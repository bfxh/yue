//! 语音池：活跃上限、优先级抢占、虚拟语音。
//!
//! 规则（可判红的部分）：
//! - 活跃数永不超过 `max_active`。
//! - 抢占只发生在「严格更低的优先级」存在时；同优先级不互相踩。
//! - 被抢占的语音进 `Stopped`，不是静默消失；调用方拿到 victim id。
//! - 放不下的新语音进 `Virtual`，保留播放位置，等复活。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

/// 语音状态。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VoiceState {
    /// 正在渲染。
    Active,
    /// 被虚拟化，不渲染但保留位置。
    Virtual,
    /// 已停止。
    Stopped,
}

/// 一条语音。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Voice {
    /// 稳定 id。
    pub id: u32,
    /// 优先级，越大越重要。
    pub priority: u8,
    /// 状态。
    pub state: VoiceState,
    /// 已播放帧数（虚拟化时保留）。
    pub frames: u64,
}

/// 除活跃语音外最多保留的 Stopped/Virtual 语音数（4096）；超过时淘汰最旧的
/// Stopped（没有则最旧 Virtual）语音，避免无限 `start` 导致内存无界增长。
pub const MAX_RETAINED_VOICES: usize = 4096;

/// `start` 的结果。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StartOutcome {
    /// 直接拿到活跃语音。
    Started(u32),
    /// 池满，新语音被虚拟化。
    Virtualized(u32),
    /// 抢占了更低的优先级。
    Stolen {
        /// 新语音 id。
        id: u32,
        /// 被抢占的语音 id。
        victim: u32,
    },
}

/// 语音池。
#[derive(Debug)]
pub struct Pool {
    max_active: usize,
    voices: Vec<Voice>,
    next_id: u32,
}

impl Pool {
    /// 构造。`max_active` 至少为 1。
    #[must_use]
    pub fn new(max_active: usize) -> Self {
        Self {
            max_active: max_active.max(1),
            voices: Vec::new(),
            next_id: 1,
        }
    }

    /// 活跃语音数。
    #[must_use]
    pub fn active(&self) -> usize {
        self.voices
            .iter()
            .filter(|v| v.state == VoiceState::Active)
            .count()
    }

    /// 虚拟语音数。
    #[must_use]
    pub fn virtualized(&self) -> usize {
        self.voices
            .iter()
            .filter(|v| v.state == VoiceState::Virtual)
            .count()
    }

    /// 按 id 取语音。
    #[must_use]
    pub fn get(&self, id: u32) -> Option<&Voice> {
        self.voices.iter().find(|v| v.id == id)
    }

    /// 当前活跃语音的 id 列表（升序）。
    #[must_use]
    pub fn active_ids(&self) -> Vec<u32> {
        let mut ids: Vec<u32> = self
            .voices
            .iter()
            .filter(|v| v.state == VoiceState::Active)
            .map(|v| v.id)
            .collect();
        ids.sort_unstable();
        ids
    }

    /// 把当前活跃语音的 id 按存储顺序写入 `out`，不分配堆内存。
    ///
    /// 成功返回写入数量。`out` 容量小于活跃语音数时返回 `Err(needed)`，且
    /// 不修改 `out`。语音按创建顺序存储，因此在 `next_id` 未发生 32 位回绕时
    /// 写出的 id 严格递增。
    ///
    /// # Errors
    ///
    /// `out.len()` 小于当前活跃语音数时返回 `Err(活跃语音数)`。
    pub fn active_ids_into(&self, out: &mut [u32]) -> Result<usize, usize> {
        let needed = self.active();
        if out.len() < needed {
            return Err(needed);
        }
        let mut written = 0usize;
        for v in &self.voices {
            if v.state == VoiceState::Active {
                out[written] = v.id;
                written += 1;
            }
        }
        Ok(written)
    }

    fn evict_oldest_retained(&mut self) {
        let pos = self
            .voices
            .iter()
            .position(|v| v.state == VoiceState::Stopped)
            .or_else(|| {
                self.voices
                    .iter()
                    .position(|v| v.state == VoiceState::Virtual)
            });
        if let Some(index) = pos {
            self.voices.remove(index);
        }
    }

    fn allocate_voice_id(&mut self) -> u32 {
        let start = if self.next_id == 0 { 1 } else { self.next_id };
        let mut candidate = start;
        loop {
            if !self.voices.iter().any(|v| v.id == candidate) {
                self.next_id = if candidate == u32::MAX {
                    1
                } else {
                    candidate + 1
                };
                return candidate;
            }
            candidate = if candidate == u32::MAX {
                1
            } else {
                candidate + 1
            };
            if candidate == start {
                // 非零 id 空间耗尽在现实中不可达（受 MAX_RETAINED_VOICES 约束）；
                // 回退到 0 保证不 panic，0 从未被分配过。
                self.next_id = 1;
                return 0;
            }
        }
    }

    /// 申请一条语音。
    ///
    /// 保留的 Stopped/Virtual 语音超过 [`MAX_RETAINED_VOICES`] 时先淘汰最旧的
    /// 非活跃语音；`next_id` 到达 `u32::MAX` 后从 1 回绕并跳过仍在使用的 id。
    pub fn start(&mut self, priority: u8, frames: u64) -> StartOutcome {
        let retained_limit = self.max_active.saturating_add(MAX_RETAINED_VOICES);
        if self.voices.len() >= retained_limit {
            self.evict_oldest_retained();
        }
        let id = self.allocate_voice_id();

        if self.active() < self.max_active {
            self.voices.push(Voice {
                id,
                priority,
                state: VoiceState::Active,
                frames,
            });
            return StartOutcome::Started(id);
        }

        let victim = self
            .voices
            .iter()
            .filter(|v| v.state == VoiceState::Active && v.priority < priority)
            .min_by_key(|v| (v.priority, v.id))
            .map(|v| v.id);

        if let Some(victim_id) = victim {
            if let Some(v) = self.voices.iter_mut().find(|v| v.id == victim_id) {
                v.state = VoiceState::Stopped;
            }
            self.voices.push(Voice {
                id,
                priority,
                state: VoiceState::Active,
                frames,
            });
            return StartOutcome::Stolen {
                id,
                victim: victim_id,
            };
        }

        self.voices.push(Voice {
            id,
            priority,
            state: VoiceState::Virtual,
            frames,
        });
        StartOutcome::Virtualized(id)
    }

    /// 停止。返回是否命中。
    pub fn stop(&mut self, id: u32) -> bool {
        if let Some(v) = self.voices.iter_mut().find(|v| v.id == id) {
            v.state = VoiceState::Stopped;
            true
        } else {
            false
        }
    }

    /// 复活一条虚拟语音；池满则失败。
    pub fn revive(&mut self, id: u32) -> bool {
        let has_slot = self.active() < self.max_active;
        if !has_slot {
            return false;
        }
        if let Some(v) = self.voices.iter_mut().find(|v| v.id == id) {
            if v.state == VoiceState::Virtual {
                v.state = VoiceState::Active;
                return true;
            }
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn active_never_exceeds_max() {
        let mut p = Pool::new(4);
        for i in 0..20u8 {
            p.start(i, 0);
        }
        assert!(p.active() <= 4);
    }

    #[test]
    fn low_priority_is_stolen_first() {
        let mut p = Pool::new(2);
        p.start(10, 0);
        p.start(1, 0);
        let out = p.start(5, 0);
        match out {
            StartOutcome::Stolen { victim, .. } => {
                assert_eq!(p.get(victim).unwrap().state, VoiceState::Stopped);
            }
            other => panic!("expected steal, got {other:?}"),
        }
        assert_eq!(p.active(), 2);
    }

    #[test]
    fn equal_priority_is_not_stolen() {
        let mut p = Pool::new(1);
        p.start(5, 0);
        let out = p.start(5, 0);
        assert!(matches!(out, StartOutcome::Virtualized(_)));
        assert_eq!(p.active(), 1);
        assert_eq!(p.virtualized(), 1);
    }

    #[test]
    fn stop_frees_a_slot() {
        let mut p = Pool::new(1);
        let out = p.start(1, 0);
        let id = match out {
            StartOutcome::Started(id) => id,
            _ => unreachable!(),
        };
        assert!(p.stop(id));
        assert_eq!(p.active(), 0);
        assert!(matches!(p.start(1, 0), StartOutcome::Started(_)));
    }

    #[test]
    fn revive_only_when_slot_exists() {
        let mut p = Pool::new(1);
        p.start(1, 0);
        let v = match p.start(1, 0) {
            StartOutcome::Virtualized(id) => id,
            _ => unreachable!(),
        };
        assert!(!p.revive(v));
        let active = p
            .voices
            .iter()
            .find(|x| x.state == VoiceState::Active)
            .unwrap()
            .id;
        p.stop(active);
        assert!(p.revive(v));
    }

    #[test]
    fn active_ids_into_matches_active_ids_and_checks_capacity() {
        let mut p = Pool::new(2);
        assert_eq!(p.active_ids_into(&mut []), Ok(0));
        p.start(1, 10);
        p.start(3, 20);
        let virtualized = match p.start(1, 30) {
            StartOutcome::Virtualized(id) => id,
            other => panic!("expected virtualized, got {other:?}"),
        };
        assert_eq!(p.get(virtualized).unwrap().state, VoiceState::Virtual);

        let mut buf = [0u32; 2];
        assert_eq!(p.active_ids_into(&mut buf), Ok(2));
        assert_eq!(buf.to_vec(), p.active_ids());

        let mut small = [0xAAAA_AAAAu32; 1];
        assert_eq!(p.active_ids_into(&mut small), Err(2));
        assert_eq!(small, [0xAAAA_AAAA]);
    }

    #[test]
    fn active_ids_into_writes_only_prefix_and_never_touches_buffer_on_error() {
        let mut p = Pool::new(3);
        let a = match p.start(1, 10) {
            StartOutcome::Started(id) => id,
            other => panic!("expected started, got {other:?}"),
        };
        let b = match p.start(2, 20) {
            StartOutcome::Started(id) => id,
            other => panic!("expected started, got {other:?}"),
        };
        let c = match p.start(3, 30) {
            StartOutcome::Started(id) => id,
            other => panic!("expected started, got {other:?}"),
        };
        assert!(p.stop(b));
        let d = match p.start(4, 40) {
            StartOutcome::Started(id) => id,
            other => panic!("expected started, got {other:?}"),
        };
        let _ = match p.start(1, 50) {
            StartOutcome::Virtualized(id) => id,
            other => panic!("expected virtualized, got {other:?}"),
        };

        let mut big = [0xDEAD_BEEFu32; 8];
        assert_eq!(p.active_ids_into(&mut big), Ok(3));
        assert_eq!(&big[..3], &[a, c, d]);
        assert!(big[3..].iter().all(|&x| x == 0xDEAD_BEEF));

        let mut exact = [0u32; 3];
        assert_eq!(p.active_ids_into(&mut exact), Ok(3));
        assert_eq!(exact, [a, c, d]);

        for short_len in 0..3 {
            let mut small = vec![0xA5A5_5A5Au32; short_len];
            let before = small.clone();
            assert_eq!(p.active_ids_into(&mut small), Err(3));
            assert_eq!(small, before);
        }

        assert!(p.stop(a));
        assert!(p.stop(c));
        assert!(p.stop(d));
        assert_eq!(p.active_ids_into(&mut []), Ok(0));
        let mut untouched = [0x1111_2222u32; 4];
        assert_eq!(p.active_ids_into(&mut untouched), Ok(0));
        assert_eq!(untouched, [0x1111_2222; 4]);
    }

    #[test]
    fn victim_is_lowest_priority_then_lowest_id() {
        let mut p = Pool::new(3);
        p.start(2, 0);
        p.start(2, 0);
        p.start(3, 0);
        match p.start(9, 0) {
            StartOutcome::Stolen { victim, .. } => {
                assert_eq!(p.get(victim).unwrap().priority, 2);
            }
            _ => panic!(),
        }
    }

    #[test]
    fn stop_then_revive_respects_state_and_capacity() {
        let mut p = Pool::new(2);
        assert!(!p.stop(99));
        assert!(!p.revive(99));

        let a = match p.start(5, 10) {
            StartOutcome::Started(id) => id,
            other => panic!("expected started, got {other:?}"),
        };
        let b = match p.start(3, 20) {
            StartOutcome::Started(id) => id,
            other => panic!("expected started, got {other:?}"),
        };
        let v = match p.start(1, 30) {
            StartOutcome::Virtualized(id) => id,
            other => panic!("expected virtualized, got {other:?}"),
        };

        assert!(!p.revive(v));
        assert_eq!(p.get(v).unwrap().state, VoiceState::Virtual);
        assert_eq!(p.get(v).unwrap().frames, 30);

        assert!(p.stop(v));
        assert_eq!(p.get(v).unwrap().state, VoiceState::Stopped);
        assert!(!p.revive(v));
        assert!(p.stop(v));
        assert_eq!(p.get(v).unwrap().state, VoiceState::Stopped);

        assert!(p.stop(b));
        assert_eq!(p.active(), 1);
        let c = match p.start(4, 40) {
            StartOutcome::Started(id) => id,
            other => panic!("expected started, got {other:?}"),
        };
        let w = match p.start(0, 50) {
            StartOutcome::Virtualized(id) => id,
            other => panic!("expected virtualized, got {other:?}"),
        };
        assert!(!p.revive(w));
        assert!(p.stop(a));
        assert!(p.revive(w));
        assert_eq!(p.get(w).unwrap().state, VoiceState::Active);
        assert_eq!(p.get(w).unwrap().priority, 0);
        assert_eq!(p.get(w).unwrap().frames, 50);
        assert!(!p.revive(w));
        assert!(!p.revive(a));
        assert_eq!(p.get(a).unwrap().state, VoiceState::Stopped);
        assert_eq!(p.get(c).unwrap().state, VoiceState::Active);
        assert_eq!(p.active(), 2);
        assert_eq!(p.virtualized(), 0);
    }
}

#[cfg(test)]
mod retention_tests {
    use super::*;

    #[test]
    fn pool_bounds_retained_voices_and_handles_id_wrap() {
        let mut p = Pool::new(1);
        let active = match p.start(1, 0) {
            StartOutcome::Started(id) => id,
            other => panic!("expected started, got {other:?}"),
        };
        let mut first_virtual = 0;
        let mut last_virtual = 0;
        for _ in 0..=MAX_RETAINED_VOICES {
            let id = match p.start(0, 1) {
                StartOutcome::Virtualized(id) => id,
                other => panic!("expected virtualized, got {other:?}"),
            };
            if first_virtual == 0 {
                first_virtual = id;
            }
            last_virtual = id;
        }
        assert_eq!(p.voices.len(), 1 + MAX_RETAINED_VOICES);
        assert!(p.get(first_virtual).is_none());
        assert!(p.get(active).is_some());
        assert!(p.get(last_virtual).is_some());
        assert_eq!(p.active(), 1);

        let mut wrap = Pool::new(4);
        wrap.next_id = u32::MAX;
        let a = match wrap.start(1, 0) {
            StartOutcome::Started(id) => id,
            other => panic!("expected started, got {other:?}"),
        };
        let b = match wrap.start(1, 0) {
            StartOutcome::Started(id) => id,
            other => panic!("expected started, got {other:?}"),
        };
        assert_eq!(a, u32::MAX);
        assert_eq!(b, 1);
        wrap.next_id = 1;
        let c = match wrap.start(1, 0) {
            StartOutcome::Started(id) => id,
            other => panic!("expected started, got {other:?}"),
        };
        assert_eq!(c, 2);
        assert_ne!(a, c);
    }
}
