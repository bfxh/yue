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

    /// 申请一条语音。
    pub fn start(&mut self, priority: u8, frames: u64) -> StartOutcome {
        let id = self.next_id;
        self.next_id += 1;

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
}
