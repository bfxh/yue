//! 语音池与事件状态机的随机操作不变量。

use yue_event::{run, Cmd, State};
use yue_voice::{Pool, StartOutcome, VoiceState};

fn lcg(seed: &mut u64) -> u32 {
    *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
    (*seed >> 33) as u32
}

#[test]
fn pool_never_exceeds_capacity_under_random_operations() {
    let mut seed = 41u64;
    for case in 0..100 {
        let max = 1 + (lcg(&mut seed) % 8) as usize;
        let mut pool = Pool::new(max);
        let mut live: Vec<u32> = Vec::new();
        for _ in 0..500 {
            match lcg(&mut seed) % 10 {
                0..=6 => {
                    let out = pool.start((lcg(&mut seed) % 8) as u8, u64::from(lcg(&mut seed)));
                    match out {
                        StartOutcome::Started(id) | StartOutcome::Virtualized(id) => live.push(id),
                        StartOutcome::Stolen { id, victim } => {
                            live.retain(|&x| x != victim);
                            live.push(id);
                        }
                    }
                }
                7..=8 => {
                    if !live.is_empty() {
                        let idx = (lcg(&mut seed) as usize) % live.len();
                        let id = live.remove(idx);
                        let _ = pool.stop(id);
                    }
                }
                _ => {
                    if !live.is_empty() {
                        let idx = (lcg(&mut seed) as usize) % live.len();
                        let _ = pool.revive(live[idx]);
                    }
                }
            }
            assert!(pool.active() <= max, "case {case}");
            assert!(pool.virtualized() <= 500);
        }
        for v in pool.active_ids() {
            assert_eq!(pool.get(v).unwrap().state, VoiceState::Active);
        }
    }
}

#[test]
fn event_state_machine_invariants_hold_under_random_commands() {
    let mut seed = 43u64;
    let cmds = [Cmd::Start, Cmd::Stop, Cmd::Tick];
    for case in 0..200 {
        let mut s = State::Idle;
        for _ in 0..200 {
            let c = cmds[(lcg(&mut seed) % 3) as usize];
            let next = yue_event::step(s, c);
            if next == State::Playing && s != State::Playing {
                assert_eq!(c, Cmd::Start, "case {case}");
            }
            if c == Cmd::Stop {
                assert_ne!(next, State::Playing);
            }
            s = next;
        }
        let _ = run(s, &[]);
    }
}
#[test]
fn pool_steal_rule_victim_min_and_active_ids_into_under_random_operations() {
    let mut seed = 47u64;
    for case in 0..100 {
        let max = 1 + (lcg(&mut seed) % 8) as usize;
        let mut pool = Pool::new(max);
        let mut live: Vec<u32> = Vec::new();
        for _ in 0..500 {
            match lcg(&mut seed) % 10 {
                0..=6 => {
                    let priority = (lcg(&mut seed) % 8) as u8;
                    let before: Vec<(u32, u8)> = pool
                        .active_ids()
                        .into_iter()
                        .map(|id| (id, pool.get(id).unwrap().priority))
                        .collect();
                    let was_full = pool.active() == max;
                    let lower: Vec<(u32, u8)> = before
                        .iter()
                        .copied()
                        .filter(|&(_, pr)| pr < priority)
                        .collect();
                    let out = pool.start(priority, u64::from(lcg(&mut seed)));
                    match out {
                        StartOutcome::Stolen { id, victim } => {
                            assert!(was_full, "case {case}");
                            let victim_priority = before
                                .iter()
                                .find(|&&(vid, _)| vid == victim)
                                .expect("victim was active")
                                .1;
                            assert!(victim_priority < priority, "case {case}");
                            let expected_victim = lower
                                .iter()
                                .copied()
                                .min_by_key(|&(vid, pr)| (pr, vid))
                                .expect("lower priority active exists")
                                .0;
                            assert_eq!(victim, expected_victim, "case {case}");
                            assert_eq!(pool.get(victim).unwrap().state, VoiceState::Stopped);
                            live.retain(|&x| x != victim);
                            live.push(id);
                        }
                        StartOutcome::Started(id) => {
                            assert!(!was_full, "case {case}");
                            live.push(id);
                        }
                        StartOutcome::Virtualized(id) => {
                            assert!(was_full, "case {case}");
                            assert!(lower.is_empty(), "stole lower priority in case {case}");
                            live.push(id);
                        }
                    }
                }
                7..=8 => {
                    if !live.is_empty() {
                        let idx = (lcg(&mut seed) as usize) % live.len();
                        let id = live.remove(idx);
                        let _ = pool.stop(id);
                    }
                }
                _ => {
                    if !live.is_empty() {
                        let idx = (lcg(&mut seed) as usize) % live.len();
                        let _ = pool.revive(live[idx]);
                    }
                }
            }

            let expected = pool.active_ids();
            let mut buf = vec![0u32; expected.len()];
            assert_eq!(pool.active_ids_into(&mut buf), Ok(expected.len()));
            assert_eq!(buf, expected, "case {case}");
            if !expected.is_empty() {
                let mut small = vec![u32::MAX; expected.len() - 1];
                let untouched = small.clone();
                assert_eq!(pool.active_ids_into(&mut small), Err(expected.len()));
                assert_eq!(small, untouched, "case {case}");
            }
            assert!(pool.active() <= max, "case {case}");
        }
        let mut buf = [0u32; 8];
        assert_eq!(pool.active_ids_into(&mut buf), Ok(pool.active()));
    }
}

#[test]
fn pool_active_ids_into_prefix_tail_and_error_immutability_under_random_operations() {
    let mut seed = 59u64;
    for case in 0..60 {
        let max = 1 + (lcg(&mut seed) % 8) as usize;
        let mut pool = Pool::new(max);
        let mut live: Vec<u32> = Vec::new();
        for _ in 0..300 {
            match lcg(&mut seed) % 10 {
                0..=6 => {
                    let out = pool.start((lcg(&mut seed) % 8) as u8, u64::from(lcg(&mut seed)));
                    match out {
                        StartOutcome::Started(id) | StartOutcome::Virtualized(id) => live.push(id),
                        StartOutcome::Stolen { id, victim } => {
                            live.retain(|&x| x != victim);
                            live.push(id);
                        }
                    }
                }
                7..=8 => {
                    if !live.is_empty() {
                        let idx = (lcg(&mut seed) as usize) % live.len();
                        let id = live.remove(idx);
                        let _ = pool.stop(id);
                    }
                }
                _ => {
                    if !live.is_empty() {
                        let idx = (lcg(&mut seed) as usize) % live.len();
                        let _ = pool.revive(live[idx]);
                    }
                }
            }

            let expected = pool.active_ids();
            let needed = expected.len();
            let extra = (lcg(&mut seed) % 5) as usize;
            let mut big = vec![0xDEAD_BEEFu32; needed + extra];
            assert_eq!(pool.active_ids_into(&mut big), Ok(needed), "case {case}");
            assert_eq!(&big[..needed], expected.as_slice(), "case {case}");
            assert!(
                big[needed..].iter().all(|&x| x == 0xDEAD_BEEF),
                "tail overwritten in case {case}"
            );
            if needed > 0 {
                for short_len in [0, needed / 2, needed - 1] {
                    let mut small = vec![0xA5A5_5A5Au32; short_len];
                    let before = small.clone();
                    assert_eq!(pool.active_ids_into(&mut small), Err(needed), "case {case}");
                    assert_eq!(small, before, "error mutated buffer in case {case}");
                }
            }
        }
    }
}

#[test]
fn pool_stop_revive_semantics_match_oracle_under_random_operations() {
    use std::collections::BTreeMap;

    let mut seed = 53u64;
    for case in 0..100 {
        let max = 1 + (lcg(&mut seed) % 8) as usize;
        let mut pool = Pool::new(max);
        let mut model: BTreeMap<u32, (u8, u64, VoiceState)> = BTreeMap::new();
        let mut next_id = 1u32;
        for _ in 0..500 {
            match lcg(&mut seed) % 12 {
                0..=6 => {
                    let priority = (lcg(&mut seed) % 8) as u8;
                    let frames = u64::from(lcg(&mut seed));
                    let active: Vec<(u32, u8)> = model
                        .iter()
                        .filter(|(_, (_, _, state))| *state == VoiceState::Active)
                        .map(|(&id, &(priority, _, _))| (id, priority))
                        .collect();
                    let expected = if active.len() < max {
                        StartOutcome::Started(next_id)
                    } else if let Some(&(victim, _)) = active
                        .iter()
                        .filter(|&&(_, pr)| pr < priority)
                        .min_by_key(|&&(id, pr)| (pr, id))
                    {
                        StartOutcome::Stolen {
                            id: next_id,
                            victim,
                        }
                    } else {
                        StartOutcome::Virtualized(next_id)
                    };
                    let out = pool.start(priority, frames);
                    assert_eq!(out, expected, "case {case}");
                    if let StartOutcome::Stolen { victim, .. } = expected {
                        model.get_mut(&victim).expect("victim in model").2 = VoiceState::Stopped;
                    }
                    let state = match expected {
                        StartOutcome::Virtualized(_) => VoiceState::Virtual,
                        _ => VoiceState::Active,
                    };
                    model.insert(next_id, (priority, frames, state));
                    next_id += 1;
                }
                7..=8 => {
                    let target = if !model.is_empty() && lcg(&mut seed) % 4 != 0 {
                        let idx = (lcg(&mut seed) as usize) % model.len();
                        *model.keys().nth(idx).expect("key in model")
                    } else {
                        next_id + 7
                    };
                    let expected = model.contains_key(&target);
                    assert_eq!(pool.stop(target), expected, "case {case}");
                    if let Some(entry) = model.get_mut(&target) {
                        entry.2 = VoiceState::Stopped;
                    }
                }
                _ => {
                    let target = if !model.is_empty() && lcg(&mut seed) % 5 != 0 {
                        let idx = (lcg(&mut seed) as usize) % model.len();
                        *model.keys().nth(idx).expect("key in model")
                    } else {
                        next_id + 9
                    };
                    let active_before = model
                        .values()
                        .filter(|(_, _, state)| *state == VoiceState::Active)
                        .count();
                    let is_virtual = model
                        .get(&target)
                        .is_some_and(|entry| entry.2 == VoiceState::Virtual);
                    let expected = active_before < max && is_virtual;
                    assert_eq!(pool.revive(target), expected, "case {case}");
                    if expected {
                        model.get_mut(&target).expect("target in model").2 = VoiceState::Active;
                    }
                }
            }

            assert_eq!(
                pool.active(),
                model
                    .values()
                    .filter(|(_, _, state)| *state == VoiceState::Active)
                    .count(),
                "case {case}"
            );
            assert_eq!(
                pool.virtualized(),
                model
                    .values()
                    .filter(|(_, _, state)| *state == VoiceState::Virtual)
                    .count(),
                "case {case}"
            );
            for (&id, &(priority, frames, state)) in &model {
                let voice = pool.get(id).expect("voice in pool");
                assert_eq!(voice.priority, priority, "case {case}");
                assert_eq!(voice.frames, frames, "case {case}");
                assert_eq!(voice.state, state, "case {case}");
            }
            let expected_active: Vec<u32> = model
                .iter()
                .filter(|(_, (_, _, state))| *state == VoiceState::Active)
                .map(|(&id, _)| id)
                .collect();
            assert_eq!(pool.active_ids(), expected_active, "case {case}");
        }
    }
}
