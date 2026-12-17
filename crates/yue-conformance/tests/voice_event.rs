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
