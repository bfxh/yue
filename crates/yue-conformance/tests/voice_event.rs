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
