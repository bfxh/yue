//! 事件层的语音状态机。
//!
//! 四个状态、三条命令，转移表是穷举的（`step` 对每个组合都有定义）。
//! 不变量：**只有 `Start` 能进入 `Playing`**；`Stop` 永远不会把语音从
//! `Idle`/`Stopped` 拉起来。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

/// 语音状态。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    /// 空闲。
    Idle,
    /// 播放中。
    Playing,
    /// 收尾（等最后一个块渲染完）。
    Stopping,
    /// 已停止。
    Stopped,
}

/// 命令。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cmd {
    /// 起播。
    Start,
    /// 停止。
    Stop,
    /// 时钟推进一个块。
    Tick,
}

/// 状态转移。
#[must_use]
pub fn step(state: State, cmd: Cmd) -> State {
    match (state, cmd) {
        (_, Cmd::Start) => match state {
            State::Stopping => State::Stopping,
            _ => State::Playing,
        },
        (State::Playing, Cmd::Stop) => State::Stopping,
        (State::Stopping, Cmd::Tick) => State::Stopped,
        (s, _) => s,
    }
}

/// 一条语音在若干命令后的状态。
#[must_use]
pub fn run(state: State, cmds: &[Cmd]) -> State {
    cmds.iter().fold(state, |s, &c| step(s, c))
}

#[cfg(test)]
mod tests {
    use super::*;

    const STATES: [State; 4] = [State::Idle, State::Playing, State::Stopping, State::Stopped];
    const CMDS: [Cmd; 3] = [Cmd::Start, Cmd::Stop, Cmd::Tick];

    #[test]
    fn only_start_enters_playing() {
        for s in STATES {
            for c in CMDS {
                if s != State::Playing && step(s, c) == State::Playing {
                    assert_eq!(c, Cmd::Start, "state {s:?} cmd {c:?}");
                }
            }
        }
    }

    #[test]
    fn stop_never_restarts() {
        for s in STATES {
            let next = step(s, Cmd::Stop);
            assert_ne!(next, State::Playing, "state {s:?}");
        }
    }

    #[test]
    fn tick_only_moves_stopping_to_stopped() {
        for s in STATES {
            let next = step(s, Cmd::Tick);
            if next != s {
                assert_eq!(s, State::Stopping);
                assert_eq!(next, State::Stopped);
            }
        }
    }

    #[test]
    fn playing_stops_then_stops_after_tick() {
        assert_eq!(step(State::Playing, Cmd::Stop), State::Stopping);
        assert_eq!(step(State::Stopping, Cmd::Tick), State::Stopped);
    }

    #[test]
    fn start_is_idempotent_while_playing() {
        for _ in 0..10 {
            assert_eq!(step(State::Playing, Cmd::Start), State::Playing);
        }
    }

    #[test]
    fn run_composes() {
        assert_eq!(
            run(State::Idle, &[Cmd::Start, Cmd::Tick, Cmd::Stop, Cmd::Tick]),
            State::Stopped
        );
        assert_eq!(run(State::Idle, &[Cmd::Stop]), State::Idle);
    }
}
