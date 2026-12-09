import Yue.Basic

namespace Yue

/-- 语音/事件状态机的状态。 -/
inductive VState where
  | idle
  | playing
  | stopping
  | stopped
  deriving DecidableEq, Repr

/-- 状态机命令。 -/
inductive Cmd where
  | start
  | stop
  | tick
  deriving DecidableEq, Repr

/-- 一次转移。 -/
def step : VState → Cmd → VState
  | .idle, .start => .playing
  | .idle, .stop => .idle
  | .idle, .tick => .idle
  | .playing, .start => .playing
  | .playing, .stop => .stopping
  | .playing, .tick => .playing
  | .stopping, .start => .stopping
  | .stopping, .stop => .stopping
  | .stopping, .tick => .stopped
  | .stopped, .start => .playing
  | .stopped, .stop => .stopped
  | .stopped, .tick => .stopped

/-- 只有 Start 能让状态进入 Playing。 -/
theorem only_start_enters_playing :
    ∀ (s : VState) (c : Cmd), step s c = .playing → c = .start ∨ s = .playing := by
  intro s c h
  cases s <;> cases c <;> simp [step] at h ⊢

/-- Stop 永远不会直接进入 Playing。 -/
theorem stop_never_enters_playing :
    ∀ (s : VState), step s .stop ≠ .playing := by
  intro s
  cases s <;> simp [step]

/-- Playing 收到 Stop 进入 Stopping。 -/
theorem stop_from_playing : step .playing .stop = .stopping := rfl

/-- Stopping 收到 Tick 进入 Stopped。 -/
theorem tick_settles : step .stopping .tick = .stopped := rfl

/-- Tick 不会把 Playing 变成别的状态。 -/
theorem tick_keeps_playing : step .playing .tick = .playing := rfl

end Yue
