//! 三值链路诊断。
//!
//! 一条链路是若干跳：事件 → 动作 → 素材 → 包 → 总线 → 设备。
//! `diagnose` 返回**第一处非 Active 的跳**，而不是最后的总音量。
//! 这是 Wwise / FMOD 的 Profiler 不回答的问题。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

use yue_core::{TriState, UnknownReason};

/// 链路里的一个跳。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hop {
    /// 跳名。
    pub name: String,
    /// 状态。
    pub state: TriState,
    /// 非 Active 时的原因。
    pub reason: Option<UnknownReason>,
}

impl Hop {
    /// 构造一个 Active 的跳。
    #[must_use]
    pub fn active(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            state: TriState::Active,
            reason: None,
        }
    }

    /// 构造一个 Unknown 的跳。
    #[must_use]
    pub fn unknown(name: impl Into<String>, reason: UnknownReason) -> Self {
        Self {
            name: name.into(),
            state: TriState::Unknown,
            reason: Some(reason),
        }
    }

    /// 构造一个 Inactive 的跳。
    #[must_use]
    pub fn inactive(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            state: TriState::Inactive,
            reason: None,
        }
    }
}

/// 为什么没声。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
    /// 有意不响（Stop / 闪避 / 上限）。
    Intentional,
    /// 不知道，带原因码。
    Unknown(UnknownReason),
    /// 链路本身不成立（空链或证据缺失）。
    Malformed,
}

/// 诊断结论。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// 链路全 Active，听得见。
    Audible,
    /// 听不见，给出第一处断点。
    Silent {
        /// 断点跳名。
        hop: String,
        /// 原因。
        why: Why,
    },
}

/// 诊断一条链路。
#[must_use]
pub fn diagnose(chain: &[Hop]) -> Verdict {
    for hop in chain {
        match hop.state {
            TriState::Active => {}
            TriState::Inactive => {
                return Verdict::Silent {
                    hop: hop.name.clone(),
                    why: Why::Intentional,
                }
            }
            TriState::Unknown => {
                return Verdict::Silent {
                    hop: hop.name.clone(),
                    why: Why::Unknown(hop.reason.unwrap_or(UnknownReason::AssetMissing)),
                }
            }
        }
    }
    if chain.is_empty() {
        Verdict::Silent {
            hop: "<empty>".into(),
            why: Why::Malformed,
        }
    } else {
        Verdict::Audible
    }
}

/// 人类可读一行。
#[must_use]
pub fn explain(v: &Verdict) -> String {
    match v {
        Verdict::Audible => "audible".into(),
        Verdict::Silent { hop, why } => match why {
            Why::Intentional => format!("silent at {hop}: intentional"),
            Why::Unknown(r) => format!("silent at {hop}: unknown ({})", r.code()),
            Why::Malformed => format!("silent at {hop}: malformed chain"),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_active_is_audible() {
        let chain = vec![
            Hop::active("event"),
            Hop::active("bank"),
            Hop::active("bus"),
        ];
        assert_eq!(diagnose(&chain), Verdict::Audible);
    }

    #[test]
    fn missing_asset_is_reported_at_the_bank_hop() {
        let chain = vec![
            Hop::active("event"),
            Hop::unknown("bank:ui", UnknownReason::BankNotLoaded),
            Hop::active("bus"),
        ];
        assert_eq!(
            diagnose(&chain),
            Verdict::Silent {
                hop: "bank:ui".into(),
                why: Why::Unknown(UnknownReason::BankNotLoaded)
            }
        );
    }

    #[test]
    fn first_hop_wins() {
        let chain = vec![
            Hop::unknown("bank", UnknownReason::AssetMissing),
            Hop::unknown("bus", UnknownReason::BusUnreachable),
        ];
        match diagnose(&chain) {
            Verdict::Silent { hop, .. } => assert_eq!(hop, "bank"),
            _ => panic!(),
        }
    }

    #[test]
    fn inactive_is_intentional_not_unknown() {
        let chain = vec![Hop::active("event"), Hop::inactive("voice")];
        assert_eq!(
            diagnose(&chain),
            Verdict::Silent {
                hop: "voice".into(),
                why: Why::Intentional
            }
        );
    }

    #[test]
    fn empty_chain_is_malformed() {
        assert_eq!(
            diagnose(&[]),
            Verdict::Silent {
                hop: "<empty>".into(),
                why: Why::Malformed
            }
        );
    }

    #[test]
    fn unknown_without_reason_defaults_to_asset_missing() {
        let chain = vec![Hop {
            name: "x".into(),
            state: TriState::Unknown,
            reason: None,
        }];
        assert_eq!(
            diagnose(&chain),
            Verdict::Silent {
                hop: "x".into(),
                why: Why::Unknown(UnknownReason::AssetMissing)
            }
        );
    }

    #[test]
    fn explain_is_stable() {
        assert_eq!(explain(&Verdict::Audible), "audible");
        let s = explain(&Verdict::Silent {
            hop: "bus".into(),
            why: Why::Unknown(UnknownReason::BusUnreachable),
        });
        assert!(s.contains("bus_unreachable"));
    }
}
