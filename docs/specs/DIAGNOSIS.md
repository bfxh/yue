# 诊断语义

## 链条

一条可听链路按顺序是：

```
event:ui/click → action:play → bank:ui → bus:sfx → device:main
```

每一跳有一个三值状态：

- `Active`：这一跳正常。
- `Inactive`：有意不响（被 Stop、被闪避、被上限裁掉）。
- `Unknown`：还不知道（包没装载、素材缺失、参数没解析、总线不可达、设备没开、语音池饿死）。

`Unknown` 不是错误，是"缺证据"。它必须带 `UnknownReason`，否则诊断无法解释。

## 结论

```
Verdict = Audible
        | Silent { hop: String, why: Why }
Why     = Intentional | Unknown(reason) | Malformed
```

`diagnose(chain)` 的规则：

1. 空链 → `Silent { hop: "<empty>", why: Malformed }`。
2. 从链首开始，返回**第一处非 `Active`** 的跳。
3. 全 `Active` → `Audible`。
4. `Inactive` → `Why::Intentional`。
5. `Unknown` → `Why::Unknown(reason)`；缺 `reason` 时落到 `AssetMissing`（保守默认）。

为什么是"第一处"而不是"最后一处"：最后一处只告诉你"总线上没信号"，第一处告诉你"信号从哪开始没了"。后者才是可行动的。

## 输出

`explain(&Verdict)` 生成稳定、可 grep 的一行：

```
audible
silent at bank:ui: unknown (bank_not_loaded)
silent at <empty>: malformed chain
```

`UnknownReason::code()` 给出稳定的 snake_case 字符串（`asset_missing`、`bank_not_loaded`…），进日志与 JSON 用它，不用 `Debug`。新增原因码必须同时更新 [`TERMINOLOGY.md`](TERMINOLOGY.md)，且不能复用旧码。

## Lean 定理

`proofs/Yue/Doctor.lean`：

- `diagnose_nil`：空链是 `silent "<empty>" malformed`。
- `diagnoseAux_all_active`：全 `Active`（含空链）扫描为 `audible`。
- `diagnose_all_active`：非空且全 `Active` → `audible`。
- `diagnose_singleton_active`：单跳 `Active` → `audible`。
- `diagnose_head_inactive`：链首 `Inactive` → `silent name intentional`，不会继续往后扫。

模型与 Rust 实现的差异：Lean 用 `String` 名字与 `Nat` 原因码，Rust 用 `String` 与 `UnknownReason` 枚举；Lean 的 `diagnose [] = malformed` 与 Rust 一致。原因码到 `Nat` 的映射是抽象，不逐码对应。详见 [`../proofs/THEOREMS.md`](../proofs/THEOREMS.md)。
