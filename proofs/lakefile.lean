import Lake
open Lake DSL

package yue_proofs where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib Yue where
  srcDir := "."
