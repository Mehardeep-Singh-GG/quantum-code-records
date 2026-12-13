import Lake
open Lake DSL

package «ame_record» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]
  moreLeanArgs := #["-j1"]

@[default_target]
lean_lib «AmeRecord» where
  roots := #[`AmeRecord]
