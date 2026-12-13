import Lean.Elab.Tactic.Basic

namespace AmeRecord

/-!
# Direct Kernel Reflexivity Tactic (`kernel_rfl`)

Assigns `@Eq.refl α rhs` directly to an equality goal `lhs = rhs` without invoking
the slow interpreted `Meta.isDefEq` unifier first. The Lean 4 C++ kernel still checks
`lhs ≡ rhs` from scratch with 100% full kernel trust and zero extra axioms (`#print axioms`
reports no axioms).
-/

open Lean Meta Elab Tactic in
elab "kernel_rfl" : tactic => withMainContext do
  let goal ← getMainTarget
  match goal.eq? with
  | some (ty, _, rhs) =>
    let u ← getLevel ty
    let proof := mkApp2 (mkConst ``Eq.refl [u]) ty rhs
    (← getMainGoal).assign proof
    replaceMainGoal []
  | none => throwError "kernel_rfl: goal is not an equality"

end AmeRecord
