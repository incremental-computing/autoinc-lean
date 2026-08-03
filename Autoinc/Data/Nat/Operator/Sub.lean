module
public import Autoinc.Partial
public import Autoinc.Data.Nat.Change
import Autoinc.Data.Tactic

namespace ΔNat
namespace Sub
open ΔNat
variable (m : Type → Type) [MonadStateOf (Nat × Nat) m]

/-
To avoid costly branches, we simply use recomputation and difference to implement the ΔSub operator.
-/

@[simp] def partial_op [Monad m] : PartialOperator Nat Nat Nat ΔNat ΔNat ΔNat m where
  f x y := modifyGet (fun _ => (x - y, ⟨x, y⟩))
  δf_1 dx := modifyGet
    (fun ⟨x, y⟩ => let x' := x ⨁ dx; ((x' - y) ⊖ (x - y), (x', y)))
  δf_2 dy := modifyGet
    (fun ⟨x, y⟩ => let y' := y ⨁ dy; ((x - y') ⊖ (x - y), (x, y')))

public def op [Monad m] := (partial_op m).toOperator

variable [ChangeMonad m] [LawfulChangeMonad m] [LawfulMonadStateOf (Nat × Nat) m]

open LawfulChangeMonad LawfulMonadStateOf
theorem valid_1 : (partial_op m).valid_1 := by
  dop_simp_valid partial_op <;> simp_all [Difference.diff] <;> grind


theorem valid_2 : (partial_op m).valid_2 := by
  dop_simp_valid partial_op <;> simp_all [Difference.diff] <;> grind


theorem correct_1 : (partial_op m).correct_1 := by
  dop_simp_correct partial_op <;> simp [Difference.diff] <;> grind


theorem correct_2 : (partial_op m).correct_2 := by
  dop_simp_correct partial_op <;> simp [Difference.diff] <;> grind

theorem partial_spec : (partial_op m).spec where
  valid_1 := valid_1 m
  valid_2 := valid_2 m
  correct_1 := correct_1 m
  correct_2 := correct_2 m

public theorem spec : Operator.spec m (op m) := PartialOperator.toOperatorSpec (partial_op m) (partial_spec m)


end Sub
end ΔNat
