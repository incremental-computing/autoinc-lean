module
public import Autoinc.Partial
public import Autoinc.Data.Nat.Change
import Autoinc.Data.Tactic

namespace ΔNat
namespace Add
variable (m : Type → Type)

@[simp] def partial_op [Monad m] : PartialOperator Nat Nat Nat ΔNat ΔNat ΔNat m where
  f a b := pure (a + b)
  δf_1 := pure
  δf_2 := pure

public def op [Monad m] := (partial_op m).toOperator

variable [ChangeMonad m] [LawfulChangeMonad m]

theorem valid_1 : (partial_op m).valid_1 := by
  dop_simp_valid partial_op !

theorem valid_2 : (partial_op m).valid_2 := by
  dop_simp_valid partial_op !

theorem correct_1 : (partial_op m).correct_1 := by
  dop_simp_correct partial_op !

theorem correct_2 : (partial_op m).correct_2 := by
  dop_simp_correct partial_op !


theorem partial_spec : (partial_op m).spec where
  valid_1 := valid_1 m
  valid_2 := valid_2 m
  correct_1 := correct_1 m
  correct_2 := correct_2 m

public theorem spec : Operator.spec m (op m) := PartialOperator.toOperatorSpec (partial_op m) (partial_spec m)

end Add
end ΔNat
