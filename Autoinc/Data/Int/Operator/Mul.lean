module
public import Autoinc.Partial
public import Autoinc.Data.Int.Change
import Autoinc.Data.Tactic


namespace ΔInt
namespace Mul

variable (m : Type → Type)  [MonadStateOf (Int × Int) m]

@[simp, expose] public def partial_op [Monad m] : PartialOperator Int Int Int ΔInt ΔInt ΔInt m where
  f x y := modifyGet (fun _ => (x * y, (x, y)))
  δf_1 dx := modifyGet (fun ⟨x, y⟩ => (dx * y, (x + dx, y)))
  δf_2 dy := modifyGet (fun ⟨x, y⟩ => (dy * x, (x, y + dy)))

@[expose] public def op [Monad m] := (partial_op m).toOperator


variable [ChangeMonad m] [LawfulChangeMonad m] [LawfulMonadStateOf (Int × Int) m]
open LawfulChangeMonad LawfulMonadStateOf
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

end Mul
end ΔInt
