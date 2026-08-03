module
public import Autoinc.Partial
public import Autoinc.Data.Nat.Change
import Autoinc.Data.Tactic

namespace ΔNat
namespace Mul

variable (m : Type → Type)  [MonadStateOf (Nat × Nat) m]

-- Inefficient implementation
@[simp] def partial_op [Monad m] : PartialOperator Nat Nat Nat ΔNat ΔNat ΔNat m where
  f x y := modifyGet (fun _ => (x * y, (x, y)))
  δf_1 | .inc n => modifyGet (fun (x, y) => (.inc (n * y), (x + n, y)))
       | .dec n => modifyGet (fun (x, y) => (.dec (n * y), (x - n, y)))
  δf_2 | .inc n => modifyGet (fun (x, y) => (.inc (n * x), (x, y + n)))
       | .dec n => modifyGet (fun (x, y) => (.dec (n * x), (x, y - n)))

public def op [Monad m] := (partial_op m).toOperator

attribute [local simp] Nat.sub_mul
  Nat.mul_sub_left_distrib Nat.mul_sub_right_distrib
  Nat.add_mul Nat.mul_add

variable [ChangeMonad m] [LawfulChangeMonad m] [LawfulMonadStateOf (Nat × Nat) m]
open LawfulChangeMonad LawfulMonadStateOf
theorem valid_1 : (partial_op m).valid_1 := by
  dop_simp_valid partial_op !
  apply Nat.mul_le_mul_right
  omega

theorem valid_2 : (partial_op m).valid_2 := by
  dop_simp_valid partial_op !
  conv => rhs; rw [Nat.mul_comm]
  apply Nat.mul_le_mul_left
  omega




theorem correct_1 : (partial_op m).correct_1 := by
  dop_simp_correct partial_op <;>
  grind [Nat.sub_mul]



theorem correct_2 : (partial_op m).correct_2 := by
  dop_simp_correct partial_op <;>
  grind [Nat.mul_comm, Nat.sub_mul]

theorem partial_spec : (partial_op m).spec where
  valid_1 := valid_1 m
  valid_2 := valid_2 m
  correct_1 := correct_1 m
  correct_2 := correct_2 m

public theorem spec : Operator.spec m (op m) := PartialOperator.toOperatorSpec (partial_op m) (partial_spec m)


end Mul
end ΔNat
