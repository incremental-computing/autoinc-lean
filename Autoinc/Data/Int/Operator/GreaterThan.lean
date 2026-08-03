module
public import Autoinc.Partial
public import Autoinc.Data.Int.Change
public import Autoinc.Data.Bool.Change
public import Autoinc.Data.Product.Change
import Autoinc.Data.Tactic

namespace ΔInt
namespace GreaterThan

variable (m : Type → Type) [MonadStateOf Int m]

@[simp, expose] public def flip? (d1 d2 : Int) : ΔBool × Int :=
  if (d1 > 0 : Bool) != (d2 > 0 : Bool) then (ΔBool.flip, d2) else (ΔBool.noc, d2)

@[simp, expose] public def partial_op [Monad m] : PartialOperator Int Int Bool ΔInt ΔInt ΔBool m where
  f a b := modifyGet (fun _ => (if a > b then true else false, (a - b)))
  δf_1 dx := modifyGet (fun d => flip? d (d + dx))
  δf_2 dy := modifyGet (fun d => flip? d (d - dy))

@[expose] public def op [Monad m] := (partial_op m).toOperator

variable [ChangeMonad m] [LawfulChangeMonad m] [LawfulMonadStateOf Int m]
open LawfulChangeMonad LawfulMonadStateOf

attribute [local simp] Change.valid Change.patch

theorem valid_1 : (partial_op m).valid_1 := by
  dop_simp_valid partial_op !

theorem valid_2 : (partial_op m).valid_2 := by
  dop_simp_valid partial_op !

theorem correct_1 : (partial_op m).correct_1 := by
  dop_simp_correct partial_op <;> simp_all <;> grind

theorem correct_2 : (partial_op m).correct_2 := by
  dop_simp_correct partial_op <;> simp_all <;> grind

theorem partial_op_spec : (partial_op m).spec where
  valid_1 := valid_1 m
  valid_2 := valid_2 m
  correct_1 := correct_1 m
  correct_2 := correct_2 m


public theorem spec : Operator.spec m (op m) := PartialOperator.toOperatorSpec (partial_op m) (partial_op_spec m)


end GreaterThan
end ΔInt
