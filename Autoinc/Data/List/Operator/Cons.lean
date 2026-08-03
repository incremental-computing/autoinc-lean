module
public import Autoinc.Partial
public import Autoinc.Data.List.Change

namespace ΔList
namespace Cons

variable {α Δα : Type} [Change α Δα]
variable (m : Type → Type)

@[simp] public def partial_op [Monad m] :
                  PartialOperator α (List α)
                                    (List α)
                                  Δα (ΔList α Δα)
                                    (ΔList α Δα)
                                  m where
  f a as   := pure <| a :: as
  δf_1 Δa  := pure <| ΔList.upd 0 [Δa]
  δf_2 | .ins i xs  => pure <| ΔList.ins (i + 1) xs
       | .del i n   => pure <| ΔList.del (i + 1) n
       | .upd i Δxs => pure <| ΔList.upd (i + 1) Δxs

public def op [Monad m] := (partial_op (α:=α) (Δα:=Δα) m).toOperator


variable [ChangeMonad m] [LawfulChangeMonad m]
open LawfulChangeMonad

theorem valid_1 : (partial_op (α:=α) (Δα:=Δα) m).valid_1 := by
  dop_prep partial_op ; simp ; grind


theorem valid_2 : (partial_op (α:=α) (Δα:=Δα) m).valid_2 := by
  dop_simp_valid partial_op <;> simp <;> grind

theorem correct_1 : (partial_op (α:=α) (Δα:=Δα) m).correct_1 := by
  dop_prep partial_op ; simp

theorem correct_2 : (partial_op (α:=α) (Δα:=Δα) m).correct_2 := by
  dop_simp_correct partial_op <;> simp

theorem partial_spec : (partial_op (α:=α) (Δα:=Δα) m).spec where
  valid_1 := valid_1 m
  valid_2 := valid_2 m
  correct_1 := correct_1 m
  correct_2 := correct_2 m

theorem spec : Operator.spec m (op (α:=α) (Δα:=Δα) m) := PartialOperator.toOperatorSpec (partial_op (α:=α) (Δα:=Δα) m) (partial_spec m)

end Cons
end ΔList
