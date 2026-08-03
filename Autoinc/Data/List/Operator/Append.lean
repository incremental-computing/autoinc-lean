module
public import Autoinc.Data.List.Change
public import Autoinc.Partial

namespace ΔList

namespace Append
open List

variable {α Δα : Type} [Change α Δα]
variable (m : Type → Type) [MonadStateOf Nat m]
@[simp] public def partial_op [Monad m] : PartialOperator (List α) (List α) (List α) (ΔList α Δα) (ΔList α Δα) (ΔList α Δα) m where
  f x y := modifyGet (fun _ => (x ++ y, x.length))
  δf_1 dx := modifyGet (fun n => (dx, n ⨁ dx.asDeltaNat))
  δf_2 dy := do pure (dy.setPos (dy.getPos + (←get)))

public def op [Monad m] := (partial_op (α:=α) (Δα:=Δα) m).toOperator


variable [ChangeMonad m] [LawfulChangeMonad m] [LawfulMonadStateOf Nat m]
open LawfulChangeMonad LawfulMonadStateOf

attribute [local grind =] drop_append drop_of_length_le take_of_length_le take_append

theorem valid_1 : (partial_op (α:=α) (Δα:=Δα) m).valid_1 := by
  dop_simp_valid partial_op <;> simp <;> grind

theorem valid_2 : (partial_op (α:=α) (Δα:=Δα) m).valid_2 := by
  dop_simp_valid partial_op <;> simp <;> grind

attribute [simp ←] List.append_assoc
theorem correct_1 : (partial_op (α:=α) (Δα:=Δα) m).correct_1 := by
  dop_simp_correct partial_op <;> simp_all [asDeltaNat]
  · grind
  · cases hv
    · simp_all only [append_nil, take_append_drop]
    · simp (disch := grind) only [take_append, Nat.sub_eq_zero_of_le, take_zero, append_nil,
      drop_append, drop_zero, ← append_assoc]
  · grind
  · cases hv
    · simp_all
    · simp (disch:=grind) [take_append, drop_append]
  · grind
  · rcases hv with hv | hv
    · rename (0 = n) => heq
      simp_all [←heq]
    · grind only [= take_of_length_le, = drop_append_of_le_length, = drop_append,
      = take_append_of_le_length, usr append_assoc, = length_drop]


attribute [local grind =] take_of_length_le drop_of_length_le
theorem correct_2 : (partial_op (α:=α) (Δα:=Δα) m).correct_2 := by
  dop_simp_correct partial_op <;> simp <;> rcases hv with hv | hv <;> try simp at hv <;> simp_all
  · simp [List.append_assoc]
  · simp [List.take_append, List.take_of_length_le]; grind
  · simp [List.take_append, List.take_of_length_le]; grind
  · simp [List.take_append, List.take_of_length_le]; grind
  · simp [List.append_assoc]
  · simp [List.take_append, List.take_of_length_le]; grind


theorem partial_spec : (partial_op (α:=α) (Δα:=Δα) m).spec where
  valid_1 := valid_1 m
  valid_2 := valid_2 m
  correct_1 := correct_1 m
  correct_2 := correct_2 m
public theorem spec : Operator.spec m (op (α:=α) (Δα:=Δα) m) := PartialOperator.toOperatorSpec (partial_op (α:=α) (Δα:=Δα) m) (partial_spec m)

end Append


end ΔList
