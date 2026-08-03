import Autoinc.Partial
import Autoinc.Data.Set.Change

namespace ΔSet
namespace Insert

variable (α Δα : Type) [BEq α] [Hashable α] [Change α Δα]
variable (m : Type → Type) [MonadStateOf (α × HashSet α) m]

@[simp] def partial_op [Monad m] [EquivBEq α] [LawfulHashable α] : PartialOperator α (HashSet α) (HashSet α) Δα (ΔSet α) (List (ΔSet α)) m where
  f a as := do set (a, as); pure (as.insert a)
  δf_1 da := do
    let (a, a', as) ← modifyGet fun (a, as) =>
      let a' := a ⨁ da
      ((a, a', as), (a', as))
    if a == a' then
      pure []
    else
      match as.contains a, as.contains a' with
      | true, true => pure []
      | true, false => pure [ΔSet.ins (HashSet.ofList [a'])]
      | false, true => pure [ΔSet.del (HashSet.ofList [a])]
      | false, false => pure [ΔSet.del (HashSet.ofList [a]), ΔSet.ins (HashSet.ofList [a'])]
  δf_2 das := do
    let a ← modifyGet fun (a, as) => (a, (a, as ⨁ das))
    match das with
    | .ins da =>
      pure [ΔSet.ins (da \ {a})]
    | .del da =>
      pure [ΔSet.del (da \ {a})]

variable [ChangeMonad m] [LawfulChangeMonad m] [LawfulMonadStateOf (α × HashSet α) m]
variable [EquivBEq α] [LawfulHashable α] [LawfulBEq α]

theorem valid_1 : (partial_op α Δα m).valid_1 := by
  intro a as da h
  cmsimp
  cases ha : a == a ⨁ da with
  | true => simp
  | false =>
    cases h1 : as.contains a with
    | true => cases h2 : as.contains (a ⨁ da) with
      | true => simp_all [Change.valid]
      | false =>
        simp_all [Change.valid, Set.insert]
        cmsimp; set_elim; grind
    | false => cases h2 : as.contains (a ⨁ da) with
      | true => simp_all [Change.valid, Set.insert]
      | false =>
        simp_all [Change.valid, Set.insert]

theorem valid_2 : (partial_op α Δα m).valid_2 := by
  intro a as das h
  cases das with
  | ins da =>
    cmsimp
    set_elim
    simp_all [Change.valid, Set.insert]
    grind
  | del as =>
    cmsimp
    set_elim
    simp_all [Change.valid, Set.insert]
    grind

theorem correct_1 : (partial_op α Δα m).correct_1 := by
  intro a as da h
  cmsimp
  by_cases ha : a = a ⨁ da
  · rw [← ha]; simp
  · have hh : (a == a ⨁ da) = false := by simp_all
    rw [hh]; simp
    cmsimp
    congr
    by_cases h1 : as.contains a
    <;> by_cases h2 : as.contains (a ⨁ da)
    <;> simp [h1, h2] <;> ext <;> congr 1
    <;> apply Std.ExtHashSet.eq_Set <;> ext y <;> (try simp [Set.insert]) <;> grind

theorem correct_2 : (partial_op α Δα m).correct_2 := by
  intro a as das h
  cases das with
  | ins bs =>
    simp_all only [Change.valid, partial_op]
    cmsimp
    congr; ext x; congr
    apply Std.ExtHashSet.eq_Set
    simp [Set.insert]
    ext y; grind
  | del bs =>
    simp_all only [Change.valid, partial_op]
    cmsimp
    congr; ext x; congr 1
    apply Std.ExtHashSet.eq_Set
    simp [Set.insert]
    ext y; grind


def partial_spec : (partial_op α Δα m).spec where
  valid_1 := valid_1 α Δα m
  valid_2 := valid_2 α Δα m
  correct_1 := correct_1 α Δα m
  correct_2 := correct_2 α Δα m

def op [Monad m] := (partial_op α Δα m).toOperator
def spec := PartialOperator.toOperatorSpec (partial_op α Δα m) (partial_spec α Δα m)

end Insert
end ΔSet
