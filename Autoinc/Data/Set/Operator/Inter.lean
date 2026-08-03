import Autoinc.Partial
import Autoinc.Data.Set.Change

namespace ΔSet
namespace Inter

variable (α : Type) [BEq α] [Hashable α]
variable (m : Type → Type) [MonadStateOf (HashSet α × HashSet α) m]

@[simp] def partial_op [Monad m] [EquivBEq α] [LawfulHashable α] : PartialOperator (HashSet α) (HashSet α) (HashSet α) (ΔSet α) (ΔSet α) (ΔSet α) m where
  f a b := do set (a,b); pure (a.inter b)
  δf_1 da := do
    let b ← modifyGet fun (a, b) => (b, (a ⨁ da, b))
    match da with
    | .ins da =>
      pure (ΔSet.ins (da ∩ b))
    | .del da =>
      pure (ΔSet.del (da ∩ b))
  δf_2 db := do
    let a ← modifyGet fun (a, b) => (a, (a, b ⨁ db))
    match db with
    | .ins db =>
      pure (ΔSet.ins (a ∩ db))
    | .del db =>
      pure (ΔSet.del (a ∩ db))

@[simp] def partial_op_both [Monad m] [EquivBEq α] [LawfulHashable α] : PartialOperatorBoth (ΔSet α) (ΔSet α) (ΔSet α) m where
  δf_1_2 da db := do
    let (a,b) ← modifyGet fun (a, b) => ((a, b), (a ⨁ da, b ⨁ db))
    match da, db with
    | .ins da, .ins db => pure [ΔSet.ins ((da ∩ b) ∪ (a ∩ db) ∪ (da ∩ db))]
    | .ins da, .del db => pure [ΔSet.del (a ∩ db), ΔSet.ins (da ∩ (b \ db))]
    | .del da, .ins db => pure [ΔSet.del (da ∩ b), ΔSet.ins ((a \ da) ∩ db)]
    | .del da, .del db => pure [ΔSet.del ((da ∩ b) ∪ (a ∩ db) ∪ (da ∩ db))]


variable [ChangeMonad m] [LawfulChangeMonad m] [LawfulMonadStateOf (HashSet α × HashSet α) m]
variable [EquivBEq α] [LawfulHashable α]

theorem valid_1 : (partial_op α m).valid_1 := by
  intro xs ys dx h
  cases dx with
  | ins as =>
    simp_all [Change.valid]
    cmsimp
    set_elim
    grind
  | del as =>
    simp_all [Change.valid]
    cmsimp
    set_elim
    grind

theorem valid_2 : (partial_op α m).valid_2 := by
  intro xs ys dy h
  cases dy with
  | ins bs =>
    simp_all [Change.valid]
    cmsimp
    set_elim
    grind
  | del bs =>
    simp_all [Change.valid]
    cmsimp
    set_elim
    grind

variable [LawfulBEq α]

theorem correct_1 : (partial_op α m).correct_1 := by
  intro xs ys dx h
  cases dx with
  | ins as =>
    simp_all only [Change.valid, partial_op]
    cmsimp
    congr; funext; congr 1
    apply Std.ExtHashSet.eq_Set
    simp; grind
  | del as =>
    simp_all only [Change.valid, partial_op]
    cmsimp
    congr; funext; congr 1
    apply Std.ExtHashSet.eq_Set
    simp; grind

theorem correct_2 : (partial_op α m).correct_2 := by
  intro xs ys dy h
  cases dy with
  | ins bs =>
    simp_all only [Change.valid, partial_op]
    cmsimp
    congr; funext; congr 1
    apply Std.ExtHashSet.eq_Set
    simp; grind
  | del bs =>
    simp_all only [Change.valid, partial_op]
    cmsimp
    congr; funext; congr 1
    apply Std.ExtHashSet.eq_Set
    simp; grind

theorem valid_1_2 : (partial_op α m).valid_1_2 (partial_op_both α m) := by
  intro a b da db hda hdb
  cases da with
  | ins da =>
    cases db with
    | ins db =>
      simp_all [Change.valid]
      cmsimp
      set_elim
      simp [Change.valid]; grind
    | del db =>
      simp_all [Change.valid]
      cmsimp
      set_elim
      simp [Change.valid]; grind
  | del da =>
    cases db with
    | ins db =>
      simp_all [Change.valid]
      cmsimp
      set_elim
      simp [Change.valid]; grind
    | del db =>
      simp_all [Change.valid]
      cmsimp
      set_elim
      simp [Change.valid]; grind

theorem correct_1_2 : (partial_op α m).correct_1_2 (partial_op_both α m) := by
  intro a b da db hx hy
  cases da with
  | ins da =>
    cases db with
    | ins db =>
      simp_all only [Change.valid, partial_op, partial_op_both]
      cmsimp
      congr; funext; congr 1
      apply Std.ExtHashSet.eq_Set
      simp; grind
    | del db =>
      simp_all only [Change.valid, partial_op, partial_op_both]
      cmsimp
      congr; funext; congr 1
      apply Std.ExtHashSet.eq_Set
      simp; grind
  | del da =>
    cases db with
    | ins db =>
      simp_all only [Change.valid, partial_op, partial_op_both]
      cmsimp
      congr; funext; congr 1
      apply Std.ExtHashSet.eq_Set
      simp; grind
    | del db =>
      simp_all only [Change.valid, partial_op, partial_op_both]
      cmsimp
      congr; funext; congr 1
      apply Std.ExtHashSet.eq_Set
      simp; grind

def partial_spec : (partial_op α m).spec where
  valid_1 := valid_1 α m
  valid_2 := valid_2 α m
  correct_1 := correct_1 α m
  correct_2 := correct_2 α m

def op [Monad m] := (partial_op α m).toOperator
def spec := PartialOperator.toOperatorSpec (partial_op α m) (partial_spec α m)

end Inter
end ΔSet
