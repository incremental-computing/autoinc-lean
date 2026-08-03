import Autoinc.Change
import Autoinc.Data.Set.HashSet
import Mathlib.Data.Finset.Basic

/-- change representation for Set -/
inductive ΔSet α [BEq α] [Hashable α] : Type where
  | ins : HashSet α → ΔSet α
  | del : HashSet α → ΔSet α

instance [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] : BEq (ΔSet α) where
  beq | .ins s1, .ins s2 => s1 == s2
      | .del s1, .del s2 => s1 == s2
      | _, _ => false

variable {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]

instance
    [ToString α] [LE α] [DecidableLE α]
    [IsTrans α (· ≤ ·)] [IsAntisymm α (· ≤ ·)] [IsTotal α (· ≤ ·)] :
    ToString (ΔSet α) where
  toString | .ins s => s!"insert {s}"
           | .del s => s!"delete {s}"
instance
    [ToString α] [LE α] [DecidableLE α]
    [IsTrans α (· ≤ ·)] [IsAntisymm α (· ≤ ·)] [IsTotal α (· ≤ ·)] :
    Repr (ΔSet α) where
  reprPrec d _ := toString d

/-- change class for Set -/
instance SetChange : Change (HashSet α) (ΔSet α) where
  patch s1 d := match d with
  | .ins s2 => s1.union s2
  | .del s2 => s1.diff s2
  valid s1 d := match d with
  | .ins s2 => s1.toSet ∩ s2.toSet = ∅
  | .del s2 => s1.toSet ⊇ s2.toSet

@[simp, grind] theorem SetChange.valid_insert (s1 s2 : HashSet α) : s1.toSet ∩ s2.toSet = ∅ → s1 ⊢ ΔSet.ins s2 := by simp [Change.valid]
@[simp, grind] theorem SetChange.valid_delete {s1 s2 : HashSet α} : s2.toSet ⊆ s1.toSet → s1 ⊢ ΔSet.del s2 := by simp_all [Change.valid]
@[grind] theorem SetChange.valid_delete_elim {s1 s2 : HashSet α} : s1 ⊢ ΔSet.del s2 → s2.toSet ⊆ s1.toSet := by simp_all [Change.valid]
@[simp, grind] theorem SetChange.patch_insert (s1 s2 : HashSet α) : Change.patch s1 (ΔSet.ins s2) = s1.union s2 := rfl
@[simp, grind] theorem SetChange.patch_delete (s1 s2 : HashSet α) : Change.patch s1 (ΔSet.del s2) = s1.diff s2 := rfl
