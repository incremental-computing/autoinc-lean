import Std.Data.ExtHashSet
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Autoinc.Data.Set.Set
import Mathlib.Data.List.Sort


abbrev HashSet := Std.ExtHashSet
@[simp] def HashSet.ofList [BEq α] [Hashable α] (l : List α) : HashSet α :=
  Std.ExtHashSet.ofList l


theorem List.Perm_mergesort
    [LE α] [DecidableLE α]
    [IsTrans α (· ≤ ·)] [IsAntisymm α (· ≤ ·)] [IsTotal α (· ≤ ·)]
    (l₁ l₂ : List α) (h : l₁.Perm l₂) :
    l₁.mergeSort = l₂.mergeSort := by
  exact ((List.mergeSort_perm l₁ _).trans <|
    h.trans (List.mergeSort_perm l₂ _).symm).eq_of_pairwise'
      (List.pairwise_mergeSort' _ _) (List.pairwise_mergeSort' _ _)

variable {α : Type} [BEq α] [Hashable α]

namespace Std

theorem DHashMap.Equiv_toList_Perm
    (m₁ m₂ : Std.DHashMap α β)
    (h : m₁.Equiv m₂) :
    List.Perm (m₁.toList) (m₂.toList) :=
  h.toList_perm

instance : LE Unit where
  le _ _ := True
instance : DecidableLE Unit := fun a b =>
  isTrue (by simp [LE.le])
instance [LE α] [LE β] : LE ((_ : α) × β) where
  le a b := match a, b with
  | ⟨a1, a2⟩, ⟨b1, b2⟩ => a1 ≤ b1 ∧ a2 ≤ b2
instance [LE α] [LE β] [DecidableLE α] [DecidableLE β] : DecidableLE ((_ :α) × β) :=
  fun a b => match a, b with
  | ⟨a1, a2⟩, ⟨b1, b2⟩ =>
    if h1 : a1 ≤ b1 then
      if h2 : a2 ≤ b2 then isTrue (by simp [LE.le, *] at *)
      else isFalse (by simp [LE.le, *] at *)
    else isFalse (by simp [LE.le, *] at *)

def ExtDHashMap.toList
    [LE ((a : α) × β a)] [DecidableLE ((a : α) × β a)]
    [IsTrans ((a : α) × β a) (· ≤ ·)]
    [IsAntisymm ((a : α) × β a) (· ≤ ·)]
    [IsTotal ((a : α) × β a) (· ≤ ·)]
    (s : ExtDHashMap α β) : List ((a : α) × β a) :=
  s.lift (fun s => s.toList |>.mergeSort) (by
    intros a b h
    simp_all
    apply List.Perm_mergesort
    apply Std.DHashMap.Equiv_toList_Perm
    exact h
  )

def ExtHashMap.toList
    [LE ((_ : α) × β)] [DecidableLE ((_ : α) × β)]
    [IsTrans ((_ : α) × β) (· ≤ ·)]
    [IsAntisymm ((_ : α) × β) (· ≤ ·)]
    [IsTotal ((_ : α) × β) (· ≤ ·)]
    (s : ExtHashMap α β) : List (α × β) :=
  s.inner.toList.map fun ⟨a, b⟩ => (a, b)

def ExtHashSet.toList
    [LE α] [DecidableLE α]
    [IsTrans α (· ≤ ·)] [IsAntisymm α (· ≤ ·)] [IsTotal α (· ≤ ·)]
    (s : ExtHashSet α) : List α :=
  s.inner.inner.lift (fun s => (s.toList.map Sigma.fst).mergeSort) (by
    intro a b h
    apply List.Perm_mergesort
    exact h.toList_perm.map Sigma.fst
  )

def ExtHashSet.toString
    [LE α] [DecidableLE α]
    [IsTrans α (· ≤ ·)] [IsAntisymm α (· ≤ ·)] [IsTotal α (· ≤ ·)]
    [ToString α] (s : ExtHashSet α) : String :=
  let content := s.toList.map ToString.toString |>.intersperse ", " |>.foldl (· ++ ·) ""
  "{" ++ content ++ "}"

instance
    [LE α] [DecidableLE α]
    [IsTrans α (· ≤ ·)] [IsAntisymm α (· ≤ ·)] [IsTotal α (· ≤ ·)]
    [ToString α] : ToString (ExtHashSet α) where
  toString s := s.toString
instance
    [LE α] [DecidableLE α]
    [IsTrans α (· ≤ ·)] [IsAntisymm α (· ≤ ·)] [IsTotal α (· ≤ ·)]
    [ToString α] : Repr (ExtHashSet α) where
  reprPrec s _ := s.toString

#eval! ExtHashSet.ofList [1, 2, 3]
#eval! (ExtHashSet.ofList [1, 2, 3]) == (ExtHashSet.ofList [3, 1, 2, 2])


variable [EquivBEq α] [LawfulHashable α]

def ExtHashSet.toSet (s : ExtHashSet α) : Set α :=
  {x | x ∈ s }
notation "⦃" xs "⦄" => ExtHashSet.toSet xs

@[simp] theorem ExtHashSet.ofList_toSet [LawfulBEq α] {xs : List α} :
    (ExtHashSet.ofList xs).toSet = {x | x ∈ xs} := by
  induction xs <;> simp_all [toSet]

@[simp] theorem ExtHashSet.union_toSet (s t : ExtHashSet α) :
    (s ∪ t).toSet = s.toSet ∪ t.toSet := by
  simp [ExtHashSet.toSet]; grind

@[simp] theorem ExtHashSet.inter_toSet (s t : ExtHashSet α) :
    (s ∩ t).toSet = s.toSet ∩ t.toSet := by
  simp [ExtHashSet.toSet]; grind

@[simp] theorem ExtHashSet.diff_toSet (s t : ExtHashSet α) :
    (s \ t).toSet = s.toSet \ t.toSet := by
  simp [ExtHashSet.toSet]; grind

@[simp] theorem ExtHashSet.insert_toSet [LawfulBEq α] (s : ExtHashSet α) (t : α) :
    (s.insert t).toSet = s.toSet.insert t := by
  simp [ExtHashSet.toSet, Set.insert]; grind

@[simp] theorem ExtHashSet.singleton_toSet [LawfulBEq α] (t : α) :
    (({} : ExtHashSet α).insert t).toSet = {t} := by
  ext x
  simp only [ExtHashSet.toSet, Set.mem_setOf_eq, ExtHashSet.mem_insert,
    ExtHashSet.not_mem_empty, or_false, Set.mem_singleton_iff]
  constructor
  · intro hb
    exact (eq_of_beq hb).symm
  · intro hx
    rw [hx]
    exact BEq.rfl

@[simp] theorem ExtHashSet.erase_toSet [LawfulBEq α] (s : ExtHashSet α) (t : α) :
    (s.erase t).toSet = s.toSet \ {t} := by
  ext x
  simp only [ExtHashSet.toSet, Set.mem_setOf_eq, ExtHashSet.mem_erase,
    Set.mem_diff, Set.mem_singleton_iff]
  constructor
  · intro h
    exact ⟨h.2, fun hx => by rw [hx, BEq.rfl] at h; cases h.1⟩
  · intro h
    have hne : ¬ (t == x) = true := by
      intro hb
      exact h.2 (eq_of_beq hb).symm
    exact ⟨Bool.eq_false_iff.mpr hne, h.1⟩

@[simp] theorem ExtHashSet.empty_toSet :
    ({} : ExtHashSet α).toSet = ∅ := by
  simp [ExtHashSet.toSet]

@[simp, grind] theorem ExtHashSet.contains_true_toSet (s : ExtHashSet α) (t : α) :
    s.contains t = true → t ∈ s.toSet := by
  simp [ExtHashSet.toSet]

@[simp, grind] theorem ExtHashSet.contains_false_toSet (s : ExtHashSet α) (t : α) :
    s.contains t = false → t ∉ s.toSet := by
  simp [ExtHashSet.toSet]; grind

theorem ExtHashSet.eq_Set [LawfulBEq α] {s t : ExtHashSet α}
    (h : s.toSet = t.toSet) :
    s = t := by
  apply ExtHashSet.ext_mem
  intro x
  exact Set.ext_iff.mp h x



end Std
