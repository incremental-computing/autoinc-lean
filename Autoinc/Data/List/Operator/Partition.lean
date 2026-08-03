module
public import Autoinc.Operator
public import Autoinc.Monad
public import Autoinc.Data.Bool.Change
public import Autoinc.Data.List.Change
public import Autoinc.Data.List.SeqTree
public import Autoinc.Data.List.Tactic.NormTakeDrop



namespace ΔList
namespace Partition
open SeqTree


/-- Count how many elements go to each side of `partition p`. -/
public def partitionMeasure (p : α → Bool) : Measure α (Nat × Nat) where
  empty := (0, 0)
  elem x :=
    if p x then
      (1, 0)
    else
      (0, 1)
  append a b :=
    (a.1 + b.1, a.2 + b.2)


instance (p : α → Bool) :
    LawfulMeasure (partitionMeasure p) where
  append_left s := by simp [partitionMeasure]
  append_right s := by simp [partitionMeasure]
  append_assoc := by simp [partitionMeasure]; omega

public abbrev PartitionState (p : α → Bool) :=
  SeqState (partitionMeasure p)

open SeqTree in
theorem summarizeList_partitionMeasure
    (p : α → Bool) (xs : List α) :
    summarizeList (partitionMeasure p) xs =
      ((List.filter p xs).length, (List.filter (not ∘ p) xs).length) := by
  induction xs with
  | nil =>
      simp [summarizeList, partitionMeasure]
  | cons x xs ih =>
      simp [summarizeList, partitionMeasure]
      split
      · simp_all; grind [partitionMeasure]
      · simp_all [partitionMeasure]; omega



theorem filter_three_part
    (p : α → Bool) (x : List α) (i n : Nat) :
    x.filter p =
      (x.take i).filter p ++
      ((x.drop i).take n).filter p ++
      (x.drop (i + n)).filter p := by
  conv => lhs; rw [list_three_part x i n]
  simp [List.filter_append, List.append_assoc]


variable [Change α Δα] [Difference α Δα]
variable (p : α → Bool)
variable (m : Type → Type)
variable [ChangeMonad m]
variable [MonadStateOf (PartitionState p) m]

public def op :
    Operator
      (List α) (List α × List α)
      (ΔList α Δα) (List (ΔList α Δα) × List (ΔList α Δα))
      m where

  f xs := do
    let spec := partitionMeasure p
    set (SeqState.fromList spec xs)
    pure (xs.filter p, xs.filter (not ∘ p))

  Δf d := do
    let spec := partitionMeasure p
    let t ← get

    match d with
    | .ins i xs =>
        let j := SeqState.prefixSummary spec t i
        let t' := SeqState.insertAt spec t i xs
        set t'

        let (xs₁, xs₂) := xs.partition p

        pure
          ( [ΔList.ins j.1 xs₁]
          , [ΔList.ins j.2 xs₂]
          )

    | .del i n =>
        let (j, k, t') := SeqState.deleteRangeInfo spec t i n
        set t'

        pure
          ( [ΔList.del j.1 k.1]
          , [ΔList.del j.2 k.2]
          )

    | .upd i dxs =>
        let (j, oldXs, t') :=
          SeqState.updateRangeWithDeltas spec t i dxs

        let newXs := oldXs.zipWith Change.patch dxs

        let oldLeft  := oldXs.filter p
        let oldRight := oldXs.filter (not ∘ p)

        let newLeft  := newXs.filter p
        let newRight := newXs.filter (not ∘ p)

        set t'

        pure
          ( shiftChanges j.1 (newLeft ⊖ oldLeft)
          , shiftChanges j.2 (newRight ⊖ oldRight)
          )

variable [LawfulChangeMonad m]
variable [LawfulMonadStateOf (PartitionState p) m]

attribute [simp] instHasEquivOfSetoid Setoid.r WFTree.Equiv



theorem ins_correct : (op (α:=α) (Δα:=Δα) p m).f (x ⨁ (.ins i xs : ΔList α Δα)) = (op (α:=α) (Δα:=Δα) p m).f x ⨁ (op (α:=α) (Δα:=Δα) p m).Δf (ins i xs) := by
  simp only [op, Change.patch]
  monad_simp
  cmsimp
  solve_monad_eq
  · apply Quotient.sound
    wf_tree_eq
    simp
    seqtree_toList
  · seqstate_simp
    quotient_simp
    seqtree_toList
    simp only [summarizeList_partitionMeasure]
    congr 1
    · have h : x.filter p = (x.take i).filter p ++ (x.drop i).filter p := by grind [List.take_append_drop]
      rw [h]
      simp
    · have h : x.filter (not ∘ p) = (x.take i).filter (not ∘ p) ++ (x.drop i).filter (not ∘ p) := by grind [List.take_append_drop]
      rw [h]
      simp


theorem del_correct : (op (α:=α) (Δα:=Δα) p m).f (x ⨁ (.del i n : ΔList α Δα)) = (op (α:=α) (Δα:=Δα) p m).f x ⨁ (op (α:=α) (Δα:=Δα) p m).Δf (del i n) := by
  simp only [op, Change.patch]
  monad_simp
  cmsimp
  solve_monad_eq
  · apply Quotient.sound
    wf_tree_eq
    simp
    seqtree_toList
  · seqstate_simp
    quotient_simp
    seqtree_toList
    simp only [summarizeList_partitionMeasure]
    let a := x.take i
    let b := (x.drop i).take n
    let c := x.drop (i + n)
    congr 1
    · have hfilter :
          x.filter p = a.filter p ++ b.filter p ++ c.filter p := by
        rw [list_three_part x i n]
        simp [a, b, c, List.filter_append, List.append_assoc]
      rw [hfilter]
      simp only [List.append_assoc, List.take_left', List.drop_length_add_append, List.drop_left', a,
        b, c]
    · have hfilter :
        x.filter (not ∘ p) = a.filter (not ∘ p) ++ b.filter (not ∘ p) ++ c.filter (not ∘ p) := by
        rw [list_three_part x i n]
        simp [a, b, c, List.filter_append, List.append_assoc]
      rw [hfilter]
      simp only [List.append_assoc, List.take_left', List.drop_length_add_append, List.drop_left', a,
        b, c]


theorem upd_correct : (op (α:=α) (Δα:=Δα) p m).f (x ⨁ (.upd i dx : ΔList α Δα)) = (op (α:=α) (Δα:=Δα) p m).f x ⨁ (op (α:=α) (Δα:=Δα) p m).Δf (.upd i dx) := by
  simp only [op]
  conv => rhs; unfold Change.patch
  simp only [ChangeMonad.ChangeMonad.Change]
  monad_simp
  cmsimp
  solve_monad_eq
  · apply Quotient.sound
    wf_tree_eq
    simp
    seqtree_toList
    simp only [List.drop_drop]
  · seqstate_simp
    quotient_simp
    seqtree_toList
    rw [summarizeList_partitionMeasure]
    congr 1
    · rw [filter_three_part p x i dx.length]
      rw [patch_shiftChanges]
      rw [Difference.diff_correct]
      simp [List.append_assoc]
      rfl
      apply Difference.diff_valid
    · rw [filter_three_part (not ∘ p) x i dx.length]
      rw [patch_shiftChanges]
      rw [Difference.diff_correct]
      simp [List.append_assoc]
      rfl
      apply Difference.diff_valid

theorem ins_valid (hv : x ⊢ (.ins i xs : ΔList α Δα)) : (op (α:=α) (Δα:=Δα) p m).f x ⊢ (op (α:=α) (Δα:=Δα) p m).Δf (ins i xs) := by
  simp only [op, Change.valid]
  monad_simp
  cmsimp
  apply LawfulChangeMonad.mprop_bind_const_pure
  rcases hv with hv | hv
  · simp_all
  · constructor
    all_goals (
      right
      seqstate_simp
      quotient_simp
      seqtree_toList
      simp only [summarizeList_partitionMeasure]
      grind only [=> List.getElem_filter_eq_getElem_getElem_findIdxs, = List.findIdxs_take,
        = List.getElem_take, = List.length_findIdxs, usr List.countP_eq_length_filter])


theorem del_valid (hv : x ⊢ (.del i n : ΔList α Δα)) : (op (α:=α) (Δα:=Δα) p m).f x ⊢ (op (α:=α) (Δα:=Δα) p m).Δf (del i n) := by
  simp only [op, Change.valid]
  monad_simp
  cmsimp
  apply LawfulChangeMonad.mprop_bind_const_pure
  rcases hv with hv | hv
  · simp_all
    constructor
    all_goals (
      seqstate_simp
      quotient_simp
      seqtree_toList
      simp only [summarizeList_partitionMeasure]
      simp only [List.take_zero, List.filter_nil, List.length_nil, Nat.add_zero]
      grind only [=> List.getElem_filter_eq_getElem_getElem_findIdxs, = List.findIdxs_take,
        = List.getElem_take, = List.length_findIdxs, usr List.countP_eq_length_filter])
  · constructor
    all_goals(
    right
    seqstate_simp
    quotient_simp
    seqtree_toList
    simp only [summarizeList_partitionMeasure]
    try rw [filter_three_part p x i n]
    try rw [filter_three_part (not ∘ p) x i n]
    simp)

theorem upd_valid (hv : x ⊢ (.upd i dxs : ΔList α Δα)) : (op (α:=α) (Δα:=Δα) p m).f x ⊢ (op (α:=α) (Δα:=Δα) p m).Δf (upd i dxs) := by
  simp only [op, Change.valid]
  monad_simp
  cmsimp
  apply LawfulChangeMonad.mprop_bind_const_pure
  rcases hv with hv | hv
  · simp_all
    seqstate_simp
    quotient_simp
    seqtree_toList
    simp only [summarizeList_partitionMeasure]
    simp [List.take_zero, List.filter_nil, List.length_nil, Difference.diff, shiftChanges, shiftChange]
  · seqstate_simp
    quotient_simp
    seqtree_toList
    simp only [summarizeList_partitionMeasure]
    rw [filter_three_part p x i dxs.length]
    rw [filter_three_part (not ∘ p) x i dxs.length]
    constructor
    all_goals (
      apply valid_shiftChanges
      apply Difference.diff_valid)


theorem op_correct : (op (α:=α) (Δα:=Δα) p m).correct := by
  intro x dx hv
  cases dx with
  | ins i xs => exact ins_correct p m
  | del i k => exact del_correct p m
  | upd i ds => exact upd_correct p m


theorem op_valid : (op (α:=α) (Δα:=Δα) p m).valid := by
  intro x dx hv
  cases dx with
  | ins i xs => exact ins_valid p m hv
  | del i k => exact del_valid p m hv
  | upd i ds => exact upd_valid p m hv

public theorem spec : (op (α:=α) (Δα:=Δα) p m).spec where
  valid := op_valid p m
  correct := op_correct p m




end Partition

end ΔList
