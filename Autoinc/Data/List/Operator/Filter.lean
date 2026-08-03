module
public import Autoinc.Operator
public import Autoinc.Monad
public import Autoinc.Data.Bool.Change
public import Autoinc.Data.List.Change
public import Autoinc.Data.List.SeqTree
public import Autoinc.Data.List.Tactic.NormTakeDrop

namespace ΔList
namespace Filter


public def filterMeasure (p : α → Bool) : Measure α Nat where
  empty := 0
  elem x := if p x then 1 else 0
  append := Nat.add



instance LawfulFilterMeasure {α} (p : α → Bool) : LawfulMeasure (filterMeasure p) where
  append_left s := by simp [filterMeasure]
  append_right s := by simp [filterMeasure]
  append_assoc := by simp [filterMeasure]; omega

open SeqTree in
theorem summarizeList_filterMeasure
    (p : α → Bool) (xs : List α) :
    summarizeList (filterMeasure p) xs =
      (List.filter p xs).length := by
  induction xs with
  | nil =>
      simp [summarizeList, filterMeasure]
  | cons x xs ih =>
      simp [summarizeList, filterMeasure]
      split
      · simp_all; grind [filterMeasure]
      · simp_all [filterMeasure]


open SeqTree in
public abbrev FilterState (p : α → Bool) :=
  SeqState (filterMeasure p)


theorem filter_three_part
    (p : α → Bool) (x : List α) (i n : Nat) :
    x.filter p =
      (x.take i).filter p ++
      ((x.drop i).take n).filter p ++
      (x.drop (i + n)).filter p := by
  conv => lhs; rw [list_three_part x i n]
  simp [List.filter_append, List.append_assoc]




open SeqTree
variable {α Δα : Type} [Change α Δα] [Difference α Δα]
variable (p : α → Bool)
variable (m : Type → Type)
variable [ChangeMonad m]
variable [MonadStateOf (FilterState p) m]

public def op :
    Operator (List α) (List α)
      (ΔList α Δα) (List (ΔList α Δα)) m where

  f xs := do
    let spec := filterMeasure p
    set (SeqState.fromList spec xs)
    pure (xs.filter p)

  Δf d := do
    let spec := filterMeasure p
    let t ← get

    match d with
    | .ins i ys =>
        let j := SeqState.prefixSummary spec t i
        let t' := SeqState.insertAt spec t i ys
        set t'
        pure [ΔList.ins j (ys.filter p)]

    | .del i n =>
        let (j, k, t') := SeqState.deleteRangeInfo spec t i n
        set t'
        pure [ΔList.del j k]

    | .upd i dxs =>
        let (j, oldXs, t') :=
          SeqState.updateRangeWithDeltas spec t i dxs

        let newXs := oldXs.zipWith Change.patch dxs
        let oldOut := oldXs.filter p
        let newOut := newXs.filter p

        set t'
        pure (shiftChanges j (newOut ⊖ oldOut))

variable [LawfulChangeMonad m]
variable [LawfulMonadStateOf (FilterState p) m]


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
    simp only [summarizeList_filterMeasure]
    grind only [= List.filter_append, List.take_append, = List.drop_append, = List.take_zero, List.take_append_drop,
      = List.drop_zero, = List.drop_length, = List.take_length]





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
    simp only [summarizeList_filterMeasure]
    let a := x.take i
    let b := (x.drop i).take n
    let c := x.drop (i + n)
    have hfilter :
        x.filter p = a.filter p ++ b.filter p ++ c.filter p := by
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
    rw [summarizeList_filterMeasure]
    rw [filter_three_part p x i dx.length]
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
  · right
    seqstate_simp
    quotient_simp
    seqtree_toList
    simp only [summarizeList_filterMeasure]
    grind only [=> List.getElem_filter_eq_getElem_getElem_findIdxs, = List.findIdxs_take,
      = List.getElem_take, = List.length_findIdxs, usr List.countP_eq_length_filter]


theorem del_valid (hv : x ⊢ (.del i n : ΔList α Δα)) : (op (α:=α) (Δα:=Δα) p m).f x ⊢ (op (α:=α) (Δα:=Δα) p m).Δf (del i n) := by
  simp only [op, Change.valid]
  monad_simp
  cmsimp
  apply LawfulChangeMonad.mprop_bind_const_pure
  rcases hv with hv | hv
  · simp_all
    right
    seqstate_simp
    quotient_simp
    seqtree_toList
    simp only [summarizeList_filterMeasure]
    simp only [List.take_zero, List.filter_nil, List.length_nil, Nat.add_zero]
    grind only [=> List.getElem_filter_eq_getElem_getElem_findIdxs, = List.findIdxs_take,
      = List.getElem_take, = List.length_findIdxs, usr List.countP_eq_length_filter]
  · right
    seqstate_simp
    quotient_simp
    seqtree_toList
    simp only [summarizeList_filterMeasure]
    rw [filter_three_part p x i n]
    simp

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
    simp only [summarizeList_filterMeasure]
    simp [List.take_zero, List.filter_nil, List.length_nil, Difference.diff, shiftChanges, shiftChange]
  · seqstate_simp
    quotient_simp
    seqtree_toList
    simp only [summarizeList_filterMeasure]
    have h :
      List.filter p x =
        List.filter p (List.take i x) ++
        List.filter p (List.take dxs.length (List.drop i x)) ++
        List.filter p (List.drop (i + dxs.length) x) := by
          grind [list_three_part x i dxs.length]
    rw [h]
    apply valid_shiftChanges
    apply Difference.diff_valid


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


end Filter

end ΔList
