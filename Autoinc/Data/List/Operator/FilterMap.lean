module
public import Autoinc.Operator
public import Autoinc.Monad
public import Autoinc.Data.Bool.Change
public import Autoinc.Data.List.Change
public import Autoinc.Data.List.SeqTree
public import Autoinc.Data.List.Tactic.NormTakeDrop


namespace ΔList
namespace FilterMap
open SeqTree

/-- Count how many output elements `filterMap f` produces. -/
public def filterMapMeasure (f : α → Option β) : Measure α Nat where
  empty := 0
  elem x :=
    match f x with
    | none => 0
    | some _ => 1
  append := Nat.add


instance LawfulFilterMapMeasure (f : α → Option β) :
    LawfulMeasure (filterMapMeasure f) where
  append_left s := by simp [filterMapMeasure]
  append_right s := by simp [filterMapMeasure]
  append_assoc := by simp [filterMapMeasure]; omega

open SeqTree in
public abbrev FilterMapState (f : α → Option β) :=
  SeqState (filterMapMeasure f)


open SeqTree in
theorem summarizeList_filterMapMeasure
    (f : α → Option β) (xs : List α) :
    summarizeList (filterMapMeasure f) xs =
      (List.filterMap f xs).length := by
  induction xs with
  | nil =>
      simp [summarizeList, filterMapMeasure]
  | cons x xs ih =>
      simp [summarizeList, filterMapMeasure]
      split
      · simp_all; grind [filterMapMeasure]
      · simp_all [filterMapMeasure]; omega


theorem filterMap_three_part
    (f : α → Option β) (x : List α) (i n : Nat) :
    x.filterMap f =
      (x.take i).filterMap f ++
      ((x.drop i).take n).filterMap f ++
      (x.drop (i + n)).filterMap f := by
  conv => lhs; rw [list_three_part x i n]
  simp [List.append_assoc]




variable [Change α Δα]
variable [Change β Δβ] [Difference β Δβ]

variable (f : α → Option β)
variable (m : Type → Type)
variable [ChangeMonad m]
variable [MonadStateOf (FilterMapState f) m]

public def op :
    Operator (List α) (List β)
      (ΔList α Δα) (List (ΔList β Δβ)) m where

  f xs := do
    let spec := filterMapMeasure f
    set (SeqState.fromList spec xs)
    pure (xs.filterMap f)

  Δf d := do
    let spec := filterMapMeasure f
    let t ← get

    match d with
    | .ins i xs =>
        let j := SeqState.prefixSummary spec t i
        let t' := SeqState.insertAt spec t i xs
        set t'
        pure [ΔList.ins j (xs.filterMap f)]

    | .del i n =>
        let (j, k, t') := SeqState.deleteRangeInfo spec t i n
        set t'
        pure [ΔList.del j k]

    | .upd i dxs =>
        let (j, oldXs, t') :=
          SeqState.updateRangeWithDeltas spec t i dxs

        let newXs := oldXs.zipWith Change.patch dxs
        let oldOut := oldXs.filterMap f
        let newOut := newXs.filterMap f

        set t'
        pure (shiftChanges j (newOut ⊖ oldOut))


variable [LawfulChangeMonad m]
variable [LawfulMonadStateOf (FilterMapState f) m]


attribute [local simp] List.take_append List.drop_append
attribute [simp] instHasEquivOfSetoid Setoid.r WFTree.Equiv

theorem ins_correct : (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).f (x ⨁ (.ins i xs : ΔList α Δα)) = (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).f x ⨁ (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).Δf (ins i xs) := by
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
    simp [summarizeList_filterMapMeasure]
    have h : x.filterMap f = (x.take i).filterMap f ++ (x.drop i).filterMap f := by grind [List.take_append_drop]
    rw [h]
    simp




theorem del_correct : (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).f (x ⨁ (.del i n : ΔList α Δα)) = (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).f x ⨁ (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).Δf (del i n) := by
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
    simp only [summarizeList_filterMapMeasure]
    let a := x.take i
    let b := (x.drop i).take n
    let c := x.drop (i + n)
    have hfilter :
        x.filterMap f = a.filterMap f ++ b.filterMap f ++ c.filterMap f := by
      rw [list_three_part x i n]
      simp [a, b, c, List.append_assoc]
    rw [hfilter]
    simp only [List.append_assoc, List.take_left', List.drop_length_add_append, List.drop_left', a,
      b, c]


theorem upd_correct : (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).f (x ⨁ (.upd i dxs : ΔList α Δα)) = (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).f x ⨁ (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).Δf (upd i dxs) := by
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
    rw [summarizeList_filterMapMeasure]
    rw [filterMap_three_part f x i dxs.length]
    rw [patch_shiftChanges]
    rw [Difference.diff_correct]
    simp [List.append_assoc]
    rfl
    apply Difference.diff_valid



theorem ins_valid (hv : x ⊢ (.ins i xs : ΔList α Δα)) : (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).f x ⊢ (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).Δf (ins i xs) := by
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
    simp [summarizeList_filterMapMeasure]
    have h : x.filterMap f = (x.take i).filterMap f ++ (x.drop i).filterMap f := by grind [List.take_append_drop]
    rw [h]
    simp

theorem del_valid (hv : x ⊢ (.del i n : ΔList α Δα)) : (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).f x ⊢ (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).Δf (del i n) := by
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
    simp [summarizeList_filterMapMeasure]
    have h : x.filterMap f = (x.take i).filterMap f ++ (x.drop i).filterMap f := by grind [List.take_append_drop]
    rw [h]
    simp
  · right
    seqstate_simp
    quotient_simp
    seqtree_toList
    simp [summarizeList_filterMapMeasure]
    let a := x.take i
    let b := (x.drop i).take n
    let c := x.drop (i + n)
    have hfilter :
        x.filterMap f = a.filterMap f ++ b.filterMap f ++ c.filterMap f := by
      rw [list_three_part x i n]
      simp [a, b, c, List.append_assoc]
    rw [hfilter]
    grind



theorem upd_valid (hv : x ⊢ (.upd i dxs : ΔList α Δα)) : (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).f x ⊢ (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).Δf (upd i dxs) := by
  simp only [op, Change.valid]
  monad_simp
  cmsimp
  apply LawfulChangeMonad.mprop_bind_const_pure
  rcases hv with hv | hv
  · simp_all
    seqstate_simp
    quotient_simp
    seqtree_toList
    simp only [summarizeList_filterMapMeasure]
    simp [List.take_zero, List.length_nil, Difference.diff, shiftChanges, shiftChange]
  · seqstate_simp
    quotient_simp
    seqtree_toList
    simp only [summarizeList_filterMapMeasure]
    have h :
      List.filterMap f x =
        List.filterMap f (List.take i x) ++
        List.filterMap f (List.take dxs.length (List.drop i x)) ++
        List.filterMap f (List.drop (i + dxs.length) x) := by
          grind [list_three_part x i dxs.length]
    rw [h]
    apply valid_shiftChanges
    apply Difference.diff_valid


theorem op_correct : (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).correct := by
  intro x dx hv
  cases dx with
  | ins i xs => exact ins_correct f m
  | del i k => exact del_correct f m
  | upd i ds => exact upd_correct f m


theorem op_valid : (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).valid := by
  intro x dx hv
  cases dx with
  | ins i xs => exact ins_valid f m hv
  | del i k => exact del_valid f m hv
  | upd i ds => exact upd_valid f m hv

public theorem spec : (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) f m).spec where
  valid := op_valid f m
  correct := op_correct f m

end FilterMap

end ΔList
