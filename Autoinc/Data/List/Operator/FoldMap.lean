module
public import Autoinc.Operator
public import Autoinc.Monad
public import Autoinc.Data.List.Change
public import Autoinc.Data.List.SeqTree
public import Autoinc.Data.Bool.Change

namespace ΔList
namespace FoldMap

open SeqTree

public abbrev FoldState (measure : Measure α β) :=
  SeqState measure

variable {α β Δα Δβ : Type}
variable [Change α Δα]
variable [Change β Δβ] [Difference β Δβ]
variable (measure : Measure α β)
variable [LawfulMeasure measure]
variable (m : Type → Type)
variable [ChangeMonad m]
variable [MonadStateOf (FoldState measure) m]

public def op :
    Operator (List α) β (ΔList α Δα) Δβ m where
  f xs := do
    let t := SeqState.fromList measure xs
    set t
    pure (SeqState.summary measure t)

  Δf dx := do
    let t ← get
    let old := SeqState.summary measure t
    match dx with
    | .ins i xs =>
        let t' := SeqState.insertAt measure t i xs
        let new := SeqState.summary measure t'
        set t'
        pure (new ⊖ old)
    | .del i n =>
        let t' := SeqState.deleteRange measure t i n
        let new := SeqState.summary measure t'
        set t'
        pure (new ⊖ old)
    | .upd i dxs =>
        let (_, _, t') := SeqState.updateRangeWithDeltas measure t i dxs
        let new := SeqState.summary measure t'
        set t'
        pure (new ⊖ old)

variable [LawfulChangeMonad m]
variable [LawfulMonadStateOf (FoldState measure) m]

attribute [simp] instHasEquivOfSetoid Setoid.r WFTree.Equiv


theorem fromList_insertAt
    (x xs : List α) (i : Nat) :
    SeqState.fromList measure (x ⨁ (.ins i xs : ΔList α Δα)) =
      SeqState.insertAt measure (SeqState.fromList measure x) i xs := by
  apply Quotient.sound
  wf_tree_eq
  simp
  seqtree_toList

theorem fromList_deleteRange
    (x : List α) (i n : Nat) :
    SeqState.fromList measure (x ⨁ (.del i n : ΔList α Δα)) =
      SeqState.deleteRange measure (SeqState.fromList measure x) i n := by
  apply Quotient.sound
  wf_tree_eq
  simp
  seqtree_toList

theorem fromList_updateRangeWithDeltas
    (x : List α) (i : Nat) (dxs : List Δα) :
    SeqState.fromList measure (x ⨁ (.upd i dxs : ΔList α Δα)) =
      (SeqState.updateRangeWithDeltas measure
        (SeqState.fromList measure x) i dxs).2.2 := by
  apply Quotient.sound
  wf_tree_eq
  simp
  seqtree_toList
  simp [List.drop_drop]

theorem valid_ins
    (_hv : x ⊢ (.ins i xs : ΔList α Δα)) :
    (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).f x ⊢
      (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).Δf (.ins i xs) := by
  simp only [op, Change.valid]
  monad_simp
  cmsimp
  apply LawfulChangeMonad.mprop_bind_const_pure
  exact Difference.diff_valid _ _

theorem valid_del
    (_hv : x ⊢ (.del i n : ΔList α Δα)) :
    (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).f x ⊢
      (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).Δf (.del i n) := by
  simp only [op, Change.valid]
  monad_simp
  cmsimp
  apply LawfulChangeMonad.mprop_bind_const_pure
  exact Difference.diff_valid _ _

theorem valid_upd
    (_hv : x ⊢ (.upd i dxs : ΔList α Δα)) :
    (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).f x ⊢
      (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).Δf (.upd i dxs) := by
  simp only [op, Change.valid]
  monad_simp
  cmsimp
  apply LawfulChangeMonad.mprop_bind_const_pure
  exact Difference.diff_valid _ _

theorem correct_ins
    (_hv : x ⊢ (.ins i xs : ΔList α Δα)) :
    (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).f
        (x ⨁ (.ins i xs : ΔList α Δα)) =
      (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).f x ⨁
        (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).Δf (.ins i xs) := by
  simp only [op, Change.patch]
  monad_simp
  cmsimp
  solve_monad_eq
  · simpa [Change.patch] using
      (fromList_insertAt (measure:=measure) (Δα:=Δα) (x:=x) (xs:=xs) i)
  · rw [Difference.diff_correct]
    simpa [Change.patch] using
      congrArg (SeqState.summary measure)
        (fromList_insertAt (measure:=measure) (Δα:=Δα) (x:=x) (xs:=xs) i)

theorem correct_del
    (_hv : x ⊢ (.del i n : ΔList α Δα)) :
    (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).f
        (x ⨁ (.del i n : ΔList α Δα)) =
      (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).f x ⨁
        (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).Δf (.del i n) := by
  simp only [op, Change.patch]
  monad_simp
  cmsimp
  solve_monad_eq
  · simpa [Change.patch] using
      (fromList_deleteRange (measure:=measure) (Δα:=Δα) (x:=x) i n)
  · rw [Difference.diff_correct]
    simpa [Change.patch] using
      congrArg (SeqState.summary measure)
        (fromList_deleteRange (measure:=measure) (Δα:=Δα) (x:=x) i n)

theorem correct_upd
    (_hv : x ⊢ (.upd i dxs : ΔList α Δα)) :
    (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).f
        (x ⨁ (.upd i dxs : ΔList α Δα)) =
      (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).f x ⨁
        (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).Δf (.upd i dxs) := by
  simp only [op, Change.patch]
  monad_simp
  cmsimp
  solve_monad_eq
  · simpa [Change.patch] using
      (fromList_updateRangeWithDeltas (measure:=measure) (x:=x) i dxs)
  · rw [Difference.diff_correct]
    simpa [Change.patch] using
      congrArg (SeqState.summary measure)
        (fromList_updateRangeWithDeltas (measure:=measure) (x:=x) i dxs)

theorem op_valid :
    (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).valid := by
  intro x dx hv
  cases dx with
  | ins i xs => exact valid_ins (measure:=measure) (m:=m) hv
  | del i n => exact valid_del (measure:=measure) (m:=m) hv
  | upd i dxs => exact valid_upd (measure:=measure) (m:=m) hv

theorem op_correct :
    (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).correct := by
  intro x dx hv
  cases dx with
  | ins i xs => exact correct_ins (measure:=measure) (m:=m) hv
  | del i n => exact correct_del (measure:=measure) (m:=m) hv
  | upd i dxs => exact correct_upd (measure:=measure) (m:=m) hv

public theorem spec : (op (α:=α) (Δα:=Δα) (Δβ:=Δβ) measure m).spec where
  valid := op_valid (measure:=measure) (m:=m)
  correct := op_correct (measure:=measure) (m:=m)

public def allMeasure {α : Type} (p : α → Bool) : Measure α Bool where
  empty := true
  elem x := p x
  append := Bool.and

instance : LawfulMeasure (allMeasure p) where
  append_left s := by simp [allMeasure]
  append_right s := by simp [allMeasure]
  append_assoc x y z := by simp [allMeasure]; grind


public def allFold {α : Type} (p : α → Bool) [Change α Δα] [MonadStateOf (FoldState (allMeasure p)) m] := op (allMeasure p) (α:=α) (Δα:=Δα) (Δβ:=ΔBool) m

public def anyMeasure {α : Type} (p : α → Bool) : Measure α Bool where
  empty := False
  elem x := p x
  append := Bool.or

instance : LawfulMeasure (anyMeasure p) where
  append_left s := by simp [anyMeasure]
  append_right s := by simp [anyMeasure]
  append_assoc x y z := by simp [anyMeasure]; grind


public def anyFold {α : Type} (p : α → Bool) [Change α Δα] [MonadStateOf (FoldState (anyMeasure p)) m] := op (anyMeasure p) (α:=α) (Δα:=Δα) (Δβ:=ΔBool) m


end FoldMap
end ΔList
