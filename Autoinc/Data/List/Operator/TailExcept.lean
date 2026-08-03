module
public import Autoinc.Operator
public import Autoinc.Data.List.Change
public import Autoinc.Data.Option.Change
public import Autoinc.Lazy
public import Autoinc.ChangeArrow

namespace ΔList
namespace Tail!
open LawfulMonadStateOf
attribute [simp] LawfulMonadStateOf.set_bind_get modifyGet_eq get_bind_get_bind get_bind_const get_bind_set_bind set_bind_get

local macro "mysimp₁" : tactic => `(tactic|
simp only [modifyGet, MonadStateOf.modifyGet, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.bind, pure, get, set, bind, getThe, liftM, MonadStateOf.get, ExceptT.bindCont, ExceptT.pure]
)

local macro "mysimp₂" : tactic => `(tactic | repeat (first | cmsimp | mysimp₁))
open LawfulMonadStateOf
attribute [simp] LawfulMonadStateOf.set_bind_get modifyGet_eq get_bind_get_bind get_bind_const get_bind_set_bind set_bind_get lazyModify lazyModifyThe ExceptT.lift

attribute [simp] LawfulMonadRollback.rollback_pure
attribute [simp] LawfulMonadRollback.rollback_throw


variable {α Δα} [Change α Δα]
variable {ε} {m} [ChangeMonad m] [MonadStateOf α m] [LazyMonadStateOf (List α) m]
variable  (tailError : ε)

open ΔList
@[simp] public def op : Operator (List α) (List α) (ΔList α Δα) (ΔList α Δα) (ExceptT ε m) where
  f xs : ExceptT ε m (List α) := do
    match xs with
    | [] => throw tailError
    | hd :: tl => set hd; set tl; return tl
  Δf (dx : ΔList α Δα) : ExceptT ε m (ΔList α Δα) := do
    match dx with
    | ins _ [] =>
      return nocThe (ΔList α Δα)
    | ins 0 (y :: ys) =>
      let x ← getThe α
      lazyModify (fun xs => ys ++ x :: xs)
      set y
      return (ins 0 (ys ++ [x]))
    | ins (i+1) ys =>
      lazyModifyThe (List α) (fun xs => xs ⨁ (ins i ys : ΔList α Δα))
      return (ins i ys)
    | del _ 0 =>
      return nocThe (ΔList α Δα)
    | del 0 (n + 1) =>
      let xs ← get
      match xs.drop n with
      | [] => throw tailError
      | hd :: tl => set hd; set tl; return (del 0 (n + 1))
    | del (i+1) k =>
      lazyModifyThe (List α) (fun xs => xs ⨁ (del i k : ΔList α Δα))
      return (del i k)
    | upd _ [] =>
      return nocThe (ΔList α Δα)
    | upd 0 (d :: ds) =>
      lazyModifyThe (List α) (fun xs => xs ⨁ (upd 0 ds : ΔList α Δα))
      let x ← getThe α
      set (x ⨁ d)
      return (upd 0 ds)
    | upd (i+1) ds =>
      lazyModifyThe (List α) (fun xs => xs ⨁ (upd i ds : ΔList α Δα))
      return (upd i ds)

variable [LawfulMonadStateOf α m]
variable [LawfulLazyMonadStateOf (List α) m]
variable [MonadSavepoint m] [LawfulMonadSavepoint m]
variable [IndependentStates α (List α) m]
attribute [local grind .] LawfulNoChange.correct_noc Difference.diff_correct
attribute [simp] ExceptT.mk ExceptT.run ExceptT.pure ExceptT.bind ExceptT.bindCont throw throwThe MonadExceptOf.throw liftM

attribute [grind .] throw throwThe MonadExceptOf.throw ExceptT.mk List.drop_add_one_eq_tail_drop

attribute [simp] MonadRollback.rollback
attribute [simp] LawfulMonadSavepoint.save_ignore LawfulMonadSavepoint.restore_erase

set_option maxHeartbeats 500000

private theorem ins_correct : ∀ x, Operator.arrow_correct' (ExceptT ε m) (op (α:=α) (Δα:=Δα) tailError) x (ins i l) := by
  intro x hv
  simp only [ChangeArrow.patchK]
  cmsimp
  rcases x with _ | ⟨hd₁, tl₁⟩ <;> rcases hv <;> cmsimp
  · mysimp₂
  · mysimp₂
  · mysimp₂; grind
  · rcases i with _ | ⟨i⟩
    · cmsimp;
      match h₄:(l ++ hd₁ :: tl₁) with
      | .nil => simp_all
      | hd₃ :: tl₃ =>
        mysimp₁
        cmsimp ; cases l <;> cmsimp ; grind
        conv =>
          rhs
          rw [set_set_swap]
          simp
          rw [set_set_swap]
          simp
        cmsimp
        rw [set_set_swap]
    · cmsimp
      simp only [bind]
      cmsimp
      mysimp₁
      cmsimp
      rcases l with _ | ⟨hd₂, tl₂⟩
      · cmsimp; grind
      · cmsimp

private theorem del_correct : ∀ x, Operator.arrow_correct' (ExceptT ε m) (op (α:=α) (Δα:=Δα) tailError) x (del i n) := by
  intro x hv
  simp only [ChangeArrow.patchK]
  cmsimp
  rcases hv
  · cmsimp
    rcases x with _ | ⟨hd₁, tl₁⟩ <;> cmsimp
    mysimp₂
    grind only [LawfulNoChange.correct_noc]
  · rcases x with _ | ⟨hd₁, tl₁⟩ <;> cmsimp
    rcases i with _ | ⟨i⟩ <;> cmsimp
    monad_simp
    cmsimp
    mysimp₁
    cmsimp
    match h₃:i, n with
    | _, 0 =>
      mysimp₂
      grind only [LawfulNoChange.correct_noc]
    | 0, .succ n =>
      mysimp₂
      match h₂: List.drop n tl₁ with
      | [] =>
        mysimp₂;
        obtain h₄ := LawfulMonadSavepoint.restore_erase (p:=(do set (m:=m) hd₁; set tl₁)) (q:=pure (Except.error tailError))
        cmsimp
        rw [h₄]
      | hd :: tl =>
        mysimp₂
        grind
    | .succ i, .succ k =>
      mysimp₂
      grind

private theorem upd_correct : ∀ x, Operator.arrow_correct' (ExceptT ε m) (op (α:=α) (Δα:=Δα) tailError) x (upd i dl) := by
  intro x hv
  simp only [ChangeArrow.patchK]
  cmsimp
  rcases hv <;> mysimp₁
  · cmsimp; rcases x <;> cmsimp; grind
  · split <;> cmsimp <;> rcases x <;> cmsimp <;> split <;> cmsimp
    · grind only
    · grind only
    · grind
    · conv =>
        rhs
        rw [set_set_swap, set_bind_get_bind, set_bind_set_bind]
      rw [set_set_swap]
      grind
    · grind




private theorem op_correct : Operator.arrow_correct (ExceptT ε m) (op (α:=α) (Δα:=Δα) tailError) := by
  intro x dx hv
  simp only [ChangeArrow.patchK]
  rcases dx with ⟨i, l⟩ | ⟨i, n⟩ | ⟨i, dl⟩
  · apply ins_correct; trivial
  · apply del_correct; trivial
  · apply upd_correct; trivial
attribute [grind .] LawfulNoChange.valid_noc Difference.diff_valid


local macro "valid_tac" : tactic =>
  `(tactic | {cmsimp; (first | apply LawfulChangeMonad.mprop_bind_const_pure | apply LawfulChangeMonad.mprop_pure); grind})
variable [LawfulChangeMonad m]


open LawfulChangeMonad in
private theorem ins_valid : ∀ x, Operator.arrow_valid' (ExceptT ε m) (op (α:=α) (Δα:=Δα) tailError) x (ins i l) := by
  intro x hv
  simp only [ChangeArrow.validK]
  cmsimp
  rcases x with _ | ⟨hd₁, tl₁⟩ <;> rcases hv <;> cmsimp
  · mysimp₂; grind
  · mysimp₂; grind
  · mysimp₂; apply pure_2; grind
  · rcases i with _ | ⟨i⟩
    · cmsimp;
      match h₄:(l ++ hd₁ :: tl₁) with
      | .nil => simp_all
      | hd₃ :: tl₃ =>
        mysimp₁
        cmsimp ; cases l
        · simp [nocThe, Noc.noc]; cmsimp
        · simp;
          rw [set_set_swap, set_bind_get_bind, set_set_swap, set_bind_get_bind]
          cmsimp
    · cmsimp
      simp only [bind]
      cmsimp
      mysimp₁
      cmsimp
      rcases l with _ | ⟨hd₂, tl₂⟩
      · simp [nocThe, Noc.noc]; cmsimp
      · cmsimp

open LawfulChangeMonad in
private theorem del_valid : ∀ x, Operator.arrow_valid' (ExceptT ε m) (op (α:=α) (Δα:=Δα) tailError) x (del i n) := by
  intro x hv
  simp only [ChangeArrow.validK]
  cmsimp
  rcases hv
  · cmsimp
    rcases x with _ | ⟨hd₁, tl₁⟩ <;> cmsimp
    · mysimp₂; grind
    · mysimp₂; apply pure_2; grind
  · rcases x with _ | ⟨hd₁, tl₁⟩ <;> cmsimp
    rcases i with _ | ⟨i⟩ <;> cmsimp
    monad_simp
    cmsimp; grind
    mysimp₁
    cmsimp
    match h₃:i, n with
    | _, 0 =>
      dsimp
      cmsimp
      apply pure_2; grind
    | 0, .succ n =>
      mysimp₂
      match h₂: List.drop n tl₁ with
      | [] =>
        cmsimp;
        obtain h := LawfulMonadSavepoint.restore_erase (p:=(do set (m:=m) hd₁; set tl₁)) (q:=pure True)
        cmsimp; grind
      | hd :: tl =>
        mysimp₂; apply pure_2; grind
    | .succ i, .succ k =>
      mysimp₂; apply pure_2; grind

open LawfulChangeMonad in
private theorem upd_valid : ∀ x, Operator.arrow_valid' (ExceptT ε m) (op (α:=α) (Δα:=Δα) tailError) x (upd i dl) := by
  intro x hv
  simp only [ChangeArrow.validK]
  cmsimp
  rcases hv <;> mysimp₁
  · cmsimp; rcases x <;> cmsimp
    · grind
    · apply pure_2; grind
  · split <;> cmsimp
    · grind [mprop_pure]
    · split <;> cmsimp
      · apply pure_2; grind
      · rw [set_set_swap, set_bind_get_bind]
        apply pure_3; grind
      · apply pure_2; grind


theorem op_valid : Operator.arrow_valid (ExceptT ε m) (op (α:=α) (Δα:=Δα) tailError) := by
  intro x dx hv
  simp only [ChangeArrow.validK]
  rcases dx with ⟨i, l⟩ | ⟨i, n⟩ | ⟨i, dl⟩
  · apply ins_valid; trivial
  · apply del_valid; trivial
  · apply upd_valid; trivial

public theorem spec : (op (α:=α) (Δα:=Δα) (m:=m) tailError).ArrowSpec where
  valid := op_valid tailError
  correct := op_correct tailError



end Tail!

end ΔList
