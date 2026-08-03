module
public import Autoinc.Operator
public import Autoinc.Data.List.Change
public import Autoinc.Data.Option.Change
public import Autoinc.Lazy
public import Autoinc.ChangeArrow

namespace ΔList
namespace Head!
open LawfulMonadStateOf
attribute [simp] LawfulMonadStateOf.set_bind_get modifyGet_eq get_bind_get_bind get_bind_const get_bind_set_bind set_bind_get

local macro "mysimp₁" : tactic => `(tactic|
simp only [modifyGet, MonadStateOf.modifyGet, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.bind, pure, get, set, bind, getThe, liftM, MonadStateOf.get, ExceptT.bindCont, ExceptT.pure]
)

local macro "mysimp₂" : tactic => `(tactic | repeat (first | cmsimp | mysimp₁))
open LawfulMonadStateOf
attribute [simp] LawfulMonadStateOf.set_bind_get modifyGet_eq get_bind_get_bind get_bind_const get_bind_set_bind set_bind_get

attribute [simp] LawfulMonadRollback.rollback_pure
attribute [simp] LawfulMonadRollback.rollback_throw


variable {α Δα} [Change α Δα]
variable {ε} {m} [ChangeMonad m] [MonadStateOf α m] [LazyMonadStateOf (List α) m]
variable  (headError : ε)
variable [Difference α Δα] [Noc Δα]
open ΔList
@[simp] public def op : Operator (List α) α (ΔList α Δα) Δα (ExceptT ε m) where
  f xs : ExceptT ε m α := do
    match xs with
    | [] => throw headError
    | hd :: tl => set hd; set tl; return hd
  Δf (dx : ΔList α Δα) : ExceptT ε m Δα := do
    match dx with
    | ins _ [] =>
      return nocThe Δα
    | ins 0 (y :: ys) =>
      let x ← getThe α
      set y
      lazyModify (fun xs : List α => ys ++ x :: xs)
      return y ⊖ x
    | ins (i+1) ys =>
      lazyModify (fun xs : List α => xs ⨁ (ins i ys : ΔList α Δα))
      return nocThe Δα
    | del _ 0 =>
      return nocThe Δα
    | del 0 (n + 1) =>
      let x ← getThe α
      let xs ← getThe (List α)
      match xs.drop n with
      | [] => throw headError
      | hd :: tl => set hd; set tl; return hd ⊖ x
    | del (i+1) k =>
      lazyModify (fun xs : List α => xs ⨁ (del i k : ΔList α Δα))
      return nocThe Δα
    | upd _ [] =>
      return nocThe Δα
    | upd 0 (d :: ds) =>
      let x ← getThe α
      set (x ⨁ d)
      lazyModify (fun xs : List α => xs ⨁ (upd 0 ds : ΔList α Δα))
      return d
    | upd (i+1) ds =>
      lazyModify (fun xs : List α => xs ⨁ (upd i ds : ΔList α Δα))
      return nocThe Δα

variable [LawfulNoChange α Δα]
variable [LawfulMonadStateOf α m]
variable [LawfulLazyMonadStateOf (List α) m]
variable [IndependentStates α (List α) m]
variable [MonadSavepoint m] [LawfulMonadSavepoint m]
attribute [local grind .] LawfulNoChange.correct_noc Difference.diff_correct
attribute [simp] ExceptT.mk ExceptT.run ExceptT.pure ExceptT.bind ExceptT.bindCont throw throwThe MonadExceptOf.throw liftM ExceptT.lift lazyModify

attribute [grind] throw throwThe MonadExceptOf.throw ExceptT.mk

attribute [simp] MonadRollback.rollback
attribute [simp] LawfulMonadSavepoint.save_ignore LawfulMonadSavepoint.restore_erase

omit [MonadSavepoint m] [LawfulMonadSavepoint m] in
private theorem setHeadTail_getHead_setHead_getTail_setTail {β}
    (oldHead : α) (oldTail : List α)
    (newHead : α → α) (newTail : α → List α → List α) (res : α → β) :
    ((do
      set oldHead
      set oldTail
      let x ← (MonadStateOf.get : m α)
      set (newHead x)
      let xs ← (MonadStateOf.get : m (List α))
      set (newTail x xs)
      pure (res x)) : m β) =
    ((do
      set (newHead oldHead)
      set (newTail oldHead oldTail)
      pure (res oldHead)) : m β) := by
  rw [set_set_get₁ (m:=m) (σ₁:=α) (σ₂:=List α)]
  rw [set_set_set (m:=m) (σ₁:=α) (σ₂:=List α)]
  rw [set_set_get₁ (m:=m) (σ₁:=List α) (σ₂:=α)]
  rw [set_set_set (m:=m) (σ₁:=List α) (σ₂:=α)]

omit [Difference α Δα] [Noc Δα] [LawfulNoChange α Δα] [MonadSavepoint m] [LawfulMonadSavepoint m] in
private theorem setHeadTail_updHeadTail {ε}
    (oldHead newHead : α) (oldTail newTail : List α)
    (d : Δα) (ds : List Δα)
    (hHead : oldHead ⨁ d = newHead)
    (hTail : List.zipWith Change.patch (List.take ds.length oldTail) ds ++
        List.drop ds.length oldTail = newTail) :
    ((do
      set newHead
      set newTail
      pure (Except.ok newHead)) : m (Except ε α)) =
    ((do
      set oldHead
      set oldTail
      let x ← (MonadStateOf.get : m α)
      set (x ⨁ d)
      let xs ← (MonadStateOf.get : m (List α))
      set (List.zipWith Change.patch (List.take ds.length xs) ds ++ List.drop ds.length xs)
      pure (Except.ok newHead)) : m (Except ε α)) := by
  symm
  rw [setHeadTail_getHead_setHead_getTail_setTail (m:=m)
    (oldHead:=oldHead) (oldTail:=oldTail)
    (newHead:=fun x => x ⨁ d)
    (newTail:=fun _ xs =>
      List.zipWith Change.patch (List.take ds.length xs) ds ++ List.drop ds.length xs)
      (res:=fun _ => Except.ok newHead)]
  simp [hHead, hTail]

omit [Difference α
  Δα] [Noc Δα] [LawfulNoChange α Δα] [MonadSavepoint m] [LawfulMonadSavepoint m] in
private theorem setHeadTail_updHeadTail_get {ε}
    (oldHead newHead : α) (oldTail newTail : List α)
    (d : Δα) (ds : List Δα)
    (hHead : oldHead ⨁ d = newHead)
    (hTail : List.zipWith Change.patch (List.take ds.length oldTail) ds ++
        List.drop ds.length oldTail = newTail) :
    ((do
      set newHead
      set newTail
      pure (Except.ok newHead)) : m (Except ε α)) =
    ((do
      set oldHead
      set oldTail
      let x ← (MonadStateOf.get : m α)
      set (x ⨁ d)
      let xs ← (MonadStateOf.get : m (List α))
      set (List.zipWith Change.patch (List.take ds.length xs) ds ++ List.drop ds.length xs)
      pure (Except.ok newHead)) : m (Except ε α)) := by
  exact setHeadTail_updHeadTail (m:=m)
    (oldHead:=oldHead) (newHead:=newHead)
    (oldTail:=oldTail) (newTail:=newTail)
    (d:=d) (ds:=ds) hHead hTail

omit [MonadSavepoint m] [LawfulMonadSavepoint m] in
private theorem setHeadTail_getHead_setConst_getTail_setTail {β}
    (oldHead newHead : α) (oldTail : List α)
    (newTail : α → List α → List α) (res : α → β) :
    ((do
      set oldHead
      set oldTail
      let x ← (MonadStateOf.get : m α)
      set newHead
      let xs ← (MonadStateOf.get : m (List α))
      set (newTail x xs)
      pure (res x)) : m β) =
    ((do
      set newHead
      set (newTail oldHead oldTail)
      pure (res oldHead)) : m β) := by
  rw [set_set_get₁ (m:=m) (σ₁:=α) (σ₂:=List α)]
  rw [set_set_set (m:=m) (σ₁:=α) (σ₂:=List α)]
  rw [set_set_get₁ (m:=m) (σ₁:=List α) (σ₂:=α)]
  rw [set_set_set (m:=m) (σ₁:=List α) (σ₂:=α)]

private theorem setHeadTail_getHead_getTail {β}
    (oldHead : α) (oldTail : List α) (k : α → List α → m β) :
    ((do
      set oldHead
      set oldTail
      let x ← (MonadStateOf.get : m α)
      let xs ← (MonadStateOf.get : m (List α))
      k x xs) : m β) =
    ((do
      set oldHead
      set oldTail
      k oldHead oldTail) : m β) := by
  rw [set_set_get₁ (m:=m) (σ₁:=α) (σ₂:=List α)]
  simp


private theorem bind_setHeadTail_getHead_getTail {γ β}
    (pre : m γ) (oldHead : α) (oldTail : List α)
    (k : γ → α → List α → m β) :
    ((do
      let s ← pre
      set oldHead
      set oldTail
      let x ← (MonadStateOf.get : m α)
      let xs ← (MonadStateOf.get : m (List α))
      k s x xs) : m β) =
    ((do
      let s ← pre
      set oldHead
      set oldTail
      k s oldHead oldTail) : m β) := by
  congr
  funext s
  rw [setHeadTail_getHead_getTail (m:=m)]

private theorem bind_setHeadTail_bind_getHead_getTail {γ δ β}
    (pre : m γ) (oldHead : α) (oldTail : List α)
    (k : α → List α → m δ) (cont : γ → δ → m β) :
    ((do
      let s ← pre
      set oldHead
      set oldTail
      let y ← (do
        let x ← (MonadStateOf.get : m α)
        let xs ← (MonadStateOf.get : m (List α))
        k x xs)
      cont s y) : m β) =
    ((do
      let s ← pre
      set oldHead
      set oldTail
      let y ← k oldHead oldTail
      cont s y) : m β) := by
  simp only [bind_assoc]
  congr
  funext s
  rw [setHeadTail_getHead_getTail (m:=m)
    (oldHead:=oldHead) (oldTail:=oldTail)
    (k:=fun x xs => do
      let y ← k x xs
      cont s y)]


set_option maxHeartbeats 500000

theorem ins_correct : ∀ x, Operator.arrow_correct' (ExceptT ε m) (op (α:=α) (Δα:=Δα) headError) x (ins i l) := by
  intro x hv
  simp only [ChangeArrow.patchK]
  cmsimp
  rcases x with _ | ⟨hd₁, tl₁⟩ <;> rcases hv <;> cmsimp
  · mysimp₂
  · mysimp₂
  · mysimp₂; grind
  · rcases i with _ | ⟨i⟩
    · cmsimp
      match h₄:(l ++ hd₁ :: tl₁) with
      | .nil => simp_all
      | hd₃ :: tl₃ =>
        mysimp₁
        cmsimp
        cases l with
        | nil => cmsimp; grind
        | cons head tail =>
          cmsimp
          symm
          calc
            ((do
              set hd₁
              set tl₁
              let x ← (MonadStateOf.get : m α)
              set hd₃
              let xs ← (MonadStateOf.get : m (List α))
              set (tail ++ x :: xs)
              pure (Except.ok (hd₁ ⨁ hd₃ ⊖ x))) : m (Except ε α))
                = ((do
                  set hd₃
                  set (tail ++ hd₁ :: tl₁)
                  pure (Except.ok (hd₁ ⨁ hd₃ ⊖ hd₁))) : m (Except ε α)) := by
                    rw [setHeadTail_getHead_setConst_getTail_setTail (m:=m)
                      (oldHead:=hd₁) (newHead:=hd₃) (oldTail:=tl₁)
                      (newTail:=fun x xs => tail ++ x :: xs)
                      (res:=fun x => Except.ok (hd₁ ⨁ hd₃ ⊖ x))]
            _ = ((do
                  set hd₃
                  set tl₃
                  pure (Except.ok hd₃)) : m (Except ε α)) := by
                    grind
    · cmsimp
      simp only [bind]
      cmsimp
      mysimp₁
      monad_simp
      simp only [map_eq_pure_bind]
      rcases l with _ | ⟨hd₂, tl₂⟩
      · cmsimp; grind
      · cmsimp; grind

private theorem del_correct : ∀ x, Operator.arrow_correct' (ExceptT ε m) (op (α:=α) (Δα:=Δα) headError) x (del i n) := by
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
      simp only [List.take_zero, List.nil_append, Nat.zero_add, List.drop_succ_cons]
      simp only [bind_assoc]
      symm
      simp only [← monadStateOf_get_eq_get]
      rw [bind_setHeadTail_getHead_getTail (m:=m)
        (pre:=MonadSavepoint.save) (oldHead:=hd₁) (oldTail:=tl₁)]
      match h₂: List.drop n tl₁ with
      | [] =>
        simp only [pure_bind]
        obtain hh := LawfulMonadSavepoint.restore_erase
            (m:=m) (p := ((do set hd₁; set tl₁) : m PUnit))
            (q := (pure (Except.error headError) : m (Except ε α)))
        grind [bind_assoc]
      | hd :: tl =>
        cmsimp
        grind
    | .succ i, .succ k =>
      mysimp₂
      grind

private theorem upd_correct : ∀ x, Operator.arrow_correct' (ExceptT ε m) (op (α:=α) (Δα:=Δα) headError) x (upd i dl) := by
  intro x hv
  simp only [ChangeArrow.patchK]
  cmsimp
  rcases hv <;> mysimp₁
  · cmsimp; rcases x <;> cmsimp; grind
  · split <;> cmsimp
    · rcases x with _ | ⟨head, tail⟩ <;> cmsimp
      split <;> cmsimp <;> grind
    · rename_i xsNew newHead newTail
      rcases x with _ | ⟨head, tail⟩ <;> cmsimp
      split <;> cmsimp
      · grind only [LawfulNoChange.correct_noc]
      case h_8 =>
        rename_i xsOld dx' d ds hvalid hidx
        exact setHeadTail_updHeadTail_get (m:=m)
          (oldHead:=head) (newHead:=xsNew)
          (oldTail:=tail) (newTail:=newHead)
          (d:=d) (ds:=ds) newTail.1 newTail.2
      case h_9 =>
        rename_i xsOld dx' j ds hvalid hne hidx
        rcases newTail with ⟨hhead, htail⟩
        have hdrop :
            List.drop (j + 1 + ds.length) (head :: tail) =
              List.drop (j + ds.length) tail := by
          rw [show j + 1 + ds.length = (j + ds.length) + 1 by omega]
          rw [List.drop_succ_cons]
        have htail' :
            List.take j tail ++
                (List.zipWith Change.patch (List.take ds.length (List.drop j tail)) ds ++
                  List.drop (j + ds.length) tail) = newHead := by
          simpa [hdrop] using htail
        rw [← hhead, ← htail']
        grind only [LawfulNoChange.correct_noc]



private theorem op_correct : Operator.arrow_correct (ExceptT ε m) (op (α:=α) (Δα:=Δα) headError) := by
  intro x dx hv
  simp only [ChangeArrow.patchK]
  rcases dx with ⟨i, l⟩ | ⟨i, n⟩ | ⟨i, dl⟩
  · apply ins_correct; trivial
  · apply del_correct; trivial
  · apply upd_correct; trivial
attribute [grind .] LawfulNoChange.valid_noc Difference.diff_valid
variable [LawfulChangeMonad m]


local macro "valid_tac" : tactic =>
  `(tactic | {
    try cmsimp
    try simp only [← bind_assoc, ← bind_pure_comp, Functor.map_map]
    (first
      | apply LawfulChangeMonad.pure_3
      | apply LawfulChangeMonad.pure_2
      | apply LawfulChangeMonad.pure_1
      | apply LawfulChangeMonad.mprop_bind_const_pure
      | apply LawfulChangeMonad.mprop_pure
      | apply LawfulChangeMonad.mprop_map_const)
    grind
  })


open LawfulChangeMonad in
private theorem ins_valid : ∀ x, Operator.arrow_valid' (ExceptT ε m) (op (α:=α) (Δα:=Δα) headError) x (ins i l) := by
  intro x hv
  simp only [ChangeArrow.validK]
  cmsimp
  rcases x with _ | ⟨hd₁, tl₁⟩ <;> rcases hv <;> cmsimp
  · mysimp₂; grind
  · mysimp₂; grind
  · mysimp₂; valid_tac
  · rcases i with _ | ⟨i⟩
    · cmsimp
      match h₄:(l ++ hd₁ :: tl₁) with
      | .nil => simp at h₄
      | hd₃ :: tl₃ =>
        mysimp₁
        cmsimp
        cases l
        · cmsimp
          valid_tac
        · cmsimp
          simp only [← monadStateOf_get_eq_get]
          rw [setHeadTail_getHead_setConst_getTail_setTail (m:=m)]
          valid_tac
    · cmsimp
      simp only [bind]
      cmsimp
      mysimp₁
      cmsimp
      rcases l with _ | ⟨hd₂, tl₂⟩
      · valid_tac
      · valid_tac

open LawfulChangeMonad in
private theorem del_valid : ∀ x, Operator.arrow_valid' (ExceptT ε m) (op (α:=α) (Δα:=Δα) headError) x (del i n) := by
  intro x hv
  simp only [ChangeArrow.validK]
  cmsimp
  rcases hv
  · cmsimp
    rcases x with _ | ⟨hd₁, tl₁⟩ <;> cmsimp
    · mysimp₂; grind
    · mysimp₂; valid_tac
  · rcases x with _ | ⟨hd₁, tl₁⟩ <;> cmsimp
    rcases i with _ | ⟨i⟩ <;> cmsimp
    monad_simp
    cmsimp; grind
    obtain h := @LawfulMonadSavepoint.save_ignore
    mysimp₁
    cmsimp
    match h₃:i, n with
    | _, 0 =>
      valid_tac
    | 0, .succ n =>
      dsimp
      cmsimp
      conv =>
        rhs
        conv =>
          rhs
          conv =>
            intro
            rw [set_set_swap]
            rhs
            intro
            rw [set_bind_get_bind]
          intro
          rw [set_set_swap]
          simp
      split
      · cmsimp
        obtain h₄ := LawfulMonadSavepoint.restore_erase (p:=(do set (m:=m) hd₁; set tl₁)) (q:=pure True)
        simp at h₄
        cmsimp
        grind
      · cmsimp; apply pure_2; grind
    | .succ i, .succ k => valid_tac

open LawfulChangeMonad in
private theorem upd_valid : ∀ x, Operator.arrow_valid' (ExceptT ε m) (op (α:=α) (Δα:=Δα) headError) x (upd i dl) := by
  intro x hv
  simp only [ChangeArrow.validK]
  cmsimp
  rcases hv <;> mysimp₁
  · cmsimp; rcases x <;> valid_tac
  · split <;> cmsimp
    · grind [mprop_pure]
    · split <;> cmsimp
      · valid_tac
      · conv =>
          rhs
          rw [set_set_swap]
          conv =>
            rhs
            intro
            rw [set_bind_get_bind]
          rw [set_set_swap]
          conv =>
            rhs
            intro
            rw [set_set_swap]
            simp
        cmsimp
      · apply pure_2; grind





theorem op_valid : Operator.arrow_valid (ExceptT ε m) (op (α:=α) (Δα:=Δα) headError) := by
  intro x dx hv
  simp only [ChangeArrow.validK]
  rcases dx with ⟨i, l⟩ | ⟨i, n⟩ | ⟨i, dl⟩
  · apply ins_valid; trivial
  · apply del_valid; trivial
  · apply upd_valid; trivial

public theorem spec : (op (α:=α) (Δα:=Δα) (m:=m) headError).ArrowSpec where
  valid := op_valid headError
  correct := op_correct headError


end Head!

end ΔList
