module
public import Autoinc.Operator
public import Autoinc.Monad
public import Autoinc.Lazy
public import Autoinc.Data.List.Change
public import Autoinc.Data.List.Operator.DropWhile

namespace ΔList

namespace TakeWhile

variable {α Δα : Type} [Change α Δα]
variable (f : α → Bool)

variable (m : Type → Type) [ChangeMonad m] [MonadStateOf Nat m] [LazyMonadStateOf (List α) m]

@[simp] abbrev takeCount (xs : List α) : Nat :=
  (xs.takeWhile f).length

def replaceOutput (oldOut newOut : List α) : List (ΔList α Δα) :=
  [ΔList.del 0 oldOut.length, ΔList.ins 0 newOut]

public def op : Operator (List α) (List α) (ΔList α Δα) (List (ΔList α Δα)) m where
  f x := do
    let n := takeCount f x
    set n
    set x
    pure (x.take n)

  Δf dx := do
    let n ← getThe Nat
    match dx with
    | ins i _ =>
      if i > n then
        lazyModify (fun x : List α => x ⨁ dx)
        pure []
      else
        let oldInput ← getThe (List α)
        let oldOut := oldInput.take n
        let newInput := oldInput ⨁ dx
        let newN := takeCount f newInput
        let newOut := newInput.take newN
        set newN
        set newInput
        pure (replaceOutput oldOut newOut)

    | del i _ =>
      if i > n then
        lazyModify (fun x : List α => x ⨁ dx)
        pure []
      else
        let oldInput ← getThe (List α)
        let oldOut := oldInput.take n
        let newInput := oldInput ⨁ dx
        let newN := takeCount f newInput
        let newOut := newInput.take newN
        set newN
        set newInput
        pure (replaceOutput oldOut newOut)

    | upd i _ =>
      if i > n then
        lazyModify (fun x : List α => x ⨁ dx)
        pure []
      else
        let oldInput ← getThe (List α)
        let oldOut := oldInput.take n
        let newInput := oldInput ⨁ dx
        let newN := takeCount f newInput
        let newOut := newInput.take newN
        set newN
        set newInput
        pure (replaceOutput oldOut newOut)

theorem replaceOutput_valid (oldOut newOut : List α) :
    oldOut ⊢ replaceOutput (α:=α) (Δα:=Δα) oldOut newOut := by
  simp [replaceOutput, Change.valid, Change.patch]

theorem replaceOutput_correct (oldOut newOut : List α) :
    oldOut ⨁ replaceOutput (α:=α) (Δα:=Δα) oldOut newOut = newOut := by
  simp [replaceOutput, Change.patch]

variable [LawfulChangeMonad m] [LawfulLazyMonadStateOf (List α) m]
  [LawfulMonadStateOf Nat m] [IndependentStates Nat (List α) m]

open LawfulChangeMonad LawfulMonadStateOf LawfulLazyMonadStateOf

omit [LawfulLazyMonadStateOf (List α) m] in
theorem setNat_setList_getNat {β} (n : Nat) (xs : List α) (k : Nat → m β) :
    (do
      set n
      set xs
      let n' ← (get : m Nat)
      k n') =
    (do
      set n
      set xs
      k n) := by
  change
    (do
      set n
      set xs
      let n' ← getThe Nat
      k n') =
    (do
      set n
      set xs
      k n)
  rw [set_set_get₁]

theorem takeCount_ins_after (x xs : List α) (i : Nat)
    (hv : xs = [] ∨ i ≤ x.length)
    (h : takeCount f x < i) :
    takeCount f (List.take i x ++ (xs ++ List.drop i x)) =
      takeCount f x := by
  simpa [takeCount, DropWhile.dropCount]
    using DropWhile.dropCount_ins_after (f:=f) x xs i hv h

theorem takeCount_del_after (x : List α) (i k : Nat)
    (hv : k = 0 ∨ i + k ≤ x.length)
    (h : takeCount f x < i) :
    takeCount f (List.take i x ++ List.drop (i + k) x) =
      takeCount f x := by
  simpa [takeCount, DropWhile.dropCount]
    using DropWhile.dropCount_del_after (f:=f) x i k hv h

theorem takeCount_upd_after (x : List α) (i : Nat) (ds : List Δα)
    (hv : x ⊢ (ΔList.upd i ds : ΔList α Δα))
    (h : takeCount f x < i) :
    takeCount f (x ⨁ (ΔList.upd i ds : ΔList α Δα)) =
      takeCount f x := by
  simpa [takeCount, DropWhile.dropCount]
    using DropWhile.dropCount_upd_after (f:=f) x i ds hv h

theorem take_ins_after (x xs : List α) (i n : Nat)
    (hv : xs = [] ∨ i ≤ x.length)
    (h : n < i) :
    List.take n (List.take i x ++ (xs ++ List.drop i x)) =
      List.take n x := by
  rcases hv with rfl | hi
  · simp [List.take_append_drop]
  · have hlen : (List.take i x).length = i := by
      simp [List.length_take, hi]
    rw [List.take_append_of_le_length]
    · simp [List.take_take]
      have hni : n ≤ i := by omega
      have hnx : n ≤ x.length := by omega
      simp [Nat.min_eq_left hni, Nat.min_eq_left hi, Nat.min_eq_left hnx]
    · rw [hlen]
      omega

theorem take_del_after (x : List α) (i k n : Nat)
    (hv : k = 0 ∨ i + k ≤ x.length)
    (h : n < i) :
    List.take n (List.take i x ++ List.drop (i + k) x) =
      List.take n x := by
  rcases hv with rfl | hlen
  · simp [List.take_append_drop]
  · have hi : i ≤ x.length := by omega
    have hlen_take : (List.take i x).length = i := by
      simp [List.length_take, hi]
    rw [List.take_append_of_le_length]
    · simp [List.take_take]
      have hni : n ≤ i := by omega
      have hnx : n ≤ x.length := by omega
      simp [Nat.min_eq_left hni, Nat.min_eq_left hi, Nat.min_eq_left hnx]
    · rw [hlen_take]
      omega

theorem take_upd_after (x : List α) (i n : Nat) (ds : List Δα)
    (hv : x ⊢ (ΔList.upd i ds : ΔList α Δα))
    (h : n < i) :
    List.take n (x ⨁ (ΔList.upd i ds : ΔList α Δα)) =
      List.take n x := by
  rcases hv with hds | hv
  · rw [List.isEmpty_iff] at hds
    subst ds
    simp [Change.patch, List.take_append_drop]
  · obtain ⟨hlen, _⟩ := hv
    have hi : i ≤ x.length := by omega
    simp [Change.patch, List.take_append, List.take_take]
    have hni : n ≤ i := by omega
    have hnx : n ≤ x.length := by omega
    simp [Nat.min_eq_left hni, Nat.min_eq_left hi]
    omega

theorem valid_ins (x : List α) (i : Nat) (xs : List α) :
    x ⊢ (ΔList.ins i xs : ΔList α Δα) →
      (op (α:=α) (Δα:=Δα) f m).f x ⊢
        (op (α:=α) (Δα:=Δα) f m).Δf (ΔList.ins i xs) := by
  intro hv
  monad_simp
  simp only [op, Change.valid]
  rcases hv <;> cmsimp
  all_goals
    conv =>
      arg 1
      rw [setNat_setList_getNat]
    split <;> cmsimp
    all_goals
      apply pure_2
      apply replaceOutput_valid

theorem valid_del (x : List α) (i k : Nat) :
    x ⊢ (ΔList.del i k : ΔList α Δα) →
      (op (α:=α) (Δα:=Δα) f m).f x ⊢
        (op (α:=α) (Δα:=Δα) f m).Δf (ΔList.del i k) := by
  intro hv
  monad_simp
  simp only [op, Change.valid]
  rcases hv <;> cmsimp
  all_goals
    conv =>
      arg 1
      rw [setNat_setList_getNat]
    split <;> cmsimp
    all_goals
      apply pure_2
      apply replaceOutput_valid

theorem valid_upd (x : List α) (i : Nat) (ds : List Δα) :
    x ⊢ (ΔList.upd i ds : ΔList α Δα) →
      (op (α:=α) (Δα:=Δα) f m).f x ⊢
        (op (α:=α) (Δα:=Δα) f m).Δf (ΔList.upd i ds) := by
  intro hv
  monad_simp
  simp only [op, Change.valid]
  rcases hv <;> cmsimp
  all_goals
    conv =>
      arg 1
      rw [setNat_setList_getNat]
    split <;> cmsimp
    all_goals
      apply pure_2
      apply replaceOutput_valid

theorem correct_ins (x : List α) (i : Nat) (xs : List α) :
    x ⊢ (ΔList.ins i xs : ΔList α Δα) →
      (op (α:=α) (Δα:=Δα) f m).f
          (x ⨁ (ΔList.ins i xs : ΔList α Δα)) =
        (op (α:=α) (Δα:=Δα) f m).f x ⨁
          (op (α:=α) (Δα:=Δα) f m).Δf (ΔList.ins i xs) := by
  intro hv
  monad_simp
  simp only [op]
  conv => rhs; unfold Change.patch
  simp only [ChangeMonad.ChangeMonad.Change]
  cmsimp
  conv =>
    rhs
    rw [setNat_setList_getNat]
  try cmsimp
  repeat' split <;> try cmsimp
  · have hcount := takeCount_ins_after (f:=f) x xs i hv (by simpa [takeCount])
    have htake := take_ins_after x xs i (takeCount f x) hv (by simpa [takeCount])
    simp [takeCount] at hcount htake
    rw [hcount, htake]
    congr; funext; simp [ListChange]
  · simp [ListChange]; rw [replaceOutput_correct]

theorem correct_del (x : List α) (i k : Nat) :
    x ⊢ (ΔList.del i k : ΔList α Δα) →
      (op (α:=α) (Δα:=Δα) f m).f
          (x ⨁ (ΔList.del i k : ΔList α Δα)) =
        (op (α:=α) (Δα:=Δα) f m).f x ⨁
          (op (α:=α) (Δα:=Δα) f m).Δf (ΔList.del i k) := by
  intro hv
  monad_simp
  simp only [op]
  conv => rhs; unfold Change.patch
  simp only [ChangeMonad.ChangeMonad.Change]
  cmsimp
  conv =>
    rhs
    rw [setNat_setList_getNat]
  try cmsimp
  repeat' split <;> try cmsimp
  · have hcount := takeCount_del_after (f:=f) x i k hv (by simpa [takeCount])
    have htake := take_del_after x i k (takeCount f x) hv (by simpa [takeCount])
    simp [takeCount] at hcount htake
    rw [hcount, htake]
    simp [ListChange]
  · rw [replaceOutput_correct]
    simp [ListChange]

theorem correct_upd (x : List α) (i : Nat) (ds : List Δα) :
    x ⊢ (ΔList.upd i ds : ΔList α Δα) →
      (op (α:=α) (Δα:=Δα) f m).f
          (x ⨁ (ΔList.upd i ds : ΔList α Δα)) =
        (op (α:=α) (Δα:=Δα) f m).f x ⨁
          (op (α:=α) (Δα:=Δα) f m).Δf (ΔList.upd i ds) := by
  intro hv
  monad_simp
  simp only [op]
  conv => rhs; unfold Change.patch
  simp only [ChangeMonad.ChangeMonad.Change]
  cmsimp
  conv =>
    rhs
    rw [setNat_setList_getNat]
  try cmsimp
  repeat' split <;> try cmsimp
  · have hv' : x ⊢ (ΔList.upd i ds : ΔList α Δα) := by
      simpa [Change.valid] using hv
    have hcount := takeCount_upd_after (f:=f) x i ds hv' (by simpa [takeCount])
    have htake := take_upd_after x i (takeCount f x) ds hv' (by simpa [takeCount])
    simp [takeCount, Change.patch] at hcount htake
    rw [hcount, htake]
    simp [ListChange]
  · simp; rw [replaceOutput_correct]
    simp [ListChange]



theorem op_valid : (op (α:=α) (Δα:=Δα) f m).valid := by
  intro x dx hv
  cases dx with
  | ins i xs => exact valid_ins (f:=f) (m:=m) x i xs hv
  | del i k => exact valid_del (f:=f) (m:=m) x i k hv
  | upd i ds => exact valid_upd (f:=f) (m:=m) x i ds hv

theorem op_correct : (op (α:=α) (Δα:=Δα) f m).correct := by
  intro x dx hv
  cases dx with
  | ins i xs => exact correct_ins (f:=f) (m:=m) x i xs hv
  | del i k => exact correct_del (f:=f) (m:=m) x i k hv
  | upd i ds => exact correct_upd (f:=f) (m:=m) x i ds hv

public theorem spec : (op (α:=α) (Δα:=Δα) f m).spec where
  valid := op_valid (f:=f) m
  correct := op_correct (f:=f) m

end TakeWhile

end ΔList
