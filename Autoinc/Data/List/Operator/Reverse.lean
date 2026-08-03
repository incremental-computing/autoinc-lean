module
public import Autoinc.Operator
public import Autoinc.Data.List.Change

namespace List
attribute [grind cases] List.Forall₂ List
variable {α β : Type} (f : α → β → Prop)
theorem forall₂_app (xs₁ xs₂ : List α) (ys₁ ys₂ : List β) :
  List.Forall₂ f xs₁ ys₁ →
  List.Forall₂ f xs₂ ys₂ →
  List.Forall₂ f (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction xs₁ generalizing xs₂ ys₁ ys₂ with
  | nil => simp_all; grind
  | cons hd tl ih =>
    intro h
    match ys₁ with
    | nil => grind
    | cons _ _ => simp_all


theorem forall₂_rev (xs : List α) (ys : List β) :
  List.Forall₂ f xs ys →
  List.Forall₂ f xs.reverse ys.reverse := by
  induction xs generalizing ys with
  | nil => intro h; simp_all ; grind
  | cons hd tl tail_ih =>
    intro h; simp_all
    match ys with
    | List.nil => grind
    | List.cons Δhd Δtl =>
      simp_all
      obtain ⟨h₁, h₂⟩ := h
      specialize (tail_ih _ h₂)
      apply forall₂_app; grind; simp; grind


end List

namespace ΔList
namespace Reverse

variable {α Δα : Type} [Change α Δα]
variable (m : Type → Type) [MonadStateOf Nat m] -- state is the length of input
@[simp] public def op [Monad m] :
    Operator (List α) (List α)
             (ΔList α Δα) (ΔList α Δα)
             m where
  f xs := modifyGet (fun _ => (xs.reverse, xs.length))
  Δf Δl := do
    match Δl with
    | ins i [] => pure (ins i [])
    | ins i (x :: xs)  => modifyGet (fun len =>
        let n := (x :: xs).length; (ins (len - i) (x :: xs).reverse, len + n)
      )
    | del i 0 => pure (del i 0)
    | del i (n + 1) => modifyGet (fun len => (del (len - i - (n + 1)) (n + 1), len - (n + 1)))
    | upd i [] => pure (upd i [])
    | upd i dxs  =>
      let len ← get
      pure <| ΔList.upd (len - i - dxs.length) dxs.reverse

variable [ChangeMonad m] [LawfulChangeMonad m] [LawfulMonadStateOf Nat m]
open LawfulChangeMonad LawfulMonadStateOf
attribute [local simp] List.drop_reverse List.take_reverse List.drop_take
theorem op_valid : (op (α:=α) (Δα:=Δα) m).valid := by
  dop_simp_valid op <;> simp_all
  · omega
  · constructor
    · omega
    · have : (x.length - (x.length - i - dxs.length) - (x.length - (x.length - i - (dxs.length)) - (dxs.length))) = dxs.length := by omega
      simp_all
      have : x.length - (x.length - i - dxs.length) - dxs.length = i := by omega
      simp_all
      apply List.forall₂_rev
      exact hv.2


attribute [simp] List.take_take List.reverse_zipWith
theorem op_correct : (op (α:=α) (Δα:=Δα) m).correct := by
  dop_simp_correct op <;> simp_all <;> try omega
  · congr <;> omega
  · congr <;> omega
  · congr
    · omega
    · rw [List.reverse_zipWith]
      congr
      omega
      omega
      simp; omega
    · omega




public theorem spec : (op (α:=α) (Δα:=Δα) m).spec where
  valid := op_valid m
  correct := op_correct m


end Reverse
end ΔList
