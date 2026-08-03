import Batteries.Data.List
import Batteries.Control.LawfulMonadState

section Changes

class Change (α Δα : Type) : Type where
  /-- patch function to apply a change to a value -/
  patch : α → Δα → α
  /-- validity predicate to check if a change is valid for a given value -/
  valid : α → Δα → Prop

infixl:60 " ⨁ " => Change.patch
infixl:40 " ⊢ " => Change.valid



inductive ΔNat where
  | inc : Nat → ΔNat
  | dec : Nat → ΔNat

instance : Change Nat ΔNat where
  patch n d := match d with
  | .inc m => n + m
  | .dec m => n - m
  valid n d := match d with
  | .inc _ => True
  | .dec m => m ≤ n

#eval 5 ⨁ ΔNat.inc 3
#eval 5 ⨁ ΔNat.dec 3


-- Why validity?
-- 1. to rule out invalid changes (e.g. deleting more than the length of the string)
-- 2. to ensure that patching is well-defined (e.g. patching with an invalid change could lead to default behavior)
-- 3. to enable reasoning about changes (e.g. we can prove properties about valid changes, such as that patching with a valid change preserves certain invariants)
--
-- For example, we expect that `(x ⨁ dx) ⊖ x = dx`, which only holds if `x ⊢ dx`.


inductive ΔList (α Δα : Type) where
  | ins : Nat → List α → ΔList α Δα
  | del : Nat → Nat → ΔList α Δα
  | upd : Nat → List Δα → ΔList α Δα

instance {α Δα : Type} [Change α Δα] : Change (List α) (ΔList α Δα) where
  patch xs d := match d with
  | .ins i ys =>
    let (xs₁, xs₂) := List.splitAt i xs
    xs₁ ++ ys ++ xs₂
  | .del i n =>
    let (xs₁, xs₂) := List.splitAt i xs
    xs₁ ++ xs₂.drop n
  | .upd i ds =>
    let (xs₁, xs₂) := List.splitAt i xs
    let (ys, zs) := List.splitAt ds.length xs₂
    xs₁ ++ ys.zipWith Change.patch ds ++ zs
  valid xs ds := match ds with
  | .ins i _ => i ≤ xs.length
  | .del i n => i + n ≤ xs.length
  | .upd i ds => ds.isEmpty ∨ i + ds.length < xs.length ∧
      let ys := (xs.drop i).take ds.length
      List.Forall₂ Change.valid ys ds

#eval [1, 2, 3] ⨁ ΔList.ins (Δα := ΔNat) 1 [4, 5]
#eval [1, 2, 3] ⨁ ΔList.del (α := Nat) (Δα := ΔNat) 0 2
#eval [1, 2, 3] ⨁ ΔList.upd (α := Nat) 1 [ΔNat.inc 1, ΔNat.dec 2]


-- Δα ⊕ Δβ is the disjoint union of Δα and Δβ, representing changes to either α or β in a pair (α × β)
instance [Change α Δα] [Change β Δβ] : Change (α × β) (Δα ⊕ Δβ) where
  patch p d := match d with
  | .inl dx => (p.1 ⨁ dx, p.2)
  | .inr dy => (p.1, p.2 ⨁ dy)
  valid p d := match d with
  | .inl dx => p.1 ⊢ dx
  | .inr dy => p.2 ⊢ dy

end Changes




section Operators

structure PureOperator (α β Δα Δβ : Type) [Change α Δα] [Change β Δβ] where
  /-- original function -/
  op : α → β
  /-- differential funciton -/
  Δop : Δα → Δβ
  /-- validity property: valid input changes lead to valid output changes -/
  valid : x ⊢ Δx → op x ⊢ Δop Δx
  /-- correctness property: patching the previous output is equal to the recomputed output -/
  correct : x ⊢ Δx → op (x ⨁ Δx) = op x ⨁ Δop Δx

def ΔList.length [Change α Δα] : PureOperator (List α) Nat (ΔList α Δα) ΔNat where
  op xs := xs.length -- O(|xs|)
  Δop Δxs := match Δxs with
  | .ins _ ys => ΔNat.inc ys.length -- O(|Δxs|)
  | .del _ n => ΔNat.dec n -- O(1)
  | .upd _ _ => ΔNat.inc 0 -- O(1)

  valid := by
    intro xs Δxs h_valid
    cases Δxs <;> simp_all [Change.valid] ; grind
  correct := by
    intro xs Δxs h_valid
    cases Δxs <;> simp_all [Change.valid, Change.patch] <;> grind



def ΔList.map [Change α Δα] [Change β Δβ]
  (g : PureOperator α β Δα Δβ) : PureOperator (List α) (List β) (ΔList α Δα) (ΔList β Δβ) where

  op xs := List.map g.op xs -- O(|xs|)

  Δop Δxs := match Δxs with
  | .ins i ys => .ins i (List.map g.op ys) -- O(|Δxs|)
  | .del i n => .del i n -- O(1)
  | .upd i ds => .upd i (List.map g.Δop ds) -- O(|Δxs|)

  valid := by
    intro xs Δxs val_xs
    cases Δxs with
    | ins => simp_all [Change.valid]
    | del => simp_all [Change.valid]
    | upd i ds =>
      by_cases h_ds : ds = [] <;> simp_all [Change.valid] ; clear h_ds
      induction ds generalizing i with
      | nil => simp_all
      | cons d ds ih =>
        simp_all
        rw [List.drop_eq_getElem_cons (by grind), List.take_succ_cons, List.forall₂_cons] at *
        obtain ⟨x, ⟨val_x, val_ys⟩⟩ := val_xs
        constructor
        · simp ; apply g.valid ; trivial
        · apply ih; omega; simpa

  correct := by
    intro xs Δxs val_xs
    cases Δxs with
    | ins i ys => simp_all [Change.valid, Change.patch]
    | del i n => simp_all [Change.valid, Change.patch]
    | upd i ds =>
      by_cases h_ds : ds = [] <;> simp_all [Change.valid, Change.patch] ; clear h_ds
      obtain ⟨bound, val_ds⟩ := val_xs
      induction ds generalizing i with
      | nil => simp_all
      | cons d ds ih =>
        simp_all
        rw [List.drop_eq_getElem_cons (by grind), List.take_succ_cons, List.forall₂_cons] at *
        simp [← List.map_drop, ← List.map_take, List.map_zipWith]
        sorry


def ΔList.append_pure? [Change α Δα] : PureOperator (List α × List α) (List α) (ΔList α Δα ⊕ ΔList α Δα) (ΔList α Δα) where
  op p := p.1 ++ p.2 -- O(|p.1|)

  Δop Δp := match Δp with
  | .inl Δxs => Δxs -- O(1)
  | .inr Δys =>
    let p1Length := sorry -- we need p.1.length
    match Δys with
    | .ins i ys => .ins (i + p1Length) ys -- O(1)
    | .del i n => .del (i + p1Length) n -- O(1)
    | .upd i ds => .upd (i + p1Length) ds -- O(1)

  valid := sorry
  correct := sorry

structure MonadicOperator (m : Type → Type) (α β Δα Δβ : Type) [Change α Δα] [Change (m β) (m Δβ)] where
  /-- original function -/
  op : α → m β
  /-- differential funciton -/
  Δop : Δα → m Δβ
  /-- validity property: valid input changes lead to valid output changes -/
  valid : x ⊢ Δx → op x ⊢ Δop Δx
  /-- correctness property: patching the previous output is equal to the recomputed output -/
  correct : x ⊢ Δx → op (x ⨁ Δx) = op x ⨁ Δop Δx

instance [Change β Δβ] : Change (StateM σ β) (StateM σ Δβ) where
  patch mb Δmb := do
    let b ← mb
    let Δb ← Δmb
    pure (b ⨁ Δb)
  valid mb Δmb :=
    ∀ (s : σ), (do
      let b ← mb
      let Δb ← Δmb
      pure (b ⊢ Δb)).run' s


def ΔList.append [Change α Δα] : MonadicOperator (StateM Nat) (List α × List α) (List α) (ΔList α Δα ⊕ ΔList α Δα) (ΔList α Δα) where
  op p := do set p.1.length; pure (p.1 ++ p.2) -- O(|p.1|)

  Δop Δp := match Δp with
  | .inl Δxs => do modify (· ⨁ ΔList.length.Δop Δxs); pure Δxs -- O(1)
  | .inr Δys => do
    let p1Length ← get -- we need p.1.length
    pure $ match Δys with
    | .ins i ys => .ins (i + p1Length) ys -- O(1)
    | .del i n => .del (i + p1Length) n -- O(1)
    | .upd i ds => .upd (i + p1Length) ds -- O(1)

  valid := by
    intro p Δp val_p
    have ⟨ p₁, p₂ ⟩ := p
    cases Δp with
    | inl Δxs =>
      simp_all [Change.valid, Functor.map, modify, StateT.run]
      cases Δxs with
      | ins i ys => sorry
      | del i n => sorry
      | upd i ds => sorry
    | inr Δys =>
      intro s
      simp_all [Change.valid, Functor.map, bind, StateT.bind, StateT.run, set, StateT.set, pure, StateT.pure]
      cases Δys with
      | ins i ys => sorry
      | del i n => sorry
      | upd i ds => sorry

  correct := by
    sorry

end Operators
