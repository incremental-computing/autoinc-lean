import Autoinc.Change
import Autoinc.Data.Nat.Change
import Batteries.Data.List


open ΔNat


/-- change representation for List -/
inductive ΔList α : Type where
  | ins : Nat → List α → ΔList α
  | del : Nat → Nat → ΔList α
  deriving Repr, BEq

open ΔList



instance [ToString α] : ToString (ΔList α) where
  toString
    | ΔList.ins i ts => s!"ins {i} [{String.intercalate ", " (ts.map ToString.toString)}]"
    | ΔList.del i n => s!"del {i} {n}"

namespace ΔList
variable {α Δα : Type} [Change α Δα]

instance : Inhabited (ΔList α) where
  default := .ins 0 []

/-- change class for List -/
instance ListChange : Change (List α) (ΔList α) where
  patch xs d := match d with
  | .ins i ys =>
    let (xs₁, xs₂) := List.splitAt i xs
    xs₁ ++ ys ++ xs₂
  | .del i n =>
    let (xs₁, xs₂) := List.splitAt i xs
    xs₁ ++ xs₂.drop n
  valid xs ds := match ds with
  | .ins i ys => ys.isEmpty ∨ i ≤ xs.length
  | .del i n => n = 0 ∨ i + n ≤ xs.length

@[simp] theorem ListChange.valid_ins {α Δα : Type} [Change α Δα]
  (xs ys : List α) (i : Nat) :
  xs ⊢ (ΔList.ins i ys : ΔList α) ↔ ys.isEmpty ∨ i ≤ xs.length := by simp [Change.valid]
@[simp] theorem ListChange.valid_del {α Δα : Type} [Change α Δα]
  (xs : List α) (i n : Nat) :
  xs ⊢ (ΔList.del i n : ΔList α) ↔ n = 0 ∨ i + n ≤ xs.length := by simp [Change.valid]

@[simp] theorem ListChange.patch_ins {α Δα : Type} [Change α Δα]
  (xs ys : List α) (i : Nat) :
  xs ⨁ (ΔList.ins i ys : ΔList α) =
    let (xs₁, xs₂) := List.splitAt i xs
    xs₁ ++ ys ++ xs₂ := by simp [Change.patch]
@[simp] theorem ListChange.patch_del {α Δα : Type} [Change α Δα]
  (xs : List α) (i n : Nat) :
  xs ⨁ (ΔList.del i n : ΔList α) =
    let (xs₁, xs₂) := List.splitAt i xs
    xs₁ ++ xs₂.drop n := by simp [Change.patch]


@[simp] def asDeltaNat : ΔList α → ΔNat
  | .ins _ l => .inc l.length
  | .del _ n => .dec n

@[simp] def length : ΔList α → Nat
  | .ins _ l => l.length
  | .del _ n => n

@[simp] def getPos : ΔList α → Nat
  | .ins i _ => i
  | .del i _ => i

@[simp] def setPos (k : Nat) : ΔList α → ΔList α
  | .ins _ l => .ins k l
  | .del _ n => .del k n

@[simp] def changePosWith (f : Nat → Nat) : ΔList α → ΔList α
  | .ins i l => .ins (f i) l
  | .del i n => .del (f i) n


def shift : ΔList α -> ΔNat -> ΔList α
  | ins i t, offset => ins (i ⨁ offset) t
  | del i n, offset => del (i ⨁ offset) n


end ΔList
