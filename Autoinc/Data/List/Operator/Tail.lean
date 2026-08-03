module
public import Autoinc.Operator
public import Autoinc.Data.List.Change
public import Autoinc.Data.Nat.Change
public import Autoinc.Lazy

namespace ΔList
attribute [local simp] Change.patch
namespace Tail
variable {α Δα : Type} [Change α Δα]
variable (m : Type → Type)
variable [LazyMonadStateOf (List α) m]

@[simp] public def op [Monad m] : Operator (List α) (List α) (ΔList α Δα) (ΔList α Δα) m where
  f x := modifyGet (fun _ => (x.tail, x))
  Δf dx := do
    match dx with
    | ins 0 [] => pure $ ins 0 []
    | ins 0 (_ :: tl) =>
      modifyGet (fun x => (ins 0 (tl ++ x.take 1), x ⨁ dx))
    | ins (i + 1) xs => do
      lazyModify (fun x : List α => x ⨁ dx)
      pure $ ins i xs
    | del 0 n => modifyGet (fun x => let dy := if x.length == n then del 0 (n - 1) else del 0 n; (dy, x ⨁ dx))
    | del (i + 1) n => lazyModify (fun x : List α => x ⨁ dx); pure (del i n)
    | upd 0 ds => lazyModify (fun x : List α => x ⨁ dx); pure (upd 0 ds.tail)
    | upd (i + 1) ds => lazyModify (fun x : List α => x ⨁ dx); pure (upd i ds)

variable [ChangeMonad m] [LawfulChangeMonad m] [LawfulLazyMonadStateOf (List α) m]
open LawfulChangeMonad LawfulMonadStateOf

theorem op_valid : (op (α:=α) (Δα:=Δα) m).valid := by
  dop_simp_valid op <;> simp_all
  · grind
  · grind
  · grind
  · rcases hv with hv | ⟨hv₁, hv₂⟩; grind; right; constructor
    · grind
    · rcases x <;> rcases ds <;> simp_all
  · grind

attribute [grind cases] List
theorem op_correct : (op (α:=α) (Δα:=Δα) m).correct := by
  dop_simp_correct op <;> simp_all
  · grind
  · grind
  · rcases hv
    · simp_all
    · unhygienic split
      · unhygienic split at * <;> contradiction
      · unhygienic split at * <;> simp_all;
        · obtain hi : i = 0 := by omega
          simp only [hi]
          simp
          omega
        · grind
      · grind
  · grind
  · rcases hv
    · simp_all
    · simp [List.tail_append, List.tail_zipWith] ; unhygienic split
      · rename (ds = [] ∨ x = []) ∨ ds = [] => hh
        rcases hh with ⟨hh | hh⟩ | hh <;> simp_all
      · simp_all; grind
  · grind

public theorem spec : (op (α:=α) (Δα:=Δα) m).spec where
  valid := op_valid m
  correct := op_correct m


end Tail

end ΔList
