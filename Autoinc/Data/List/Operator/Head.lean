module
public import Autoinc.Operator
public import Autoinc.Data.List.Change
public import Autoinc.Data.Option.Change
public import Autoinc.Lazy


namespace ΔList

namespace Head
variable {α Δα : Type} [Change α Δα] [Difference α Δα]
variable (m : Type → Type)
variable [LazyMonadStateOf (List α) m]

@[simp] public def op [Monad m] : Operator (List α) (Option α) (ΔList α Δα) (ΔOption α Δα) m where
  f x := modifyGet (fun _ => (x.head?, x))
  Δf dx := do
    match dx with
    | ins 0 (y :: _) => modifyGet (fun x => (some y ⊖ x.head?, x ⨁ dx))
    | del 0 (n + 1) => modifyGet (fun x => (x[n + 1]? ⊖ x.head?, x ⨁ dx))
    | upd 0 (d :: _) => modifyGet (fun x => (ΔOption.change_some d, x ⨁ dx))
    | _ => lazyModifyThe (List α) (· ⨁ dx); pure ΔOption.noc

variable [ChangeMonad m] [LawfulChangeMonad m] [LawfulLazyMonadStateOf (List α) m]
open LawfulChangeMonad LawfulMonadStateOf

attribute [grind! .] Difference.diff_correct Difference.diff_valid
attribute [simp] Difference.diff Difference.diff_correct
attribute [grind cases] List

theorem op_valid : (op (α:=α) (Δα:=Δα) m).valid := by
      dop_prep op
  <;> rcases a with _ | a
  <;> rcases a_1 with _ | ⟨hd, tl⟩
  <;> dop_simp_monad_state
  <;> dop_valid
  <;> simp_all
      · grind
      · grind
      · grind
      · grind
      · grind
      · rcases hx: x with _ | ⟨hd, tl⟩ <;> simp_all

attribute [grind =] Difference.diff_correct
theorem op_correct : (op (α:=α) (Δα:=Δα) m).correct := by
  dop_simp_correct op
  any_goals (rcases x with _ | ⟨hd, tl⟩ <;> simp_all <;> fail)
  · simp_all; grind
  · simp_all; grind
  · simp_all;
    rcases hv
    · simp_all; rcases a; simp; grind; grind
    · rcases a
      · simp_all; rcases a_1; grind; grind
      · grind
  · simp_all
    rcases hv
    · simp_all; rcases a; simp; grind; grind
    · rcases a
      · simp_all; rcases a_1; grind; grind
      · grind


public theorem spec : (op (α:=α) (Δα:=Δα) m).spec where
  valid := op_valid m
  correct := op_correct m


end Head

end ΔList
