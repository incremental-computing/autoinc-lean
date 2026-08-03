module
public import Autoinc.Language.StackUnstructured.Syntax
public import Std.Data.HashMap

@[expose] public section

open Instruction

inductive ValueType where
| tint
| tbool
open ValueType


abbrev StackType := List ValueType

abbrev Ctx := Std.HashMap String ValueType
abbrev LabelTypes := Nat → StackType × StackType

@[grind] inductive Program.Typed : Ctx → LabelTypes → Point → StackType → StackType → Prop where
| nil stk :
  p.inst? = none →
  Program.Typed ctx lt p stk stk
| push i stk :
  p.inst? = some (push i) →
  Program.Typed ctx lt p.step (tint::stk) stk' →
  Program.Typed ctx lt p stk stk'
| drop t stk :
  p.inst? = some drop →
  Program.Typed ctx lt p.step stk stk' →
  Program.Typed ctx lt p (t::stk) stk'
| swap t1 t2 stk :
  p.inst? = some swap →
  Program.Typed ctx lt p.step (t2::t1::stk) stk' →
  Program.Typed ctx lt p (t1::t2::stk) stk'
| getlocal name t stk :
  p.inst? = some (getlocal name) →
  ctx[name]? = some t →
  Program.Typed ctx lt p.step (t::stk) stk' →
  Program.Typed ctx lt p stk stk'
| setlocal name t stk :
  p.inst? = some (setlocal name) →
  ctx[name]? = some t →
  Program.Typed ctx lt p.step stk stk' →
  Program.Typed ctx lt p (t::stk) stk'
| add stk :
  p.inst? = some add →
  Program.Typed ctx lt p.step (tint::stk) stk' →
  Program.Typed ctx lt p (tint::tint::stk) stk'
| sub stk :
  p.inst? = some sub →
  Program.Typed ctx lt p.step (tint::stk) stk' →
  Program.Typed ctx lt p (tint::tint::stk) stk'
| mul stk :
  p.inst? = some mul →
  Program.Typed ctx lt p.step (tint::stk) stk' →
  Program.Typed ctx lt p (tint::tint::stk) stk'
| gt stk :
  p.inst? = some gt →
  Program.Typed ctx lt p.step (tbool::stk) stk' →
  Program.Typed ctx lt p (tint::tint::stk) stk'
| label stk :
  p.inst? = some label →
  lt p.pc = (stk, stk') →
  Program.Typed ctx lt p.step stk stk' →
  Program.Typed ctx lt p stk stk'
| jump target stk stk0 stk1 :
  p.inst? = some (jump target) →
  p.prog[target]? = some label →
  lt target = (stk, stk') →
  Program.Typed ctx lt p.step stk0 stk1 →
  Program.Typed ctx lt p stk stk'
| jump_if target stk :
  p.inst? = some (jump_if target) →
  p.prog[target]? = some label →
  lt target = (stk, stk') →
  Program.Typed ctx lt p.step stk stk' →
  Program.Typed ctx lt p (tbool::stk) stk'

theorem Program.Typed_jump_if_inv
    (h_ty : Program.Typed ctx lt p stk0 stk1)
    (h_inst : p.inst? = some (jump_if target)) :
    ∃ stk1, stk0 = tbool :: stk1 := by
  cases h_ty <;> grind

@[simp] def Program.WellTyped (ctx : Ctx) (lt : LabelTypes) (p : Prog) : Prop :=
  ∃ stk stk', Program.Typed ctx lt (Point.mk p 0) stk stk'

@[simp] def Point.WellTyped (ctx : Ctx) (lt : LabelTypes) (p : Point) : Prop :=
  ∃ stk stk', Program.Typed ctx lt p stk stk'

@[grind .] theorem Program.Typed_step
    (h_ty : Program.Typed ctx lt p stk1 stk2)
    (h_step : p.isStep) :
    ∃ stk1', Program.Typed ctx lt p.step stk1' stk2 := by
  cases h_ty with
  | nil => grind
  | push i stk0 h_inst h_ty0 => exists (tint::stk1)
  | drop t stk0 h_inst h_ty0 => exists stk0
  | swap t1 t2 stk0 h_inst h_ty0 => exists (t2::t1::stk0)
  | getlocal name t stk0 h_inst h_ctx h_ty0 => exists (t :: stk1)
  | setlocal name t stk0 h_inst h_ctx h_ty0 => exists stk0
  | add stk0 h_inst h_ty0 => exists (tint::stk0)
  | sub stk0 h_inst h_ty0 => exists (tint::stk0)
  | mul stk0 h_inst h_ty0 => exists (tint::stk0)
  | gt stk0 h_inst h_ty0 => exists (tbool::stk0)
  | label stk0 h_lt h_ty0 => exists stk1
  | _ => simp_all; cases h_step

@[grind .] theorem Program.Typed_unique
    (h_ty1 : Program.Typed ctx lt p stk stk1)
    (h_ty2 : Program.Typed ctx lt p stk stk2) :
  stk1 = stk2 := by
  induction h_ty1 generalizing stk2
  <;> cases h_ty2 <;> grind

@[grind .] theorem Point.WellTyped_step
    (h_ty : Point.WellTyped ctx lt p) :
    Point.WellTyped ctx lt p.step := by
  rcases h_ty with ⟨ t1, t2, h_ty ⟩
  simp [Point.WellTyped]
  cases h_ty <;> try grind
  exists [], []; grind

theorem Program.WellTyped_Point (pc : PC)
    (h_ty : Program.WellTyped ctx lt pr) :
    Point.WellTyped ctx lt ⟨ pr, pc ⟩ := by
  induction pc with
  | zero => simp_all
  | succ m' ih =>
    rcases ih with ⟨ stk, stk', h_ty1 ⟩
    cases h_ty1 with
    | nil a h_inst => exists [], []; apply Program.Typed.nil; grind
    | push i stk0 h_inst h_ty0 => exists (tint::stk), stk'
    | drop t stk0 h_inst h_ty0 => exists stk0, stk'
    | swap t1 t2 stk0 h_inst h_ty0 => exists (t2::t1::stk0), stk'
    | getlocal name t stk0 h_inst h_ctx h_ty0 => exists (t::stk), stk'
    | setlocal name t stk0 h_inst h_ctx h_ty0 => exists stk0, stk'
    | add stk0 h_inst h_ty0 => exists (tint::stk0), stk'
    | sub stk0 h_inst h_ty0 => exists (tint::stk0), stk'
    | mul stk0 h_inst h_ty0 => exists (tint::stk0), stk'
    | gt stk0 h_inst h_ty0 => exists (tbool::stk0), stk'
    | label stk0 h_lt h_ty0 => exists stk, stk'
    | jump target _ stk0 stk1 h_label h_lt h_ty0 => exists stk0, stk1
    | jump_if target stk0 stk1 h_label h_lt h_ty0 => exists stk0, stk'

theorem Program.WellTypedLabels {lt : LabelTypes} {p : Prog}
  (h_ty : Program.WellTyped ctx lt p)
  (h_inst : p[pc]? = some label)
  (h_lt : lt pc = (stk, stk')) :
    Program.Typed ctx lt (Point.mk p pc) stk stk' := by
  have h := Program.WellTyped_Point pc h_ty
  rcases h with ⟨ t1, t2, h_ty1 ⟩
  cases h_ty1 with
    | label stk0 h_inst h_lt' h_ty1 =>
      simp at h_lt'; rw [h_lt] at h_lt'; cases h_lt'
      apply Program.Typed.label <;> assumption
    | _ => grind

@[grind .] theorem Program.Typed_jump
    (h_prog : Program.WellTyped ctx lt p.prog)
    (h_ty : Program.Typed ctx lt p stk1 stk2)
    (h_step : p.inst? = some (jump target)) :
    Program.Typed ctx lt (p.jump target) stk1 stk2 := by
  cases h_ty with
  | jump =>
    simp_all
    apply Program.WellTypedLabels <;> try assumption
  | _ => grind

@[grind .] theorem Program.Typed_jump_if_true
    (h_prog : Program.WellTyped ctx lt p.prog)
    (h_ty : Program.Typed ctx lt p (tbool::stk1) stk2)
    (h_step : p.inst? = some (jump_if target)) :
    Program.Typed ctx lt (p.jump target) stk1 stk2 := by
  cases h_ty with
  | jump_if =>
    simp_all
    apply Program.WellTypedLabels <;> assumption
  | _ => grind

@[grind .] theorem Program.Typed_jump_if_false
    (h_ty : Program.Typed ctx lt p (tbool::stk1) stk2)
    (h_step : p.inst? = some (jump_if target)) :
    Program.Typed ctx lt p.step stk1 stk2 := by
  cases h_ty with
  | jump_if => assumption
  | _ => grind
