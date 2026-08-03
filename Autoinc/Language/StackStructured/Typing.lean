module
public import Autoinc.Language.StackStructured.Syntax
public import Std.Data.HashMap
@[expose] public section

open Instruction
open ValueType

abbrev StackType := List ValueType

abbrev Ctx := Std.HashMap String ValueType
abbrev LabelTypes := List StackType

@[grind .] theorem list_single_getElem? {a b : α} {ix : Nat}
  (h : [a][ix]? = some b) :
  a = b := by
  cases ix <;> simp_all

@[grind] inductive Program.Typed : Ctx → LabelTypes → Point → StackType → StackType → Prop where
| nil stk :
  p.inst? = none →
  Program.Typed ctx (stk::lt) p stk stk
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
| block stk stkOut :
  p.inst? = some (block body _ stkOut) →
  Program.Typed ctx (stkOut :: lt) (p.enter body) stk stkOut →
  Program.Typed ctx lt p.step stkOut stk' →
  Program.Typed ctx lt p stk stk'
| loop stkIn stk' :
  p.inst? = some (loop _ stkIn _) →
  ¬ p.looping →
  Program.Typed ctx (stkIn :: lt) p.loop stkIn stkIn →
  Program.Typed ctx lt p.step stkIn stk' →
  Program.Typed ctx lt p stkIn stk'
| iterate stkIn :
  p.prog = [loop body stkIn _] →
  p.looping →
  Program.Typed ctx (stkIn :: lt) (p.enter body) stkIn stkIn →
  Program.Typed ctx (stkIn :: lt) p stkIn stkIn
| jump levels stk stk' :
  p.inst? = some (jump levels) →
  lt[levels]? = some stk →
  Program.Typed ctx lt p.step stk stk' →
  Program.Typed ctx lt p stk stk'
| jump_if levels stk :
  p.inst? = some (jump_if levels) →
  lt[levels]? = some stk →
  Program.Typed ctx lt p.step stk stk' →
  Program.Typed ctx lt p (tbool::stk) stk'

namespace Point
inductive In : Point → LabelTypes → Prog → Prop where
| init : ∀ p, In (init p) [] p
| step : ∀ p lt pr,
  ¬ p.looping →
  In p lt pr →
  In p.step lt pr
| block : ∀ p lt pr body stkOut,
  In p lt pr →
  p.inst? = some (Instruction.block body _ stkOut) →
  In (p.enter body) (stkOut :: lt) pr
| loop : ∀ p lt pr body stkIn,
  In p lt pr →
  p.inst? = some (Instruction.loop body stkIn _) →
  ¬ p.looping →
  In p.loop (stkIn :: lt) pr
| iterate : ∀ p lt pr body stkIn,
  In p lt pr →
  p.inst? = some (Instruction.loop body stkIn _) →
  p.looping →
  In (p.enter body) lt pr

end Point


@[grind .] theorem Program.Typed_jump_if_inv
    (h_ty : Program.Typed ctx lt p stk0 stk1)
    (h_inst : p.inst? = some (jump_if target)) :
    ∃ stk1, stk0 = tbool :: stk1 ∧ lt[target]? = some stk1 := by
  cases h_ty <;> grind

@[simp] def Program.WellTyped (ctx : Ctx) (p : Prog) : Prop :=
  ∃ stk stk', Program.Typed ctx [] (Point.init p) stk stk'

@[simp] def Point.WellTyped (ctx : Ctx) (lt : LabelTypes) (p : Point) : Prop :=
  ∃ stk stk', Program.Typed ctx lt p stk stk'

@[grind .] theorem Program.Typed_step
    (h_ty : Program.Typed ctx lt p stk1 stk2)  :
    ∃ stk1', Program.Typed ctx lt p.step stk1' stk2 := by
  cases h_ty with
  | nil => exists stk1; grind
  | push i stk0 h_inst h_ty0 => exists (tint::stk1)
  | drop t stk0 h_inst h_ty0 => exists stk0
  | swap t1 t2 stk0 h_inst h_ty0 => exists (t2::t1::stk0)
  | getlocal name t stk0 h_inst h_ctx h_ty0 => exists (t :: stk1)
  | setlocal name t stk0 h_inst h_ctx h_ty0 => exists stk0
  | add stk0 h_inst h_ty0 => exists (tint::stk0)
  | sub stk0 h_inst h_ty0 => exists (tint::stk0)
  | mul stk0 h_inst h_ty0 => exists (tint::stk0)
  | gt stk0 h_inst h_ty0 => exists (tbool::stk0)
  | block stk stkOut h_inst h_body h_step => exists stkOut
  | loop stkIn h_inst h_body h_step => exists stk1
  | iterate stkIn h_inst h_iter h_step => exists stk1; grind
  | jump target stk stk' h_inst h_lt h_ty0 => exists stk1
  | jump_if target stk0 stk1 h_lt h_ty0 => exists stk0

@[grind .] theorem Program.Typed_unique
    (h_ty1 : Program.Typed ctx lt p stk stk1)
    (h_ty2 : Program.Typed ctx lt p stk stk2) :
  stk1 = stk2 := by
  induction h_ty1 generalizing stk2
  <;> cases h_ty2 <;> grind

@[grind .] theorem Program.Typed_block_enter
    (h_step : p.inst? = some (block b stkIn stkOut))
    (h_ty : Program.Typed ctx lt p stk1 stk2) :
    Program.Typed ctx (stkOut :: lt) (p.enter b) stk1 stkOut := by
  cases h_ty with
  | block stk stkOut h_inst h_body h_step' => simp_all
  | _ => try grind

@[grind .] theorem Program.Typed_block_step
    (h_step : p.inst? = some (block b stkIn stkOut))
    (h_ty : Program.Typed ctx lt p stk1 stk2) :
    Program.Typed ctx lt p.step stkOut stk2 := by
  cases h_ty with
  | block stk stkOut h_inst h_body h_step' => simp_all
  | _ => grind

@[grind .] theorem Program.Typed_loop_start
    (h_step : p.inst? = some (loop b stkIn stkOut))
    (h_iter : ¬ p.looping)
    (h_ty : Program.Typed ctx lt p stk1 stk2) :
    Program.Typed ctx (stkIn :: lt) (p.loop) stk1 stkIn := by
  cases h_ty with
  | loop stk stkIn h_inst h_body h_step' => simp_all
  | _ => grind

@[grind .] theorem Program.Typed_loop_step
    (h_step : p.inst? = some (loop b stkIn stkOut))
    (h_iter : ¬ p.looping)
    (h_ty : Program.Typed ctx lt p stk1 stk2) :
    Program.Typed ctx lt p.step stkIn stk2 := by
  cases h_ty <;> grind

@[grind .] theorem Program.Typed_iter
    (h_step : p.inst? = some (loop b stkIn stkOut))
    (h_iter : p.looping)
    (h_ty : Program.Typed ctx lt p stk1 stk2) :
    Program.Typed ctx lt (p.enter b) stkIn stkIn
      ∧ stk1 = stkIn ∧ stk2 = stkIn
      ∧ lt[0]? = some stkIn := by
  cases h_ty <;> grind

@[grind .] theorem Program.Typed_jump_if_false
    (h_step : p.inst? = some (jump_if levels))
    (h_ty : Program.Typed ctx lt p (tbool::stk1) stk2) :
    Program.Typed ctx lt p.step stk1 stk2 := by
  cases h_ty with
  | jump_if => assumption
  | _ => grind
