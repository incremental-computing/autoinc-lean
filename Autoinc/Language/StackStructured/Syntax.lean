module
@[expose] public section

abbrev PC := Nat

inductive ValueType where
| tint
| tbool
open ValueType

@[grind] inductive Instruction where
| push (i : Int)
| drop
| swap
| getlocal (name : String)
| setlocal (name : String)
| add
| sub
| mul
| gt
| block (body : List Instruction) (stkIn stkOut : List ValueType)
| loop (body : List Instruction) (stkIn stkOut : List ValueType)
| jump (levels : Nat)
| jump_if (levels : Nat)



@[simp] def Instruction.isStep : Instruction → Prop
| push _ => True
| drop => True
| swap => True
| getlocal _ => True
| setlocal _ => True
| add => True
| sub => True
| mul => True
| gt => True
| block _ _ _ => False
| loop _ _ _ => False
| jump _ => False
| jump_if _ => False


abbrev Prog := List Instruction

structure Point where
  prog : Prog
  pc : PC
  cont : Option Point
  looping : Bool

namespace Point
@[simp, grind] def init (prog : Prog) : Point :=
  { prog := prog, pc := 0, cont := none, looping := false }

@[simp, grind] def inst? (p : Point) : Option Instruction := p.prog[p.pc]?

@[simp, grind] def isStep (p : Point) : Prop :=
  match p.inst? with
  | some instr => instr.isStep
  | none => false

@[grind] def step (p : Point) : Point :=
  { p with pc := p.pc + 1 }

@[simp, grind] def enter (body : List Instruction) (p : Point) : Point :=
  { prog := body, pc := 0, cont := some p, looping := false }

@[simp, grind] def loop (p : Point) : Point :=
  { prog := p.inst?.toList, pc := 0, cont := some p, looping := true }

end Point
