module
@[expose] public section
abbrev PC := Nat

inductive Instruction where
| push (i : Int)
| drop
| swap
| getlocal (name : String)
| setlocal (name : String)
| add
| sub
| mul
| gt
| label
| jump (target : PC)
| jump_if (target : PC)

@[grind] inductive Instruction.isStep : Instruction → Prop where
| push (i : Int) : Instruction.isStep (Instruction.push i)
| drop : Instruction.isStep Instruction.drop
| swap : Instruction.isStep Instruction.swap
| getlocal (name : String) : Instruction.isStep (Instruction.getlocal name)
| setlocal (name : String) : Instruction.isStep (Instruction.setlocal name)
| add : Instruction.isStep Instruction.add
| sub : Instruction.isStep Instruction.sub
| mul : Instruction.isStep Instruction.mul
| gt : Instruction.isStep Instruction.gt
| label : Instruction.isStep Instruction.label

instance Instruction.isStep.decidable (instr : Instruction) : Decidable (Instruction.isStep instr) :=
  match instr with
  | Instruction.push _ => isTrue (Instruction.isStep.push _)
  | Instruction.drop => isTrue Instruction.isStep.drop
  | Instruction.swap => isTrue Instruction.isStep.swap
  | Instruction.getlocal _ => isTrue (Instruction.isStep.getlocal _)
  | Instruction.setlocal _ => isTrue (Instruction.isStep.setlocal _)
  | Instruction.add => isTrue Instruction.isStep.add
  | Instruction.sub => isTrue Instruction.isStep.sub
  | Instruction.mul => isTrue Instruction.isStep.mul
  | Instruction.gt => isTrue Instruction.isStep.gt
  | Instruction.label => isTrue Instruction.isStep.label
  | Instruction.jump _ => isFalse (by intro h; cases h)
  | Instruction.jump_if _ => isFalse (by intro h; cases h)


abbrev Prog := List Instruction

structure Point where
  prog : Prog
  pc : PC

@[simp, grind] def Point.inst? (p : Point) : Option Instruction := p.prog[p.pc]?
@[simp, grind] def Point.isStep (p : Point) : Prop :=
  match p.inst? with
  | some instr => instr.isStep
  | none => false
@[simp, grind] def Point.step (p : Point) : Point := { p with pc := p.pc + 1 }
@[simp, grind] def Point.jump (p : Point) (target : PC) : Point := { p with pc := target }

instance Point.isStep.decidable (p : Point) : Decidable (p.isStep) :=
  match h : p.inst? with
  | some instr => if hi : decide (instr.isStep) then isTrue (by grind) else isFalse (by grind)
  | none => isFalse (by grind)
