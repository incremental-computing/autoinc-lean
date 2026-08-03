-- import Autoinc.Change
-- import Autoinc.Data.Nat.Change
-- import Batteries.Data.List
-- import Autoinc.Operator
-- import Autoinc.Monad
-- import Lean
-- open Lean Meta Elab Tactic




-- private def Lean.Expr.isTakeN (e : Expr) : Bool :=
--   e.isAppOfArity ``List.take 3 && !e.hasLooseBVars

-- private def Lean.Expr.isDropN (e : Expr) : Bool :=
--   e.isAppOfArity ``List.drop 3 && !e.hasLooseBVars

-- private def Lean.Expr.isMin (e : Expr) : Bool :=
--   e.isAppOfArity ``Min.min 4 && !e.hasLooseBVars



-- def Lean.Expr.collectAcc (e : Expr) (p : Expr → Bool) (acc : Std.HashSet Expr := Std.HashSet.emptyWithCapacity) : Std.HashSet Expr :=
--   let acc' := if p e then acc.insert e else acc
--   match e with
--   | .app f a => collectAcc f p (collectAcc a p acc')
--   | .lam _ _ b _ => collectAcc b p acc'
--   | .forallE _ _ b _ => collectAcc b p acc'
--   | .letE _ _ v b _ => collectAcc v p (collectAcc b p acc')
--   | .mdata _ b => collectAcc b p acc'
--   | .proj _ _ b => collectAcc b p acc'
--   | _ => acc'


-- def Lean.Expr.collect (e : Expr) (p : Expr → Bool) := collectAcc e p ∅


-- def proveZero (e : Expr) : TacticM (Option Expr) := do
--   let s ← saveState
--   let originalGoals ← getUnsolvedGoals
--   let mainGoal ← getMainGoal
--   try
--     mainGoal.withContext do
--       let args := e.getAppArgs
--       let n := args[1]!
--       let zeroExpr := mkNatLit 0
--       let eqType ← mkEq n zeroExpr
--       let mvar ← mkFreshExprMVar eqType
--       let mvarId := mvar.mvarId!
--       setGoals [mvarId]
--       evalTactic (← `(tactic| grind))
--       let remainingGoals ← getUnsolvedGoals
--       if remainingGoals.isEmpty then
--         -- logInfo m!"For {e}, grind proves {eqType}"
--         let pf ← instantiateMVars mvar
--         setGoals originalGoals
--         return some pf
--       else
--         -- logInfo m!"For {e}, grind cannot prove {eqType}"
--         restoreState s
--         return none
--   catch _ =>
--     restoreState s
--     return none


-- def proveGE (thm : Name) (e : Expr) : TacticM (Option Expr) := do
--   let s ← saveState
--   let originalGoals ← getUnsolvedGoals
--   let mainGoal ← getMainGoal
--   try
--     mainGoal.withContext do
--       -- Extract `n` and `l` from the `List.drop` expression
--       let args := e.getAppArgs
--       let n := args[1]!
--       let l := args[2]!

--       -- 1. Build the expression `l.length`
--       -- mkAppM automatically figures out the implicit type `α`
--       let lenExpr ← mkAppM ``List.length #[l]

--       -- 2. Build the expression `l.length ≤ n`
--       let leExpr ← mkAppM ``LE.le #[lenExpr, n]

--       -- 3. Create the goal and run grind
--       let mvar ← mkFreshExprMVar leExpr
--       let mvarId := mvar.mvarId!

--       setGoals [mvarId]
--       evalTactic (← `(tactic| grind))

--       let remainingGoals ← getUnsolvedGoals
--       if remainingGoals.isEmpty then
--         -- logInfo m!"For {e}, grind proves {leExpr} and applies {thm}"
--         -- We successfully proved `l.length ≤ n`!
--         let pfLe ← instantiateMVars mvar

--         -- 4. Pass that proof to `thm` to get `List.drop n l = []` or `List.take n l = l`
--         let pfEq ← mkAppM thm #[pfLe]

--         setGoals originalGoals
--         return some pfEq
--       else
--         -- logInfo m!"For {e}, grind cannot prove {leExpr}"
--         restoreState s
--         return none
--   catch _ =>
--     restoreState s
--     return none


-- def tryProveDir (leType : Expr) (lemmaName : Name) : TacticM (Option Expr) := do
--   let s ← saveState
--   try
--     let mvar ← mkFreshExprMVar leType
--     setGoals [mvar.mvarId!]
--     evalTactic (← `(tactic| grind))

--     if (← getUnsolvedGoals).isEmpty then
--       let pfLe ← instantiateMVars mvar
--       -- Build and return the final equality proof
--       return some (← mkAppM lemmaName #[pfLe])
--     else
--       restoreState s
--       return none
--   catch _ =>
--     restoreState s
--     return none

-- def proveMin (e : Expr) : TacticM (Option Expr) := do
--   let originalGoals ← getUnsolvedGoals
--   let mainGoal ← getMainGoal

--   -- Nat.min only has 2 arguments, so we use index 0 and 1.
--   let args := e.getAppArgs
--   let n := args[2]!
--   let m := args[3]!

--   mainGoal.withContext do
--     let leLeft ← mkAppM ``LE.le #[n, m]
--     let leRight ← mkAppM ``LE.le #[m, n]

--     -- Declaratively list the attempts: (Target proposition, Lemma to apply)
--     let attempts := #[
--       (leLeft, ``Nat.min_eq_left),
--       (leRight, ``Nat.min_eq_right)
--     ]

--     -- Loop through each attempt
--     for (goalType, lemmaName) in attempts do
--       match ← tryProveDir goalType lemmaName with
--       | some pfEq =>
--         setGoals originalGoals
--         return some pfEq
--       | none =>
--         continue

--     return none

-- def testAndSubst (s : Std.HashSet Expr) (f : Expr → TacticM (Option Expr)) : TacticM PUnit := do
--   for expr in s do
--     match ← f expr with
--     | some pfEq =>
--       let mvarId ← getMainGoal
--       let currentTarget ← getMainTarget
--       try
--         -- Rewrite the target using the equality we just built
--         let rwResult ← mvarId.rewrite currentTarget pfEq
--         let newMVarId ← mvarId.replaceTargetEq rwResult.eNew rwResult.eqProof
--         replaceMainGoal [newMVarId]
--         -- logInfo m!"Success: replaced {expr} with {rwResult.eNew}"
--       catch _ =>
--         pure ()
--     | none => pure ()
--       -- logInfo m!"Skipped: grind could not prove length condition for {expr}"



-- elab "simp_take_drop₁" : tactic => do
--   let target ← getMainTarget
--   let nsToTest := target.collect
--     (fun e => Expr.isTakeN e || Expr.isDropN e)
--   testAndSubst nsToTest proveZero

-- elab "simp_take_drop₂" : tactic => do
--   let target ← getMainTarget
--   testAndSubst (target.collect Expr.isDropN) (proveGE ``List.drop_of_length_le)
--   testAndSubst (target.collect Expr.isTakeN) (proveGE ``List.take_of_length_le)

-- elab "simp_min" : tactic => do
--   let target ← getMainTarget
--   testAndSubst (target.collect Expr.isMin) proveMin



-- elab "my_simp" : tactic => do
--   evalTactic (← `(tactic| simp_min))
--   evalTactic (← `(tactic| simp_take_drop₁))
--   evalTactic (← `(tactic| simp_take_drop₂))
--   evalTactic (← `(tactic| simp_all))


-- macro "split_both " h:Lean.Parser.Tactic.elimTarget : tactic => `(tactic| (
--   rcases $h with ⟨left, right⟩
--   rcases left <;> rcases right
-- ))


-- /-- Scans the expression tree for `Nat.min i (List.length x)`. -/
-- def findMinLength? (e : Expr) : Option (Expr × Expr) :=
--   let found? := e.find? fun sub =>
--     -- Case A: Generic typeclass `Min.min` (Arity 4)
--     if sub.isAppOfArity ``Min.min 4 && !sub.hasLooseBVars then
--       let right := sub.getAppArgs[3]!
--       right.isAppOfArity ``List.length 2

--     -- Case B: Specific `Nat.min` (Arity 2)
--     else if sub.isAppOfArity ``Nat.min 2 && !sub.hasLooseBVars then
--       let right := sub.getAppArgs[1]!
--       right.isAppOfArity ``List.length 2

--     else false

--   match found? with
--   | some found =>
--     let minArgs := found.getAppArgs

--     -- Extract using the correct indices depending on which function we found
--     if found.isAppOfArity ``Min.min 4 then
--       let i := minArgs[2]!
--       let rightArgs := minArgs[3]!.getAppArgs
--       let x := rightArgs[1]!
--       some (i, x)
--     else
--       let i := minArgs[0]!
--       let rightArgs := minArgs[1]!.getAppArgs
--       let x := rightArgs[1]!
--       some (i, x)

--   | none => none
-- /-- Splitting tactic that conditionally applies by_cases on the resulting goals. -/
-- elab "split_and_cases " h:Lean.Parser.Tactic.elimTarget : tactic => do
--   -- 1. Run the splitting tactics
--   evalTactic (← `(tactic| rcases $h with ⟨left, right⟩))
--   evalTactic (← `(tactic| rcases left <;> rcases right))

--   -- 2. Collect all newly generated subgoals
--   let currentGoals ← getUnsolvedGoals
--   let mut finalGoals := []

--   -- 3. Check each subgoal's target individually
--   for g in currentGoals do

--     -- Extract the generated goals from inside the context closure
--     let nextGoals ← g.withContext do
--       setGoals [g]
--       let target ← getMainTarget

--       match findMinLength? target with
--       | some (i, x) =>
--         let iStx ← PrettyPrinter.delab i
--         let xStx ← PrettyPrinter.delab x

--         evalTactic (← `(tactic| by_cases h_le : $iStx ≤ List.length $xStx))
--         -- logInfo m!"Found min expression. Applied by_cases for {i} ≤ {x}.length"

--         -- Return the newly generated subgoals
--         getUnsolvedGoals

--       | none =>
--         -- Return the unmodified goal
--         pure [g]

--     -- Mutate the array safely in the outer loop scope
--     finalGoals := finalGoals ++ nextGoals

--   -- 4. Update the global tactic state
--   setGoals finalGoals


-- open ChangeMonad
-- open ΔNat


-- /-- change representation for List -/
-- inductive ΔList α : Type where
--   | ins : Nat → List α → ΔList α
--   | del : Nat → Nat → ΔList α
--   deriving Repr, BEq

-- open ΔList



-- instance [ToString α] : ToString (ΔList α) where
--   toString
--     | ΔList.ins i ts => s!"ins {i} [{String.intercalate ", " (ts.map ToString.toString)}]"
--     | ΔList.del i n => s!"del {i} {n}"

-- namespace ΔList
-- variable {α Δα : Type} [Change α Δα]

-- instance : Inhabited (ΔList α) where
--   default := .ins 0 []

-- /-- change class for List -/
-- instance ListChange : Change (List α) (ΔList α) where
--   patch xs d := match d with
--   | .ins i ys =>
--     let (xs₁, xs₂) := List.splitAt i xs
--     xs₁ ++ ys ++ xs₂
--   | .del i n =>
--     let (xs₁, xs₂) := List.splitAt i xs
--     xs₁ ++ xs₂.drop n
--   valid xs ds := match ds with
--   | .ins i ys => ys.isEmpty ∨ i ≤ xs.length
--   | .del i n => n = 0 ∨ i + n ≤ xs.length

-- @[simp] theorem ListChange.valid_ins {α Δα : Type} [Change α Δα]
--   (xs ys : List α) (i : Nat) :
--   xs ⊢ (ΔList.ins i ys : ΔList α) ↔ ys.isEmpty ∨ i ≤ xs.length := by simp [Change.valid]
-- @[simp] theorem ListChange.valid_del {α Δα : Type} [Change α Δα]
--   (xs : List α) (i n : Nat) :
--   xs ⊢ (ΔList.del i n : ΔList α) ↔ n = 0 ∨ i + n ≤ xs.length := by simp [Change.valid]

-- @[simp] theorem ListChange.patch_ins {α Δα : Type} [Change α Δα]
--   (xs ys : List α) (i : Nat) :
--   xs ⨁ (ΔList.ins i ys : ΔList α) =
--     let (xs₁, xs₂) := List.splitAt i xs
--     xs₁ ++ ys ++ xs₂ := by simp [Change.patch]
-- @[simp] theorem ListChange.patch_del {α Δα : Type} [Change α Δα]
--   (xs : List α) (i n : Nat) :
--   xs ⨁ (ΔList.del i n : ΔList α) =
--     let (xs₁, xs₂) := List.splitAt i xs
--     xs₁ ++ xs₂.drop n := by simp [Change.patch]


-- @[simp] def asDeltaNat : ΔList α → ΔNat
--   | .ins _ l => .inc l.length
--   | .del _ n => .dec n

-- @[simp] def length : ΔList α → Nat
--   | .ins _ l => l.length
--   | .del _ n => n

-- @[simp] def getPos : ΔList α → Nat
--   | .ins i _ => i
--   | .del i _ => i

-- @[simp] def setPos (k : Nat) : ΔList α → ΔList α
--   | .ins _ l => .ins k l
--   | .del _ n => .del k n

-- @[simp] def changePosWith (f : Nat → Nat) : ΔList α → ΔList α
--   | .ins i l => .ins (f i) l
--   | .del i n => .del (f i) n


-- def shiftChange : (ΔList α) -> ΔNat -> ΔList α
--   | ins i t, offset => ins (i ⨁ offset) t
--   | del i n, offset => del (i ⨁ offset) n

-- /--
-- Invariant for the compression results: [Δ₁, Δ₂, ...]
-- - If the current change is insertion, the next change's position must be greater than or equal to the current change's position plus the length of the inserted string.
-- - If the current change is deletion, the next change's position must be greater than or equal to the current change's position.
-- -/

-- structure SwapRes where
--   compressed : List (ΔList α)
--   residue : Option (ΔList α)
--   offset : ΔNat


-- @[simp] def swap (d1 d2 : ΔList α) : SwapRes (α:=α) :=
--   match d1, d2 with
--   | ins i t1, ins j t2 =>
--     if j = i + t1.length then ⟨[ins i (t1 ++ t2)], none, inc t2.length⟩ -- keep invariant
--     else if j > i + t1.length then ⟨[ins i t1], some (ins j t2), inc 0⟩ -- keep invariant
--     else if j = i then ⟨[ins i (t2 ++ t1)], none, inc t2.length⟩ -- keep invariant
--     else if j < i then ⟨[ins j t2, ins (i + t2.length) t1], none, inc t2.length⟩ -- keep invariant
--     else -- if j > i && j < i + t1.length then
--       ⟨[ins i ((t1.take (j - i)) ++ t2 ++ (t1.drop (j - i)))], none, inc t2.length⟩ -- keep invariant
--   | ins i t, del j n =>
--     -- deletion happens after the inserted string
--     if j >= i + t.length then ⟨[ins i t], some (del j n), inc 0⟩ -- keep invariant
--     -- deletion happens before the inserted string
--     else if j + n <= i then ⟨[del j n, ins (i - n) t], none, dec n⟩ -- keep invariant
--     -- deletion happens at the same index of insertion
--     else if j = i && j + n < i + t.length then
--       ⟨[ins i (t.drop n)], none, dec n⟩ -- keep invariant
--     else if j = i && n = t.length then
--       ⟨[], none, dec n⟩ -- keep invariant
--     else if j = i && n > t.length then
--       -- ⟨[del i (n - t.length)], none, dec n)
--       ⟨[], some (del j (n - t.length)), dec t.length⟩ -- keep invariant
--     -- deletion happens before the insertion
--     else if j < i && j + n < i + t.length then
--       ⟨[del j (i - j), ins j (t.drop (j + n - i))], none, dec n⟩ -- keep invariant
--     else if j < i && j + n = i + t.length then
--       ⟨[del j (i - j)], none, dec n⟩ -- keep invariant
--     else if j < i && j + n > i + t.length then
--       -- dbg_trace "j < i && j + n > i + t.length"
--       let k := n - t.length
--       ⟨[del j k], none, dec k⟩ -- keep invariant
--     -- deletion happens inside the inserted string
--     else if j > i && j + n <= i + t.length then
--       ⟨[ins i (t.take (j - i) ++ t.drop (j - i + n))], none, dec n⟩ -- keep invariant
--     else -- if j > i && j + n > i + t.length then
--       let k := t.length + i - j
--       -- ⟨[ins i (t.take (j - i)), del j k], some (del j (n - k)), dec k⟩ -- keep invariant
--       ⟨[ins i (t.take (j - i))], some (del j (n - (i + t.length - j))), dec k⟩ -- keep invariant
--   | del i n, ins j t =>
--     if j >= i then ⟨[del i n], some (ins j t), inc 0⟩ -- keep invariant
--     else ⟨[ins j t, del (i + t.length) n], none, inc t.length⟩ -- keep invariant
--   | del i n₁, del j n₂ =>
--     if j >= i then
--       ⟨[del i n₁], some (del j n₂), dec 0⟩ -- keep invariant
--     else if j < i && j + n₂ >= i then
--       ⟨[del j (n₁ + i - j)], some (del j (n₂ - (i - j))), dec (i - j)⟩ -- keep invariant
--     else -- j < i && j + n₂ < i
--       ⟨[del j n₂, del (i - n₂) n₁], none, dec n₂⟩ -- keep invariant


-- instance : Change (List α) (SwapRes (α := α)) where
--   patch xs : SwapRes (α := α) → List α
--     | ⟨c, r, _⟩ => xs ⨁ c ⨁ r
--   valid xs : SwapRes (α := α) → Prop
--     | ⟨c, none, _⟩ => xs ⊢ c
--     | ⟨c, some d, _⟩ => xs ⊢ (c ++ [d])

-- attribute [simp] Change.valid Change.patch

-- theorem swap_valid_ins_ins (x t1 t2 : List α) (i j : Nat) :
--   x ⊢ [ins i t1, ins j t2] →
--   x ⊢ (swap (ins i t1) (ins j t2)) := by
--   intro h
--   if j = i + t1.length then
--     simp_all; grind
--   else if j > i + t1.length then
--     simp_all
--   else if j = i then
--     simp_all [-Change.valid]
--     split <;> simp_all
--   else if j < i then
--     simp_all [-Change.valid]
--     split <;> simp_all ; grind
--   else -- if j > i && j < i + t1.length then
--     simp_all [-Change.valid]
--     split
--     · simp_all
--     · split; grind
--       simp_all ; grind
-- set_option maxHeartbeats 1000000
-- theorem swap_valid_ins_del (x t : List α) (i j : Nat) (n : Nat) :
--   x ⊢ [ins i t, del j n] →
--   x ⊢ (swap (ins i t) (del j n)) := by
--   intro h
--   if j >= i + t.length then
--     simp_all
--   else if j + n <= i then
--     simp_all [-Change.valid]
--     split
--     · simp_all
--     · simp_all ; grind
--   else if j = i && j + n < i + t.length then
--     simp_all [-Change.valid]
--     split
--     · simp_all
--     · split
--       · simp_all; grind
--       · split; simp_all; grind; split; grind; split; grind; simp_all
--   else if j = i && n = t.length then
--     simp_all [-Change.valid]
--     split <;> simp_all
--   else if j = i && n > t.length then
--     simp_all [-Change.valid]
--     split
--     · simp_all
--     · split; simp; grind; split; simp_all; grind; simp_all; grind
--   else if j < i && j + n < i + t.length then
--     simp_all [-Change.valid]
--     split; grind;
--     split; grind;
--     split; grind
--     apply And.intro
--     · simp_all; grind
--     · simp_all; grind
--   else if j < i && j + n = i + t.length then
--     simp_all [-Change.valid]
--     split
--     · simp_all
--     · split; grind; split; grind; split; grind;
--       simp_all
--       rcases h with ⟨left, right⟩
--       cases left <;> cases right <;> simp_all; grind
--   else if j < i && j + n > i + t.length then
--     simp_all [-Change.valid]
--     split; grind; split; grind; split; grind; simp; split at *; split at *; simp_all; split at *; simp_all; split at *; simp_all; grind; simp_all;
--     rename_i heq; rcases heq with ⟨l, r⟩; rw [←l]; simp_all; grind
--     split at *; simp_all; split at *; grind; split at *; grind; simp_all
--   else
--     simp_all [-Change.valid, -swap]
--     simp only [swap]
--     split; grind
--     split; grind
--     split; grind
--     split; grind
--     split; grind
--     split; grind
--     split; grind
--     split; grind
--     split
--     · simp_all; grind
--     · simp_all;
--       rcases h with ⟨left, right⟩
--       cases left <;> cases right
--       · grind only [= List.length_nil]
--         -- apply And.intro; grind; by_cases h : i ≤ x.length <;> simp_all only
--       · grind only [NatChange.valid_dec_elim, = List.length_nil, NatChange.valid_dec]
--       · grind only [NatChange.valid_dec_elim, NatChange.valid_dec]
--       · apply And.intro; grind; grind


-- theorem swap_del_ins_valid (x t : List α) (i j n : Nat) :
--   x ⊢ [del i n, ins j t] →
--   x ⊢ (swap (del i n) (ins j t)) := by
--   intro h
--   if j >= i then
--     simp_all
--   else
--     simp_all [-Change.valid]
--     split; grind; simp_all; grind


-- theorem swap_valid_del_del (x : List α) (i j m n : Nat) :
--   x ⊢ [del (α:=α) i n, del j m] →
--   x ⊢ (swap (del (α:=α) i n) (del j m)) := by
--   intro h
--   if j >= i then
--     simp_all
--   else if j < i && j + n <= i then
--     simp_all [-Change.valid]
--     split; grind
--     split; simp_all; grind
--     simp_all; grind
--   else
--     simp_all [-Change.valid]
--     split; grind
--     split; simp_all; grind
--     simp_all; grind




-- theorem swap_valid (d1 d2 : ΔList α) (x : List α) :
--   x ⊢ [d1, d2] →
--   x ⊢ swap d1 d2 := by
--   match d1, d2 with
--   | ins _ _, ins _ _ => apply swap_valid_ins_ins
--   | ins _ _, del _ _ => apply swap_valid_ins_del
--   | del _ _, ins _ _ => apply swap_del_ins_valid
--   | del _ _, del _ _ => apply swap_valid_del_del


-- attribute [simp] List.take_take List.take_append List.drop_append List.drop_take List.take_append_drop Nat.min_comm

-- attribute [grind .] List.take_take List.take_append List.drop_append List.take_zero List.take_append_drop List.drop_of_length_le List.take_of_length_le

-- theorem swap_correct_ins_ins (x t1 t2 : List α) (i j : Nat) :
--   x ⊢ [ins i t1, ins j t2] →
--   x ⨁ [ins i t1, ins j t2] = x ⨁ (swap (ins i t1) (ins j t2)) := by
--   intro h
--   if j = i + t1.length then
--     simp_all; split_and_cases h <;> my_simp
--   else if j > i + t1.length then
--     simp_all
--   else if j = i then
--     simp_all [-Change.valid]
--     split <;> simp_all
--   else if j < i then
--     simp_all [-Change.valid]
--     split <;> simp_all ; split_and_cases h <;> my_simp <;> grind
--   else
--     simp_all; split <;> simp_all
--     split_and_cases h <;> my_simp <;> grind only [usr List.append_assoc, = List.foldl_cons,
--       = Option.elim_none, List.take_append_drop, = List.foldl_nil]


-- theorem swap_correct_del_ins (x t : List α) (i j n : Nat) :
--   x ⊢ [del i n, ins j t] →
--   x ⨁ [del i n, ins j t] = x ⨁ (swap (del i n) (ins j t)) := by
--   intro h
--   if j >= i then
--     simp_all
--   else
--     simp_all [-Change.valid]
--     split <;> simp_all
--     split_and_cases h <;> my_simp <;> grind only [= Nat.min_def, NatChange.valid_dec_elim,
--       NatChange.valid_dec]




-- @[grind =] theorem take_drop_sub (h : j ≤ i) : List.take j x ++ List.take (i - j) (List.drop j x) = List.take i x := by
--   conv => rhs; arg 2; rw [←List.take_append_drop (i:=j) (l:=x)]
--   rw [List.take_append]
--   grind

-- theorem swap_correct_del_del₁ (x : List α) (i j m n : Nat) (h₁ : j ≥ i) :
--   x ⊢ [del (α:=α) i n, del j m] →
--   x ⨁ [del (α:=α) i n, del j m] = x ⨁ (swap (del (α:=α) i n) (del j m)) := by
--   intro h
--   simp_all
--   have : List.take (i - (j + m)) (List.drop (j + m) x) = [] := by rw [Nat.sub_eq_zero_of_le] <;> grind
--   rw [this]
--   rcases h with ⟨left, right⟩ ; rcases left <;> rcases right <;> grind only [List.take_of_length_le,
--     = Nat.min_def, NatChange.valid_dec_elim, = List.length_drop, NatChange.valid_dec]

-- set_option maxHeartbeats 10000000 in
-- theorem swap_correct_del_del₂ (x : List α) (i j m n : Nat) (h₁ : j < i && j + n <= i) :
--   x ⊢ [del (α:=α) i n, del j m] →
--   x ⨁ [del (α:=α) i n, del j m] = x ⨁ (swap (del (α:=α) i n) (del j m)) := by
--   intro h
--   simp_all
--   have : x.take (min i j) = x.take j := by grind
--   simp_all only
--   split <;> try grind only
--   split_and_cases h <;> split
--   · my_simp; grind
--   · my_simp; grind
--   · my_simp; grind
--   · my_simp;
--   · my_simp; by_cases h : j ≤ x.length <;> my_simp ; grind only [= Nat.min_def]
--   · my_simp; by_cases h : j ≤ x.length <;> my_simp ; grind only
--   · my_simp; grind only [= Nat.min_def]
--   · my_simp; by_cases h : j ≤ x.length <;> my_simp
--   · my_simp; grind only
--   · my_simp; grind only [usr List.append_assoc, = take_drop_sub]
--   · my_simp; grind only
--   · my_simp; grind only
--   · my_simp; by_cases h : j ≤ x.length <;> my_simp ; grind only
--   · simp; simp_min; simp_take_drop₁; congr 1
--     simp; grind
--   · simp; simp_min; congr 1; grind; grind
--   · simp_min; simp only [Option.elim]; simp;
--     by_cases h : j ≤ x.length
--     grind; grind




-- theorem swap_correct_del_del₃ (x : List α) (i j m n : Nat) (h₁ : j < i) (h₂ : j + n > i) :
--   x ⊢ [del (α:=α) i n, del j m] →
--   x ⨁ [del (α:=α) i n, del j m] = x ⨁ (swap (del (α:=α) i n) (del j m)) := by
--   intro h
--   simp_all
--   have : x.take (min i j) = x.take j := by grind
--   simp_all only; clear this
--   split <;> try grind only
--   split <;> simp_all
--   · congr 1 <;> grind
--   · congr 1; grind
--     split_and_cases h <;> my_simp <;> grind only [= Nat.min_def, NatChange.valid_dec_elim,
--       NatChange.valid_dec]


-- theorem swap_correct_del_del (x : List α) (i j m n : Nat) :
--   x ⊢ [del (α:=α) i n, del j m] →
--   x ⨁ [del (α:=α) i n, del j m] = x ⨁ (swap (del (α:=α) i n) (del j m)) := by
--   intro h
--   if j >= i then
--     grind only [swap_correct_del_del₁]
--   else if j < i && j + n <= i then
--     grind only [swap_correct_del_del₂]
--   else
--     grind only [swap_correct_del_del₃]

-- theorem swap_correct_ins_del₁ (x t : List α) (i j : Nat) (h₁ : j >= i + t.length) :
--   x ⊢ [ins i t, del j n] →
--   x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
--   intro h
--   simp_all
--   split_and_cases h <;> my_simp <;> grind



-- theorem swap_correct_ins_del₂ (x t : List α) (i j : Nat) (h₁ : j + n <= i) :
--   x ⊢ [ins i t, del j n] →
--   x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
--   intro h
--   simp_all
--   split_and_cases h
--   · split <;> my_simp ; grind
--   · split <;> my_simp
--   · split <;> my_simp
--     grind only [NatChange.valid_dec_elim, List.take_append_drop]
--     by_cases h : j ≤ x.length <;> my_simp ; grind
--   · split <;> my_simp
--     grind only [= Nat.min_def]
--     by_cases h : j ≤ x.length <;> my_simp
--   · split <;> my_simp <;> grind
--   · split <;> my_simp
--   · split <;> my_simp
--     · simp_min; simp_take_drop₁; simp
--     · simp_min; simp_take_drop₁; simp; grind
--   · split <;> my_simp

-- theorem swap_correct_ins_del₃ (x t : List α) (i j : Nat) (h₁ : j = i && j + n < i + t.length) :
--   x ⊢ [ins i t, del j n] →
--   x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
--   intro h
--   simp_all
--   split_and_cases h <;> simp_all <;> try split <;> my_simp <;> try grind
--   · grind
--   · grind
--   · repeat' split <;> my_simp ; repeat split <;> my_simp <;> grind




-- theorem swap_correct_ins_del₄ (x t : List α) (i j n : Nat) (h : j = i && n = t.length) :
--   x ⊢ [ins i t, del j n] →
--   x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
--   intro h
--   simp_all
--   split_and_cases h <;> simp_all <;> try split <;> my_simp <;> try grind
--   · grind
--   · grind
--   · repeat' split
--     have : t = [] := by cases t <;> grind
--     grind


-- theorem swap_correct_ins_del₅ (x t : List α) (i j n : Nat) (h : j = i && n > t.length) :
--   x ⊢ [ins i t, del j n] →
--   x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
--   intro h
--   simp_all
--   split_and_cases h <;> simp_all <;> try split <;> my_simp <;> try grind
--   grind


-- theorem swap_correct_ins_del₆ (x t : List α) (i j n : Nat) (h : j < i && j + n < i + t.length) :
--   x ⊢ [ins i t, del j n] →
--   x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
--   intro h
--   simp_all
--   split_and_cases h <;> simp_all <;> try split <;> my_simp <;> try grind
--   · split <;> my_simp
--     · by_cases h : j ≤ x.length <;> my_simp ; grind
--     · split <;> by_cases h : j ≤ x.length <;> my_simp; grind; grind
--   · split <;> my_simp
--     · by_cases h : j ≤ x.length <;> my_simp
--       congr 1; grind; grind
--     · split <;> by_cases h : j ≤ x.length <;> my_simp; grind; grind


-- theorem swap_correct_ins_del₇ (x t : List α) (i j n : Nat) (h : j < i && j + n = i + t.length) :
--   x ⊢ [ins i t, del j n] →
--   x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
--   intro h
--   simp_all
--   split_and_cases h <;> simp_all <;> try split <;> my_simp <;> try grind
--   · my_simp
--   · my_simp; grind
--   · split <;> my_simp
--     · by_cases h : j ≤ x.length <;> my_simp
--       · have : t = [] := by cases t <;> grind
--         grind
--       · grind
--     · split <;> my_simp ; split <;> by_cases h : j ≤ x.length <;> my_simp; grind




-- set_option maxHeartbeats 1000000000 in
-- theorem swap_correct_ins_del₈ (x t : List α) (i j n : Nat) (h : j < i && j + n > i + t.length) :
--   x ⊢ [ins i t, del j n] →
--   x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
--   intro h
--   split_and_cases h <;> simp only [swap] <;> try split <;> my_simp <;> try grind
--   repeat split
--   · my_simp ; grind
--   · repeat split <;> my_simp
--     grind
--     repeat split <;> my_simp <;> grind

-- set_option maxHeartbeats 1000000000 in
-- theorem swap_correct_ins_del₉ (x t : List α) (i j n : Nat) (h : j > i && j + n <= i + t.length) :
--   x ⊢ [ins i t, del j n] →
--   x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
--   intro h
--   split_and_cases h <;> simp only [swap] <;> repeat split <;> my_simp
--   · grind
--   · split
--     · simp; my_simp; grind
--     · split <;> my_simp
--       · grind
--       · my_simp
--         split
--         · my_simp
--         · split;
--           · my_simp
--           · split; my_simp; split; my_simp; grind
--             split; my_simp; grind; split; my_simp; grind
--             my_simp;
--             congr 1; grind; grind



-- set_option maxHeartbeats 1000000000 in
-- theorem swap_correct_ins_del₁₀ (x t : List α) (i j n : Nat) (h : j > i && j + n > i + t.length) :
--   x ⊢ [ins i t, del j n] →
--   x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
--   intro h
--   split_and_cases h <;> simp only [swap] <;> repeat split <;> my_simp
--   · grind
--   · split
--     · simp; my_simp; grind
--     · split
--       · grind
--       · split
--         · my_simp
--         · split;
--           · my_simp
--           · split; my_simp; split; my_simp; grind
--             split; my_simp;
--             split; my_simp; grind; split; my_simp; grind
--             my_simp;
--             congr 1; grind;
--             congr 1; my_simp; grind



-- theorem swap_correct_ins_del (x t : List α) (i j n : Nat) :
--   x ⊢ [ins i t, del j n] →
--   x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
--   if j >= i + t.length then
--     grind only [swap_correct_ins_del₁]
--   -- deletion happens before the inserted string
--   else if j + n <= i then
--     grind only [swap_correct_ins_del₂]
--   -- deletion happens at the same index of insertion
--   else if j = i && j + n < i + t.length then
--     grind only [swap_correct_ins_del₃]
--   else if j = i && n = t.length then
--     grind only [swap_correct_ins_del₄]
--   else if j = i && n > t.length then
--     grind only [swap_correct_ins_del₅]
--   -- deletion happens before the insertion
--   else if j < i && j + n < i + t.length then
--     grind only [swap_correct_ins_del₆]
--   else if j < i && j + n = i + t.length then
--     grind only [swap_correct_ins_del₇]
--   else if j < i && j + n > i + t.length then
--     grind only [swap_correct_ins_del₈]
--   -- deletion happens inside the inserted string
--   else if j > i && j + n <= i + t.length then
--     grind only [swap_correct_ins_del₉]
--   else -- if j > i && j + n > i + t.length then
--     grind [swap_correct_ins_del₁₀]

-- theorem swap_correct (d1 d2 : ΔList α) (x : List α) :
--   x ⊢ [d1, d2] →
--   x ⨁ [d1, d2] = x ⨁ (swap d1 d2) := by
--   match d1, d2 with
--   | ins _ _, ins _ _ => apply swap_correct_ins_ins
--   | ins _ _, del _ _ => apply swap_correct_ins_del
--   | del _ _, ins _ _ => apply swap_correct_del_ins
--   | del _ _, del _ _ => apply swap_correct_del_del

-- structure PR α where
--   ch : (ΔList α) × ΔNat

-- def PR.norm (pr : PR α) := pr.ch.1.shiftChange pr.ch.2

-- def PR.getPos (pr : PR α) := pr.norm.getPos

-- structure LCL α where
--   chs : List (PR α)

-- def LCL.cons (lcl : LCL α) (pr : PR α) := {lcl with chs := pr :: lcl.chs}


-- inductive LCLInvariant : LCL α → Prop where
--   | lcl_empty : LCLInvariant ⟨[]⟩
--   | lcl_singleton : ∀ d, LCLInvariant ⟨[d]⟩
--   | lcl_sorted_ins :
--     ∀ (i : Nat) (t : List α) (dn : ΔNat) (d₂ : PR α) (ds : LCL α),
--     (i ⨁ dn) + t.length ≤ d₂.getPos →
--     LCLInvariant (ds.cons d₂) →
--     LCLInvariant ((ds.cons d₂).cons ⟨ins i t, dn⟩)
--   | lcl_sorted_del :
--     ∀ (i len : Nat) (dn : ΔNat) (d₂ : PR α) (ds : LCL α),
--     i ⨁ dn ≤ d₂.getPos →
--     LCLInvariant (ds.cons d₂) →
--     LCLInvariant ((ds.cons d₂).cons ⟨del i len, dn⟩)



-- def combine : List (ΔList α) → Option (ΔList α) → ΔNat → List (ΔList α)
--   | [], none, _ => []
--   | [], some d, _ => [d]
--   | d :: ds, none, dn => (d.shiftChange dn) :: combine ds none dn
--   | d :: ds, some x, dn =>
--     let ⟨cur_d, next_d, next_offset⟩ := swap (d.shiftChange dn) x
--     cur_d ++ (combine ds next_d (next_offset <++> dn))
--   termination_by ds => ds.length

-- @[simp] def compress_1 (ds : List (ΔList α)) : List (ΔList α) :=
--   List.foldl (fun acc d => combine acc (some d) (inc 0)) [] ds

-- -- def compress_2 : List (ΔList α) → List (ΔList α)
-- --   | [] => []
-- --   | [d] => [d]
-- --   | del i₁ n₁ :: del i₂ n₂ :: ds =>
-- --       if i₁ = i₂ then
-- --         let new_del := del i₁ (n₁ + n₂)
-- --         compress_2 (new_del :: ds)
-- --       else
-- --         del i₁ n₁ :: compress_2 (del i₂ n₂ :: ds)
-- --   | d :: ds => d :: compress_2 ds

-- -- def compress : List (ΔList α) → List (ΔList α) := compress_2 ∘ compress_1
-- def compress : List (ΔList α) → List (ΔList α) := compress_1


-- abbrev sins (n : Nat) (s : String) : ΔList Char := ins n (s.toList)

-- def compression_test_cases : List (String × (List (ΔList Char))) :=
--   [ ("1234567", [sins 0 "abc", del 2 1, sins 1 "def", sins 5 "ghi"]),
--     ("1234567", [sins 5 "abc", del 2 1]),
--     ("1234567", [sins 5 "abc", del 6 2]),
--     ("1234567", [sins 5 "abc", del 6 2, sins 5 "xyz"]),
--     ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz"]),
--     ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5]),
--     ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1]),
--     ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def"]),
--     ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def", del 3 4]),
--     ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def", del 3 4, sins 3 "ghi"]),
--     ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def", del 3 4, sins 3 "ghi", del 1 2]),
--     ("1234567", [sins 5 "abc", sins 6 "xyz"]),
--     ("abcdef", [sins 3 "X", del 2 4, sins 2 "Y"]), -- 26. Insert, Delete spanning insert, Insert in gap
--     ("abcdef", [del 0 2, del 0 2, del 0 2]),       -- 27. Cascading deletes from start
--     ("abcdef", [sins 0 "1", sins 1 "2", sins 2 "3"]), -- 28. Cascading inserts at start
--     ("abcdef", [sins 6 "A", sins 7 "B", sins 8 "C"]), -- 29. Cascading inserts at end
--     ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def", del 3 4, sins 3 "ghi", del 1 2]), -- 30. Your complex chain
--     ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz"]), -- 31. Medium chain
--     ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5]), -- 32. Medium chain 2
--     ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1]), -- 33. Medium chain 3
--     ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def"]), -- 34. Medium chain 4
--     ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def", del 3 4]), -- 35. Medium chain 5
--     ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def", del 3 4, sins 3 "ghi"]), -- 36. Medium chain 6
--     ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def", del 3 4, sins 3 "ghi", del 1 2]), -- 37. Medium chain 7
--     ("1234567", [sins 5 "abc", sins 6 "xyz"]), -- 38. Two inserts nearby
--     ("1234567", [del 2 1, del 2 1, del 2 1]), -- 39. Repeated delete same index
--     ("1234567", [sins 3 "A", sins 3 "B", sins 3 "C"]), -- 40. Repeated insert same index
--     ("1234567", [del 0 7, sins 0 "NEW"]),    -- 41. Clear all and replace
--     ("1234567", [sins 7 "A", sins 7 "B", del 7 1]), -- 42. Insert at end x2, delete one
-- ]



-- def print_compression_trace (s : List Char) (ds : List (ΔList Char)) : IO Unit := do
--   let ds' := compress ds
--   let before := s ⨁ ds
--   let after := s ⨁ ds'
--   IO.println s!"Before compression: {ds}"
--   IO.println s!"After compression: {ds'}"
--   IO.println s!""
--   if before == after then
--     IO.println "success\n"
--   else
--     IO.println "failure\n"

-- #eval! compression_test_cases.forM (fun (s, ds) => print_compression_trace s.toList ds)


-- -- @[simp] def converter : Operator (List α) (List α) (List (ΔList α)) (List (ΔList α)) Id where
-- --   f := id
-- --   Δf := compress_1


-- -- -- theorem op_valid₁ (x : List α) (dx : List (ΔList α)) (acc : List (ΔList α)) :
-- -- --   x ⊢ (acc ++ dx) →
-- -- --   x ⊢ List.foldl (fun acc d => compress_1.combine acc (some d) (inc 0)) acc dx := by
-- -- --   induction dx generalizing x acc
-- -- --   · grind
-- -- --   · intro h1
-- -- --     simp_all
-- -- --     rename_i head tail ih
-- -- --     match acc with
-- -- --     | [] =>
-- -- --       simp [compress_1.combine]
-- -- --       apply ih
-- -- --       grind
-- -- --     | ins i ks :: acc_tl =>
-- -- --       simp [compress_1.combine, ΔList.shiftChange]
-- -- --       apply ih
-- -- --       match head with
-- -- --       | .ins m ks' =>
-- -- --         simp_all [ΔList.swap]
-- -- --         repeat split <;> simp_all



-- -- -- theorem op_valid : (converter (α := α)).valid := by
-- -- --   intro x dx h
-- -- --   simp_all [Id.run, Functor.map, Seq.seq]
-- -- --   induction dx generalizing x
-- -- --   · simp_all
-- -- --   · rename_i head tail ih
-- -- --     simp_all [Change.valid]
-- -- --     match head with
-- -- --     | ins i ys =>
-- -- --       simp_all [compress_1.combine]
-- -- --       match h with
-- -- --       | ⟨l, r⟩ =>
-- -- --         cases l
-- -- --         · simp_all

-- --   -- -- apply foldl_invariant
-- --   -- trivial
-- --   -- intro b y h₁
-- --   -- induction b generalizing x y
-- --   -- · simp_all [compress_1.combine];









-- -- end ΔList
