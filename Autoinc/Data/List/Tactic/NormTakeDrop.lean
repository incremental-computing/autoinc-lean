module
public import Lean
public meta import Lean.Meta.Tactic.Rewrite
@[expose] public section
open Lean Meta Elab Tactic




meta def Lean.Expr.isTakeN (e : Expr) : Bool :=
  e.isAppOfArity ``List.take 3 && !e.hasLooseBVars

meta def Lean.Expr.isDropN (e : Expr) : Bool :=
  e.isAppOfArity ``List.drop 3 && !e.hasLooseBVars

meta def Lean.Expr.isMin (e : Expr) : Bool :=
  e.isAppOfArity ``Min.min 4 && !e.hasLooseBVars



meta def Lean.Expr.collectAcc (e : Expr) (p : Expr → Bool) (acc : Std.HashSet Expr := Std.HashSet.emptyWithCapacity) : Std.HashSet Expr :=
  let acc' := if p e then acc.insert e else acc
  match e with
  | .app f a => collectAcc f p (collectAcc a p acc')
  | .lam _ _ b _ => collectAcc b p acc'
  | .forallE _ _ b _ => collectAcc b p acc'
  | .letE _ _ v b _ => collectAcc v p (collectAcc b p acc')
  | .mdata _ b => collectAcc b p acc'
  | .proj _ _ b => collectAcc b p acc'
  | _ => acc'


meta def Lean.Expr.collect (e : Expr) (p : Expr → Bool) := collectAcc e p ∅


meta def proveZero (e : Expr) : TacticM (Option Expr) := do
  let s ← saveState
  let originalGoals ← getUnsolvedGoals
  let mainGoal ← getMainGoal
  try
    mainGoal.withContext do
      let args := e.getAppArgs
      let n := args[1]!
      let zeroExpr := mkNatLit 0
      let eqType ← mkEq n zeroExpr
      let mvar ← mkFreshExprMVar eqType
      let mvarId := mvar.mvarId!
      setGoals [mvarId]
      evalTactic (← `(tactic| grind))
      let remainingGoals ← getUnsolvedGoals
      if remainingGoals.isEmpty then
        -- logInfo m!"For {e}, grind proves {eqType}"
        let pf ← instantiateMVars mvar
        setGoals originalGoals
        return some pf
      else
        -- logInfo m!"For {e}, grind cannot prove {eqType}"
        restoreState s
        return none
  catch _ =>
    restoreState s
    return none


meta def proveGE (thm : Name) (e : Expr) : TacticM (Option Expr) := do
  let s ← saveState
  let originalGoals ← getUnsolvedGoals
  let mainGoal ← getMainGoal
  try
    mainGoal.withContext do
      -- Extract `n` and `l` from the `List.drop` expression
      let args := e.getAppArgs
      let n := args[1]!
      let l := args[2]!

      -- 1. Build the expression `l.length`
      -- mkAppM automatically figures out the implicit type `α`
      let lenExpr ← mkAppM ``List.length #[l]

      -- 2. Build the expression `l.length ≤ n`
      let leExpr ← mkAppM ``LE.le #[lenExpr, n]

      -- 3. Create the goal and run grind
      let mvar ← mkFreshExprMVar leExpr
      let mvarId := mvar.mvarId!

      setGoals [mvarId]
      evalTactic (← `(tactic| grind))

      let remainingGoals ← getUnsolvedGoals
      if remainingGoals.isEmpty then
        -- logInfo m!"For {e}, grind proves {leExpr} and applies {thm}"
        -- We successfully proved `l.length ≤ n`!
        let pfLe ← instantiateMVars mvar

        -- 4. Pass that proof to `thm` to get `List.drop n l = []` or `List.take n l = l`
        let pfEq ← mkAppM thm #[pfLe]

        setGoals originalGoals
        return some pfEq
      else
        -- logInfo m!"For {e}, grind cannot prove {leExpr}"
        restoreState s
        return none
  catch _ =>
    restoreState s
    return none


meta def tryProveDir (leType : Expr) (lemmaName : Name) : TacticM (Option Expr) := do
  let s ← saveState
  try
    let mvar ← mkFreshExprMVar leType
    setGoals [mvar.mvarId!]
    evalTactic (← `(tactic| grind))

    if (← getUnsolvedGoals).isEmpty then
      let pfLe ← instantiateMVars mvar
      -- Build and return the final equality proof
      return some (← mkAppM lemmaName #[pfLe])
    else
      restoreState s
      return none
  catch _ =>
    restoreState s
    return none

meta def proveMin (e : Expr) : TacticM (Option Expr) := do
  let originalGoals ← getUnsolvedGoals
  let mainGoal ← getMainGoal

  -- Nat.min only has 2 arguments, so we use index 0 and 1.
  let args := e.getAppArgs
  let n := args[2]!
  let m := args[3]!

  mainGoal.withContext do
    let leLeft ← mkAppM ``LE.le #[n, m]
    let leRight ← mkAppM ``LE.le #[m, n]

    -- Declaratively list the attempts: (Target proposition, Lemma to apply)
    let attempts := #[
      (leLeft, ``Nat.min_eq_left),
      (leRight, ``Nat.min_eq_right)
    ]

    -- Loop through each attempt
    for (goalType, lemmaName) in attempts do
      match ← tryProveDir goalType lemmaName with
      | some pfEq =>
        setGoals originalGoals
        return some pfEq
      | none =>
        continue

    return none

meta def testAndSubst (s : Std.HashSet Expr) (f : Expr → TacticM (Option Expr)) : TacticM PUnit := do
  for expr in s do
    match ← f expr with
    | some pfEq =>
      let mvarId ← getMainGoal
      let currentTarget ← getMainTarget
      try
        -- Rewrite the target using the equality we just built
        let rwResult ← mvarId.rewrite currentTarget pfEq
        let newMVarId ← mvarId.replaceTargetEq rwResult.eNew rwResult.eqProof
        replaceMainGoal [newMVarId]
        -- logInfo m!"Success: replaced {expr} with {rwResult.eNew}"
      catch _ =>
        pure ()
    | none => pure ()
      -- logInfo m!"Skipped: grind could not prove length condition for {expr}"



elab "simp_take_drop₁" : tactic => do
  let target ← getMainTarget
  let nsToTest := target.collect
    (fun e => Expr.isTakeN e || Expr.isDropN e)
  testAndSubst nsToTest proveZero

elab "simp_take_drop₂" : tactic => do
  let target ← getMainTarget
  testAndSubst (target.collect Expr.isDropN) (proveGE ``List.drop_of_length_le)
  testAndSubst (target.collect Expr.isTakeN) (proveGE ``List.take_of_length_le)

elab "simp_min" : tactic => do
  let target ← getMainTarget
  testAndSubst (target.collect Expr.isMin) proveMin



elab "norm_take_drop" : tactic => do
  evalTactic (← `(tactic| try simp_min))
  evalTactic (← `(tactic| try simp_take_drop₁))
  evalTactic (← `(tactic| try simp_take_drop₂))
  evalTactic (← `(tactic| try simp_all))


macro "split_both " h:Lean.Parser.Tactic.elimTarget : tactic => `(tactic| (
  rcases $h with ⟨left, right⟩
  rcases left <;> rcases right
))


/-- Scans the expression tree for `Nat.min i (List.length x)`. -/
meta def findMinLength? (e : Expr) : Option (Expr × Expr) :=
  let found? := e.find? fun sub =>
    -- Case A: Generic typeclass `Min.min` (Arity 4)
    if sub.isAppOfArity ``Min.min 4 && !sub.hasLooseBVars then
      let right := sub.getAppArgs[3]!
      right.isAppOfArity ``List.length 2

    -- Case B: Specific `Nat.min` (Arity 2)
    else if sub.isAppOfArity ``Nat.min 2 && !sub.hasLooseBVars then
      let right := sub.getAppArgs[1]!
      right.isAppOfArity ``List.length 2

    else false

  match found? with
  | some found =>
    let minArgs := found.getAppArgs

    -- Extract using the correct indices depending on which function we found
    if found.isAppOfArity ``Min.min 4 then
      let i := minArgs[2]!
      let rightArgs := minArgs[3]!.getAppArgs
      let x := rightArgs[1]!
      some (i, x)
    else
      let i := minArgs[0]!
      let rightArgs := minArgs[1]!.getAppArgs
      let x := rightArgs[1]!
      some (i, x)

  | none => none
/-- Splitting tactic that conditionally applies by_cases on the resulting goals. -/
elab "split_and_cases " h:Lean.Parser.Tactic.elimTarget : tactic => do
  -- 1. Run the splitting tactics
  evalTactic (← `(tactic| rcases $h with ⟨left, right⟩))
  evalTactic (← `(tactic| rcases left <;> rcases right))

  -- 2. Collect all newly generated subgoals
  let currentGoals ← getUnsolvedGoals
  let mut finalGoals := []

  -- 3. Check each subgoal's target individually
  for g in currentGoals do

    -- Extract the generated goals from inside the context closure
    let nextGoals ← g.withContext do
      setGoals [g]
      let target ← getMainTarget

      match findMinLength? target with
      | some (i, x) =>
        let iStx ← PrettyPrinter.delab i
        let xStx ← PrettyPrinter.delab x

        evalTactic (← `(tactic| by_cases h_le : $iStx ≤ List.length $xStx))
        -- logInfo m!"Found min expression. Applied by_cases for {i} ≤ {x}.length"

        -- Return the newly generated subgoals
        getUnsolvedGoals

      | none =>
        -- Return the unmodified goal
        pure [g]

    -- Mutate the array safely in the outer loop scope
    finalGoals := finalGoals ++ nextGoals

  -- 4. Update the global tactic state
  setGoals finalGoals
