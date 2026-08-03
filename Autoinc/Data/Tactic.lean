/-
This file introduces helpful attributes for operator development.
-/
module
public meta import Lean
public import Batteries.Control.LawfulMonadState
public import Autoinc.Change
public import Autoinc.Partial
public import Autoinc.Monad
public import Autoinc.Lazy

@[expose] public section

open Lean Elab Tactic

abbrev OpTacticM := ReaderT (TSyntax `ident) TacticM


syntax (name := dop_simp_monad_basic) "dop_simp_monad_basic" : tactic
syntax (name := dop_simp_monad_state) "dop_simp_monad_state" : tactic
syntax (name := dop_simp_valid) "dop_simp_valid" ident ("!")? : tactic
syntax (name := dop_simp_correct) "dop_simp_correct" ident ("!")? : tactic
syntax (name := dop_solve_mprop) "dop_solve_mprop" : tactic
syntax (name := dop_prep) "dop_prep" ident : tactic
syntax (name := dop_rcases) "dop_rcases" ident : tactic
syntax (name := dop_unfold_spec) "dop_unfold_spec" : tactic
syntax (name := dop_intro) "dop_intro" : tactic
syntax (name := dop_valid) "dop_valid" : tactic
syntax (name := dop_reduce) "dop_reduce" : tactic


/- For swapping monadic actions over different states -/
syntax (name := dop_swap) "dop_swap" : tactic


/--
Apply laws in `LawfulChangeMoand`
-/
meta def elabDopValid : TacticM Unit := do
  evalTactic $ ← `(tactic | any_goals
    first | apply LawfulChangeMonad.mprop_pure
          | apply LawfulChangeMonad.mprop_bind_const_pure
          | apply LawfulChangeMonad.pure_2
          | skip)

/--
Reduce a monadic goal into a pure goal
-/
meta def elabDopReduce : TacticM Unit := do
  let hv := mkIdent `hv
  evalTactic $ ← `(tacticSeq | any_goals (
    intro $hv:ident
    (try simp only [Change.valid] at $hv:ident)
    repeat ((first | simp only [Change.valid] | simp only [Change.patch])
            (try unhygienic split) <;>
            (first | dop_simp_monad_state | dop_simp_monad_basic))
  ))


meta def elabDopUnfoldSpec : TacticM Unit := do
  evalTactic $ ← `(tactic | simp only
    [ Operator.correct'
    , Operator.valid'
    , PartialOperator.valid_1'
    , PartialOperator.valid_2'
    , PartialOperator.correct_1'
    , PartialOperator.correct_2']

  )


/-
Case analysis over a change term
-/
meta def elabDopRcases (tm : TSyntax `ident) : TacticM Unit := do
  evalTactic $ ← `(tactic |
    unhygienic rcases $tm:ident
  )

/--
Suppose goal has form `· <$> · <*> ·`,
rewrite it into `let _ ← _; let _ ← _; pure _`
-/
meta def elabDopSimpMonadBasic : TacticM Unit := do
  evalTactic $ ← `(tactic | simp only [← bind_pure_comp, pure_bind, seq_pure])


/--
Simplify goals which have lawful state actions
-/
meta def elabDopSimpMonadState : TacticM Unit := do
  evalTactic $ ← `(tactic | try simp only
   [ modify
   , LawfulMonadStateOf.modifyGet_eq
   , LawfulMonadStateOf.get_bind_const
   , LawfulMonad.pure_bind
   , LawfulMonad.bind_assoc
   , seq_eq_bind_map
   , LawfulMonadStateOf.set_bind_get_bind
   , LawfulMonadStateOf.set_bind_set_bind
   , ← bind_pure_comp
   , pure_bind
   , seq_pure
   , lazyModifyThe
   , LawfulLazyMonadStateOf.lazyModify_eq
   , set_set_set
   ]
  )


meta def elabDopIntro : TacticM Unit := do
  let target ← getMainTarget
  let head := target.getAppFn
  let introTac ← match head with
    | .const name _ =>
      let s := name.toString
      if s.startsWith "PartialOperator" then
        `(tactic | intro $(mkIdent `x₁):ident $(mkIdent `x₂):ident $(mkIdent `dx):ident)
      else if s.startsWith "Operator" then
        `(tactic | intro $(mkIdent `x):ident $(mkIdent `dx):ident)
      else
        throwError m!"[elabDopIntros ]unexpected predicate {s}"
    | _ => throwError m!"[elabDopIntros ] unexpected predicate {head}"
  evalTactic $ ← `(tactic | $introTac)




/--
Preprocess the goal (for partial operators), including
1. introducing universally quantified variables
2. Unfold the operator specification (valid, correct, ...)
-/
meta def elabDopSolvePreprocess (opName : TSyntax `ident) : TacticM Unit := do
  elabDopIntro
  evalTactic $ ← `(tactic | simp only [$opName:ident])
  elabDopUnfoldSpec
  /- cases analysis for every change constructor -/
  try elabDopRcases (mkIdent `dx) catch _ => pure () -- sometimes the change type is parametric
  elabDopReduce




/--
Simplify the operator validity goal, including
1. Unfold the change validity
2. Simplify the monadic valid relations
3. Apply `ChangeMonad` axioms to purify the monadic goal
-/
meta def elabDopSimpValid (opName : TSyntax `ident) (withGrind : Bool := false) : TacticM Unit := do
  elabDopSolvePreprocess opName
  -- for evey change constructor
  elabDopValid
  if withGrind then
    evalTactic $ ← `(tactic | any_goals grind only)

/--
Simplify the operator correctness goal via congruence rules
-/
meta def elabDopSimpCorrect (opName : TSyntax `ident) (withGrind : Bool := false) : TacticM Unit := do
  elabDopSolvePreprocess opName
  -- for evey change constructor
  evalTactic $ ← `(tactic | any_goals solve_monad_eq)
  if withGrind then
    evalTactic $ ← `(tactic | any_goals grind only)

/--
Suppose the shape of monadic actions is `set (... : α); set (... : β); let ... : α ← get ; let ... : β ← get`, merge the first (second) `set` and the first (second) `get`
-/
meta def elabDopSwap : TacticM Unit := do
  evalTactic $ ← `(tacticSeq | repeat (first | rw [set_set_get₁] | rw [set_set_get₂] | simp only [get]))


@[tactic dop_simp_monad_basic,
  tactic dop_simp_monad_state,
  tactic dop_simp_valid,
  tactic dop_simp_correct,
  tactic dop_prep,
  tactic dop_rcases,
  tactic dop_unfold_spec,
  tactic dop_intro,
  tactic dop_valid,
  tactic dop_reduce,
  tactic dop_swap
]
meta def dopTactics : Tactic := fun stx => do
  match stx with
  | `(tactic | dop_intro) =>
      elabDopIntro
  | `(tactic | dop_valid) =>
      elabDopValid
  | `(tactic | dop_simp_valid $op:ident $[!%$agg]?) =>
      elabDopSimpValid op (agg.isSome)
  | `(tactic | dop_simp_correct $op:ident  $[!%$agg]?) =>
      elabDopSimpCorrect op (agg.isSome)
  | `(tactic | dop_prep $op:ident) =>
      elabDopSolvePreprocess op
  | `(tactic | dop_simp_monad_basic) =>
      elabDopSimpMonadBasic
  | `(tactic | dop_simp_monad_state) =>
      elabDopSimpMonadState
  | `(tactic | dop_rcases $ch:ident) =>
      elabDopRcases ch
  | `(tactic | dop_unfold_spec) =>
      elabDopUnfoldSpec
  | `(tactic | dop_reduce) =>
      elabDopReduce
  | `(tactic | dop_swap) =>
      elabDopSwap
  | _ => throwUnsupportedSyntax
