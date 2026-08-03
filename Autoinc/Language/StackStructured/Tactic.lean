module

public import Autoinc.Language.StackStructured.Semantics
public meta import Batteries.Lean.Expr
@[expose] public section

section Tactic

open Lean Meta Elab Tactic

variable {Tr : Type} [LawfulTrace Tr]

meta def Lean.Expr.getAppFnArgs' (e : Expr) : MetaM (Name × Array Expr) :=
  do pure (← whnfCore e).getAppFnArgs
meta def Lean.Expr.getAppFnArgs'' (e : Expr) : MetaM (Name × Array Expr) := do
  let (f, args) ← e.getAppFnArgs'
  pure (f, ← args.mapM whnfCore)

theorem Cache.equiv_compose {p : Point} {tr : Tr} (h : α → (ch1 ≈[p, tr] ch2)) :
    α → Quotient.mk (CacheSetoid p tr) ch1 = Quotient.mk (CacheSetoid p tr) ch2 :=
  fun x => Quotient.sound (h x)

meta def metaHave (h : Name) (prTy : Expr) (pr : Expr) :=
  liftMetaTactic fun mvarId => do
    let mvarIdNew ← mvarId.assert h prTy pr
    let (_, mvarIdNew) ← mvarIdNew.intro1P
    return [mvarIdNew]

meta def metaHaveByGrind (name : Name) (proofTy : Expr) : TacticM Unit := do
  let m ← Meta.mkFreshExprMVar proofTy
  let _ ← evalTacticAt (← `(tactic| grind)) (m.mvarId!)
  metaHave name proofTy m



namespace PrintUsedLemmas
open Lean Elab Command

/-- Collect all constants appearing syntactically in an expression. -/
meta partial def collectConsts (e : Expr) (acc : Array Name := #[]) : Array Name :=
  match e with
  | .const n _ =>
      if acc.contains n then acc else acc.push n

  | .app f a =>
      collectConsts a (collectConsts f acc)

  | .lam _ ty body _ =>
      collectConsts body (collectConsts ty acc)

  | .forallE _ ty body _ =>
      collectConsts body (collectConsts ty acc)

  | .letE _ ty val body _ =>
      collectConsts body (collectConsts val (collectConsts ty acc))

  | .mdata _ e =>
      collectConsts e acc

  | .proj _ _ e =>
      collectConsts e acc

  | .bvar _
  | .fvar _
  | .mvar _
  | .sort _
  | .lit _ =>
      acc

/-- Return the body/proof of a declaration, if it has one. -/
meta def ConstantInfo.valueExpr? : ConstantInfo → Option Expr
  | .defnInfo v   => some v.value
  | .thmInfo v    => some v.value
  | .opaqueInfo v => some v.value
  | _             => none

/-- Is this constant a theorem or axiom? -/
meta def isLemmaLike (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.thmInfo _)  => true
  | some (.axiomInfo _) => true
  | _                  => false

syntax "#print " "used_lemmas " ident : command

elab_rules : command
  | `(#print used_lemmas $id:ident) => do
      let declName ← liftCoreM <| realizeGlobalConstNoOverload id
      let env ← getEnv

      let some ci := env.find? declName
        | throwError "unknown declaration {declName}"

      let some val := ci.value?
        | throwError "{declName} has no body/proof term"

      let consts :=
        collectConsts val
        |>.filter fun n =>
          n != declName && isLemmaLike env n

      if consts.isEmpty then
        logInfo m!"no theorem/axiom constants found in proof term of {declName}"
      else
        let list := consts.toList
        let str := "  " ++ list.head!.toString ++ (list.tail.foldl (fun acc n => acc ++ "\n  " ++ n.toString) "")
        logInfo m!"theorem/axiom constants directly used by {declName}:\n{str}"

end PrintUsedLemmas

namespace SolveCacheEq
meta def add_cache_independent_decls (point:Expr) (traceCtr:Expr) (traceArg:Expr) : TacticM Unit :=
  withMainContext do
    let ctx ← getLCtx
    -- dbg_trace f!"add_cache_independent_decls: pointCtr: {pointCtr}, traceCtr: {traceCtr}"
    ctx.forM fun decl: Lean.LocalDecl => do
      let declExpr := decl.toExpr
      let declType ← inferType declExpr
      -- dbg_trace f!"add_cache_independent_decls: {declExpr} : {declType}"
      match ← declType.getAppFnArgs' with
      | (``Run, #[_, _, _,Expr.app traceCtr' _, _, _, _, _, _]) =>
        if !(← isExprDefEq traceCtr traceCtr') then
          -- dbg_trace f!"Found Run hypo {declName} where {pointCtr}!={pointCtr'} and {traceCtr}!={traceCtr'}"
          let indep_equiv ← mkAppM ``Run.cache_independent #[ point, Expr.app traceCtr traceArg, declExpr ]
          let prTy ← inferType indep_equiv
          let h ← mkFreshUserName (Name.mkSimple "h_equiv")
          metaHave h prTy indep_equiv
      | (``ΔRun, #[_, _, _, Expr.app traceCtr' _, _, _, _, _, _]) =>
        if !(← isExprDefEq traceCtr traceCtr') then
          -- dbg_trace f!"Found ΔRun hypo {declName} where {pointCtr}!={pointCtr'} and {traceCtr}!={traceCtr'}"
          let indep_equiv ← mkAppM ``ΔRun.cache_independent #[ point, Expr.app traceCtr traceArg, declExpr ]
          let prTy ← inferType indep_equiv
          let h ← mkFreshUserName (Name.mkSimple "h_equiv")
          metaHave h prTy indep_equiv
      | (``Step, #[_, _, _, trace, _, _, _, _, _, _]) =>
        if (← isExprDefEq traceArg trace) then
          let indep_equiv ← mkAppM ``Step.cache_unreachable #[ point, Expr.app traceCtr traceArg, declExpr ]
          let prTy ← inferType indep_equiv
          let h ← mkFreshUserName (Name.mkSimple "h_equiv")
          metaHave h prTy indep_equiv
      | (``ΔStep, #[_, _, _, trace, _, _, _, _, _, _]) =>
        if (← isExprDefEq traceArg trace) then
          let indep_equiv ← mkAppM ``ΔStep.cache_unreachable #[ point, Expr.app traceCtr traceArg, declExpr ]
          let prTy ← inferType indep_equiv
          let h ← mkFreshUserName (Name.mkSimple "h_equiv")
          metaHave h prTy indep_equiv
      | _ => pure ()

meta def add_specialized_cache_equivs (point:Expr) (traceCtr:Expr) (traceArg:Expr) : TacticM Unit :=
  withMainContext do
    let ctx ← getLCtx
    -- dbg_trace f!"add_specialized_cache_equivs: pointCtr: {pointCtr}, pointArg: {pointArg}, traceCtr: {traceCtr}, traceArg: {traceArg}"
    ctx.forM fun decl: Lean.LocalDecl => do
      let declExpr := decl.toExpr
      let declType ← inferType declExpr
      -- dbg_trace f!"Checking decl {declName} with type {declType}"
      match ← declType.getAppFnArgs' with
      | (``equiv, #[_, _, _, _, trace, ch1 ,ch2]) =>
        if (← isExprDefEq traceArg trace) then
          -- dbg_trace f!"Found equiv hypo {declName} where point: {point} and trace: {trace}"
          let h ← mkFreshUserName (Name.mkSimple "h_equiv")
          let prTy ← mkAppM ``equiv #[point, Expr.app traceCtr trace, ch1 ,ch2]
          metaHaveByGrind h prTy
          pure ()
        -- else
          -- dbg_trace f!"Skipping equiv hypo {declName} where point:\n  {pointArg} != {point}\n  and trace:\n  {traceArg} != {trace}"
      | _ => pure ()

meta def add_unreachable_insert_equivs : TacticM Unit :=
  withMainContext do
    let ctx ← getLCtx
    ctx.forM fun decl: Lean.LocalDecl => do
      let declExpr := decl.toExpr
      let declType ← inferType declExpr
      match ← declType.getAppFnArgs' with
      | (``equiv, #[_, _, _, _, Expr.app _ trace, ch1 ,_]) =>
        match ← ch1.getAppFnArgs' with
        | (``Cache.insert, #[_, _, _, _, trace', _]) =>
          if (← isExprDefEq trace trace') then
            -- dbg_trace f!"Found insert eq equiv hypo {declName} where ch1: {ch1} is Cache.insert of ch2"
            let insert_unreach ← mkAppM ``Cache.equiv_insert_unreachable' #[ declExpr ]
            let prTy ← inferType insert_unreach
            let h ← mkFreshUserName (Name.mkSimple "h_equiv")
            metaHave h prTy insert_unreach
        | _ => pure ()
      | _ => pure ()

/-- Given ``h : HS → equiv r1 r2`, build `h' : HS → ⟦r1⟧ = ⟦r2⟧`. -/
meta def transformHypType (h : Expr) (hTy : Expr) : MetaM (Option Expr) := do
  match h, hTy with
  | _, .forallE _ hDom hTyBody _ =>
    -- dbg_trace f!"\ntransformHypType forallE:\n  h: {h},\n  hName: {hName},\n  hDom: {hDom},\n  hTy: {hTyBody}"
    let var ← Meta.mkFreshExprMVar hDom
    let hBody := Expr.app h var
    -- dbg_trace f!"\ntransformHypType forallE after mkLambdaFVars:\n  hBody: {hBody}"
    match ← transformHypType hBody hTyBody with
    | some repl =>
      let hLam ← Meta.mkLambdaFVars #[var] repl
      -- dbg_trace f!"\ntransformHypType forallE after recursive call:\n  repl: {hLam}"
      pure hLam
    | none => pure none
  | _, hTy =>
     match ← hTy.getAppFnArgs' with
      | (``equiv, _) => mkAppM ``Quotient.sound #[h]
      | _ => pure none

meta def replaceEquivDeclsQuotientEq : TacticM Unit :=
  withMainContext do
    let ctx ← getLCtx
    ctx.forM fun decl: Lean.LocalDecl => do
      let declExpr := decl.toExpr
      let declType ← inferType declExpr
      -- dbg_trace f!"\n##################\nChecking decl {declName} with type {declType}"
      match ← transformHypType declExpr declType with
      | some repl =>
        let h ← mkFreshUserName (Name.mkSimple "h_cache_eq")
        metaHave h (← inferType repl) repl
        -- let goal ← getMainGoal
        -- dbg_trace f!"Replacing decl\n  {declName} with\n  {repl}"
        -- let result ← goal.replace declExpr.fvarId! repl
        -- setGoals [result.mvarId]
      | none => pure ()

elab "derive_cache_eq" : tactic =>
  withMainContext do
    let goal ← getMainTarget
    match ← goal.getAppFnArgs' with
    | (``equiv, #[_, _, _, point, Expr.app traceCtr traceArg, _ ,_]) =>
      -- dbg_trace f!"Found cache_equiv:\n  point_ctr: {pointCtr}},\n  trace_ctr: {traceCtr}\n  ch1: {ch1},\n  ch2: {ch2}"
      add_cache_independent_decls point traceCtr traceArg
      add_specialized_cache_equivs point traceCtr traceArg
      add_unreachable_insert_equivs
      replaceEquivDeclsQuotientEq
    | _ => pure ()

elab "solve_cache_eq" : tactic => do
  evalTactic (← `(tactic| derive_cache_eq; apply Quotient.exact; grind))

end SolveCacheEq




namespace SolveTyped

set_option linter.unusedVariables false

meta def inferTypeOfValue (v : Expr) : TacticM (Option Expr) := do
  -- dbg_trace f!"inferTypeOfValue: v: {← whnf v}"
  match ← v.getAppFnArgs' with
  | (``Value.vbool, #[_]) => pure $ some $ mkConst ``ValueType.tbool
  | (``Value.vint, #[_]) => pure $ some $ mkConst ``ValueType.tint
  | _ => pure none

meta partial def inferTypeOfStack (s : Expr) : TacticM (Option Expr) := do
  -- dbg_trace f!"inferTypeOfStack: s: {← whnf s}"
  match ← s.getAppFnArgs' with
  | (``Change.patch, #[_, _, _, s', _]) =>
    -- dbg_trace f!"  inferTypeOfStack: s is Change.patch, inferring type of s': {← whnf s'}"
    return ← inferTypeOfStack s'
  | (``List.cons, #[_, v, s']) =>
    let mvty ← inferTypeOfValue v
    let mty' ← inferTypeOfStack s'
    -- dbg_trace f!"inferTypeOfStack: inferred stack type: mvty: {mvty}, mty': {mty'}"
    match mvty, mty' with
    | some vty, some ty' =>
      mkAppM ``List.cons #[vty, ty']
    | _, _ => pure none
  | _ =>
    let lctx ← getLCtx
    let res ← lctx.findDeclM? fun decl: Lean.LocalDecl => do
      let declExpr := decl.toExpr
      let declType ← inferType declExpr
      match ← declType.getAppFnArgs' with
      | (``Stack.Typed, #[s', ty]) =>
        if (← isExprDefEq s s') then
          pure $ some ty
        else
          pure none
      | _ => pure none
    match res with
    | some ty => pure $ some ty
    | none =>
      -- dbg_trace f!"inferTypeOfStack: no matching Stack.Typed hypo found for s: {← whnf s}"
      pure none


meta def solveResultTyped (goal : MVarId) (lt r stk ctx : Expr) : TacticM (Option (List MVarId)) := do
  dbg_trace f!"solveResultTyped: goal type:\n   {← r.getAppFnArgs'}  :  {← stk.getAppFnArgs'}"
  let res ← goal.withContext do
    let lctx ← getLCtx
    -- dbg_trace f!"solveResultTyped: search for run that yields r: {← whnf r}"
    lctx.findDeclM? fun decl: Lean.LocalDecl => do
      let declExpr := decl.toExpr
      let declType ← inferType declExpr
      match ← declType.getAppFnArgs' with
      | (``Run, #[_, _, _, _, _, _, s, r', _]) =>
        -- dbg_trace f!"###\nsolveResultTyped: found Run hypo {decl.userName}: {← whnf declExpr} with s: {← whnf s}, r': {← whnf r'}"
        if ! (← isExprDefEq r r') then return none
        dbg_trace f!"solveResultTyped: r matches r', now checking stack s: {← whnf s}"
        let stkIn ← inferTypeOfStack s
        dbg_trace f!"solveResultTyped: inferred stack {s}, {← whnfCore s} type stkIn: {stkIn}"
        if stkIn.isNone then return none
        dbg_trace f!"solveResultTyped: apply Run.Typed stack type stkIn: {← whnf stkIn.get!}"
        let tactic ← `(tactic| apply Run.Typed (lt := $(← lt.toSyntax))
                                              (ctx := $(← ctx.toSyntax))
                                              (stk1 := $(← stkIn.get!.toSyntax))
                                              (stk2 := $(← stk.toSyntax))
                                              $(← declExpr.toSyntax))
        let newGoals ← evalTacticAt tactic goal
        pure $ some newGoals
      | _ => pure none
  if res.isSome then return res
  match ← r.getAppFnArgs' with
  | (``Result.done, _) => goal.applyConst ``Result.Typed.done
  | (``Result.br, #[_, s, _]) =>
    dbg_trace f!"solveResultTyped: found Result.br, inferring type of stack s: s, {← whnf s}"
    let stkIn ← inferTypeOfStack s
    dbg_trace f!"solveResultTyped: inferred stack {s}, {← whnfCore s} type stkIn: {stkIn}"
    if stkIn.isSome then
      dbg_trace f!"solveResultTyped: inferred stack type stkIn: {← whnf stkIn.get!}"
      let tactic ← `(tactic| apply Result.Typed.br (stk := $(← stkIn.get!.toSyntax)))
      let newGoals ← evalTacticAt tactic goal
      pure $ some newGoals
    else
      dbg_trace f!"solveResultTyped: could not infer stack type, apply Result.Typed.br_shift"
      let tactic ← `(tactic| try apply Result.Typed_br_shift _ (Result.Typed_br_unlevel (by assumption)))
      let newGoals ← evalTacticAt tactic goal
      pure $ some newGoals
  | _ => pure none

meta def solveProgramTyped (goal : MVarId) (ctx lt p stk1 stk2 : Expr) : TacticM (Option (List MVarId)) := do
  goal.withContext do
    let lctx ← getLCtx
    lctx.findDeclM? fun decl: Lean.LocalDecl => do
      let declExpr := decl.toExpr
      let declType ← inferType declExpr
      match ← declType.getAppFnArgs' with
      -- | (``Run, #[_, _, _, _, _, _, _, r', _]) =>
      --   if (← isExprDefEq r r') then
      --     let lemStx ← `(tactic| apply Run.Typed (lt := $(← lt.toSyntax)) (ctx := $(← ctx.toSyntax)) (stk2 := $(← stk.toSyntax)) $(← declExpr.toSyntax))
      --     let newGoals ← evalTacticAt lemStx goal
      --     pure $ some newGoals
      --   else
      --     pure none
      | _ => pure none

meta def solveQStoreTyped (goal : MVarId) (ctx : Expr) (σ : Expr) : TacticM (Option (List MVarId)) := do
  goal.withContext do
    match ← σ.getAppFnArgs' with
    | (``Change.patch, _) =>
      let tactic ← `(tactic| apply QStore.Typed_patch (ctx := $(← ctx.toSyntax)))
      let newGoals ← evalTacticAt tactic goal
      pure $ some newGoals
    | _ =>
      goal.withContext do
        let lctx ← getLCtx
        -- dbg_trace f!"solveResultTyped: search for run that yields r: {← whnf r}"
        lctx.findDeclM? fun decl: Lean.LocalDecl => do
          let declExpr := decl.toExpr
          let declType ← inferType declExpr
          match ← declType.getAppFnArgs' with
          | (``Run, #[_, _, _, _, _, _, s, r, _]) =>
            match ← r.getAppFnArgs' with
            | (``Result.done, #[s', σ']) =>
              if ! (← isExprDefEq σ σ') then return none
              let stkIn ← inferTypeOfStack s
              if stkIn.isNone then return none
              let tactic ← `(tactic| apply Run.QStore_Typed_done
                                                    (ctx := $(← ctx.toSyntax))
                                                    (stk1 := $(← stkIn.get!.toSyntax))
                                                    $(← declExpr.toSyntax))
              let newGoals ← evalTacticAt tactic goal
              pure $ some newGoals
            | (``Result.br, #[_, s', σ']) =>
              if ! (← isExprDefEq σ σ') then return none
              let stkIn ← inferTypeOfStack s
              if stkIn.isNone then return none
              let tactic ← `(tactic| apply Run.QStore_Typed_br
                                                    (ctx := $(← ctx.toSyntax))
                                                    (stk1 := $(← stkIn.get!.toSyntax))
                                                    $(← declExpr.toSyntax))
              let newGoals ← evalTacticAt tactic goal
              pure $ some newGoals

            | _ => pure none
          | _ => pure none

meta def solveStackTyped (goal : MVarId) (stk : Expr) (s : Expr) : TacticM (Option (List MVarId)) := do
  goal.withContext do
    dbg_trace f!"solveStackTyped: goal type:\n   {← s.getAppFnArgs''}  :  {← stk.getAppFnArgs''}"
    match ← s.getAppFnArgs' with
    | (``Change.patch, _) =>
      let tactic ← `(tactic| apply Stack.Typed_patch (stkt := $(← stk.toSyntax)))
      let newGoals ← evalTacticAt tactic goal
      pure $ some newGoals
    | (``List.cons, _) =>
      let tactic ← `(tactic| apply Stack.Typed.cons)
      let newGoals ← evalTacticAt tactic goal
      pure $ some newGoals
    | _ =>
      goal.withContext do
        let lctx ← getLCtx
        -- dbg_trace f!"solveResultTyped: search for run that yields r: {← whnf r}"
        lctx.findDeclM? fun decl: Lean.LocalDecl => do
          let declExpr := decl.toExpr
          let declType ← inferType declExpr
          match ← declType.getAppFnArgs' with
          | (``Run, #[_, _, _, _, _, _, sin, r, _]) =>
            match ← r.getAppFnArgs' with
            | (``Result.done, #[s', σ']) =>
              if ! (← isExprDefEq s s') then return none
              let stkIn ← inferTypeOfStack sin
              if stkIn.isNone then return none
              let tactic ← `(tactic| apply Run.Stack_Typed_done
                                                    (stk1 := $(← stkIn.get!.toSyntax))
                                                    (stk2 := $(← stk.toSyntax))
                                                    $(← declExpr.toSyntax))
              let newGoals ← evalTacticAt tactic goal
              pure $ some newGoals
            | (``Result.br, #[_, s', σ']) =>
              if ! (← isExprDefEq s s') then return none
              let stkIn ← inferTypeOfStack sin
              if stkIn.isNone then return none
              let tactic ← `(tactic| apply Run.Stack_Typed_br
                                                    (stk1 := $(← stkIn.get!.toSyntax))
                                                    (stk2 := $(← stk.toSyntax))
                                                    $(← declExpr.toSyntax))
              let newGoals ← evalTacticAt tactic goal
              pure $ some newGoals
            | _ => pure none
          | _ => pure none

meta def solveΔStackTyped (goal : MVarId) (Δs : Expr) : TacticM (Option (List MVarId)) := do
  goal.withContext do
    -- dbg_trace f!"solveΔStackTyped: goal type:\n   {Δs}"
    let lctx ← getLCtx
    lctx.findDeclM? fun decl: Lean.LocalDecl => do
      let declExpr := decl.toExpr
      let declType ← inferType declExpr
      match ← declType.getAppFnArgs' with
      | (``Change.valid, #[_, _, _, s, Δs']) =>
        if (← isExprDefEq Δs Δs') then
          let tactic ← `(tactic| apply Stack.Typed_valid (stk := $(← s.toSyntax)))
          let newGoals ← evalTacticAt tactic goal
          pure $ some newGoals
        else
          pure none
      | (``List.Forall₂, #[_, _, R, s, Δs']) =>
        if R.getAppFn.constName == ``Change.valid && (← isExprDefEq Δs Δs') then
          let tactic ← `(tactic| apply Stack.Typed_valid (stk := $(← s.toSyntax)))
          let newGoals ← evalTacticAt tactic goal
          pure $ some newGoals
        else
          pure none
      | _ => pure none

meta def solveValidResult (goal : MVarId) (r Δr : Expr) : TacticM (Option (List MVarId)) := do
  -- dbg_trace f!"solveValidResult: goal type:\n   {← r.getAppFnArgs''}  :  {← Δr.getAppFnArgs''}"
  match ← r.getAppFnArgs', ← Δr.getAppFnArgs' with
  | (``Result.br, _), (``ΔResult.update, _)
  | (``Result.done, _), (``ΔResult.update, _) => goal.applyConst ``And.intro
  | _, (``ΔResult.repl, _) =>
    goal.withContext do
      let lctx ← getLCtx
      lctx.findDeclM? fun decl: Lean.LocalDecl => do
        let declExpr := decl.toExpr
        let declType ← inferType declExpr
        match ← declType.getAppFnArgs' with
        | (``Program.Typed, _) =>
          let tactic ← `(tactic| apply Result.Typed_valid_repl' $(← declExpr.toSyntax))
          let newGoals ← evalTacticAt tactic goal
          pure $ some newGoals
        | _ => pure none
  | _, _ => pure none


meta def solveTypedGoal (goal : MVarId) : TacticM (Option (List MVarId)) := do
  let goalType ← goal.getType
  -- dbg_trace f!"solveTypedGoal goal type:\n   {← goal.getType}\n  {goalType.isMVar}, {goalType.isFVar}, {goalType.isApp}, {goalType.isConst}"
  if !goalType.isConst then
    if (← goal.assumptionCore) then return some []
  match ← goalType.getAppFnArgs' with
  | (``And, #[_, _]) => goal.applyConst ``And.intro
  | (``Result.Typed, #[lt, r, stk, ctx]) => solveResultTyped goal lt r stk ctx
  | (``ΔResult.Typed, #[_, Δr, _, _]) =>
    match ← Δr.getAppFnArgs' with
    | (``ΔResult.update, #[_, _]) => goal.applyConst ``ΔResult.Typed.cont
    | (``ΔResult.repl, #[_]) => goal.applyConst ``ΔResult.Typed.repl
    | _ => pure none
  | (``Program.Typed, #[ctx, lt, p, stk1, stk2]) => solveProgramTyped goal ctx lt p stk1 stk2
  | (``QStore.Typed, #[ctx, σ]) => solveQStoreTyped goal ctx σ
  | (``Stack.Typed, #[s, stk]) => solveStackTyped goal stk s
  | (``ΔStack.Typed, #[s, _]) => solveΔStackTyped goal s
  | (``Value.Typed, #[_, ty]) =>
    match ← ty.getAppFnArgs' with
    | (``ValueType.tbool, #[]) => goal.applyConst ``Value.Typed.vbool
    | (``ValueType.tint, #[]) => goal.applyConst ``Value.Typed.vint
    | _ => pure none
  | (``Change.valid, #[T, _, _, r, Δr]) =>
    if let (``PartialDifference.pdiff, #[_, _, _, rnew, rold]) := (← Δr.getAppFnArgs') then
      if (← isExprDefEq r rold) then
        let tactic ← `(tactic| apply PartialDifference.pdiff_valid)
        let newGoals ← evalTacticAt tactic goal
        pure $ some newGoals
      else
        pure none
    else if T.constName == ``Result then
      solveValidResult goal r Δr
    else
      pure none
  | (``PartialDifference.compat, _) =>
    let tactic ← `(tactic| try apply PartialDifference.compat_symm (by assumption))
    let newGoals ← evalTacticAt tactic goal
    pure $ some newGoals
  | _ =>
    -- dbg_trace f!"no match solveTypedGoal:\n   {goalType}"
    pure none

meta partial def solveTypedGoals (goals : Array MVarId) (normalized : Array MVarId := #[]) : TacticM (Array MVarId) := do
  -- dbg_trace f!"#############\nsolveTypedGoals: {goals.size} goals to solve:\n  {← goals.mapM (fun g => g.getType)}"
  let mut finished := normalized
  let mut newGoals := #[]
  for goal in goals do
    match ← solveTypedGoal goal with
    | some subgoals =>
      -- dbg_trace f!"####\nsolveTypedGoals: {subgoals.length} subgoals"
      -- dbg_trace f!"####\nsolveTypedGoals: subgoal types:\n  {← subgoals.mapM (fun g => g.getType')}"
      for g in subgoals do newGoals := newGoals.push g
    | none =>
      -- dbg_trace f!"####\nsolveTypedGoals: no match for goal type"
      finished := finished.push goal
  if (newGoals.isEmpty) then
    return finished
  else
    solveTypedGoals newGoals finished

meta partial def normalizeGoalDecls (goal : MVarId) : TacticM (List MVarId) := do
  goal.withContext do
    let lctx ← getLCtx
    let res ← lctx.findDeclM? fun decl: Lean.LocalDecl => do
      let declExpr := decl.toExpr
      let declType ← inferType declExpr
      match ← declType.getAppFnArgs' with
      | (``Stack.Typed, #[stk, _]) =>
        if stk.getAppFn.constName == ``List.cons then
          let newGoals ← goal.cases decl.fvarId
          pure $ some (newGoals.map fun g => g.mvarId)
        else
          pure none
      | (``ΔResult.Typed, #[_, Δr, _, _]) =>
        if Δr.getAppFn.constName == ``ΔResult.repl then
          let newGoals ← goal.cases decl.fvarId
          pure $ some (newGoals.map fun g => g.mvarId)
        else
          pure none
      | (``Result.Typed, #[_, r, _, _]) =>
        if r.getAppFn.constName == ``Result.done || r.getAppFn.constName == ``Result.br then
          let newGoals ← goal.cases decl.fvarId
          pure $ some (newGoals.map fun g => g.mvarId)
        else
          pure none
      | (``Change.valid, #[T, _, _, x, Δx]) =>
        if T.constName == ``Stack && x.getAppFn.constName == ``List.cons && Δx.getAppFn.constName == ``List.cons then
          let newGoals ← goal.cases decl.fvarId
          pure $ some (newGoals.map fun g => g.mvarId)
        else
          pure none
      | (``Value.Typed, #[v, _]) =>
        if v.getAppFn.constName == ``Value.vbool || v.getAppFn.constName == ``Value.vint then
          let newGoals ← goal.cases decl.fvarId
          pure $ some (newGoals.map fun g => g.mvarId)
        else
          pure none
      | _ => pure none
    match res with
    | some newGoals => newGoals.toList.flatMapM normalizeGoalDecls
    | none => pure [goal]

elab "solve_typed" : tactic => do
  withMainContext do
    let goals ← getGoals
    let normalizedGoals ← goals.mapM normalizeGoalDecls
    setGoals normalizedGoals.flatten
  withMainContext do
    let goals ← getGoals
    let newGoals ← solveTypedGoals goals.toArray
    setGoals newGoals.toList

open Instruction
open Std
open ValueType Value ΔValue
open PartialDifference




end SolveTyped



end Tactic
