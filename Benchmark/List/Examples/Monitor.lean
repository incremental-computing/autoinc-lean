/-
This file define an incremental pipeline

(dropWhile f) >>> (filterMap g) >>> (all p &&& head!)
-/
module
public import Autoinc.Operator
public import Autoinc.Combinator
public import Autoinc.Data.List.Operator
public import Autoinc.Data.Seq.Operator
public import Benchmark.Experiment
@[expose] public section

open scoped ChangeMonad

instance
  [MonadLiftT m₁ m₂] :
  MonadLiftT (ExceptT ε m₁) (ExceptT ε m₂) where

  monadLift x := ExceptT.mk <| monadLift x.run

/-
### state required by each operator

· dropWhile : Nat, List (lazy), use m₁
· filterMap : SeqTree, use m₂
· head! : α, List α, use m₃
· all : Bool, List (Lazy), use m₄

-/

variable {α β Δα Δβ ε : Type} [Change α Δα] [Change β Δβ] [Difference β Δβ] [Noc Δβ]
variable (f : α → Bool)
variable (g : α → Option β)
variable (p : β → Bool)
variable (headError : ε)

open ΔList
abbrev filterMapState := FilterMap.FilterMapState (f:=g)

def ΔdropWhile (m m' : Type → Type) [ChangeMonad m] [ChangeMonad m'] [MonadLiftT m m']
  [MonadStateOf Nat m] [LazyMonadStateOf (List α) m] := liftOp m (m':=ExceptT ε m') (DropWhile.op (α:=α) (Δα:=Δα) f m)

def ΔfilterMap (m m' : Type → Type) [ChangeMonad m] [ChangeMonad m'] [MonadLiftT m m']
    [MonadStateOf (filterMapState g) m] :=
  liftOp m (m':=ExceptT ε m') (Operator.toSeq (FilterMap.op (α:=α) (β:=β) (Δα:=Δα) (Δβ:=Δβ) g m))

def Δhead! (m m' : Type → Type) [ChangeMonad m] [ChangeMonad m'] [MonadLiftT m m']
    [MonadStateOf β m] [LazyMonadStateOf (List β) m] :=
  liftOp (ExceptT ε m) (m':=ExceptT ε m') $ Operator.toSeq (Head!.op (α:=β) (Δα:=Δβ) (m:=m) headError)


def Δall (m m' : Type → Type) [ChangeMonad m] [ChangeMonad m'] [MonadLiftT m m']
    [MonadStateOf Bool m] [LazyMonadStateOf (List β) m] [MonadReaderOf (β -> Bool) m] :=
  (liftOp m (m':=ExceptT ε m') $ Operator.toSeq (All.op (α:=β) (Δα:=Δβ) (m:=m)))

def pipe
  (f : α → Bool)
  (g : α → Option β)
  (headError : ε)
  (m₁ m₂ m₃ m₄ m : Type → Type)
  [ChangeMonad m₁] [ChangeMonad m₂] [ChangeMonad m₃] [ChangeMonad m₄] [ChangeMonad m]
  [MonadStateOf Nat m₁] [LazyMonadStateOf (List α) m₁]  -- dropWhile
  [MonadStateOf (FilterMap.FilterMapState (f:=g)) m₂]  -- filterMap
  [MonadStateOf β m₃] [LazyMonadStateOf (List β) m₃]    -- head!
  [MonadStateOf Bool m₄] [LazyMonadStateOf (List β) m₄] [MonadReaderOf (β -> Bool) m₄] -- all
  [MonadLiftT m₁ m] [MonadLiftT m₂ m]
  [MonadLiftT m₃ m] [MonadLiftT m₄ m]
    : Operator (List α) (β × Bool) (ΔList α Δα) (List Δβ × List ΔBool) (ExceptT ε m) :=
         ΔdropWhile f m₁ m
    >>>> ΔfilterMap g m₂ m
    >>>> Flatten.op
    >>>> (Δhead! headError m₃ m &&&& Δall m₄ m)

namespace Monitor

inductive Severity where
  | info
  | warning
  | error
deriving Repr, BEq, DecidableEq, Inhabited

instance : ToString Severity where
  toString
    | .info => "info"
    | .warning => "warning"
    | .error => "error"

structure Finding where
  rule : String
  location : String
  severity : Severity
  resolved : Bool
deriving Repr, BEq, DecidableEq, Inhabited

instance : ToString Finding where
  toString f :=
    s!"{f.rule}@{f.location}:{f.severity}:resolved={f.resolved}"

structure LogEvent where
  time : Nat
  file : String
  finding : Option Finding
deriving Repr, BEq, DecidableEq, Inhabited

instance : ToString LogEvent where
  toString e :=
    let finding :=
      match e.finding with
      | none => "none"
      | some f => s!"some({f})"
    s!"time={e.time},file={e.file},finding={finding}"

def isOld (cutoff : Nat) (e : LogEvent) : Bool :=
  e.time < cutoff

def extractFindings (e : LogEvent) : Option Finding :=
  e.finding

def isResolved (f : Finding) : Bool :=
  f.resolved

def noFindingError : String :=
  "no finding"

inductive ΔSeverity where
  | noc
  | replace (s : Severity)

instance : ToString ΔSeverity where
  toString
    | .noc => "noc"
    | .replace s => s!"replace({s})"

inductive ΔFinding where
  | noc
  | replace (f : Finding)
  | setRule (rule : String)
  | setLocation (location : String)
  | setSeverity (ds : ΔSeverity)
  | flipResolved

instance : ToString ΔFinding where
  toString
    | .noc => "noc"
    | .replace f => s!"replace({f})"
    | .setRule rule => s!"setRule({rule})"
    | .setLocation location => s!"setLocation({location})"
    | .setSeverity ds => s!"setSeverity({ds})"
    | .flipResolved => "flipResolved"

inductive ΔLogEvent where
  | noc
  | replace (e : LogEvent)
  | setTime (time : Nat)
  | setFile (file : String)
  | setFinding (finding : Option Finding)

instance : ToString ΔLogEvent where
  toString
    | .noc => "noc"
    | .replace e => s!"replace({e})"
    | .setTime time => s!"setTime({time})"
    | .setFile file => s!"setFile({file})"
    | .setFinding none => "setFinding(none)"
    | .setFinding (some finding) => s!"setFinding(some({finding}))"

instance : Change Severity ΔSeverity where
  patch s
    | .noc => s
    | .replace s' => s'
  valid _ _ := True

instance : Noc ΔSeverity where
  noc := .noc

instance : Difference Severity ΔSeverity where
  diff new _old := .replace new
  diff_valid _old _new := trivial
  diff_correct _old _new := rfl

instance : Change Finding ΔFinding where
  patch f
    | .noc => f
    | .replace f' => f'
    | .setRule rule => { f with rule := rule }
    | .setLocation location => { f with location := location }
    | .setSeverity ds => { f with severity := f.severity ⨁ ds }
    | .flipResolved => { f with resolved := !f.resolved }
  valid _ _ := True

instance : Noc ΔFinding where
  noc := .noc

instance : Difference Finding ΔFinding where
  diff new _old := .replace new
  diff_valid _old _new := trivial
  diff_correct _old _new := rfl

instance : Change LogEvent ΔLogEvent where
  patch e
    | .noc => e
    | .replace e' => e'
    | .setTime time => { e with time := time }
    | .setFile file => { e with file := file }
    | .setFinding finding => { e with finding := finding }
  valid _ _ := True



abbrev AnalysisBase :=
  ReaderT (Finding → Bool) Id

abbrev AnalysisAllM :=
  LazyEagerStateT (List Finding) Bool AnalysisBase

abbrev AnalysisHeadM :=
  LazyEagerStateT (List Finding) Finding AnalysisAllM

abbrev AnalysisFilterM :=
  StateT (FilterMap.FilterMapState (f:=extractFindings)) AnalysisHeadM

abbrev AnalysisM :=
  LazyEagerStateT (List LogEvent) Nat AnalysisFilterM

def analysisPipe (cutoff : Nat)
    : Operator
        (List LogEvent)
        (Finding × Bool)
        (ΔList LogEvent ΔLogEvent)
        (List ΔFinding × List ΔBool)
        (ExceptT String AnalysisM) :=
  pipe
    (α:=LogEvent) (β:=Finding)
    (Δα:=ΔLogEvent) (Δβ:=ΔFinding)
    (ε:=String)
    (isOld cutoff)
    extractFindings
    noFindingError
    AnalysisM
    AnalysisFilterM
    AnalysisHeadM
    AnalysisAllM
    AnalysisM

namespace Benchmark

open StructProd4

-- `Experiment.Case` expects a single `StateT Env IO` operator.  The pipeline
-- itself still uses one local monad per operator; `Env` stores those local
-- states as separate fields and the `MonadLiftT` instances below route each
-- local state action through the matching lens.
abbrev A := List LogEvent
abbrev B := Finding × Bool
abbrev ΔA := ΔList LogEvent ΔLogEvent
abbrev ΔB := List ΔFinding × List ΔBool

abbrev DropBenchState := LazyEagerState (List LogEvent) Nat
abbrev FilterBenchState := FilterMap.FilterMapState (f:=extractFindings)
abbrev HeadBenchState := LazyEagerState (List Finding) Finding
abbrev AllBenchState := LazyEagerState (List Finding) Bool

instance : Inhabited FilterBenchState where
  default :=
    SeqTree.SeqState.fromList
      (FilterMap.filterMapMeasure extractFindings)
      []

abbrev Env := T
  DropBenchState
  FilterBenchState
  HeadBenchState
  AllBenchState

abbrev BenchIdM := StateT Env Id
abbrev BenchM := StateT Env IO

abbrev DropBenchM := LazyEagerStateT (List LogEvent) Nat Id
abbrev FilterBenchM := StateT FilterBenchState Id
abbrev HeadBenchM := LazyEagerStateT (List Finding) Finding Id
abbrev AllBenchM := LazyEagerStateT (List Finding) Bool Id

def liftStateId {σ α : Type} (lens : Lens Env σ)
    (x : StateT σ Id α) : BenchIdM α := do
  let env ← get
  let (a, localState') := x.run (lens.get env)
  set (lens.set env localState')
  pure a

instance : MonadLiftT DropBenchM BenchIdM where
  monadLift x := liftStateId (Lens₀ : Lens Env DropBenchState) x

instance : MonadLiftT FilterBenchM BenchIdM where
  monadLift x := liftStateId (Lens₁ : Lens Env FilterBenchState) x

instance : MonadLiftT HeadBenchM BenchIdM where
  monadLift x := liftStateId (Lens₂ : Lens Env HeadBenchState) x

instance : MonadLiftT AllBenchM BenchIdM where
  monadLift x := liftStateId (Lens₃ : Lens Env AllBenchState) x

instance : MonadReaderOf (Finding → Bool) AllBenchM where
  read := pure isResolved

def analysisPipeExceptId (cutoff : Nat)
    : Operator A B ΔA ΔB (ExceptT String BenchIdM) :=
  pipe
    (α:=LogEvent) (β:=Finding)
    (Δα:=ΔLogEvent) (Δβ:=ΔFinding)
    (ε:=String)
    (isOld cutoff)
    extractFindings
    noFindingError
    DropBenchM
    FilterBenchM
    HeadBenchM
    AllBenchM
    BenchIdM

def runExceptId {α : Type} (x : ExceptT String BenchIdM α) : BenchM α := do
  let env ← get
  let (res, env') := x.run.run env
  set env'
  match res with
  | .ok a => pure a
  | .error e => IO.throwServerError e

def analysisOp (cutoff : Nat) : Operator A B ΔA ΔB BenchM where
  f x := runExceptId ((analysisPipeExceptId cutoff).f x)
  Δf dx := runExceptId ((analysisPipeExceptId cutoff).Δf dx)

-- Benchmark scale: the first `cutoff` events are historical and removed by
-- `dropWhile`; the active stream therefore has 9000 events for `inputSize = 10000`.
def inputSize : Nat := 10000
def cutoff : Nat := 1000
def sparseUpdateStart : Nat := cutoff + 1000
def repetitions : Nat := 30

instance : SizeOf A where
  sizeOf _ := inputSize

-- Synthetic log population.  Most events have no finding; findings are sparse,
-- have mixed severity, and include both resolved and unresolved states.
def severityOf (i : Nat) : Severity :=
  if i % 97 == 0 then .error
  else if i % 13 == 0 then .warning
  else .info

def serviceName (i : Nat) : String :=
  match i % 8 with
  | 0 => "auth"
  | 1 => "billing"
  | 2 => "api"
  | 3 => "worker"
  | 4 => "scheduler"
  | 5 => "storage"
  | 6 => "ingest"
  | _ => "frontend"

def fileOf (i : Nat) : String :=
  let stream := if i % 11 == 0 then "security" else if i % 5 == 0 then "error" else "app"
  s!"/var/log/{serviceName i}/{stream}.log"

def hasFinding (i : Nat) : Bool :=
  i % 5 == 0 || i % 17 == 0 || i % 43 == 0

def resolvedOf (i : Nat) : Bool :=
  !(i % 37 == 0 || i % 101 == 0)

def mkFinding (i : Nat) (resolved : Bool) : Finding where
  rule :=
    if i % 97 == 0 then "privilege-escalation"
    else if i % 37 == 0 then "suspicious-login"
    else if i % 13 == 0 then "slow-query"
    else s!"rule-{i % 32}"
  location := s!"{serviceName i}:{i % 2048}"
  severity := severityOf i
  resolved := resolved

def findingOf (i : Nat) : Option Finding :=
  if hasFinding i then
    some (mkFinding i (resolvedOf i))
  else
    none

def mkEvent (i : Nat) : LogEvent where
  time := i
  file := fileOf i
  finding := findingOf i

def input : A :=
  (List.range inputSize).map mkEvent

def endInsertEvents (size : Nat) : List LogEvent :=
  (List.range size).map (fun i => mkEvent (inputSize + i))

def oldPrefixEvents (size : Nat) : List LogEvent :=
  (List.range size).map fun i =>
    let event := mkEvent (200000 + i)
    { event with time := i % cutoff }

def maxSparseUpdates : Nat :=
  (inputSize - sparseUpdateStart + 1) / 2

def updatedFinding (j : Nat) : Option Finding :=
  if j % 11 == 0 then
    none
  else
    some (mkFinding (100000 + j) (!(j % 3 == 0)))

-- Compact sparse-update encoding: one `upd` range with `noc` gaps.  This saves
-- change-descriptor space compared with a list of point updates, but still
-- represents non-consecutive modified positions.
def sparseUpdateDeltas (size : Nat) : List ΔLogEvent :=
  (List.range (2 * size - 1)).map fun j =>
    if j % 2 = 0 then
      .setFinding (updatedFinding j)
    else
      .noc

def genAddEnd (_ : StdGen) (size : Nat) : ΔA :=
  .ins inputSize (endInsertEvents size)

def genDeleteEnd (_ : StdGen) (size : Nat) : ΔA :=
  let size := min size inputSize
  .del (inputSize - size) size

def genSparseUpdate (_ : StdGen) (size : Nat) : ΔA :=
  let size := min size maxSparseUpdates
  .upd sparseUpdateStart (sparseUpdateDeltas size)

def genOldPrefixInsert (_ : StdGen) (size : Nat) : ΔA :=
  .ins 0 (oldPrefixEvents size)

def genOldPrefixDelete (_ : StdGen) (size : Nat) : ΔA :=
  .del 0 (min size cutoff)

-- The case matrix is 5 change families x 3 change sizes.  `Case.exec` derives
-- the concrete size from `p * sizeOf input`, so 1% means 100 events here.
def buildCase (id : Nat) (description : String) (p : Float)
    (genChange : StdGen → Nat → ΔA) : Case A B ΔA ΔB Env where
  op := analysisOp cutoff
  id := id
  description := description
  rep := repetitions
  input := input
  p := p
  genChange := genChange

def cases : List (Case A B ΔA ΔB Env) :=
  [ buildCase 1 "append events at end" 1 genAddEnd
  , buildCase 2 "append events at end" 5 genAddEnd
  , buildCase 3 "append events at end" 10 genAddEnd
  , buildCase 4 "delete events at end" 1 genDeleteEnd
  , buildCase 5 "delete events at end" 5 genDeleteEnd
  , buildCase 6 "delete events at end" 10 genDeleteEnd
  , buildCase 7 "update events at non-consecutive positions" 1 genSparseUpdate
  , buildCase 8 "update events at non-consecutive positions" 5 genSparseUpdate
  , buildCase 9 "update events at non-consecutive positions" 10 genSparseUpdate
  , buildCase 10 "insert old events at front absorbed by dropWhile" 1 genOldPrefixInsert
  , buildCase 11 "insert old events at front absorbed by dropWhile" 5 genOldPrefixInsert
  , buildCase 12 "insert old events at front absorbed by dropWhile" 10 genOldPrefixInsert
  , buildCase 13 "delete old events at front absorbed by dropWhile" 1 genOldPrefixDelete
  , buildCase 14 "delete old events at front absorbed by dropWhile" 5 genOldPrefixDelete
  , buildCase 15 "delete old events at front absorbed by dropWhile" 10 genOldPrefixDelete
  ]

def runCSV : IO Unit :=
  Case.execAllCSV' cases /- (caption:=some "monitor pipeline, 10000 events") -/ 10000

def runTable : IO Unit :=
  Case.execAll' cases (caption:=some "monitor pipeline, 10000 events")

end Benchmark


end Monitor
