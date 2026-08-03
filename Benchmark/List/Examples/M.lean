-- module
-- public import Autoinc.Combinator
-- public import Autoinc.Data.Seq.Operator
-- public import Autoinc.Data.Nat.Operator
-- public import Autoinc.Data.List.Operator
-- public import Benchmark.Experiment
-- public import Benchmark.List.Random
-- @[expose] public section




-- namespace Example3_All

-- variable (p : Nat → Bool)


-- def all :=
--   ΔList.All.op
--     (α:=Nat)
--     (Δα:=ΔNat)
--     (m:=LazyEagerStateT (List Nat) Bool IO)
--     p
--   |> Operator.toSeq


-- def op := all p

-- namespace Benchmark

-- abbrev A := List Nat
-- abbrev B := Bool
-- abbrev ΔA := List (ΔList Nat ΔNat)
-- abbrev ΔB := List (ΔBool)

-- abbrev input := List.range' 3000 3000

-- instance : Inhabited (Thunk (List Nat)) where
--   default := Thunk.mk (fun _ => [])

-- def buildCase (id : Nat) (description : String) (genChange : StdGen → Nat → ΔA) (pred : Nat → Bool) (rep:Nat:=100)  : Case A B ΔA ΔB (LazyEagerState (List Nat) Bool) where
--   op := op pred
--   id := id
--   description := description
--   rep := rep
--   input := input
--   p := 1
--   genChange := genChange

-- def case_1 :=
--   buildCase
--     (id := 1)
--     (description := "optimal case")
--     (genChange := fun _ _ => [.del 2999 1, .ins 500 [1]])
--     (pred := fun x => x > 0)



-- def cases :=
--   [
--     case_1,
--   ]



-- end Benchmark


-- end Example3_All


-- namespace Example3_Take_All_LazyEager

-- variable (p : Nat → Bool)
-- open StructProd2


-- abbrev TakeState := LazyEagerState (List Nat) (Nat × Nat)
-- abbrev AllState := LazyEagerState (List Nat) Bool

-- abbrev Env := T TakeState AllState


-- def take := Operator.zoomStateT
--   (τ := Env)
--   (m := _)
--   (op := ΔList.Take.op (α:=Nat) (Δα:=ΔNat) (LazyEagerStateT (List Nat) (Nat × Nat) IO))
--   (lens := Lens₀)

-- def all := Operator.zoomStateT
--   (τ := Env)
--   (m := _)
--   (op := ΔList.All.op (pred:=p) (α:=Nat) (Δα:=ΔNat) (LazyEagerStateT (List Nat) Bool IO))
--   (lens := Lens₁)
--   |> Operator.toSeq



-- def op := take >>>> Flatten.op >>>> all p

-- namespace Benchmark

-- abbrev A := (List Nat × Nat)
-- abbrev B := Bool
-- abbrev ΔA := ΔProd (ΔList Nat ΔNat) ΔNat
-- abbrev ΔB := (List ΔBool)


-- abbrev input := (List.range' 3000 60000, 6000)

-- instance : Inhabited (Thunk (List Nat)) where
--   default := Thunk.mk (fun _ => [])

-- def buildCase (id : Nat) (description : String) (genChange : StdGen → Nat → ΔA) (pred : Nat → Bool) (rep:Nat:=100) : Case A B ΔA ΔB Env where
--   op := op pred
--   id := id
--   description := description
--   rep := rep
--   input := input
--   p := 1
--   genChange := genChange

-- def case_1 :=
--   buildCase
--     (id := 1)
--     (description := "optimal case")
--     (genChange := fun _ _ => ΔProd._1 (ΔList.ins 500 [1]))
--     (pred := fun x => x > 0)





-- def cases :=
--   [
--     case_1,
--   ]



-- end Benchmark



-- end Example3_Take_All_LazyEager


-- -- namespace Example3_Full
-- -- /- drop -> take -> all -/

-- -- /-
-- -- digraph G {
-- --   node [shape=box, fixedsize=true, width=1, height=1];
-- --   input_0_nat [shape=none];
-- --   input_1_list [shape=none];
-- --   input_2_nat [shape=none];

-- --   input_0_nat -> drop;
-- --   input_1_list -> drop;
-- --   input_2_nat -> take;
-- --   drop -> take;
-- --   take -> all;
-- -- }
-- -- -/
-- -- variable (p : Nat → Bool)


-- -- abbrev StackAll := LazyStateT (List Nat) (StateT Bool Id)
-- -- abbrev StackTake := LazyStateT (List Nat) (StateT (Nat × Nat) StackAll)
-- -- abbrev StackDrop := LazyStateT (List Nat) (StateT (Nat × Nat) StackTake)
-- -- def drop := ΔList.Drop.op (α:=Nat) (Δα:=ΔNat) StackDrop


-- -- def take :=
-- --    ΔList.Take.partial_op (α:=Nat) (Δα:=ΔNat) StackTake |>
-- --    PartialOperator.toSeq₁ |>
-- --    PartialOperator.toOperator |>
-- --    Operator.lift (n:=StackDrop)


-- -- def all :=
-- --   ΔList.All.op (α:=Nat) (Δα:=ΔNat) StackAll p |>
-- --   Operator.lift (n:=StackTake) |>
-- --   Operator.lift (n:=StackDrop) |>
-- --   Operator.toSeq


-- -- def op := drop >>>>₁ take >>>> Flatten.op >>>> Flatten.op >>>> all p

-- -- namespace Benchmark

-- -- abbrev A := (List Nat × Nat) × Nat
-- -- abbrev B := Bool
-- -- abbrev ΔA := (ΔProd (ΔProd (ΔList Nat ΔNat) ΔNat) ΔNat)
-- -- abbrev ΔB := (List (ΔBool))

-- -- abbrev input₁ := List.range 9000
-- -- abbrev input₂ := 3000
-- -- abbrev input₃ := 3000
-- -- abbrev input := ((input₁, input₂), input₃)

-- -- abbrev TotalState := Thunk (List Nat) × (Nat × Nat) × Thunk (List Nat) × (Nat × Nat) × Thunk (List Nat) × Bool × Unit

-- -- instance : Inhabited (Thunk (List Nat)) where
-- --   default := Thunk.mk (fun _ => [])

-- -- def buildCase (id : Nat) (description : String) (genChange : StdGen → Nat → ΔA) (pred : Nat → Bool) (rep:Nat:=100) : Case A B ΔA ΔB TotalState StackDrop where
-- --   op := op pred
-- --   id := id
-- --   description := description
-- --   rep := rep
-- --   input := input
-- --   p := 1
-- --   genChange := genChange
-- --   runner := RunStack.runStack
-- -- /-
-- -- Optimal case:
-- -- - Drop : insertion after the drop point; deletion
-- -- - Take : insertion
-- -- - All  : insertion / deletion when the predicate is `true` on all elements
-- -- -/

-- -- def case_1 :=
-- --   buildCase
-- --     (id := 1)
-- --     (description := "optimal case")
-- --     -- (genChange := fun g size => randIns 3001 4000 size g |> (·.1) |> ΔProd.first_1)
-- --     (genChange := fun _ _ => (ΔProd.first_1 (ΔList.ins 3500 [1])))
-- --     (pred := fun x => x > 0)


-- -- def cases :=
-- --   [
-- --     case_1,
-- --   ]



-- -- end Benchmark


-- -- end Example3_Full

-- -- namespace Example3_TakeDrop


-- -- /- drop -> take -> all -/

-- -- /-
-- -- digraph G {
-- --   node [shape=box, fixedsize=true, width=1, height=1];
-- --   input_0_nat [shape=none];
-- --   input_1_list [shape=none];
-- --   input_2_nat [shape=none];

-- --   input_0_nat -> drop;
-- --   input_1_list -> drop;
-- --   input_2_nat -> take;
-- --   drop -> take;
-- --   take -> all;
-- -- }
-- -- -/
-- -- variable (p : Nat → Bool)


-- -- -- abbrev StackAll := LazyStateT (List Nat) (StateT Bool Id)
-- -- abbrev StackTake := LazyStateT (List Nat) (StateT (Nat × Nat) Id)
-- -- abbrev StackDrop := LazyStateT (List Nat) (StateT (Nat × Nat) StackTake)
-- -- def drop := ΔList.Drop.op (α:=Nat) (Δα:=ΔNat) StackDrop


-- -- def take :=
-- --    ΔList.Take.partial_op (α:=Nat) (Δα:=ΔNat) StackTake |>
-- --    PartialOperator.toSeq₁ |>
-- --    PartialOperator.toOperator |>
-- --    Operator.lift (n:=StackDrop)



-- -- def op := drop >>>>₁ take >>>> Flatten.op >>>> Flatten.op

-- -- namespace Benchmark

-- -- abbrev A := (List Nat × Nat) × Nat
-- -- abbrev B := List Nat
-- -- abbrev ΔA := (ΔProd (ΔProd (ΔList Nat ΔNat) ΔNat) ΔNat)
-- -- abbrev ΔB := (List (ΔList Nat ΔNat))

-- -- abbrev input₁ := List.range 9000
-- -- abbrev input₂ := 3000
-- -- abbrev input₃ := 3000
-- -- abbrev input := ((input₁, input₂), input₃)

-- -- abbrev TotalState := Thunk (List Nat) × (Nat × Nat) × Thunk (List Nat) × (Nat × Nat) × Unit

-- -- instance : Inhabited (Thunk (List Nat)) where
-- --   default := Thunk.mk (fun _ => [])

-- -- def buildCase (id : Nat) (description : String) (genChange : StdGen → Nat → ΔA) (rep:Nat:=100) : Case A B ΔA ΔB TotalState StackDrop where
-- --   op := op
-- --   id := id
-- --   description := description
-- --   rep := rep
-- --   input := input
-- --   p := 1
-- --   genChange := genChange
-- --   runner := RunStack.runStack


-- -- def case_1 :=
-- --   buildCase
-- --     (id := 1)
-- --     (description := "optimal case")
-- --     (genChange := fun _ _ => (ΔProd.first_1 (ΔList.ins 3500 [1])))




-- -- def cases :=
-- --   [
-- --     case_1
-- --   ]



-- -- end Benchmark


-- -- end Example3_TakeDrop

-- -- namespace Example3_All

-- -- variable (p : Nat → Bool)


-- -- abbrev StackAll := LazyStateT (List Nat) (StateT Bool Id)


-- -- def all :=
-- --   ΔList.All.op (α:=Nat) (Δα:=ΔNat) StackAll p
-- --   |> Operator.toSeq


-- -- def op := all p

-- -- namespace Benchmark

-- -- abbrev A := List Nat
-- -- abbrev B := Bool
-- -- abbrev ΔA := List (ΔList Nat ΔNat)
-- -- abbrev ΔB := List (ΔBool)

-- -- abbrev input := List.range' 3000 3000
-- -- abbrev TotalState := Thunk (List Nat) × Bool × Unit

-- -- instance : Inhabited (Thunk (List Nat)) where
-- --   default := Thunk.mk (fun _ => [])

-- -- def buildCase (id : Nat) (description : String) (genChange : StdGen → Nat → ΔA) (pred : Nat → Bool) (rep:Nat:=100)  : Case A B ΔA ΔB TotalState StackAll where
-- --   op := op pred
-- --   id := id
-- --   description := description
-- --   rep := rep
-- --   input := input
-- --   p := 1
-- --   genChange := genChange
-- --   runner := RunStack.runStack

-- -- def case_1 :=
-- --   buildCase
-- --     (id := 1)
-- --     (description := "optimal case")
-- --     (genChange := fun _ _ => [.del 2999 1, .ins 500 [1]])
-- --     (pred := fun x => x > 0)



-- -- def cases :=
-- --   [
-- --     case_1,
-- --   ]



-- -- end Benchmark


-- -- end Example3_All


-- -- namespace Example3_Length

-- -- variable (p : Nat → Bool)


-- -- abbrev StackAll := LazyStateT (List Nat) (StateT Bool Id)


-- -- def all :=
-- --   ΔList.Length.op (α := Nat) (Δα := ΔNat) StackAll |>
-- --   Operator.toSeq


-- -- def op := all

-- -- namespace Benchmark

-- -- abbrev A := List Nat
-- -- abbrev B := Nat
-- -- abbrev ΔA := List (ΔList Nat ΔNat)
-- -- abbrev ΔB := List ΔNat

-- -- abbrev input := List.range' 3000 30000
-- -- abbrev TotalState := Thunk (List Nat) × Bool × Unit

-- -- instance : Inhabited (Thunk (List Nat)) where
-- --   default := Thunk.mk (fun _ => [])

-- -- def buildCase (id : Nat) (description : String) (genChange : StdGen → Nat → ΔA) (pred : Nat → Bool) (rep:Nat:=100)  : Case A B ΔA ΔB TotalState StackAll where
-- --   op := op
-- --   id := id
-- --   description := description
-- --   rep := rep
-- --   input := input
-- --   p := 1
-- --   genChange := genChange
-- --   runner := RunStack.runStack

-- -- def case_1 :=
-- --   buildCase
-- --     (id := 1)
-- --     (description := "optimal case")
-- --     (genChange := fun _ _ => [.del 2999 1, .ins 500 [1]])
-- --     (pred := fun x => x > 0)



-- -- def cases :=
-- --   [
-- --     case_1,
-- --   ]



-- -- end Benchmark


-- -- end Example3_Length



-- -- namespace Example3_All_Lazy_Lazy_State

-- -- variable (p : Nat → Bool)


-- -- abbrev StackTake := LazyStateT (List Nat) (LazyStateT (List Nat) (StateT Bool Id))


-- -- def all :=
-- --   ΔList.All.op (α:=Nat) (Δα:=ΔNat) StackTake p
-- --   |> Operator.toSeq


-- -- def op := all p

-- -- namespace Benchmark

-- -- abbrev A := List Nat
-- -- abbrev B := Bool
-- -- abbrev ΔA := List (ΔList Nat ΔNat)
-- -- abbrev ΔB := List (ΔBool)

-- -- abbrev input := List.range' 3000 3000
-- -- abbrev TotalState := Thunk (List Nat) × Thunk (List Nat) × Bool × Unit

-- -- instance : Inhabited (Thunk (List Nat)) where
-- --   default := Thunk.mk (fun _ => [])

-- -- def buildCase (id : Nat) (description : String) (genChange : StdGen → Nat → ΔA) (pred : Nat → Bool) (rep:Nat:=100)  : Case A B ΔA ΔB TotalState StackTake where
-- --   op := op pred
-- --   id := id
-- --   description := description
-- --   rep := rep
-- --   input := input
-- --   p := 1
-- --   genChange := genChange
-- --   runner := RunStack.runStack

-- -- def case_1 :=
-- --   buildCase
-- --     (id := 1)
-- --     (description := "optimal case")
-- --     (genChange := fun _ _ => [.del 2999 1, .ins 500 [1]])
-- --     (pred := fun x => x > 0)




-- -- def cases :=
-- --   [
-- --     case_1,
-- --   ]



-- -- end Benchmark


-- -- end Example3_All_Lazy_Lazy_State




-- -- namespace Example3_All_Lazy2_State

-- -- variable (p : Nat → Bool)


-- -- abbrev StackTake := LazyStateT₂ (List Nat) (List Nat) (StateT Bool Id)


-- -- def all :=
-- --   ΔList.All.op (α:=Nat) (Δα:=ΔNat) StackTake p
-- --   |> Operator.toSeq


-- -- def op := all p

-- -- namespace Benchmark

-- -- abbrev A := List Nat
-- -- abbrev B := Bool
-- -- abbrev ΔA := List (ΔList Nat ΔNat)
-- -- abbrev ΔB := List (ΔBool)

-- -- abbrev input := List.range' 3000 3000
-- -- abbrev TotalState := (Thunk (List Nat) × Thunk (List Nat)) × Bool × Unit

-- -- instance : Inhabited (Thunk (List Nat)) where
-- --   default := Thunk.mk (fun _ => [])

-- -- def buildCase (id : Nat) (description : String) (genChange : StdGen → Nat → ΔA) (pred : Nat → Bool) (rep:Nat:=100)  : Case A B ΔA ΔB TotalState StackTake where
-- --   op := op pred
-- --   id := id
-- --   description := description
-- --   rep := rep
-- --   input := input
-- --   p := 1
-- --   genChange := genChange
-- --   runner := RunStack.runStack

-- -- def case_1 :=
-- --   buildCase
-- --     (id := 1)
-- --     (description := "optimal case")
-- --     (genChange := fun _ _ => [.del 2999 1, .ins 500 [1]])
-- --     (pred := fun x => x > 0)




-- -- def cases :=
-- --   [
-- --     case_1,
-- --   ]



-- -- end Benchmark


-- -- end Example3_All_Lazy2_State


-- -- namespace Example3_All_Lazy_State_Lazy_State

-- -- variable (p : Nat → Bool)


-- -- abbrev StackTake := LazyStateT (List Nat) (StateT Nat (LazyStateT (List Nat) (StateT Bool Id)))


-- -- def all :=
-- --   ΔList.All.op (α:=Nat) (Δα:=ΔNat) StackTake p
-- --   |> Operator.toSeq


-- -- def op := all p

-- -- namespace Benchmark

-- -- abbrev A := List Nat
-- -- abbrev B := Bool
-- -- abbrev ΔA := List (ΔList Nat ΔNat)
-- -- abbrev ΔB := List (ΔBool)

-- -- abbrev input := List.range' 3000 3000
-- -- abbrev TotalState := Thunk (List Nat) × Nat × Thunk (List Nat) × Bool × Unit

-- -- instance : Inhabited (Thunk (List Nat)) where
-- --   default := Thunk.mk (fun _ => [])

-- -- def buildCase (id : Nat) (description : String) (genChange : StdGen → Nat → ΔA) (pred : Nat → Bool) (rep:Nat:=100)  : Case A B ΔA ΔB TotalState StackTake where
-- --   op := op pred
-- --   id := id
-- --   description := description
-- --   rep := rep
-- --   input := input
-- --   p := 1
-- --   genChange := genChange
-- --   runner := RunStack.runStack

-- -- def case_1 :=
-- --   buildCase
-- --     (id := 1)
-- --     (description := "optimal case")
-- --     (genChange := fun _ _ => [.del 2999 1, .ins 500 [1]])
-- --     (pred := fun x => x > 0)




-- -- def cases :=
-- --   [
-- --     case_1,
-- --   ]



-- -- end Benchmark


-- -- end Example3_All_Lazy_State_Lazy_State




-- -- namespace Example3_All_Lazy2_State2

-- -- variable (p : Nat → Bool)


-- -- abbrev StackTake := LazyStateT₂ (List Nat) (List Nat) (StateT (Nat × Bool) Id)

-- -- instance : MonadStateOf σ₁ (StateT (σ₁ × σ₂) Id) where
-- --   get := do
-- --     let (a, _) ← StateT.get
-- --     return a
-- --   set s1 := StateT.modifyGet (fun (_, s2) => (PUnit.unit, (s1, s2)))
-- --   modifyGet f := do
-- --     let (s1, s2) ← StateT.get
-- --     let (a, s1') := f s1
-- --     StateT.set (s1', s2)
-- --     return a

-- -- instance : MonadStateOf σ₂ (StateT (σ₁ × σ₂) Id) where
-- --   get := do
-- --     let (_, b) ← StateT.get
-- --     return b
-- --   set s2 := StateT.modifyGet (fun (s1, _) => (PUnit.unit, (s1, s2)))
-- --   modifyGet f := do
-- --     let (s1, s2) ← StateT.get
-- --     let (a, s2') := f s2
-- --     StateT.set (s1, s2')
-- --     return a

-- -- def all :=
-- --   ΔList.All.op (α:=Nat) (Δα:=ΔNat) StackTake p
-- --   |> Operator.toSeq


-- -- def op := all p

-- -- namespace Benchmark

-- -- abbrev A := List Nat
-- -- abbrev B := Bool
-- -- abbrev ΔA := List (ΔList Nat ΔNat)
-- -- abbrev ΔB := List (ΔBool)

-- -- abbrev input := List.range' 3000 3000
-- -- abbrev TotalState := (Thunk (List Nat) × Thunk (List Nat)) × (Nat × Bool) × Unit

-- -- instance : Inhabited (Thunk (List Nat)) where
-- --   default := Thunk.mk (fun _ => [])

-- -- def buildCase (id : Nat) (description : String) (genChange : StdGen → Nat → ΔA) (pred : Nat → Bool) (rep:Nat:=100)  : Case A B ΔA ΔB TotalState StackTake where
-- --   op := op pred
-- --   id := id
-- --   description := description
-- --   rep := rep
-- --   input := input
-- --   p := 1
-- --   genChange := genChange
-- --   runner := RunStack.runStack

-- -- def case_1 :=
-- --   buildCase
-- --     (id := 1)
-- --     (description := "optimal case")
-- --     (genChange := fun _ _ => [.del 2999 1, .ins 500 [1]])
-- --     (pred := fun x => x > 0)




-- -- def cases :=
-- --   [
-- --     case_1,
-- --   ]



-- -- end Benchmark


-- -- end Example3_All_Lazy2_State2



-- -- namespace Example3_All_LazyEager2

-- -- variable (p : Nat → Bool)


-- -- abbrev StackTake := LazyEagerStateT₂ (List Nat) (List Nat) Nat Bool Id

-- -- def all :=
-- --   ΔList.All.op (α:=Nat) (Δα:=ΔNat) StackTake p
-- --   |> Operator.toSeq


-- -- def op := all p

-- -- namespace Benchmark

-- -- abbrev A := List Nat
-- -- abbrev B := Bool
-- -- abbrev ΔA := List (ΔList Nat ΔNat)
-- -- abbrev ΔB := List (ΔBool)

-- -- abbrev input := List.range' 3000 3000
-- -- abbrev TotalState := (LazyEagerState2 (List Nat) (List Nat) Nat Bool) × Unit

-- -- instance : Inhabited (Thunk (List Nat)) where
-- --   default := Thunk.mk (fun _ => [])

-- -- def buildCase (id : Nat) (description : String) (genChange : StdGen → Nat → ΔA) (pred : Nat → Bool) (rep:Nat:=100)  : Case A B ΔA ΔB TotalState StackTake where
-- --   op := op pred
-- --   id := id
-- --   description := description
-- --   rep := rep
-- --   input := input
-- --   p := 1
-- --   genChange := genChange
-- --   runner := RunStack.runStack

-- -- def case_1 :=
-- --   buildCase
-- --     (id := 1)
-- --     (description := "optimal case")
-- --     (genChange := fun _ _ => [.del 2999 1, .ins 500 [1]])
-- --     (pred := fun x => x > 0)




-- -- def cases :=
-- --   [
-- --     case_1,
-- --   ]



-- -- end Benchmark


-- -- end Example3_All_LazyEager2


-- -- namespace Example3_Take_All

-- -- variable (p : Nat → Bool)


-- -- abbrev StackTake := LazyStateT (List Nat) (StateT (Nat × Nat) (LazyStateT (List Nat) (StateT Bool Id)))


-- -- def take :=
-- --    ΔList.Take.op (α:=Nat) (Δα:=ΔNat) StackTake

-- -- def all :=
-- --   ΔList.All.op (α:=Nat) (Δα:=ΔNat) StackTake p |>
-- --   Operator.toSeq


-- -- def op := take >>>> Flatten.op >>>> all p

-- -- namespace Benchmark

-- -- abbrev A := (List Nat × Nat)
-- -- abbrev B := Bool
-- -- abbrev ΔA := (ΔProd (ΔList Nat ΔNat) ΔNat)
-- -- abbrev ΔB := (List ΔBool)


-- -- abbrev input := (List.range' 3000 60000, 6000)

-- -- abbrev TotalState := Thunk (List Nat) × (Nat × Nat) × Thunk (List Nat) × Bool × Unit

-- -- instance : Inhabited (Thunk (List Nat)) where
-- --   default := Thunk.mk (fun _ => [])

-- -- def buildCase (id : Nat) (description : String) (genChange : StdGen → Nat → ΔA) (pred : Nat → Bool) (rep:Nat:=100) : Case A B ΔA ΔB TotalState StackTake where
-- --   op := op pred
-- --   id := id
-- --   description := description
-- --   rep := rep
-- --   input := input
-- --   p := 1
-- --   genChange := genChange
-- --   runner := RunStack.runStack

-- -- def case_1 :=
-- --   buildCase
-- --     (id := 1)
-- --     (description := "optimal case")
-- --     (genChange := fun _ _ => (ΔProd._1 (ΔList.ins 500 [1])))
-- --     (pred := fun x => x > 100)





-- -- def cases :=
-- --   [
-- --     case_1,
-- --   ]



-- -- end Benchmark



-- -- end Example3_Take_All



-- -- namespace Example3_Take_All_LazyEager

-- -- variable (p : Nat → Bool)


-- -- abbrev StackTake := LazyEagerStateT₂ (List Nat) (List Nat) (Nat × Nat) Bool Id


-- -- -- abbrev TakeMonad := LazyStateT (List Nat) (StateM (Nat × Nat))
-- -- abbrev TakeState := LazyEagerState (List Nat) (Nat × Nat)
-- -- abbrev AllState := LazyEagerState (List Nat) Bool
-- -- abbrev TotalState := TakeState × AllState

-- -- def take := Operator.zoomStateT
-- --   (τ := TotalState)
-- --   (m := Id)
-- --   (op := ΔList.Take.op (α:=Nat) (Δα:=ΔNat) (StateM (LazyEagerState (List Nat) (Nat × Nat))))
-- --   (lens := Tuple2.Lens₀)

-- -- def all := Operator.zoomStateT
-- --   (τ := TotalState)
-- --   (m := Id)
-- --   (op := ΔList.All.op (pred:=p) (α:=Nat) (Δα:=ΔNat) (StateM (LazyEagerState (List Nat) (Bool))))
-- --   (lens := Tuple2.Lens₁)
-- --   |> Operator.toSeq



-- -- def op := take >>>> Flatten.op >>>> all p

-- -- namespace Benchmark

-- -- abbrev A := (List Nat × Nat)
-- -- abbrev B := Bool
-- -- abbrev ΔA := ΔProd (ΔList Nat ΔNat) ΔNat
-- -- abbrev ΔB := (List ΔBool)


-- -- abbrev input := (List.range' 3000 60000, 6000)

-- -- -- abbrev TotalState := (LazyEagerState2 (List Nat) (List Nat) (Nat × Nat) Bool) × Unit

-- -- instance : Inhabited (Thunk (List Nat)) where
-- --   default := Thunk.mk (fun _ => [])

-- -- def buildCase (id : Nat) (description : String) (genChange : StdGen → Nat → ΔA) (pred : Nat → Bool) (rep:Nat:=100) : Case A B ΔA ΔB TotalState (StateM TotalState) where
-- --   op := op pred
-- --   id := id
-- --   description := description
-- --   rep := rep
-- --   input := input
-- --   p := 1
-- --   genChange := genChange
-- --   runner m := m.run

-- -- def case_1 :=
-- --   buildCase
-- --     (id := 1)
-- --     (description := "optimal case")
-- --     (genChange := fun _ _ => ΔProd._1 (ΔList.ins 500 [1]))
-- --     (pred := fun x => x > 0)





-- -- def cases :=
-- --   [
-- --     case_1,
-- --   ]



-- -- end Benchmark



-- -- end Example3_Take_All_LazyEager



-- -- namespace Example3_Take_Length

-- -- variable (p : Nat → Bool)


-- -- abbrev StackTake := LazyStateT (List Nat) (StateT (Nat × Nat) Id)


-- -- def take :=
-- --    ΔList.Take.op (α:=Nat) (Δα:=ΔNat) StackTake

-- -- def length :=
-- --   ΔList.Length.op (α:=Nat) (Δα:=ΔNat) StackTake |>
-- --   Operator.lift (n:=StackTake) |>
-- --   Operator.toSeq


-- -- def op := take >>>> Flatten.op >>>> length

-- -- namespace Benchmark

-- -- abbrev A := (List Nat × Nat)
-- -- abbrev B := Nat
-- -- abbrev ΔA := (ΔProd (ΔList Nat ΔNat) ΔNat)
-- -- abbrev ΔB := (List ΔNat)


-- -- abbrev input := (List.range' 3000 6000, 3000)

-- -- abbrev TotalState := Thunk (List Nat) × (Nat × Nat) × Unit

-- -- instance : Inhabited (Thunk (List Nat)) where
-- --   default := Thunk.mk (fun _ => [])

-- -- def buildCase (id : Nat) (description : String) (genChange : StdGen → Nat → ΔA) (rep:Nat:=100) : Case A B ΔA ΔB TotalState StackTake where
-- --   op := op
-- --   id := id
-- --   description := description
-- --   rep := rep
-- --   input := input
-- --   p := 1
-- --   genChange := genChange
-- --   runner := RunStack.runStack

-- -- def case_1 :=
-- --   buildCase
-- --     (id := 1)
-- --     (description := "optimal case")
-- --     (genChange := fun _ _ => (ΔProd._1 (ΔList.ins 500 [1])))





-- -- def cases :=
-- --   [
-- --     case_1,
-- --   ]



-- -- end Benchmark



-- -- end Example3_Take_Length





-- -- namespace Example3_Take_Length'

-- -- variable (p : Nat → Bool)


-- -- abbrev StackAll := LazyStateT (List Nat) (StateT Bool Id)
-- -- abbrev StackTake := LazyStateT (List Nat) (StateT (Nat × Nat) StackAll)



-- -- def take :=
-- --    ΔList.Take.op (α:=Nat) (Δα:=ΔNat) StackTake

-- -- def length :=
-- --   ΔList.Length.op (α:=Nat) (Δα:=ΔNat) StackTake |>
-- --   Operator.lift (n:=StackTake) |>
-- --   Operator.toSeq


-- -- def op := take >>>> Flatten.op >>>> length

-- -- namespace Benchmark

-- -- abbrev A := (List Nat × Nat)
-- -- abbrev B := Nat
-- -- abbrev ΔA := (ΔProd (ΔList Nat ΔNat) ΔNat)
-- -- abbrev ΔB := (List ΔNat)


-- -- abbrev input := (List.range' 3000 6000, 3000)

-- -- abbrev TotalState := Thunk (List Nat) × (Nat × Nat) × Thunk (List Nat) × Bool × Unit


-- -- instance : Inhabited (Thunk (List Nat)) where
-- --   default := Thunk.mk (fun _ => [])

-- -- def buildCase (id : Nat) (description : String) (genChange : StdGen → Nat → ΔA) (rep:Nat:=100) : Case A B ΔA ΔB TotalState StackTake where
-- --   op := op
-- --   id := id
-- --   description := description
-- --   rep := rep
-- --   input := input
-- --   p := 1
-- --   genChange := genChange
-- --   runner := RunStack.runStack

-- -- def case_1 :=
-- --   buildCase
-- --     (id := 1)
-- --     (description := "optimal case")
-- --     (genChange := fun _ _ => (ΔProd._1 (ΔList.ins 500 [1])))





-- -- def cases :=
-- --   [
-- --     case_1,
-- --   ]



-- -- end Benchmark



-- -- end Example3_Take_Length'


-- -- namespace Example3_Take



-- -- abbrev StackTake := LazyStateT (List Nat) (StateT (Nat × Nat) Id)


-- -- def take :=
-- --    ΔList.Take.op (α:=Nat) (Δα:=ΔNat) StackTake



-- -- def op := take >>>> Flatten.op

-- -- namespace Benchmark

-- -- abbrev A := (List Nat × Nat)
-- -- abbrev B := List Nat
-- -- abbrev ΔA := (ΔProd (ΔList Nat ΔNat) ΔNat)
-- -- abbrev ΔB := ((List (ΔList Nat ΔNat)))


-- -- abbrev input := (List.range' 3000 6000, 3000)

-- -- abbrev TotalState := Thunk (List Nat) × (Nat × Nat) × Unit

-- -- instance : Inhabited (Thunk (List Nat)) where
-- --   default := Thunk.mk (fun _ => [])

-- -- def buildCase (id : Nat) (description : String) (genChange : StdGen → Nat → ΔA) (rep:Nat:=100) : Case A B ΔA ΔB TotalState StackTake where
-- --   op := op
-- --   id := id
-- --   description := description
-- --   rep := rep
-- --   input := input
-- --   p := 1
-- --   genChange := genChange
-- --   runner := RunStack.runStack

-- -- def case_1 :=
-- --   buildCase
-- --     (id := 1)
-- --     (description := "optimal case")
-- --     (genChange := fun _ _ => (ΔProd._1 (ΔList.ins 500 [1])))





-- -- def cases :=
-- --   [
-- --     case_1,
-- --   ]



-- -- end Benchmark



-- -- end Example3_Take


-- -- -- #eval do pure 1
-- -- -- #eval do
-- -- --   let x1 := List.range 9000
-- -- --   let x2 := 3000
-- -- --   let x3 := 3000
-- -- --   let y1 := x1.drop x2
-- -- --   let y2 := y1.take x3
-- -- --   let y3 := y2.all (fun x => x > 0)
-- -- --   IO.print y2

-- -- -- #eval do
-- -- --   IO.print $ List.range' 3000 3000
