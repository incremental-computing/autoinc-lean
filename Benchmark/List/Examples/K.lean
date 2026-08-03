/- This file is temporally deprecated as `Δmap` is undefined -/
-- module
-- public import Autoinc.Combinator
-- public import Autoinc.Data.Seq.Operator
-- public import Autoinc.Data.Nat.Operator
-- public import Autoinc.Data.List.Operator
-- public import Benchmark.ExperimentReaderT
-- public import Benchmark.List.Random
-- @[expose] public section

-- open ExperimentReaderT

-- namespace Pipe

-- /- map -> reverse -> all  -/

-- open StructProd2

-- instance [Monad m] : MonadReaderOf α (ReaderT (α × β) m) where
--   read x := pure (x.1)

-- instance [Monad m] : MonadReaderOf β (ReaderT (α × β) m) where
--   read x := pure x.2

-- #synth MonadReaderOf Nat (StateT Bool (ReaderM Nat))
-- -- instance :   MonadReaderOf (Nat → Bool) (LazyEagerStateT (List Nat) Bool (ReaderT ((Nat → Bool) × (Nat → Nat)) IO)) where
-- --   read x :=



-- abbrev reverse_op := ΔList.Reverse.op (α:=Nat) (Δα:=ΔNat) (StateT Nat (ReaderT ((Nat → Bool) × (Nat → Nat)) IO))

-- abbrev all_op := ΔList.All.op (α:=Nat) (Δα:=ΔNat) (LazyEagerStateT (List Nat) Bool (ReaderT ((Nat → Bool) × (Nat → Nat)) IO))

-- abbrev Reverse_0_ST := Nat
-- abbrev All_0_ST := LazyEagerState (List Nat) Bool

-- abbrev Env := T Reverse_0_ST All_0_ST
-- abbrev map_op := ΔList.Map.op (α:=Nat) (Δα:=ΔNat) (β:=Nat) (Δβ:=ΔNat) (StateT (T Reverse_0_ST All_0_ST) (ReaderT ((Nat → Bool) × (Nat → Nat)) IO))
-- def reverse_0 := Operator.zoomStateT (ReaderT ((Nat → Bool) × (Nat → Nat)) IO) reverse_op (Lens₀ : Lens Env _)
-- def all_0 := Operator.zoomStateT (ReaderT ((Nat → Bool) × (Nat → Nat)) IO) all_op (Lens₁ : Lens Env _)

-- def op := map_op >>>> reverse_0 >>>> all_0



-- namespace Benchmark

-- abbrev A := List Nat
-- abbrev B := Bool
-- abbrev ΔA := ΔList Nat ΔNat
-- abbrev ΔB := ΔBool

-- abbrev input := List.range 9000

-- instance : SizeOf A where
--   sizeOf _ := 9000

-- -- x < 10000 (all is constant time)
-- def case_1 : Case A B ΔA ΔB Env ((Nat → Bool) × (Nat → Nat)) where
--   op := op
--   id := 1
--   description := "insert elements, all true"
--   rep := 100
--   input := input
--   p := 5
--   genChange (g : StdGen) (size : Nat) :=
--     randIns 3000 5000 size g |> (·.1)

-- -- x < 10000 (all is constant time)
-- def case_2 : Case A B ΔA ΔB Env ((Nat → Bool) × (Nat → Nat)) where
--   op := op
--   id := 2
--   description := "delete elements, all true"
--   rep := 100
--   input := input
--   p := 5
--   genChange (g : StdGen) (size : Nat) :=
--     randDel 3000 5000 size g |> (·.1)


-- -- x % 2 == 0 (all takes |Δxs|)
-- def case_3 : Case A B ΔA ΔB Env ((Nat → Bool) × (Nat → Nat)) where
--   op := op
--   id := 3
--   description := "insert elements, all false"
--   rep := 100
--   input := input
--   p := 5
--   genChange (g : StdGen) (size : Nat) :=
--     randIns 3000 5000 size g |> (·.1)

-- -- x % 2 == 0 (all takes |xs|)
-- def case_4 : Case A B ΔA ΔB Env ((Nat → Bool) × (Nat → Nat)) where
--   op := op
--   id := 4
--   description := "delet elements, all false"
--   rep := 100
--   input := input
--   p := 5
--   genChange (g : StdGen) (size : Nat) :=
--     randDel 3000 5000 size g |> (·.1)


-- def cases_1 := (
--   (fun x => (x < 10000 : Bool), fun x => x + 1), [case_1, case_2]
-- )

-- def cases_2 := (
--   (fun x => (x < 8000 : Bool), fun x => x + 1), [case_3, case_4]
-- )



-- end Benchmark
-- end Pipe
