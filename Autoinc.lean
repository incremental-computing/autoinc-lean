-- This module serves as the root of the `Autoinc` library.
-- Import modules here that should be built as part of the library.
module
public import Autoinc.Change
public import Autoinc.Monad
public import Autoinc.Lazy
public import Autoinc.Operator
public import Autoinc.Monads.Rollback
public import Autoinc.Monads.Savepoint
public import Autoinc.ChangeArrow
public import Autoinc.Data.Product.Change
public import Autoinc.Data.Seq.Operator
public import Autoinc.Partial
public import Autoinc.Data.Nat.Change
public import Autoinc.Data.List.Change
public import Autoinc.Combinator
public import Autoinc.Data.Option.Change
public import Autoinc.Data.Bool.Change
public import Autoinc.Data.Bool.Operator
public import Autoinc.Data.Nat.Operator
public import Autoinc.Data.Int.Change
public import Autoinc.Data.Int.Operator
public import Autoinc.Data.List.SeqTree
public import Autoinc.Data.List.Operator

public import Autoinc.Language.PartialChange
public import Autoinc.Language.StackUnstructured.StackUnstructured
public import Autoinc.Language.StackStructured.StackStructured



-- Stack overflow when importing `Mathlib.Data.Set.Basic`
-- import Autoinc.Data.Set.Change
-- import Autoinc.Data.Set.Operator
