module

public import Autoinc.Change

@[expose] public section

class PartialDifference (T ΔT : Type) extends Change T ΔT where
  /-- (diff new old) function to compute the cha`nge between two values -/
  pdiff : T → T → ΔT
  compat : T → T → Prop
  compat_symm : ∀ {a b : T}, compat a b → compat b a
  pdiff_valid : ∀ {new old : T}, compat new old → old ⊢ pdiff new old
  pdiff_correct : ∀ {new old : T}, compat new old → old ⨁ pdiff new old = new

attribute [grind .] PartialDifference.pdiff_valid PartialDifference.compat_symm
attribute [simp, grind .] PartialDifference.pdiff_correct
