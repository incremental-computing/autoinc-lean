module
public import Autoinc.Change
public import Autoinc.Monad
public import Autoinc.Operator
public import Autoinc.Data.Bool.Change
namespace Not

variable (m : Type → Type) [ChangeMonad m]

@[simp] def op : Operator Bool Bool ΔBool ΔBool m where
  f b := pure b.not
  Δf := pure

variable [LawfulChangeMonad m]

private theorem valid : (op m).valid := by
  intro x dx h
  cases dx <;>
  simp only [Change.valid, op, map_pure, seq_pure] <;>
  grind only [LawfulChangeMonad]


private theorem correct : (op m).correct := by
  intro x dx h; cases dx <;> simp only [op, Change.patch, Bool.not_not, map_pure, seq_pure]


theorem spec : (op m).spec where
  valid := valid m
  correct := correct m

end Not
