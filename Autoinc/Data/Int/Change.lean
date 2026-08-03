module
public import Autoinc.Change
@[expose] public section

abbrev ΔInt := Int

instance IntChange : Change Int ΔInt where
  patch k Δk := k + Δk
  valid _ _ := True

@[simp, grind .] theorem IntChange.valid' {k : Int} {Δk : ΔInt} : k ⊢ Δk := by simp [Change.valid]
@[simp, grind .] theorem IntChange.patch' (k : Int) (Δk : ΔInt) : k ⨁ Δk = k + Δk := rfl

instance IntDifference : Difference Int ΔInt where
  diff x y := x - y
  diff_valid x y := by simp
  diff_correct x y := by simp; omega

@[simp, grind .] theorem IntDifference.diff_valid' (x y : Int) : y ⊢ (x ⊖ y : ΔInt) := by simp [Change.valid]
@[simp, grind .] theorem IntDifference.diff_correct' (x y : Int) : x ⊖ y = x - y := rfl
