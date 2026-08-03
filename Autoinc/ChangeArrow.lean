module
public import Autoinc.Monad
public import Autoinc.Operator
public import Autoinc.Monads.Rollback

@[expose] public section

/--
For computations that might "fail" (e.g., in the presence of the exception monad), it's no longer plausible to use the "applicative lifting"-way (e.g. (· ⨁ ·) <$> x <*> dx) to perform monadic patching.

The core reason is we cannot compare `f (x ⨁ dx)` with `f x ⨁ df dx` if the monad has the exception effect, such as in the case `f x` throws an error but `f (x ⨁ dx)` does not, the exception effect will drop the computation `df dx`.

Thus, we must generalize the change structure to handle patching morphisms (in our case, the Kleisli arrow).
-/
class ChangeArrow (α β Δα Δβ : Type) (m : Type → Type) [Monad m] where
  patchK : (α → m β) → (Δα → m Δβ) → (α → Δα → m β)
  validK : (α → m β) → (Δα → m Δβ) → (α → Δα → Prop)

open ChangeArrow

notation f "⨁ₖ" df => patchK f df
notation f "⊢ₖ" df => validK f df




instance [ChangeMonad m]: ChangeMonad (ExceptT ε m) where
  mprop mx :=
    ChangeMonad.mprop ( do
      match (←mx.run) with
      | .ok x => pure x
      | _ => pure False
    )


instance (priority := low)
    [ChangeMonad m] [Change β Δβ] :
    ChangeArrow α β Δα Δβ m where
  patchK f df x dx := (· ⨁ ·) <$> f x <*> df dx
  validK f df x dx :=
    ChangeMonad.mprop $ (· ⊢ ·) <$> f x <*> df dx

open MonadRollback ChangeMonad in
section
variable {α β Δα Δβ ε} [Change α Δα] [Change β Δβ]
variable {m} [ChangeMonad m] [MonadExceptOf ε m] [MonadRollback ε m] [MonadSavepoint m]
instance : ChangeArrow α β Δα Δβ (ExceptT ε m) where
  patchK f df x dx := rollback
    ((· ⨁ ·) <$> f x <*> df dx)
    (fun _ => f (x ⨁ dx))
  validK f df x dx : Prop := mprop $ rollback
    ((· ⊢ ·) <$> f x <*> df dx)
    (fun _ => return True)
end




/-
Any basic change structure can be expressed by `ChangeArrow`
-/
open ChangeMonad in
instance [Change β Δβ] : ChangeArrow α β Δα Δβ Id where
  patchK f df x dx := f x ⨁ df dx
  validK f df x dx := f x ⊢ df dx

/-
Based on `ChangeArrow`, we generalize the correctness of `Opeartor`
-/
open ChangeArrow
namespace Operator


variable (m : Type → Type) [Monad m]
variable {α β Δα Δβ : Type}
variable [Change α Δα]
variable [ChangeArrow α β Δα Δβ m]
variable (op : Operator α β Δα Δβ m)
variable (x : α) (dx : Δα)

abbrev arrow_correct' :=
  x ⊢ dx → op.f (x ⨁ dx) = (op.f ⨁ₖ op.Δf) x dx
abbrev arrow_correct := ∀ x dx, arrow_correct' m op x dx
abbrev arrow_valid' := x ⊢ dx → (op.f ⊢ₖ op.Δf) x dx
abbrev arrow_valid := ∀ x dx, arrow_valid' m op x dx
structure ArrowSpec where
  valid : op.arrow_valid
  correct : op.arrow_correct

end Operator
