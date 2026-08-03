module
@[expose] public section
class MonadSavepoint (m : Type → Type) [Monad m] where
  γ : Type
  save : m γ
  restore : γ → m Unit


instance : MonadSavepoint Id where
  γ := Unit
  save := pure ()
  restore _ := pure ()

namespace MonadSavepoint

variable [Monad m] [K : MonadSavepoint m]
instance : MonadSavepoint (ReaderT ρ m) where
  γ := K.γ
  save := K.save
  restore s := K.restore s

instance : MonadSavepoint (StateT σ m) where
  γ := σ × K.γ
  save := do
    let s ← get
    let innerS ← liftM save
    return (s, innerS)

  restore s := do
    K.restore s.2
    set s.1

end MonadSavepoint

open MonadSavepoint in
public class LawfulMonadSavepoint m [Monad m] [MonadSavepoint m] extends LawfulMonad m where
  save_ignore (p : m α) :
    (do let _ ← save; p) = p
  restore_erase (p : m α) (q : m β) :
    (do let s ← save; let _ ← p; restore s; q) = q

open LawfulMonadSavepoint MonadSavepoint in
section
local macro "mysimp" : tactic =>
  `(tactic| simp only [modifyGet, MonadStateOf.modifyGet, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.bind, pure, get, set, bind, getThe, liftM, MonadStateOf.get, ExceptT.bindCont, ExceptT.pure, ← bind_pure_comp,
     pure_bind, bind_assoc,
    seq_eq_bind_map, modify, StateT.bind, save, restore,
    save_ignore, restore_erase, StateT.pure, StateT.lift,
    StateT.get, StateT.set, ReaderT.bind, ExceptT.bindCont]
)

instance : LawfulMonadSavepoint Id where
  save_ignore _ := rfl
  restore_erase _ _ := rfl

variable [Monad m] [MonadSavepoint m] [LawfulMonadSavepoint m]



instance : LawfulMonadSavepoint (StateT σ m) where
  save_ignore p := by funext a ; mysimp
  restore_erase p q := by funext a; mysimp


instance : LawfulMonadSavepoint (ReaderT ρ m) where
  save_ignore p := by funext a; mysimp; apply save_ignore
  restore_erase p q := by funext a; mysimp; apply restore_erase


/-
**Note**: there is no lawful `MonadSavepoint` instance for ExceptT, since in the law `restore_erase`, a computation may fail before `restore`.

This means we cannot enclose the ExceptT in an abstract monad `m`.
-/



@[simp] theorem save_restore {α : Type} (q : m α) :
    (do let s ← save; restore s; q) = q := by
    simpa using restore_erase (m := m) (p := pure ()) (q := q)

end

/--
Putting `ExceptT` underneath `StateT` is incompatible with the savepoint law
used by rollback-based monadic differentials.

If an inner exception is thrown after saving, the outer state transformer cannot
run the subsequent `restore`. The law `restore_erase` would therefore force
`throw e = get`, which is impossible after running the state at `s`.
-/
theorem not_lawful_stateT_exceptT
    {σ ε : Type} (s : σ) (e : ε)
    [MonadSavepoint (StateT σ (ExceptT ε Id))] :
    ¬ LawfulMonadSavepoint (StateT σ (ExceptT ε Id)) := by
  intro h
  let M := StateT σ (ExceptT ε Id)
  have hLaw := LawfulMonadSavepoint.restore_erase
    (m := M)
    (p := (throw e : M Unit))
    (q := (get : M σ))
  have hDrop :
      (do
        let γ ← MonadSavepoint.save (m := M)
        let _ ← (throw e : M Unit)
        MonadSavepoint.restore γ
        (get : M σ)) =
      (do
        let _ ← MonadSavepoint.save (m := M)
        (throw e : M σ)) := by
    funext s₀
    simp [M, bind, StateT.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
      throw, throwThe, MonadExceptOf.throw, StateT.lift, pure]
  have hThrow := LawfulMonadSavepoint.save_ignore
    (m := M)
    (p := (throw e : M σ))
  have hEq : (throw e : M σ) = (get : M σ) := by
    rw [← hThrow]
    rw [← hDrop]
    exact hLaw
  have hRun := congrArg (fun x => ExceptT.run (StateT.run x s)) hEq
  simp [StateT.run, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, throw,
    throwThe, MonadExceptOf.throw, get, getThe, MonadStateOf.get, StateT.get,
    StateT.lift] at hRun
  change Except.error e = Except.ok (s, s) at hRun
  contradiction
