module
public import Autoinc.Monads.Savepoint
@[expose] public section


class MonadRollback (ε : outParam Type) (m : Type → Type) [Monad m] [MonadExceptOf ε m] where
  rollback {α} : m α → (ε → m α) → m α
open MonadRollback


open MonadSavepoint in
instance [Monad m] [MonadSavepoint m] : MonadRollback ε (ExceptT ε m) where
  rollback {α} (a : ExceptT ε m α) (f : ε → ExceptT ε m α) : ExceptT ε m α := .mk do
    let s ← save
    match ← a with
    | .ok a => pure (.ok a)
    | .error e => restore s ; f e



open MonadRollback in
class LawfulMonadRollback (ε : Type) (m : Type → Type) [Monad m] [MonadExceptOf ε m] [MonadRollback ε m] where
  rollback_pure (a : α) (h : ε → m α) : rollback (pure a) h = pure a
  rollback_throw (e : ε) (h : ε → m α) : rollback (throw e) h = h e


open LawfulMonadSavepoint MonadSavepoint MonadRollback in
section
local macro "mysimp" : tactic =>
  `(tactic| simp only [modifyGet, MonadStateOf.modifyGet, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, ExceptT.bind, pure, get, set, bind, getThe, liftM, MonadStateOf.get, ExceptT.bindCont, ExceptT.pure, ← bind_pure_comp,
     pure_bind, bind_assoc,
    seq_eq_bind_map, modify, StateT.bind, save, restore,
    save_ignore, restore_erase, StateT.pure, StateT.lift,
    StateT.get, StateT.set, ReaderT.bind, ExceptT.bindCont, rollback, MonadExceptOf.throw, throw, throwThe, save_restore]
)

open MonadRollback in
instance [Monad m] [MonadSavepoint m] [LawfulMonadSavepoint m]  : LawfulMonadRollback ε (ExceptT ε m) where
  rollback_pure a h := by mysimp
  rollback_throw e h := by mysimp





@[simp] theorem MonadRollback.throw_throw [Monad m] [MonadSavepoint m] [LawfulMonadSavepoint m] (headError : ε) :
  MonadRollback.rollback
          (ε := ε) (m := ExceptT ε m)
          (throw headError : ExceptT ε m α)
          (fun _ => (throw headError : ExceptT ε m α))
        =
        (throw headError : ExceptT ε m α) :=
    by
          simpa using
            LawfulMonadRollback.rollback_throw
              (m := ExceptT ε m) (ε := ε)
              (α := α)
              headError
              (fun _ => (throw headError : ExceptT ε m α))
