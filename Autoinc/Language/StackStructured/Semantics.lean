module
public import Autoinc.Language.StackStructured.Syntax
public import Autoinc.Language.StackStructured.Trace
public import Autoinc.Language.StackStructured.Typing
public import Autoinc.Language.StackStructured.Values
public import Autoinc.Language.StackStructured.Step
public import Autoinc.Data.Nat.Change
public import Autoinc.Data.Int.Change
public import Autoinc.Data.Int.Operator
public import Batteries.Data.List

@[expose] public section

open Instruction
open Std
open ValueType Value ΔValue

section Initialization

variable {Tr : Type} [Trace Tr]

inductive Result where
| done (s : Stack) (σ : QStore)
| br (levels : Nat) (s : Stack) (σ : QStore)

open Result

@[grind] inductive Run : Point → Tr → DiffCache Tr → QStore → Stack → Result → DiffCache Tr → Prop where
| terminate p tr ch σ s :
    p.inst? = none →
    Run p tr ch σ s (done s σ) ch
| step p tr σ1 σ2 s1 s2 ch1 ch2 ch3 :
    p.isStep →
    Step p tr ch1 σ1 s1 s2 σ2 ch2 →
    Run p.step (Trace.next tr) ch2  σ2 s2 r ch3 →
    Run p tr ch1 σ1 s1 r ch3

| block_done b p tr σ1 σ2 s1 s2 ch1 ch2 ch3 :
    p.inst? = some (block b _ _) →
    Run (p.enter b) (Trace.enter tr) ch1 σ1 s1 (done s2 σ2) ch2 →
    Run p.step (Trace.next tr) ch2 σ2 s2 r ch3 →
    Run p tr ch1 σ1 s1 r (ch3.insert tr (CacheEntry.done s2 σ2))
| block_break b p tr σ1 σ2 s1 s2 ch1 ch2 ch3 :
    p.inst? = some (block b _ _) →
    Run (p.enter b) (Trace.enter tr) ch1 σ1 s1 (br 0 s2 σ2) ch2 →
    Run p.step (Trace.next tr) ch2 σ2 s2 r ch3 →
    Run p tr ch1 σ1 s1 r (ch3.insert tr (CacheEntry.done s2 σ2))
| block_escalate b p tr σ1 σ2 s1 s2 ch1 ch2 n :
    p.inst? = some (block b _ _) →
    Run (p.enter b) (Trace.enter tr) ch1 σ1 s1 (br (n + 1) s2 σ2) ch2 →
    Run p tr ch1 σ1 s1 (br n s2 σ2) (ch2.insert tr (CacheEntry.escalate))

| loop_done b p tr σ1 σ2 s1 s2 ch1 ch2 ch3 r :
    p.inst? = some (loop b _ _) →
    ¬ p.looping →
    Run p.loop (Trace.iter tr) ch1 σ1 s1 (done s2 σ2) ch2 →
    Run p.step (Trace.next tr) ch2 σ2 s2 r ch3 →
    Run p tr ch1 σ1 s1 r
      (ch3.insert tr (CacheEntry.done s2 σ2))
| loop_escalate b p tr σ1 σ2 s1 s2 ch1 ch2 n :
    p.inst? = some (loop b _ _) →
    ¬ p.looping →
    Run p.loop (Trace.iter tr) ch1 σ1 s1 (br (n + 1) s2 σ2) ch2 →
    Run p tr ch1 σ1 s1 (br n s2 σ2)
      (ch2.insert tr (CacheEntry.escalate))

| iter_done b p tr σ1 σ2 s1 s2 ch1 ch2 :
    p.inst? = some (loop b _ _) →
    p.looping →
    Run (p.enter b) (Trace.enter tr) ch1 σ1 s1 (done s2 σ2) ch2 →
    Run p tr ch1 σ1 s1 (done s2 σ2) (ch2.insert tr CacheEntry.iter_stop)
| iter_escalate b p tr σ1 σ2 s1 s2 ch1 ch2 n :
    p.inst? = some (loop b _ _) →
    p.looping →
    Run (p.enter b) (Trace.enter tr) ch1 σ1 s1 (br (n + 1) s2 σ2) ch2 →
    Run p tr ch1 σ1 s1 (br (n + 1) s2 σ2) (ch2.insert tr CacheEntry.iter_stop)
| iter_cont b p tr σ1 σ2 s1 s2 ch1 ch2 ch3 r2 :
    p.inst? = some (loop b _ _) →
    p.looping →
    Run (p.enter b) (Trace.enter tr) ch1 σ1 s1 (br 0 s2 σ2) ch2 →
    Run p (Trace.iter tr) ch2 σ2 s2 r2 ch3 →
    Run p tr ch1 σ1 s1 r2 (ch3.insert tr (CacheEntry.iter_cont s2 σ2))

| jump p tr σ1 s1 ch1 levels :
    p.inst? = some (jump levels) →
    Run p tr ch1 σ1 s1 (br levels s1 σ1) ch1
| jump_if_true p tr σ1 s1 ch1 levels :
    p.inst? = some (jump_if levels) →
    Run p tr ch1 σ1 (vbool true::s1) (br levels s1 σ1)
      (ch1.insert tr (CacheEntry.jump_if_true σ1 s1))
| jump_if_false p tr σ1 s1 ch1 ch2 levels r :
    p.inst? = some (jump_if levels) →
    Run p.step (Trace.next tr) ch1 σ1 s1 r ch2 →
    Run p tr ch1 σ1 (vbool false::s1) r
      (ch2.insert tr (CacheEntry.jump_if_false σ1 s1))


end Initialization

section Differential

variable {Tr : Type} [Trace Tr]

inductive ΔResult where
| update (Δs : ΔStack) (Δσ : ΔQStore)
| repl (r : Result)

open Result
open ΔResult

@[simp, grind] def Result.compat new old :=
  match new, old with
  | done s1 σ1, done s2 σ2
  | done s1 σ1, br 0  s2 σ2
  | br 0 s1 σ1, done s2 σ2 => PartialDifference.compat ΔStack s1 s2 ∧ PartialDifference.compat ΔQStore σ1 σ2
  | done _ _, br (_ + 1) _ _
  | br (_ + 1) _ _, done _ _ => True
  | br n s1 σ1, br m s2 σ2 =>
    if n = m then
      PartialDifference.compat ΔStack s1 s2 ∧ PartialDifference.compat ΔQStore σ1 σ2
    else
      True

theorem Result.compat_symm {new old : Result} :
  new.compat old → old.compat new :=
    match new, old with
    | done s1 σ1, done s2 σ2 => by simp; intros; split_ands <;> apply PartialDifference.compat_symm <;> assumption
    | done s1 σ1, br levels s2 σ2
    | br levels s1 σ1, done s2 σ2 => by cases levels <;> simp; intros; split_ands <;> apply PartialDifference.compat_symm <;> assumption
    | br n s1 σ1, br m s2 σ2 =>
      if h : n = m then
        by simp_all; intros; split_ands <;> apply PartialDifference.compat_symm <;> assumption
      else
        by simp_all; intro h'; symm at h'; contradiction

def Result.valid (r : Result) (d : ΔResult) :=
  match r, d with
  | done s σ, update Δs Δσ
  | br _ s σ, update Δs Δσ => s ⊢ Δs ∧ σ ⊢ Δσ
  | r, repl r' => r.compat r'

instance : Change Result ΔResult where
  patch r d := match r, d with
  | done s σ, update Δs Δσ => done (s ⨁ Δs) (σ ⨁ Δσ)
  | br n s σ, update Δs Δσ => br n (s ⨁ Δs) (σ ⨁ Δσ)
  | _, repl r => r
  valid r d := r.valid d

@[simp] theorem Result.patch_done {s σ Δs Δσ} :
  (done s σ) ⨁ (update Δs Δσ) = done (s ⨁ Δs) (σ ⨁ Δσ) := rfl
@[simp] theorem Result.patch_br {n s σ Δs Δσ} :
  (br n s σ) ⨁ (update Δs Δσ) = br n (s ⨁ Δs) (σ ⨁ Δσ) := rfl
@[simp] theorem Result.patch_repl {r r' : Result} :
  r ⨁ repl r' = r' := by cases r <;> rfl

@[simp, grind .] theorem Result.valid_done {s σ Δs Δσ} :
  (done s σ) ⊢ (update Δs Δσ) ↔ s ⊢ Δs ∧ σ ⊢ Δσ := by simp [Change.valid, Result.valid]
@[simp, grind .] theorem Result.valid_br {n s σ Δs Δσ} :
  (br n s σ) ⊢ (update Δs Δσ) ↔ s ⊢ Δs ∧ σ ⊢ Δσ := by simp [Change.valid, Result.valid]


def ΔResult.diff new old := match new, old with
  | done s1 σ1, done s2 σ2 => update (PartialDifference.pdiff s1 s2) (PartialDifference.pdiff σ1 σ2)
  | done s1 σ1, br _ _ _ => repl $ done s1 σ1
  | br levels s1 σ1, done _ _ => repl $ br levels s1 σ1
  | br n s1 σ1, br m s2 σ2 =>
    if n = m then
      update (PartialDifference.pdiff s1 s2) (PartialDifference.pdiff σ1 σ2)
    else
      repl $ br n s1 σ1

@[grind] inductive ΔRun : Point → Tr → DiffCache Tr →  ΔQStore → ΔStack → ΔResult → DiffCache Tr → Prop where
| terminate p tr Δσ Δs :
    p.inst? = none →
    ΔRun p tr ch Δσ Δs (update Δs Δσ) ch
| step p tr Δσ1 Δσ2 Δs1 Δs2 Δr :
    ΔStep p tr ch1 Δσ1 Δs1 Δs2 Δσ2 ch2 →
    ΔRun p.step (Trace.next tr) ch2 Δσ2 Δs2 Δr ch3 →
    ΔRun p tr ch1 Δσ1 Δs1 Δr ch3

| jump p tr Δσ1 Δs1 levels :
    p.inst? = some (jump levels) →
    ΔRun p tr ch1 Δσ1 Δs1 (update Δs1 Δσ1) ch1
| jump_if_true_noc p tr Δσ1 Δs1 levels :
    p.inst? = some (jump_if levels) →
    ch1[tr]? = some (CacheEntry.jump_if_true σ stk) →
    ΔRun p tr ch1 Δσ1 (Δbool ΔBool.noc::Δs1) (update Δs1 Δσ1)
      (ch1.insert tr (CacheEntry.jump_if_true (σ ⨁ Δσ1) (stk ⨁ Δs1)))
| jump_if_true_flip p tr Δσ1 Δs1 levels r :
    p.inst? = some (jump_if levels) →
    ch1[tr]? = some (CacheEntry.jump_if_true σ stk) →
    Run p.step (Trace.next tr) ch1 (σ ⨁ Δσ1) (stk ⨁ Δs1) r ch2 →
    ΔRun p tr ch1 Δσ1 (Δbool ΔBool.flip::Δs1) (repl r)
      (ch2.insert tr (CacheEntry.jump_if_false (σ ⨁ Δσ1) (stk ⨁ Δs1)))
| jump_if_false_noc p tr Δσ1 Δs1 levels Δr :
    p.inst? = some (jump_if levels) →
    ch1[tr]? = some (CacheEntry.jump_if_false σ stk) →
    ΔRun p.step (Trace.next tr) ch1 Δσ1 Δs1 Δr ch2 →
    ΔRun p tr ch1 Δσ1 (Δbool ΔBool.noc::Δs1) Δr
      (ch2.insert tr (CacheEntry.jump_if_false (σ ⨁ Δσ1) (stk ⨁ Δs1)))
| jump_if_false_flip p tr Δσ1 Δs1 levels :
    p.inst? = some (jump_if levels) →
    ch1[tr]? = some (CacheEntry.jump_if_false σ stk) →
    ΔRun p tr ch1 Δσ1 (Δbool ΔBool.flip::Δs1) (repl $ br levels (stk ⨁ Δs1) (σ ⨁ Δσ1))
      (ch1.insert tr (CacheEntry.jump_if_true (σ ⨁ Δσ1) (stk ⨁ Δs1)))

| block_done_Δdone b p tr Δσ1 Δσ2 Δs1 Δs2 Δr :
    p.inst? = some (block b _ _) →
    ch1[tr]? = some (CacheEntry.done s_old σ_old) →
    ΔRun (p.enter b) (Trace.enter tr) ch1 Δσ1 Δs1 (update Δs2 Δσ2) ch2 →
    ΔRun p.step (Trace.next tr) ch2 Δσ2 Δs2 Δr ch3 →
    ΔRun p tr ch1 Δσ1 Δs1 Δr
      (ch3.insert tr (CacheEntry.done (s_old ⨁ Δs2) (σ_old ⨁ Δσ2)))
| block_done_done b p tr Δσ1 Δs1 Δr :
    p.inst? = some (block b _ _) →
    ch1[tr]? = some (CacheEntry.done s_old σ_old) →
    ΔRun (p.enter b) (Trace.enter tr) ch1 Δσ1 Δs1 (repl $ done s2 σ2) ch2 →
    ΔRun p.step (Trace.next tr) ch2 (PartialDifference.pdiff σ2 σ_old) (PartialDifference.pdiff s2 s_old) Δr ch3 →
    ΔRun p tr ch1 Δσ1 Δs1 Δr
      (ch3.insert tr (CacheEntry.done s2 σ2))
| block_done_break b p tr Δσ1 Δs1 Δr :
    p.inst? = some (block b _ _) →
    ch1[tr]? = some (CacheEntry.done s_old σ_old) →
    ΔRun (p.enter b) (Trace.enter tr) ch1 Δσ1 Δs1 (repl $ br 0 s2 σ2) ch2 →
    ΔRun p.step (Trace.next tr) ch2 (PartialDifference.pdiff σ2 σ_old) (PartialDifference.pdiff s2 s_old) Δr ch3 →
    ΔRun p tr ch1 Δσ1 Δs1 Δr
      (ch3.insert tr (CacheEntry.done s2 σ2))
| block_escalate b p tr Δσ1 Δs1 :
    p.inst? = some (block b _ _) →
    ΔRun (p.enter b) (Trace.enter tr) ch1 Δσ1 Δs1 (repl $ br (levels + 1) s2 σ2) ch2 →
    ΔRun p tr ch1 Δσ1 Δs1 (repl $ br levels s2 σ2)
      (ch2.insert tr CacheEntry.escalate)

| block_escalate_Δbreak b p tr Δσ1 Δs1 :
    p.inst? = some (block b _ _) →
    ch1[tr]? = some (CacheEntry.escalate) →
    ΔRun (p.enter b) (Trace.enter tr) ch1 Δσ1 Δs1 (update Δs2 Δσ2) ch2 →
    ΔRun p tr ch1 Δσ1 Δs1 (update Δs2 Δσ2) ch2
| block_escalate_done b p tr Δσ1 Δs1 :
    p.inst? = some (block b _ _) →
    ch1[tr]? = some (CacheEntry.escalate) →
    ΔRun (p.enter b) (Trace.enter tr) ch1 Δσ1 Δs1 (repl $ done s2 σ2) ch2 →
    Run p.step (Trace.next tr) ch2 σ2 s2 r ch3 →
    ΔRun p tr ch1 Δσ1 Δs1 (repl r)
      (ch3.insert tr (CacheEntry.done s2 σ2))
| block_escalate_break b p tr Δσ1 Δs1 :
    p.inst? = some (block b _ _) →
    ch1[tr]? = some (CacheEntry.escalate) →
    ΔRun (p.enter b) (Trace.enter tr) ch1 Δσ1 Δs1 (repl $ br 0 s2 σ2) ch2 →
    Run p.step (Trace.next tr) ch2 σ2 s2 r ch3 →
    ΔRun p tr ch1 Δσ1 Δs1 (repl r)
      (ch3.insert tr (CacheEntry.done s2 σ2))

| loop_done_Δdone b p tr Δσ1 Δs1 Δr :
    p.inst? = some (loop b _ _) →
    ¬ p.looping →
    ch1[tr]? = some (CacheEntry.done s2 σ2) →
    ΔRun p.loop (Trace.iter tr) ch1 Δσ1 Δs1 (update Δs2 Δσ2) ch2 →
    ΔRun p.step (Trace.next tr) ch2 Δσ2 Δs2 Δr ch3 →
    ΔRun p tr ch1 Δσ1 Δs1 Δr
      (ch3.insert tr (CacheEntry.done (s2 ⨁ Δs2) (σ2 ⨁ Δσ2)))
| loop_done_done b p tr Δσ1 Δs1 Δr :
    p.inst? = some (loop b _ _) →
    ¬ p.looping →
    ch1[tr]? = some (CacheEntry.done s_old σ_old) →
    ΔRun p.loop (Trace.iter tr) ch1 Δσ1 Δs1 (repl $ done s2 σ2) ch2 →
    ΔRun p.step (Trace.next tr) ch2 (PartialDifference.pdiff σ2 σ_old) (PartialDifference.pdiff s2 s_old) Δr ch3 →
    ΔRun p tr ch1 Δσ1 Δs1 Δr
      (ch3.insert tr (CacheEntry.done s2 σ2))
| loop_escalate b p tr Δσ1 Δs1 :
    p.inst? = some (loop b _ _) →
    ¬ p.looping →
    ΔRun p.loop (Trace.iter tr) ch1 Δσ1 Δs1 (repl $ br (levels + 1) s2 σ2) ch2 →
    ΔRun p tr ch1 Δσ1 Δs1 (repl $ br levels s2 σ2)
      (ch2.insert tr (CacheEntry.escalate))

| loop_escalate_Δbr b p tr Δσ1 Δs1 :
    p.inst? = some (loop b _ _) →
    ¬ p.looping →
    ch1[tr]? = some (CacheEntry.escalate) →
    ΔRun p.loop (Trace.iter tr) ch1 Δσ1 Δs1 (update Δs2 Δσ2) ch2 →
    ΔRun p tr ch1 Δσ1 Δs1 (update Δs2 Δσ2) ch2
| loop_escalate_done b p tr Δσ1 Δs1 :
    p.inst? = some (loop b _ _) →
    ¬ p.looping →
    ch1[tr]? = some (CacheEntry.escalate) →
    ΔRun p.loop (Trace.iter tr) ch1 Δσ1 Δs1 (repl $ done s2 σ2) ch2 →
    Run p.step (Trace.next tr) ch2 σ2 s2 r ch3 →
    ΔRun p tr ch1 Δσ1 Δs1 (repl r)
      (ch3.insert tr (CacheEntry.done s2 σ2))

| iter_stop_Δstop b p tr Δσ1 Δσ2 Δs1 Δs2 :
    p.inst? = some (loop b _ _) →
    p.looping →
    ch1[tr]? = some CacheEntry.iter_stop →
    ΔRun (p.enter b) (Trace.enter tr) ch1 Δσ1 Δs1 (update Δs2 Δσ2) ch2 →
    ΔRun p tr ch1 Δσ1 Δs1 (update Δs2 Δσ2) ch2
| iter_done b p tr Δσ1 Δs1 :
    p.inst? = some (loop b _ _) →
    p.looping →
    ΔRun (p.enter b) (Trace.enter tr) ch1 Δσ1 Δs1 (repl (done s2 σ2)) ch2 →
    ΔRun p tr ch1 Δσ1 Δs1 (repl (done s2 σ2))
      (ch2.insert tr CacheEntry.iter_stop)
| iter_stop_iter b p tr Δσ1 Δs1 :
    p.inst? = some (loop b _ _) →
    p.looping →
    ch1[tr]? = some CacheEntry.iter_stop →
    ΔRun (p.enter b) (Trace.enter tr) ch1 Δσ1 Δs1 (repl (br 0 s2 σ2)) ch2 →
    Run p (Trace.iter tr) ch2 σ2 s2 r ch3 →
    ΔRun p tr ch1 Δσ1 Δs1 (repl r)
      (ch3.insert tr (CacheEntry.iter_cont s2 σ2))
| iter_escalate b p tr Δσ1 Δs1 :
    p.inst? = some (loop b _ _) →
    p.looping →
    ΔRun (p.enter b) (Trace.enter tr) ch1 Δσ1 Δs1 (repl (br (levels + 1) s2 σ2)) ch2 →
    ΔRun p tr ch1 Δσ1 Δs1 (repl (br (levels + 1) s2 σ2))
      (ch2.insert tr (CacheEntry.iter_stop))

| iter_cont_Δcont b p tr Δσ1 Δs1 Δr :
    p.inst? = some (loop b _ _) →
    p.looping →
    ch1[tr]? = some (CacheEntry.iter_cont s_old σ_old) →
    ΔRun (p.enter b) (Trace.enter tr) ch1 Δσ1 Δs1 (update Δs2 Δσ2) ch2 →
    ΔRun p (Trace.iter tr) ch2 Δσ2 Δs2 Δr ch3 →
    ΔRun p tr ch1 Δσ1 Δs1 Δr
      (ch3.insert tr (CacheEntry.iter_cont (s_old ⨁ Δs2) (σ_old ⨁ Δσ2)))
| iter_cont_cont b p tr Δσ1 Δs1 Δr :
    p.inst? = some (loop b _ _) →
    p.looping →
    ch1[tr]? = some (CacheEntry.iter_cont s_old σ_old) →
    ΔRun (p.enter b) (Trace.enter tr) ch1 Δσ1 Δs1 (repl (br 0 s2 σ2)) ch2 →
    ΔRun p (Trace.iter tr) ch2 (PartialDifference.pdiff σ2 σ_old) (PartialDifference.pdiff s2 s_old) Δr ch3 →
    ΔRun p tr ch1 Δσ1 Δs1 Δr
      (ch3.insert tr (CacheEntry.iter_cont s2 σ2))


end Differential

section Run_Properties

variable {Tr : Type} [LawfulTrace Tr]

section Inversion

theorem Run.terminate_eq {tr : Tr}
  (h_pc : p.inst? = none)
  (h_run : Run p tr ch0 σ0 s0 r ch1)
  : r = Result.done s0 σ0 ∧ ch1 = ch0
  := by cases h_run <;> simp_all
theorem Run.step_inv {tr : Tr}
  (h_pc : p.isStep)
  (h_run : Run p tr ch0 σ0 s0 r ch2)
  : exists σ1 s1 ch1,
      Step p tr ch0 σ0 s0 s1 σ1 ch1
      ∧ Run p.step (Trace.next tr) ch1 σ1 s1 r ch2
  := by cases h_run with
    | step _ _ _ σ1 _ s1 _ ch1 _ _ h_s h_r => exact ⟨σ1, s1, ch1, h_s, h_r⟩
    | _ => simp_all
theorem Run.block_inv {tr : Tr}
  (h_pc : p.inst? = some (Instruction.block b stkIn stkOut))
  (h_run : Run p tr ch0 σ0 s0 r ch2)
  :   (exists levels s2 σ2 ch2',
        Run (p.enter b) (Trace.enter tr) ch0 σ0 s0 (Result.br (levels + 1) s2 σ2) ch2'
        ∧ r = Result.br levels s2 σ2
        ∧ ch2 = ch2'.insert tr (CacheEntry.escalate))
    ∨ (exists σ1 s1 ch1 ch2',
        (Run (p.enter b) (Trace.enter tr) ch0 σ0 s0 (Result.done s1 σ1) ch1 ∨ Run (p.enter b) (Trace.enter tr) ch0 σ0 s0 (Result.br 0 s1 σ1) ch1)
        ∧ Run p.step (Trace.next tr) ch1 σ1 s1 r ch2'
        ∧ ch2 = ch2'.insert tr (CacheEntry.done s1 σ1))
  := by grind
theorem Run.block_inv_done {tr : Tr}
  (h_pc : p.inst? = some (Instruction.block b stkIn stkOut))
  (h_run : Run p tr ch0 σ0 s0 r ch2)
  (h_ch : ch2[tr]? = some (CacheEntry.done s1 σ1))
  : (exists ch1 ch2',
        (Run (p.enter b) (Trace.enter tr) ch0 σ0 s0 (Result.done s1 σ1) ch1 ∨ Run (p.enter b) (Trace.enter tr) ch0 σ0 s0 (Result.br 0 s1 σ1) ch1)
        ∧ Run p.step (Trace.next tr) ch1 σ1 s1 r ch2'
        ∧ ch2 = ch2'.insert tr (CacheEntry.done s1 σ1))
  := by
  rcases Run.block_inv h_pc h_run with ⟨levels, s2, σ2, ch2'', h1, h2, h3⟩ | ⟨σ1', s1', ch1, ch2', h1, h2, h3⟩ <;> subst_vars
  · simp at h_ch
  · simp at h_ch; cases h_ch ; subst_vars
    exists ch1, ch2'
theorem Run.block_inv_escalate {tr : Tr}
  (h_pc : p.inst? = some (Instruction.block b stkIn stkOut))
  (h_run : Run p tr ch0 σ0 s0 r ch2)
  (h_ch : ch2[tr]? = some (CacheEntry.escalate))
  : (exists levels s2 σ2 ch2',
        Run (p.enter b) (Trace.enter tr) ch0 σ0 s0 (Result.br (levels + 1) s2 σ2) ch2'
        ∧ r = Result.br levels s2 σ2
        ∧ ch2 = ch2'.insert tr (CacheEntry.escalate))
  := by
  rcases Run.block_inv h_pc h_run with ⟨levels, s2, σ2, ch2'', h1, h2, h3⟩ | ⟨σ1', s1', ch1, ch2', h1, h2, h3⟩ <;> subst_vars
  · exists levels, s2, σ2, ch2''
  · simp at h_ch

theorem Run.block_done_inv {tr : Tr}
  (h_pc : p.inst? = some (Instruction.block b stkIn stkOut))
  (h_run : Run p tr ch0 σ0 s0 (Result.done s2 σ2) ch2)
  : exists σ1 s1 ch1 ch2',
    (Run (p.enter b) (Trace.enter tr) ch0 σ0 s0 (Result.done s1 σ1) ch1 ∨ Run (p.enter b) (Trace.enter tr) ch0 σ0 s0 (Result.br 0 s1 σ1) ch1)
    ∧ Run p.step (Trace.next tr) ch1 σ1 s1 (Result.done s2 σ2) ch2'
    ∧ ch2 = ch2'.insert tr (CacheEntry.done s1 σ1)
  := by grind
theorem Run.block_escalate_inv {tr : Tr}
  (h_pc : p.inst? = some (Instruction.block b stkIn stkOut))
  (h_run : Run p tr ch0 σ0 s0 (Result.br levels s2 σ2) ch2)
  :   (exists ch2',
        Run (p.enter b) (Trace.enter tr) ch0 σ0 s0 (Result.br (levels + 1) s2 σ2) ch2'
        ∧ ch2 = ch2'.insert tr (CacheEntry.escalate))
    ∨ (exists σ1 s1 ch1 ch2',
        (Run (p.enter b) (Trace.enter tr) ch0 σ0 s0 (Result.done s1 σ1) ch1 ∨ Run (p.enter b) (Trace.enter tr) ch0 σ0 s0 (Result.br 0 s1 σ1) ch1)
        ∧ Run p.step (Trace.next tr) ch1 σ1 s1 (Result.br levels s2 σ2) ch2'
        ∧ ch2 = ch2'.insert tr (CacheEntry.done s1 σ1))
  := by grind
theorem Run.loop_not_looping_inv {tr : Tr}
  (h_pc : p.inst? = some (Instruction.loop b stkIn stkOut))
  (h_looping : ¬ p.looping)
  (h_run : Run p tr ch0 σ0 s0 r ch2)
  :   (exists levels s2 σ2 ch2',
        Run p.loop (Trace.iter tr) ch0 σ0 s0 (Result.br (levels + 1) s2 σ2) ch2'
        ∧ r = Result.br levels s2 σ2
        ∧ ch2 = ch2'.insert tr (CacheEntry.escalate))
    ∨ (exists σ1 s1 ch1 ch2',
        Run p.loop (Trace.iter tr) ch0 σ0 s0 (Result.done s1 σ1) ch1
        ∧ Run p.step (Trace.next tr) ch1 σ1 s1 r ch2'
        ∧ ch2 = ch2'.insert tr (CacheEntry.done s1 σ1))
  := by grind
theorem Run.loop_not_looping_inv_escalate {tr : Tr}
  (h_pc : p.inst? = some (Instruction.loop b stkIn stkOut))
  (h_looping : ¬ p.looping)
  (h_run : Run p tr ch0 σ0 s0 r ch2)
  (h_ch : ch2[tr]? = some CacheEntry.escalate)
  :   (exists levels s2 σ2 ch2',
        Run p.loop (Trace.iter tr) ch0 σ0 s0 (Result.br (levels + 1) s2 σ2) ch2'
        ∧ r = Result.br levels s2 σ2
        ∧ ch2 = ch2'.insert tr (CacheEntry.escalate))
  := by
  rcases Run.loop_not_looping_inv h_pc h_looping h_run with
    ⟨levels, σ2', s2', ch2'', h1, h2, h3⟩ | ⟨σ1, s1, ch1'', ch2'', h1, h2, h3⟩ <;> subst_vars
  · exists levels, σ2', s2', ch2''
  · simp at h_ch
theorem Run.loop_not_looping_inv_done {tr : Tr}
  (h_pc : p.inst? = some (Instruction.loop b stkIn stkOut))
  (h_looping : ¬ p.looping)
  (h_run : Run p tr ch0 σ0 s0 r ch2)
  (h_ch : ch2[tr]? = some (CacheEntry.done s1 σ1))
  :   (exists ch1 ch2',
        Run p.loop (Trace.iter tr) ch0 σ0 s0 (Result.done s1 σ1) ch1
        ∧ Run p.step (Trace.next tr) ch1 σ1 s1 r ch2'
        ∧ ch2 = ch2'.insert tr (CacheEntry.done s1 σ1))
  := by
  rcases Run.loop_not_looping_inv h_pc h_looping h_run with
    ⟨levels, σ2', s2', ch2'', h1, h2, h3⟩ | ⟨σ1, s1, ch1'', ch2'', h1, h2, h3⟩ <;> subst_vars
  · simp at h_ch
  · simp at h_ch; cases h_ch ; subst_vars
    exists ch1'', ch2''
theorem Run.loop_looping_inv {tr : Tr}
  (h_pc : p.inst? = some (Instruction.loop b stkIn stkOut))
  (h_looping : p.looping)
  (h_run : Run p tr ch0 σ0 s0 r ch2)
  :   (exists levels s2 σ2 ch1,
        Run (p.enter b) (Trace.enter tr) ch0 σ0 s0 (Result.br (levels + 1) s2 σ2) ch1
        ∧ r = Result.br (levels + 1) s2 σ2
        ∧ ch2 = ch1.insert tr (CacheEntry.iter_stop))
    ∨ (exists s2 σ2 ch1 ch1',
        Run (p.enter b) (Trace.enter tr) ch0 σ0 s0 (Result.br 0 s2 σ2) ch1
        ∧ Run p (Trace.iter tr) ch1 σ2 s2 r ch1'
        ∧ ch2 = ch1'.insert tr (CacheEntry.iter_cont s2 σ2))
    ∨ (exists σ1 s1 ch1,
        Run (p.enter b) (Trace.enter tr) ch0 σ0 s0 (Result.done s1 σ1) ch1
        ∧ r = (Result.done s1 σ1)
        ∧ ch2 = ch1.insert tr CacheEntry.iter_stop)
  := by grind
theorem Run.loop_looping_inv_iter_cont {tr : Tr}
  (h_pc : p.inst? = some (Instruction.loop b stkIn stkOut))
  (h_looping : p.looping)
  (h_run : Run p tr ch0 σ0 s0 r ch2)
  (h_ch : ch2[tr]? = some (CacheEntry.iter_cont s2 σ2))
  :   (exists ch1 ch1',
        Run (p.enter b) (Trace.enter tr) ch0 σ0 s0 (Result.br 0 s2 σ2) ch1
        ∧ Run p (Trace.iter tr) ch1 σ2 s2 r ch1'
        ∧ ch2 = ch1'.insert tr (CacheEntry.iter_cont s2 σ2))
  := by
  rcases Run.loop_looping_inv h_pc h_looping h_run with
    ⟨levels, s2, σ2, ch2'', h1, h2, h3⟩ | (⟨s2, σ2, ch1'', ch2'', h1, h2, h3⟩ | ⟨σ1, s1, ch1'', h1, h2, h3⟩) <;> subst_vars
  · simp at h_ch
  · exists ch1'', ch2''; simp_all
  · simp at h_ch
theorem Run.loop_looping_inv_iter_stop {tr : Tr}
  (h_pc : p.inst? = some (Instruction.loop b stkIn stkOut))
  (h_looping : p.looping)
  (h_run : Run p tr ch0 σ0 s0 r ch2)
  (h_ch : ch2[tr]? = some (CacheEntry.iter_stop))
  :   (exists levels s2 σ2 ch1,
        Run (p.enter b) (Trace.enter tr) ch0 σ0 s0 (Result.br (levels + 1) s2 σ2) ch1
        ∧ r = Result.br (levels + 1) s2 σ2
        ∧ ch2 = ch1.insert tr (CacheEntry.iter_stop))
    ∨ (exists σ1 s1 ch1,
        Run (p.enter b) (Trace.enter tr) ch0 σ0 s0 (Result.done s1 σ1) ch1
        ∧ r = (Result.done s1 σ1)
        ∧ ch2 = ch1.insert tr CacheEntry.iter_stop)
  := by
  rcases Run.loop_looping_inv h_pc h_looping h_run with
    ⟨levels, s2, σ2, ch2'', h1, h2, h3⟩ | (⟨s2, σ2, ch1'', ch2'', h1, h2, h3⟩ | ⟨σ1, s1, ch1'', h1, h2, h3⟩) <;> subst_vars
  · left; exists levels, s2, σ2, ch2''
  · simp at h_ch
  · right; exists σ1, s1, ch1''

theorem Run.jump_inv {tr : Tr}
  (h_pc : p.inst? = some (Instruction.jump levels))
  (h_run : Run p tr ch0 σ0 s0 r ch1)
  : r = Result.br levels s0 σ0 ∧ ch1 = ch0
  := by cases h_run <;> simp_all
theorem Run.jump_if_true_inv {tr : Tr}
  (h_pc : p.inst? = some (Instruction.jump_if levels))
  (h_run : Run p tr ch0 σ0 (Value.vbool true::s0) r ch1)
  : r = Result.br levels s0 σ0 ∧ ch1 = ch0.insert tr (CacheEntry.jump_if_true σ0 s0)
  := by cases h_run <;> simp_all
theorem Run.jump_if_false_inv {tr : Tr}
  (h_pc : p.inst? = some (Instruction.jump_if levels))
  (h_run : Run p tr ch0 σ0 (Value.vbool false::s0) r ch1)
  : exists ch2,
      Run p.step (Trace.next tr) ch0 σ0 s0 r ch2
      ∧ ch1 = ch2.insert tr (CacheEntry.jump_if_false σ0 s0)
  := by cases h_run with
    | jump_if_false _ _ _ _ _ ch2 _ _ _ h_s => exact ⟨ch2, h_s, rfl⟩
    | _ => simp_all
theorem Run.jump_if_true_inv_cache {tr : Tr}
  (h_pc : p.inst? = some (Instruction.jump_if levels))
  (h_run : Run p tr ch0 σ0 s0 r ch1)
  (h_cache : ch1[tr]? = some (CacheEntry.jump_if_true σ1 s1))
  : s0 = Value.vbool true :: s1 ∧ σ0 = σ1 ∧ r = Result.br levels s1 σ1 ∧ ch1 = ch0.insert tr (CacheEntry.jump_if_true σ1 s1)
  := by cases h_run <;> simp_all
theorem Run.jump_if_false_inv_cache {tr : Tr}
  (h_pc : p.inst? = some (Instruction.jump_if levels))
  (h_run : Run p tr ch0 σ0 s0 r ch1)
  (h_cache : ch1[tr]? = some (CacheEntry.jump_if_false σ1 s1))
  : exists ch2, s0 = Value.vbool false :: s1 ∧ σ0 = σ1 ∧ Run p.step (Trace.next tr) ch0 σ0 s1 r ch2 ∧ ch1 = ch2.insert tr (CacheEntry.jump_if_false σ1 s1)
  := by cases h_run with
  | jump_if_false _ _ _ _ _ ch2 _ _ _ h_s => simp_all; exact ⟨ch2, h_s, rfl⟩
  | _ => simp_all

end Inversion

section Typed

@[grind] inductive Result.Typed : LabelTypes → Result → StackType → Ctx → Prop where
| done :
  s.Typed stk →
  σ.Typed ctx →
  Result.Typed lt (Result.done s σ) stk ctx
| br stk :
  lt[levels]? = some stk →
  s.Typed stk →
  σ.Typed ctx →
  Result.Typed lt (Result.br levels s σ) stk' ctx

@[simp] theorem Result.Typed_br_shift stk''
    (h_r : Result.Typed lt (Result.br levels s σ) stk' ctx) :
    Result.Typed lt (Result.br levels s σ) stk'' ctx := by
  grind

@[simp] theorem Result.Typed_br_unlevel
    (h_r : Result.Typed (stk::lt) (Result.br (levels + 1) s σ) stk' ctx) :
    Result.Typed lt (Result.br levels s σ) stk' ctx := by
  grind


theorem Run.Typed {tr : Tr}
    (h_run : Run p tr ch1 σ1 s1 r ch2)
    (h_ty : Program.Typed ctx lt p stk1 stk2)
    (h_σ1 : σ1.Typed ctx)
    (stk : s1.Typed stk1) :
    r.Typed lt stk2 ctx := by
  induction h_run generalizing stk1 stk2 lt with
  | terminate p tr ch s h_inst =>
    cases h_ty <;> grind
  | step p tr σ1 σ2 s1 s2 ch1 ch2 ch3 h_inst h_step h_run ih  =>
    rcases Step.Typed h_ty (by grind) h_step stk with ⟨ stk_mid, h_s2_ty, h_σ2_ty, h_ty_mid ⟩
    exact ih h_ty_mid h_σ2_ty h_s2_ty
  | block_done b p tr σ1 σ2 s1 s2 ch1 ch2 ch3 h_inst h_run h_body ih1 ih2 =>
    have h1 := ih1 (Program.Typed_block_enter h_inst h_ty) h_σ1 stk
    have h2 := ih2 (Program.Typed_block_step h_inst h_ty) (by grind) (by grind)
    exact h2
  | block_break b p tr σ1 σ2 s1 s2 ch1 ch2 ch3 h_inst h_run h_step ih1 ih2 =>
    have h1 := ih1 (Program.Typed_block_enter h_inst h_ty) h_σ1 stk; cases h1
    have h2 := ih2 (Program.Typed_block_step h_inst h_ty) (by assumption) (by grind)
    exact h2
  | block_escalate b p tr σ1 σ2 s1 s2 ch1 ch2 n h_inst h_run ih1 =>
    have h1 := ih1 (Program.Typed_block_enter h_inst h_ty) h_σ1 stk; cases h1
    grind
  | loop_done b p tr σ1 σ2 s1 s2 ch1 ch2 ch3 r h_inst h_tr h_run h_step ih1 ih2 =>
    have h1 := ih1 (Program.Typed_loop_start h_inst h_tr h_ty) h_σ1 stk; cases h1
    have h2 := ih2 (Program.Typed_loop_step h_inst h_tr h_ty) (by assumption) (by assumption)
    exact h2
  | loop_escalate b p tr σ1 σ2 s1 s2 ch1 ch2 n h_inst h_tr h_run ih1 =>
    have h1 := ih1 (Program.Typed_loop_start h_inst h_tr h_ty) h_σ1 stk; cases h1
    grind
  | iter_done b p tr σ1 σ2 s1 s2 ch1 ch2 h_inst h_tr h_run ih1 =>
    rcases Program.Typed_iter h_inst h_tr h_ty with ⟨ h_ty', a, b ⟩ ; subst_vars
    have h1 := ih1 h_ty' h_σ1 stk; cases h1
    grind
  | iter_escalate b p tr σ1 σ2 s1 s2 ch1 ch2 n h_inst h_tr h_run ih1 =>
    rcases Program.Typed_iter h_inst h_tr h_ty with ⟨ h_ty', a, b ⟩ ; subst_vars
    have h1 := ih1 h_ty' h_σ1 stk; cases h1
    grind
  | iter_cont iter b p tr σ1 σ2 s1 ch1 ch2 ch3 r h_inst h_tr h_run h_repeat ih1 ih2 =>
    rcases Program.Typed_iter h_inst h_tr h_ty with ⟨ h_ty', a, b ⟩ ; subst_vars
    have h1 := ih1 h_ty' h_σ1 stk; cases h1
    have h2 := ih2 h_ty (by assumption) (by grind)
    grind
  | jump p tr σ1 s1 ch1 levels h_inst => grind
  | jump_if_true p tr σ1 s1 ch1 levels h_inst => grind
  | jump_if_false p tr σ1 s1 ch1 ch2 levels r h_inst h_run ih =>
    cases stk with | cons _ t _ stkt h_v h_s1 =>
    cases h_v
    have h1 := ih (Program.Typed_jump_if_false h_inst h_ty)
    grind

theorem Run.QStore_Typed_done {tr : Tr}
    (h_run : Run p tr ch1 σ1 s1 (Result.done s σ) ch2)
    (h_ty : Program.Typed ctx lt p stk1 stk2)
    (h_σ1 : σ1.Typed ctx)
    (stk : s1.Typed stk1) :
    σ.Typed ctx := by
  cases Run.Typed h_run h_ty h_σ1 stk
  trivial

theorem Run.QStore_Typed_br {tr : Tr}
    (h_run : Run p tr ch1 σ1 s1 (Result.br levels s σ) ch2)
    (h_ty : Program.Typed ctx lt p stk1 stk2)
    (h_σ1 : σ1.Typed ctx)
    (stk : s1.Typed stk1) :
    σ.Typed ctx := by
  cases Run.Typed h_run h_ty h_σ1 stk
  trivial

theorem Run.Stack_Typed_done {tr : Tr}
    (h_run : Run p tr ch1 σ1 s1 (Result.done s σ) ch2)
    (h_ty : Program.Typed ctx lt p stk1 stk2)
    (h_σ1 : σ1.Typed ctx)
    (stk : s1.Typed stk1) :
    s.Typed stk2 := by
  cases Run.Typed h_run h_ty h_σ1 stk
  trivial

theorem Run.Stack_Typed_br {tr : Tr}
    (h_run : Run p tr ch1 σ1 s1 (Result.br levels s σ) ch2)
    (h_ty : Program.Typed ctx lt p stk1 stk2)
    (h_σ1 : σ1.Typed ctx)
    (stk : s1.Typed stk1)
    (h_lt : lt[levels]? = some stk3) :
    s.Typed stk3 := by
  cases Run.Typed h_run h_ty h_σ1 stk
  grind

@[simp, grind .] theorem Result.Typed_compat_done
    (h_r1 : Result.Typed lt (done s1 σ1) stk ctx)
    (h_r2 : Result.Typed lt (done s2 σ2) stk ctx) :
    (done s1 σ1).compat (done s2 σ2) := by
  cases h_r1 with
  | done h_s1 h_σ1 =>
    cases h_r2 with
    | done h_s2 h_σ2 =>
      constructor
      · exists stk
      · intro name
        replace h_true_σ := QStore.Typed_name h_σ1 name
        replace h_false_σ := QStore.Typed_name h_σ2 name
        cases h1 : σ1[name]?
        <;> cases h1' : σ2[name]?
        <;> cases h_ctx : ctx[name]? with
            | some t => simp_all <;> exists t
            | none => simp_all

@[simp, grind .] theorem Result.Typed_compat_done_br0
    (h_r1 : Result.Typed (stk::lt) (done s1 σ1) stk ctx)
    (h_r2 : Result.Typed (stk::lt) (br 0 s2 σ2) stk ctx) :
    (done s1 σ1).compat (br 0 s2 σ2) := by
  cases h_r1 with
  | done h_s1 h_σ1 =>
    cases h_r2 with
    | br _ hh h_s2 h_σ2 =>
      constructor
      · exists stk; simp at hh; subst_vars; exact ⟨h_s1, h_s2⟩
      · intro name
        replace h_true_σ := QStore.Typed_name h_σ1 name
        replace h_false_σ := QStore.Typed_name h_σ2 name
        cases h1 : σ1[name]?
        <;> cases h1' : σ2[name]?
        <;> cases h_ctx : ctx[name]? with
            | some t => simp_all <;> exists t
            | none => simp_all

@[simp, grind .] theorem Result.Typed_compat_done_brSucc
    (h_r1 : Result.Typed (stk::lt) (done s1 σ1) stk ctx)
    (h_r2 : Result.Typed (stk::lt) (br (levels + 1) s2 σ2) stk ctx) :
    (done s1 σ1).compat (br (levels + 1) s2 σ2) := by
  cases h_r1 with
  | done =>
    cases h_r2 with
    | br => simp

@[simp, grind .] theorem Result.Typed_compat_brSucc_done
    (h_r1 : Result.Typed (stk::lt) (br (levels + 1) s1 σ1) stk ctx)
    (h_r2 : Result.Typed (stk::lt) (done s2 σ2) stk ctx) :
    (br (levels + 1) s1 σ1).compat (done s2 σ2) := by
  cases h_r1 with
  | br =>
    cases h_r2 with
    | done => simp

@[simp, grind .] theorem Result.Typed_compat_br0_done
    (h_r1 : Result.Typed (stk::lt) (br 0 s1 σ1) stk ctx)
    (h_r2 : Result.Typed (stk::lt) (done s2 σ2) stk ctx) :
    (br 0 s1 σ1).compat (done s2 σ2) :=
  Result.compat_symm $ Typed_compat_done_br0 h_r2 h_r1

@[simp, grind .] theorem Result.Typed_compat_br
    (h_r1 : Result.Typed lt (br levels1 s1 σ1) stk ctx)
    (h_r2 : Result.Typed lt (br levels2 s2 σ2) stk ctx) :
    (br levels1 s1 σ1).compat (br levels2 s2 σ2) := by
  cases h_r1 with
  | br _ h_lt h_s1 h_σ1 =>
    cases h_r2 with
    | br stk h_lt h_s2 h_σ2 =>
      by_cases h : levels1 = levels2 <;> simp_all
      constructor
      · subst_vars; exists stk
      · intro name
        replace h_true_σ := QStore.Typed_name h_σ1 name
        replace h_false_σ := QStore.Typed_name h_σ2 name
        cases h1 : σ1[name]?
        <;> cases h1' : σ2[name]?
        <;> cases h_ctx : ctx[name]? with
            | some t => simp_all <;> exists t
            | none => simp_all


theorem Program.Typed_block_inv
    (h_ty : Program.Typed ctx lt p stk stk')
    (h_inst : p.inst? = some (block body stkIn stkOut)) :
    Program.Typed ctx (stkOut :: lt) (p.enter body) stk stkOut
    ∧ Program.Typed ctx lt p.step stkOut stk' := by
  cases h_ty <;> grind

theorem Program.Typed_loop_inv
    (h_ty : Program.Typed ctx lt p stk stk')
    (h_inst : p.inst? = some (loop body stkIn stkOut))
    (h_iter : ¬ p.looping) :
    Program.Typed ctx (stkIn :: lt) p.loop stkIn stkIn
    ∧ Program.Typed ctx lt p.step stkIn stk'
    ∧ stk = stkIn := by
  cases h_ty <;> grind

theorem Program.Typed_jump_if_inv_lt
    (h_ty : Program.Typed ctx lt p stk stk')
    (h_inst : p.inst? = some (jump_if levels)) :
    exists stk'', stk = tbool :: stk'' ∧
    lt[levels]? = some stk'' := by
  cases h_ty <;> grind

theorem Program.Typed_br0
    (h_ty : Program.Typed ctx stk0 p stk stk')
    (h_stk : stk0 = stk''::lt) :
    stk' = stk'' := by
  induction h_ty generalizing stk'' <;> grind

theorem Program.Typed_jump_if_inv_lt_0
    (h_ty : Program.Typed ctx lt p stk stk')
    (h_inst : p.inst? = some (jump_if 0)) :
    exists lt'',
      stk = tbool :: stk' ∧
      lt = stk' :: lt'' := by
  cases h_ty with
  | jump_if levels stk0 h_lt h_inst h_ty =>
    simp_all; subst_vars
    cases lt <;> simp_all
    rw [Program.Typed_br0 h_ty]; rfl
  | _ => grind

theorem Program.Typed_inv_lt
    (h_ty : Program.Typed ctx lt p stk stk') :
    exists lt', lt = stk' :: lt' := by
  induction h_ty with
  | loop _ _ h_pc h_iter h_ty_loop h_ty_step ih_loop ih_step =>
    rcases ih_step with ⟨lt'', _⟩ ; grind
  | block _ _ h_pc h_body h_ty_block ih_block ih_step =>
    rcases ih_step with ⟨lt'', _⟩ ; grind
  | _ => grind

@[grind .] theorem Result.Typed_compat
    (h_r1 : Result.Typed (stk::lt) r1 stk ctx)
    (h_r2 : Result.Typed (stk::lt) r2 stk ctx) :
    r1.compat r2 := by
  cases r1 with
  | done =>
    cases r2 with
    | done => exact Result.Typed_compat_done h_r1 h_r2
    | br levels2 =>
      cases levels2 with
      | zero => exact Result.Typed_compat_done_br0 h_r1 h_r2
      | _ => exact Result.Typed_compat_done_brSucc h_r1 h_r2
  | br levels1 =>
    cases r2 with
    | done =>
      cases levels1 with
      | zero => exact Result.Typed_compat_br0_done h_r1 h_r2
      | _ => exact Result.Typed_compat_brSucc_done h_r1 h_r2
    | br levels2 => exact Result.Typed_compat_br h_r1 h_r2

@[grind .] theorem Result.Typed_valid_repl ctx lt stk
    (h_r1 : Result.Typed (stk::lt) r1 stk ctx)
    (h_r2 : Result.Typed (stk::lt) r2 stk ctx) :
    r1 ⊢ ΔResult.repl r2 := by
  cases r1 with
  | done =>
    cases r2 with
    | done => exact Result.Typed_compat_done h_r1 h_r2
    | br levels2 =>
      cases levels2 with
      | zero => exact Result.Typed_compat_done_br0 h_r1 h_r2
      | _ => exact Result.Typed_compat_done_brSucc h_r1 h_r2
  | br levels1 =>
    cases r2 with
    | done =>
      cases levels1 with
      | zero => exact Result.Typed_compat_br0_done h_r1 h_r2
      | _ => exact Result.Typed_compat_brSucc_done h_r1 h_r2
    | br levels2 => exact Result.Typed_compat_br h_r1 h_r2

@[grind .] theorem Result.Typed_valid_repl'
    (h_ty : Program.Typed ctx lt p stk0 stk)
    (h_r1 : Result.Typed lt r1 stk ctx)
    (h_r2 : Result.Typed lt r2 stk ctx) :
    r1 ⊢ ΔResult.repl r2 := by
  rcases Program.Typed_inv_lt h_ty with ⟨lt', h_ty_lt⟩; subst_vars
  apply Typed_valid_repl ctx lt' stk h_r1 h_r2


@[grind] inductive ΔResult.Typed : LabelTypes → ΔResult → StackType → Ctx → Prop where
| cont lt Δs stk Δσ ctx :
  ΔResult.Typed lt (update Δs Δσ) stk ctx
| repl lt r stk ctx :
  r.Typed lt stk ctx →
  ΔResult.Typed lt (ΔResult.repl r) stk ctx

end Typed

section Cache

@[grind .] theorem Run.cache_independent {tr : Tr}
    (p' : Point) (tr' : Tr)
    (h_run : Run p tr ch0 σ0 s0 r ch1)
    (h_indep : Trace.Independent tr tr') :
    (ch1 ≈[p', tr'] ch0) := by
  induction h_run generalizing p' tr' with
  | terminate => apply equiv_refl
  | step p tr'' σ0' σ1' s0' s1' ch0' ch1' ch2' h_pc h_step h_run ih =>
    have h := Quotient.sound $ Step.cache_unreachable (p' := p') (tr' := tr') h_step (Trace.not_prefix_not_reachable h_indep.unreach2)
    replace ih := Quotient.sound $ ih (p' := p') (tr' := tr') (Trace.Independent_symm (Trace.Independent_next (Trace.Independent_symm h_indep)))
    apply Quotient.exact; simp_all
  | block_done b p tr σ1 σ2 s1 s2 ch1 ch2 ch3 h_pc h_enter h_step ih1 ih2 =>
    replace ih1 := Quotient.sound $ ih1 (p' := p') (tr' := tr') (Trace.Independent_symm (Trace.Independent_enter (Trace.Independent_symm h_indep)))
    replace ih2 := Quotient.sound $ ih2 (p' := p') (tr' := tr') (Trace.Independent_symm (Trace.Independent_next (Trace.Independent_symm h_indep)))
    apply Cache.equiv_insert_unreachable (Trace.not_prefix_not_reachable h_indep.unreach2)
    apply Quotient.exact; simp_all
  | block_break b p tr σ1 σ2 s1 s2 ch1 ch2 ch3 h_pc h_enter h_step ih1 ih2 =>
    replace ih1 := Quotient.sound $ ih1 (p' := p') (tr' := tr') (Trace.Independent_symm (Trace.Independent_enter (Trace.Independent_symm h_indep)))
    replace ih2 := Quotient.sound $ ih2 (p' := p') (tr' := tr') (Trace.Independent_symm (Trace.Independent_next (Trace.Independent_symm h_indep)))
    apply Cache.equiv_insert_unreachable (Trace.not_prefix_not_reachable h_indep.unreach2)
    apply Quotient.exact; simp_all
  | block_escalate b p tr σ1 σ2 s1 s2 ch1 ch2 h_pc h_enter h_run ih1 =>
    replace ih1 := Quotient.sound $ ih1 (p' := p') (tr' := tr') (Trace.Independent_symm (Trace.Independent_enter (Trace.Independent_symm h_indep)))
    apply Cache.equiv_insert_unreachable (Trace.not_prefix_not_reachable h_indep.unreach2)
    apply Quotient.exact; simp_all
  | loop_done b p tr σ1 σ2 s1 s2 ch1 ch2 ch3 r h_pc h_tr h_enter h_step ih1 ih2 =>
    replace ih1 := Quotient.sound $ ih1 (p' := p') (tr' := tr') (Trace.Independent_symm (Trace.Independent_iter (Trace.Independent_symm h_indep)))
    replace ih2 := Quotient.sound $ ih2 (p' := p') (tr' := tr') (Trace.Independent_symm (Trace.Independent_next (Trace.Independent_symm h_indep)))
    apply Cache.equiv_insert_unreachable (Trace.not_prefix_not_reachable h_indep.unreach2)
    apply Quotient.exact; simp_all
  | loop_escalate b p tr σ1 σ2 s1 s2 ch1 ch2 n h_pc h_tr h_enter ih1 =>
    replace ih1 := Quotient.sound $ ih1 (p' := p') (tr' := tr') (Trace.Independent_symm (Trace.Independent_iter (Trace.Independent_symm h_indep)))
    apply Cache.equiv_insert_unreachable (Trace.not_prefix_not_reachable h_indep.unreach2)
    apply Quotient.exact; simp_all
  | iter_done b p tr σ1 σ2 s1 s2 ch1 ch2 h_pc h_tr h_enter ih1 =>
    replace ih1 := Quotient.sound $ ih1 (p' := p') (tr' := tr') (Trace.Independent_symm (Trace.Independent_enter (Trace.Independent_symm h_indep)))
    apply Cache.equiv_insert_unreachable (Trace.not_prefix_not_reachable h_indep.unreach2)
    apply Quotient.exact; simp_all
  | iter_escalate b p tr σ1 σ2 s1 s2 n ch1 ch2 h_pc h_tr h_enter ih1 =>
    replace ih1 := Quotient.sound $ ih1 (p' := p') (tr' := tr') (Trace.Independent_symm (Trace.Independent_enter (Trace.Independent_symm h_indep)))
    apply Cache.equiv_insert_unreachable (Trace.not_prefix_not_reachable h_indep.unreach2)
    apply Quotient.exact; simp_all
  | iter_cont b p tr σ1 σ2 s1 ch1 ch2 ch3 r h_pc h_tr h_enter h_run h_repeat ih1 ih2 =>
    replace ih1 := Quotient.sound $ ih1 (p' := p') (tr' := tr') (Trace.Independent_symm (Trace.Independent_enter (Trace.Independent_symm h_indep)))
    replace ih2 := Quotient.sound $ ih2 (p' := p') (tr' := tr') (Trace.Independent_symm (Trace.Independent_iter (Trace.Independent_symm h_indep)))
    apply Cache.equiv_insert_unreachable (Trace.not_prefix_not_reachable h_indep.unreach2)
    apply Quotient.exact; simp_all
  | jump p tr σ1 s1 ch1 levels h_pc => exact equiv_refl ch1
  | jump_if_true p tr σ1 s1 ch1 levels h_pc =>
    apply Cache.equiv_insert_unreachable (Trace.not_prefix_not_reachable h_indep.unreach2)
    exact equiv_refl ch1
  | jump_if_false p tr σ1 s1 ch1 ch2 levels r h_pc h_run ih =>
    replace ih := Quotient.sound $ ih (p' := p') (tr' := tr') (Trace.Independent_symm (Trace.Independent_next (Trace.Independent_symm h_indep)))
    apply Cache.equiv_insert_unreachable (Trace.not_prefix_not_reachable h_indep.unreach2)
    apply Quotient.exact; simp_all


@[simp, grind .] theorem Run.cache_unreachable_eq {tr : Tr} {ch0 ch1 : DiffCache Tr}
    (h_run : Run p tr ch0 σ0 s0 r ch1)
    (h_unreach : ¬ Trace.Reachable tr tr' p) :
    ch1[tr']? = ch0[tr']? := by
  induction h_run generalizing tr' <;> grind

@[simp] theorem Run.step_cache_eq_next {p : Point} {tr : Tr} {ch0 ch1 : DiffCache Tr}
    (h_run : Run p.step (Trace.next tr) ch0 σ0 s0 r ch1) :
    ch1[tr]? = ch0[tr]? := by grind

@[grind .] theorem Run.step_cache_equiv {tr' : Tr} {ch2 ch2' : DiffCache Tr}
  (h_run : Run p.step (Trace.next tr') ch1 σ1 s1 r ch2)
  (h_run' : Run p.step (Trace.next tr') ch1' σ1' s1' r' ch2')
  (h_equiv1 : ch1' ≈[p, tr'] ch1)
  (h_equiv2 : ch2' ≈[p.step, Trace.next tr'] ch2)
  (h_step : p.isStep):
  ch2' ≈[p, tr'] ch2 := by
  intro tr'' h_reach
  cases h_reach with
    | init h_eq =>
      rw [Run.step_cache_eq_next h_run, Run.step_cache_eq_next h_run']
      apply h_equiv1; apply Trace.Reachable.init
    | step h_neq h_reach' => apply h_equiv2; assumption
    | _ => simp_all

@[grind .] theorem Run.block_done_cache_equiv {tr' : Tr} {ch2 ch2' : DiffCache Tr}
  (h_inst : p.inst? = some (Instruction.block b stkIn stkOut))
  (h_enter : Run (p.enter b) (Trace.enter tr') ch1 σ1 s1 (Result.done s2 σ2) ch2)
  (h_enter' : Run (p.enter b) (Trace.enter tr') ch1' σ1' s1' (Result.done s2' σ2') ch2')
  (h_run : Run p.step (Trace.next tr') ch2 σ2 s2 r ch3)
  (h_run' : Run p.step (Trace.next tr') ch2' σ2' s2' r' ch3')
  (h_equiv1 : ch1' ≈[p, tr'] ch1)
  (h_equiv2 : ch3' ≈[p.enter b, Trace.enter tr'] ch3)
  (h_equiv3 : ch3' ≈[p.step, Trace.next tr'] ch3) :
  ch3' ≈[p, tr'] ch3 := by
  intro tr'' h_reach
  cases h_reach with
    | init h_eq =>
      rw [Run.cache_unreachable_eq h_run Trace.next_not_reachable,
          Run.cache_unreachable_eq h_run' Trace.next_not_reachable]
      rw [Run.cache_unreachable_eq h_enter Trace.enter_not_reachable,
          Run.cache_unreachable_eq h_enter' Trace.enter_not_reachable]
      apply h_equiv1; apply Trace.Reachable.init
    | block_enter _ _ _ b h_inst' h_reach' => apply h_equiv2; simp_all
    | step => apply h_equiv3; simp_all
    | _ => simp_all

@[grind .] theorem Run.block_break_cache_equiv {tr' : Tr} {ch2 ch2' : DiffCache Tr}
  (h_inst : p.inst? = some (Instruction.block b stkIn stkOut))
  (h_enter : Run (p.enter b) (Trace.enter tr') ch1 σ1 s1 (Result.br 0 s2 σ2) ch2)
  (h_enter' : Run (p.enter b) (Trace.enter tr') ch1' σ1' s1' (Result.br 0 s2' σ2') ch2')
  (h_run : Run p.step (Trace.next tr') ch2 σ2 s2 r ch3)
  (h_run' : Run p.step (Trace.next tr') ch2' σ2' s2' r' ch3')
  (h_equiv1 : ch1' ≈[p, tr'] ch1)
  (h_equiv2 : ch3' ≈[p.enter b, Trace.enter tr'] ch3)
  (h_equiv3 : ch3' ≈[p.step, Trace.next tr'] ch3) :
  ch3' ≈[p, tr'] ch3 := by
  intro tr'' h_reach
  cases h_reach with
    | init h_eq =>
      rw [Run.cache_unreachable_eq h_run Trace.next_not_reachable,
          Run.cache_unreachable_eq h_run' Trace.next_not_reachable]
      rw [Run.cache_unreachable_eq h_enter Trace.enter_not_reachable,
          Run.cache_unreachable_eq h_enter' Trace.enter_not_reachable]
      apply h_equiv1; apply Trace.Reachable.init
    | block_enter _ _ _ b h_inst' h_reach' => apply h_equiv2; simp_all
    | step => apply h_equiv3; simp_all
    | _ => simp_all

@[grind .] theorem Run.block_escalate_cache_equiv {tr' : Tr} {ch2 ch2' : DiffCache Tr}
  (h_inst : p.inst? = some (Instruction.block b stkIn stkOut))
  (h_enter : Run (p.enter b) (Trace.enter tr') ch1 σ1 s1 (Result.br (n + 1) s2 σ2) ch2)
  (h_enter' : Run (p.enter b) (Trace.enter tr') ch1' σ1' s1' (Result.br (n + 1) s2' σ2') ch2')
  (h_equiv1 : ch1' ≈[p, tr'] ch1)
  (h_equiv2 : ch2' ≈[p.enter b, Trace.enter tr'] ch2)
  (h_equiv3 : ch2' ≈[p.step, Trace.next tr'] ch2) :
  ch2' ≈[p, tr'] ch2 := by
  intro tr'' h_reach
  cases h_reach with
    | init h_eq =>
      rw [Run.cache_unreachable_eq h_enter Trace.enter_not_reachable,
          Run.cache_unreachable_eq h_enter' Trace.enter_not_reachable]
      apply h_equiv1; apply Trace.Reachable.init
    | block_enter _ _ _ b h_inst' h_reach' => apply h_equiv2; simp_all
    | step => apply h_equiv3; simp_all
    | _ => simp_all

@[grind .] theorem Run.loop_done_cache_equiv {tr' : Tr} {ch2 ch2' : DiffCache Tr}
  (h_inst : p.inst? = some (Instruction.loop b stkIn stkOut))
  (h_tr : ¬ p.looping)
  (h_enter : Run p.loop (Trace.iter tr') ch1 σ1 s1 (Result.done s2 σ2) ch2)
  (h_enter' : Run p.loop (Trace.iter tr') ch1' σ1' s1' (Result.done s2' σ2') ch2')
  (h_run : Run p.step (Trace.next tr') ch2 σ2 s2 r ch3)
  (h_run' : Run p.step (Trace.next tr') ch2' σ2' s2' r' ch3')
  (h_equiv1 : ch1' ≈[p, tr'] ch1)
  (h_equiv2 : ch3' ≈[p.loop, Trace.iter tr'] ch3)
  (h_equiv3 : ch3' ≈[p.step, Trace.next tr'] ch3) :
  ch3' ≈[p, tr'] ch3 := by
  intro tr'' h_reach
  cases h_reach with
    | init h_eq =>
      rw [Run.cache_unreachable_eq h_run Trace.next_not_reachable,
          Run.cache_unreachable_eq h_run' Trace.next_not_reachable]
      rw [Run.cache_unreachable_eq h_enter Trace.iter_not_reachable,
          Run.cache_unreachable_eq h_enter' Trace.iter_not_reachable]
      apply h_equiv1; apply Trace.Reachable.init
    | loop_start => apply h_equiv2; simp_all
    | step => apply h_equiv3; simp_all
    | _ => simp_all

@[grind .] theorem Run.loop_escalate_cache_equiv {tr' : Tr} {ch2 ch2' : DiffCache Tr}
  (h_inst : p.inst? = some (Instruction.loop b stkIn stkOut))
  (h_tr : ¬ p.looping)
  (h_enter : Run p.loop (Trace.iter tr') ch1 σ1 s1 (Result.br (levels + 1) s2 σ2) ch2)
  (h_enter' : Run p.loop (Trace.iter tr') ch1' σ1' s1' (Result.br (levels + 1) s2' σ2') ch2')
  (h_equiv1 : ch1' ≈[p, tr'] ch1)
  (h_equiv2 : ch2' ≈[p.loop, Trace.iter tr'] ch2)
  (h_equiv3 : ch2' ≈[p.step, Trace.next tr'] ch2) :
  ch2' ≈[p, tr'] ch2 := by
  intro tr'' h_reach
  cases h_reach with
    | init h_eq =>
      rw [Run.cache_unreachable_eq h_enter Trace.iter_not_reachable,
          Run.cache_unreachable_eq h_enter' Trace.iter_not_reachable]
      apply h_equiv1; apply Trace.Reachable.init
    | loop_start => apply h_equiv2; simp_all
    | step => apply h_equiv3; simp_all
    | _ => simp_all

@[grind .] theorem Run.iter_done_cache_equiv {tr' : Tr} {ch2 ch2' : DiffCache Tr}
  (h_inst : p.inst? = some (Instruction.loop b stkIn stkOut))
  (h_tr : p.looping)
  (h_enter : Run (p.enter b) (Trace.enter tr') ch1 σ1 s1 (Result.done s2 σ2) ch2)
  (h_enter' : Run (p.enter b) (Trace.enter tr') ch1' σ1' s1' (Result.done s2' σ2') ch2')
  (h_equiv1 : ch1' ≈[p, tr'] ch1)
  (h_equiv2 : ch2' ≈[p, Trace.iter tr'] ch2)
  (h_equiv3 : ch2' ≈[p.enter b, Trace.enter tr'] ch2)
  (h_equiv4 : ch2' ≈[p.step, Trace.next tr'] ch2) :
  ch2' ≈[p, tr'] ch2 := by
  intro tr'' h_reach
  cases h_reach with
    | init h_eq =>
      rw [Run.cache_unreachable_eq h_enter Trace.enter_not_reachable,
          Run.cache_unreachable_eq h_enter' Trace.enter_not_reachable]
      apply h_equiv1; apply Trace.Reachable.init
    | iter => apply h_equiv2; simp_all
    | loop_body => apply h_equiv3; simp_all
    | step => apply h_equiv4; simp_all
    | _ => simp_all

@[grind .] theorem Run.iter_escalate_cache_equiv {tr' : Tr} {ch2 ch2' : DiffCache Tr}
  (h_inst : p.inst? = some (Instruction.loop b stkIn stkOut))
  (h_tr : p.looping)
  (h_enter : Run (p.enter b) (Trace.enter tr') ch1 σ1 s1 (Result.br (levels + 1) s2 σ2) ch2)
  (h_enter' : Run (p.enter b) (Trace.enter tr') ch1' σ1' s1' (Result.br (levels + 1) s2' σ2') ch2')
  (h_equiv1 : ch1' ≈[p, tr'] ch1)
  (h_equiv2 : ch2' ≈[p, Trace.iter tr'] ch2)
  (h_equiv3 : ch2' ≈[p.enter b, Trace.enter tr'] ch2)
  (h_equiv4 : ch2' ≈[p.step, Trace.next tr'] ch2) :
  ch2' ≈[p, tr'] ch2 := by
  intro tr'' h_reach
  cases h_reach with
    | init h_eq =>
      rw [Run.cache_unreachable_eq h_enter Trace.enter_not_reachable,
          Run.cache_unreachable_eq h_enter' Trace.enter_not_reachable]
      apply h_equiv1; apply Trace.Reachable.init
    | iter => apply h_equiv2; simp_all
    | loop_body => apply h_equiv3; simp_all
    | step => apply h_equiv4; simp_all
    | _ => simp_all

@[grind .] theorem Run.iter_cache_equiv {tr' : Tr} {ch2 ch2' : DiffCache Tr}
  (h_inst : p.inst? = some (Instruction.loop b stkIn stkOut))
  (h_tr : p.looping)
  (h_enter : Run (p.enter b) (Trace.enter tr') ch1 σ1 s1 (Result.br 0 s2 σ2) ch2)
  (h_enter' : Run (p.enter b) (Trace.enter tr') ch1' σ1' s1' (Result.br 0 s2' σ2') ch2')
  (h_loop : Run p (Trace.iter tr') ch2 σ2 s2 r ch3)
  (h_loop' : Run p (Trace.iter tr') ch2' σ2' s2' r' ch3')
  (h_equiv1 : ch1' ≈[p, tr'] ch1)
  (h_equiv2 : ch3' ≈[p, Trace.iter tr'] ch3)
  (h_equiv3 : ch3' ≈[p.enter b, Trace.enter tr'] ch3)
  (h_equiv4 : ch3' ≈[p.step, Trace.next tr'] ch3) :
  ch3' ≈[p, tr'] ch3 := by
  intro tr'' h_reach
  cases h_reach with
    | init h_eq =>
      rw [Run.cache_unreachable_eq h_loop Trace.iter_not_reachable,
          Run.cache_unreachable_eq h_loop' Trace.iter_not_reachable]
      rw [Run.cache_unreachable_eq h_enter Trace.enter_not_reachable,
          Run.cache_unreachable_eq h_enter' Trace.enter_not_reachable]
      apply h_equiv1; apply Trace.Reachable.init
    | iter => apply h_equiv2; simp_all
    | loop_body => apply h_equiv3; simp_all
    | step => apply h_equiv4; simp_all
    | _ => simp_all

@[grind .] theorem Run.jump_if_false_cache_equiv {tr' : Tr} {ch2 ch2' : DiffCache Tr}
  (h_jump_if : p.inst? = some (Instruction.jump_if target))
  (h_run : Run p.step (Trace.next tr') ch1 σ1 s1 r ch2)
  (h_run' : Run p.step (Trace.next tr') ch1' σ1' s1' r' ch2')
  (h_equiv1 : ch1' ≈[p, tr'] ch1)
  (h_equiv3 : ch2' ≈[p.step, Trace.next tr'] ch2) :
  ch2' ≈[p, tr'] ch2 := by
  intro tr'' h_reach
  cases h_reach with
    | init h_eq =>
      rw [Run.cache_unreachable_eq h_run Trace.next_not_reachable,
          Run.cache_unreachable_eq h_run' Trace.next_not_reachable] at *
      apply h_equiv1; apply Trace.Reachable.init
    | _ => grind

@[grind .] theorem ΔRun.cache_independent {tr : Tr}
    (p' : Point) (tr' : Tr)
    (h_run : ΔRun p tr ch0 Δσ0 Δs0 Δr ch1)
    (h_indep : Trace.Independent tr' tr) :
    (ch0 ≈[p', tr'] ch1) := by
  induction h_run generalizing p' tr' with
  | terminate => rfl
  | step _ _ Δσ1 Δσ2 Δs1 Δs2 Δr h_step h_run ih =>
    have h1 := Quotient.sound $ ΔStep.cache_unreachable (p' := p') (tr' := tr') h_step (by grind)
    have h2 := Quotient.sound $ ih (p' := p') (tr' := tr') (by grind)
    apply Quotient.exact; simp_all
  | jump => rfl
  | jump_if_true_noc => grind
  | jump_if_true_flip => grind
  | jump_if_false_noc => grind
  | jump_if_false_flip => grind

  | block_done_Δdone b p tr Δσ1 Δσ2 Δs1 Δs2 Δr h_pc h_ch h_enter h_step ih1 ih2 =>
    apply equiv_symm (Cache.equiv_insert_unreachable (by grind) ?_)
    have h1 := Quotient.sound $ ih1 (p' := p') (tr' := tr') (by grind)
    have h2 := Quotient.sound $ ih2 (p' := p') (tr' := tr') (by grind)
    apply Quotient.exact; simp_all
  | block_done_done b p tr Δσ1 Δs1 Δr h_pc h_ch h_enter h_step ih1 ih2 =>
    apply equiv_symm (Cache.equiv_insert_unreachable (by grind) ?_)
    have h1 := Quotient.sound $ ih1 (p' := p') (tr' := tr') (by grind)
    have h2 := Quotient.sound $ ih2 (p' := p') (tr' := tr') (by grind)
    apply Quotient.exact; simp_all
  | block_done_break b p tr Δσ1 Δs1 Δr h_pc h_ch h_enter h_step ih1 ih2 =>
    apply equiv_symm (Cache.equiv_insert_unreachable (by grind) ?_)
    have h1 := Quotient.sound $ ih1 (p' := p') (tr' := tr') (by grind)
    have h2 := Quotient.sound $ ih2 (p' := p') (tr' := tr') (by grind)
    apply Quotient.exact; simp_all
  | block_escalate b p tr Δσ1 Δs1 h_pc h_enter ih =>
    apply equiv_symm (Cache.equiv_insert_unreachable (by grind) ?_)
    symm
    apply ih _ _ (Trace.Independent_enter h_indep)

  | block_escalate_Δbreak b p tr Δσ1 Δs1 h_pc h_ch h_enter ih =>
    apply ih _ _ (Trace.Independent_enter h_indep)
  | block_escalate_done b p tr Δσ1 Δs1 h_pc h_ch h_enter h_step ih =>
    apply equiv_symm (Cache.equiv_insert_unreachable (by grind) ?_)
    have h1 := Quotient.sound $ ih (p' := p') (tr' := tr') (by grind)
    have h2 := Quotient.sound $ Run.cache_independent (p' := p') (tr' := tr') h_step (by grind)
    apply Quotient.exact; simp_all
  | block_escalate_break b p tr Δσ1 Δs1 h_pc h_ch h_enter h_step ih =>
    apply equiv_symm (Cache.equiv_insert_unreachable (by grind) ?_)
    have h1 := Quotient.sound $ ih (p' := p') (tr' := tr') (by grind)
    have h2 := Quotient.sound $ Run.cache_independent (p' := p') (tr' := tr') h_step (by grind)
    apply Quotient.exact; simp_all

  | loop_done_Δdone b p tr Δσ1 Δs1 Δr h_pc h_iter h_ch h_enter h_step ih1 ih2 =>
    apply equiv_symm (Cache.equiv_insert_unreachable (by grind) ?_)
    have h1 := Quotient.sound $ ih1 (p' := p') (tr' := tr') (by grind)
    have h2 := Quotient.sound $ ih2 (p' := p') (tr' := tr') (by grind)
    apply Quotient.exact; simp_all
  | loop_done_done b p tr Δσ1 Δs1 Δr h_pc h_iter h_ch h_enter h_step ih1 ih2 =>
    apply equiv_symm (Cache.equiv_insert_unreachable (by grind) ?_)
    have h1 := Quotient.sound $ ih1 (p' := p') (tr' := tr') (by grind)
    have h2 := Quotient.sound $ ih2 (p' := p') (tr' := tr') (by grind)
    apply Quotient.exact; simp_all
  | loop_escalate b p tr Δσ1 Δs1 h_pc h_iter h_enter ih =>
    apply equiv_symm (Cache.equiv_insert_unreachable (by grind) ?_)
    symm
    apply ih _ _ (Trace.Independent_iter h_indep)

  | loop_escalate_Δbr b p tr Δσ1 Δs1 h_pc h_iter h_ch h_enter ih =>
    apply ih _ _ (Trace.Independent_iter h_indep)
  | loop_escalate_done b p tr Δσ1 Δs1 h_pc h_ch h_iter h_enter h_step ih =>
    apply equiv_symm (Cache.equiv_insert_unreachable (by grind) ?_)
    have h1 := Quotient.sound $ ih (p' := p') (tr' := tr') (by grind)
    have h2 := Quotient.sound $ Run.cache_independent (p' := p') (tr' := tr') h_step (by grind)
    apply Quotient.exact; simp_all

  | iter_stop_Δstop b p tr Δσ1 Δσ2 Δs1 Δs2 h_pc h_iter h_ch h_enter ih =>
    exact ih _ _ (Trace.Independent_enter h_indep)
  | iter_done b p tr Δσ1 Δs1 h_pc h_iter h_enter ih =>
    apply equiv_symm (Cache.equiv_insert_unreachable (by grind) ?_)
    symm
    exact ih _ _ (Trace.Independent_enter h_indep)
  | iter_stop_iter b p tr Δσ1 Δs1 h_pc h_iter h_ch h_enter h_loop ih =>
    apply equiv_symm (Cache.equiv_insert_unreachable (by grind) ?_)
    have h1 := Quotient.sound $ ih (p' := p') (tr' := tr') (by grind)
    have h2 := Quotient.sound $ Run.cache_independent (p' := p') (tr' := tr') h_loop (by grind)
    apply Quotient.exact; simp_all
  | iter_escalate b p tr Δσ1 Δs1 h_pc h_iter h_enter ih =>
    apply equiv_symm (Cache.equiv_insert_unreachable (by grind) ?_)
    symm
    exact ih _ _ (Trace.Independent_enter h_indep)

  | iter_cont_Δcont b p tr Δσ1 Δs1 Δr h_pc h_iter h_ch h_enter h_loop ih ih2 =>
    apply equiv_symm (Cache.equiv_insert_unreachable (by grind) ?_)
    have h1 := Quotient.sound $ ih (p' := p') (tr' := tr') (by grind)
    have h2 := Quotient.sound $ ih2 (p' := p') (tr' := tr') (by grind)
    apply Quotient.exact; simp_all
  | iter_cont_cont b p tr Δσ1 Δs1 Δr h_pc h_iter h_ch h_enter h_loop ih1 ih2 =>
    apply equiv_symm (Cache.equiv_insert_unreachable (by grind) ?_)
    have h1 := Quotient.sound $ ih1 (p' := p') (tr' := tr') (by grind)
    have h2 := Quotient.sound $ ih2 (p' := p') (tr' := tr') (by grind)
    apply Quotient.exact; simp_all


@[simp, grind .] public theorem Cache.equiv_insert_unreachable' {ch1 ch2 : DiffCache Tr} :
    ((ch1.insert tr e') ≈[p, root] ch2) →
    ¬ Trace.Reachable root tr p →
    (ch1 ≈[p, root] ch2) := by
  intro h_equiv h_not_reach tr' h_reach
  cases h : tr == tr'
  · replace h_equiv := h_equiv tr'
    simp_all
    simp only [getElem?, insert] at h_equiv
    simp only [getElem?]
    grind
  · simp_all

@[grind .] theorem Run.Cache_equiv_block_enter {p : Point} {tr : Tr} {ch1 ch2 : DiffCache Tr}
    (h_pc : p.inst? = some (Instruction.block b stkIn stkOut))
    (h_equiv : ch2'.insert tr e≈[p,tr]ch2)
    (h2 : Run p' (Trace.next tr) ch1 σ2 s2 rold ch2') :
    ch1≈[p.enter b,Trace.enter tr]ch2 := by
  have eq1 := Quotient.sound $ Cache.equiv_insert_unreachable' (Cache.equiv_block_enter h_pc h_equiv) Trace.enter_not_reachable
  have eq2 := Quotient.sound $ Run.cache_independent (p' := p.enter b) (tr' := Trace.enter tr) h2 (by constructor; apply LawfulTrace.not_prefix_next_enter; apply LawfulTrace.not_prefix_enter_next)
  apply Quotient.exact; simp_all

@[grind .] theorem ΔRun.Cache_equiv_block_step {p : Point} {tr : Tr} {ch1 ch2 : DiffCache Tr}
    (h_equiv : ch1.insert tr e≈[p,tr]ch2')
    (h2 : ΔRun p' (Trace.enter tr) ch2' σ2 s2 rold ch2) :
    ch1≈[p.step,Trace.next tr]ch2 := by
  have eq1 := Quotient.sound $ Cache.equiv_insert_unreachable' (Cache.equiv_step h_equiv) Trace.next_not_reachable
  have eq2 := Quotient.sound $ ΔRun.cache_independent (p' := p.step) (tr' := Trace.next tr) h2 (by constructor; apply LawfulTrace.not_prefix_next_enter; apply LawfulTrace.not_prefix_enter_next)
  apply Quotient.exact; simp_all

@[grind .] theorem Run.Cache_equiv_loop_start {p : Point} {tr : Tr} {ch1 ch2 : DiffCache Tr}
    (h_pc : p.inst? = some (Instruction.loop b stkIn stkOut))
    (h_iter : ¬ p.looping)
    (h_equiv : ch2'.insert tr e≈[p,tr]ch2)
    (h2 : Run p' (Trace.next tr) ch1 σ2 s2 rold ch2') :
    ch1≈[p.loop,Trace.iter tr]ch2 := by
  have eq1 := Quotient.sound $ Cache.equiv_insert_unreachable' (Cache.equiv_loop_start h_pc h_iter h_equiv) Trace.iter_not_reachable
  have eq2 := Quotient.sound $ Run.cache_independent (p' := p.loop) (tr' := Trace.iter tr) h2 (by constructor; apply LawfulTrace.not_prefix_next_iter; apply LawfulTrace.not_prefix_iter_next)
  apply Quotient.exact; simp_all

@[grind .] theorem ΔRun.Cache_equiv_loop_step {p : Point} {tr : Tr} {ch1 ch2 : DiffCache Tr}
    (h_equiv : ch1.insert tr e≈[p,tr]ch2')
    (h2 : ΔRun p' (Trace.iter tr) ch2' σ2 s2 rold ch2) :
    ch1≈[p.step,Trace.next tr]ch2 := by
  have eq1 := Quotient.sound $ Cache.equiv_insert_unreachable' (Cache.equiv_step h_equiv) Trace.next_not_reachable
  have eq2 := Quotient.sound $ ΔRun.cache_independent (p' := p.step) (tr' := Trace.next tr) h2 (by constructor; apply LawfulTrace.not_prefix_next_iter; apply LawfulTrace.not_prefix_iter_next)
  apply Quotient.exact; simp_all

@[grind .] theorem Run.Cache_equiv_loop_enter {ch1 ch1' : DiffCache Tr} {p : Point}
    (h_pc : p.inst? = some (loop b tstk' tstk''))
    (h_iter : p.looping)
    (h_equiv : ch2''.insert tr (CacheEntry.iter_cont s2 σ2)≈[p,tr]ch1')
    (h2 : Run p (Trace.iter tr) ch1 σ2 s2 rold ch2'') :
    ch1≈[p.enter b,Trace.enter tr]ch1' := by
  have eq1 := Quotient.sound $ Cache.equiv_insert_unreachable' (Cache.equiv_loop_enter h_pc h_iter h_equiv) Trace.enter_not_reachable
  have eq2 := Quotient.sound $ Run.cache_independent (p' := p.enter b) (tr' := Trace.enter tr) h2 (by constructor; apply LawfulTrace.not_prefix_iter_enter; apply LawfulTrace.not_prefix_enter_iter)
  apply Quotient.exact; simp_all

@[grind .] theorem ΔRun.Cache_equiv_iter {p : Point} {tr : Tr} {ch1' ch2 : DiffCache Tr}
    (h_pc : p.inst? = some (loop b tstk' tstk''))
    (h_iter : p.looping)
    (h_equiv : ch2''.insert tr e≈[p,tr]ch1')
    (h1 : ΔRun (p.enter b) (Trace.enter tr) ch1' Δσ0 Δs0 Δr ch2) :
    ch2''≈[p,Trace.iter tr]ch2 := by
  have eq1 := Quotient.sound $ Cache.equiv_insert_unreachable' (Cache.equiv_iter h_pc h_iter h_equiv) Trace.iter_not_reachable
  have eq2 := Quotient.sound $ ΔRun.cache_independent (p' := p) (tr' := Trace.iter tr) h1 (by constructor; apply LawfulTrace.not_prefix_iter_enter; apply LawfulTrace.not_prefix_enter_iter)
  apply Quotient.exact; simp_all

end Cache
end Run_Properties
