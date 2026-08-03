module
public import Autoinc.Language.StackStructured.Semantics
public import Autoinc.Language.StackStructured.Tactic

@[expose] public section
section Validity

variable {Tr : Type} [LawfulTrace Tr]

open Instruction
open Std
open ValueType Value ΔValue
open PartialDifference



set_option maxHeartbeats 300000
theorem ΔRun.valid {tr : Tr}
    (h_run : Run p tr ch0 σ0 s0 rold ch1)
    (h_ty_σ0 : σ0.Typed ctx)
    (h_ty_s0 : s0.Typed stk0)
    (h_ty : Program.Typed ctx lt p stk0 stk1)
    (h_equiv : ch1 ≈[p, tr] ch2)
    (h_valid_σ0 : σ0 ⊢ Δσ0)
    (h_valid_s0 : s0 ⊢ Δs0)
    (h_Δrun : ΔRun p tr ch2 Δσ0 Δs0 Δr ch3) :
    Δr.Typed lt stk1 ctx ∧ rold ⊢ Δr := by
  induction h_Δrun generalizing σ0 s0 rold ch0 ch1 stk0 stk1 lt with

  | terminate _ _ _ _ h_pc => simp_all only [Run.terminate_eq h_pc h_run]; grind
  | step p tr Δσ1 Δσ2 Δs1 Δs2 Δr h_Δstep _ ih =>
    rcases (Run.step_inv (ΔStep.isStep h_Δstep) h_run) with ⟨σ1'', s1'', ch1'', h_step', h_run'⟩
    rcases Step.Typed h_ty h_ty_σ0 h_step' h_ty_s0 with ⟨ stk1, h_ty_s1, h_ty_σ1, h_ty'⟩
    apply ih h_run' h_ty_σ1 h_ty_s1 h_ty' (by solve_cache_eq) (by grind) (by grind)

  | jump p tr Δσ1 Δs1 levels h_pc =>
    cases Run.jump_inv h_pc h_run; grind
  | jump_if_true_noc p tr Δσ1 Δs1 levels h_pc h_ch =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.jump_if_true_inv_cache (tr := tr) h_pc h_run h_ch with ⟨_, _, _, _⟩; subst_vars
    solve_typed
  | jump_if_true_flip p tr Δσ1 Δs1 levels r h_pc h_ch =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.jump_if_true_inv_cache (tr := tr) h_pc h_run h_ch with ⟨_, _, _, _⟩; subst_vars
    cases Program.Typed_jump_if_inv h_ty h_pc
    solve_typed <;> grind
  | jump_if_false_noc p tr Δσ1 Δs1 levels Δr h_pc h_ch _ ih =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.jump_if_false_inv_cache (tr := tr) h_pc h_run h_ch with ⟨ch2', _, _, h_step, _⟩; subst_vars
    have h_ty_step : Program.Typed ctx lt p.step stk0.tail stk1 := by solve_typed; grind
    apply ih h_step h_ty_σ0 (by solve_typed) h_ty_step (by solve_cache_eq)  h_valid_σ0 (by solve_typed)
  | jump_if_false_flip p tr Δσ1 Δs1 levels h_pc h_ch =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.jump_if_false_inv_cache (tr := tr) h_pc h_run h_ch with ⟨ch2', _, _, h_step, _⟩; subst_vars
    cases Program.Typed_jump_if_inv h_ty h_pc
    solve_typed <;> grind

  | block_done_Δdone b p tr Δσ1 Δσ2 Δs1 Δs2 Δr h_pc h_ch h_enter h_step ih1 ih2
  | block_done_done b p tr Δσ1 Δs1 Δr h_pc h_ch h_enter h_step ih1 ih2
  | block_done_break b p tr Δσ1 Δs1 Δr h_pc h_ch h_enter h_step ih1 ih2 =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.block_inv_done h_pc h_run h_ch with ⟨ch1, ch2', (h1|h1), h2, h3⟩ <;> subst_vars
    · rcases ih1 h1 h_ty_σ0 h_ty_s0 (Program.Typed_block_enter h_pc h_ty) (by solve_cache_eq) h_valid_σ0 h_valid_s0 with ⟨ _, ⟨ h_compat_s2, h_compat_σ2 ⟩ ⟩
      rcases Program.Typed_block_inv h_ty h_pc with ⟨h_ty_enter, h_ty_step⟩
      apply ih2 h2 _ _ h_ty_step (by solve_cache_eq) <;> solve_typed
    · rcases ih1 h1 h_ty_σ0 h_ty_s0 (Program.Typed_block_enter h_pc h_ty) (by solve_cache_eq) h_valid_σ0 h_valid_s0 with ⟨ _, ⟨ h_compat_s2, h_compat_σ2 ⟩ ⟩
      rcases Program.Typed_block_inv h_ty h_pc with ⟨h_ty_enter, h_ty_step⟩
      apply ih2 h2 _ _ h_ty_step (by solve_cache_eq) <;> solve_typed ; grind
  | block_escalate b p tr Δσ1 Δs1 h_pc h_enter ih =>
    rcases Run.block_inv h_pc h_run with
      ⟨levels, s2', σ2', ch2'', h1, h2, h3⟩ | ⟨σ2', s2', ch1'', ch2'', (h1 | h1), h2, h3⟩ <;> subst_vars
    all_goals
      cases ih h1 h_ty_σ0 h_ty_s0 (Program.Typed_block_enter h_pc h_ty) (by solve_cache_eq) h_valid_σ0 h_valid_s0
      solve_typed

  | block_escalate_Δbreak b p tr Δσ1 Δs1 h_pc h_ch h_enter ih =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.block_inv_escalate h_pc h_run h_ch with ⟨levels, σ2, s2, ch2'', h1, h2, h3⟩; subst_vars
    rcases ih h1 h_ty_σ0 h_ty_s0 (Program.Typed_block_enter h_pc h_ty) (by solve_cache_eq) h_valid_σ0 h_valid_s0 with ⟨ h_ty_Δr , h_valid_Δr ⟩
    solve_typed
  | block_escalate_done b p tr Δσ1 Δs1 h_pc h_ch h_enter h_step ih =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.block_inv_escalate h_pc h_run h_ch with ⟨levels, σ2, s2, ch2'', h1, h2, h3⟩; subst_vars
    rcases ih h1 h_ty_σ0 h_ty_s0 (Program.Typed_block_enter h_pc h_ty) (by solve_cache_eq) h_valid_σ0 h_valid_s0 with ⟨ h_ty_Δr, _, _ ⟩
    cases Run.Typed h1 (Program.Typed_block_enter h_pc h_ty) h_ty_σ0 h_ty_s0 with | br _ h_levels h_ty_s2' h_ty_σ2' =>
    have h_ty_new := Run.Typed h_step (Program.Typed_block_step h_pc h_ty) (by solve_typed) (by solve_typed)
    solve_typed
  | block_escalate_break b p tr Δσ1 Δs1 h_pc h_ch h_enter h_step ih =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.block_inv_escalate h_pc h_run h_ch with ⟨levels, σ2, s2, ch2'', h1, h2, h3⟩; subst_vars
    rcases ih h1 h_ty_σ0 h_ty_s0 (Program.Typed_block_enter h_pc h_ty) (by solve_cache_eq) h_valid_σ0 h_valid_s0 with ⟨ h_ty_Δr, _, _ ⟩
    have h_ty_new := Run.Typed h_step (Program.Typed_block_step h_pc h_ty) (by solve_typed) (by solve_typed; grind)
    solve_typed

  | loop_done_Δdone b p tr Δσ1 Δs1 Δr h_pc h_iter h_ch h_enter h_step ih1 ih2 =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.loop_not_looping_inv_done h_pc h_iter h_run h_ch with ⟨ch1'', ch2'', h1, h2, h3⟩; subst_vars
    rcases ih1 h1 h_ty_σ0 h_ty_s0 (Program.Typed_loop_start h_pc h_iter h_ty) (by solve_cache_eq) h_valid_σ0 h_valid_s0 with ⟨ _, ⟨ h_compat_s, h_compat_σ ⟩ ⟩
    rcases Program.Typed_loop_inv h_ty h_pc h_iter with ⟨h_ty_enter, h_ty_step, _⟩; subst_vars
    apply ih2 h2 _ _ _ (by solve_cache_eq) <;> solve_typed
  | loop_done_done b p tr Δσ1 Δs1 Δr h_pc h_iter h_ch h_enter h_step ih1 ih2 =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.loop_not_looping_inv_done h_pc h_iter h_run h_ch with ⟨ch1'', ch2'', h1, h2, h3⟩; subst_vars
    rcases ih1 h1 h_ty_σ0 h_ty_s0 (Program.Typed_loop_start h_pc h_iter h_ty) (by solve_cache_eq) h_valid_σ0 h_valid_s0 with ⟨ _, ⟨ h_compat_s, h_compat_σ ⟩⟩
    rcases Program.Typed_loop_inv h_ty h_pc h_iter with ⟨h_ty_enter, h_ty_step, _⟩; subst_vars
    apply ih2 h2 _ _ h_ty_step (by solve_cache_eq) _ _ <;> solve_typed

  | loop_escalate b p tr Δσ1 Δs1 h_pc h_iter h_enter ih =>
    rcases Program.Typed_inv_lt h_ty with ⟨lt', h_ty_lt⟩; subst_vars
    rcases Run.loop_not_looping_inv h_pc h_iter h_run with
      ⟨levels, σ2', s2', ch2'', h1, h2, h3⟩ | ⟨σ1, s1, ch1'', ch2'', h1, h2, h3⟩ <;> subst_vars
    all_goals
      cases ih h1 h_ty_σ0 h_ty_s0 (Program.Typed_loop_start h_pc h_iter h_ty) (by solve_cache_eq) h_valid_σ0 h_valid_s0
      solve_typed

  | loop_escalate_Δbr b p tr Δσ1 Δs1 h_pc h_iter h_ch h_enter ih =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.loop_not_looping_inv_escalate h_pc h_iter h_run h_ch with
      ⟨levels, σ2, s2, ch2'', h1, h2, h3⟩ ; subst_vars
    cases ih h1 h_ty_σ0 h_ty_s0 (Program.Typed_loop_start h_pc h_iter h_ty) (by solve_cache_eq) h_valid_σ0 h_valid_s0
    solve_typed

  | loop_escalate_done b p tr Δσ1 Δs1 h_pc h_iter h_ch h_enter h_step ih =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.loop_not_looping_inv_escalate h_pc h_iter h_run h_ch with
      ⟨levels, σ2', s2', ch2'', h1, h2, h3⟩; subst_vars
    rcases ih h1 h_ty_σ0 h_ty_s0 (Program.Typed_loop_start h_pc h_iter h_ty) (by solve_cache_eq) h_valid_σ0 h_valid_s0 with ⟨ h_ty_Δr, h ⟩
    solve_typed <;> grind

  | iter_stop_Δstop b p tr Δσ1 Δσ2 Δs1 Δs2 h_pc h_iter h_ch h_enter ih =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Program.Typed_iter h_pc h_iter h_ty with ⟨ h_ty_enter, _, _, h_lt ⟩ ; subst_vars
    rcases Run.loop_looping_inv_iter_stop h_pc h_iter h_run h_ch with
      ⟨levels, σ2', s2', ch2'', h1, h2, h3⟩ | ⟨σ1, s1, ch1'', h1, h2, h3⟩ <;> subst_vars
    all_goals
      cases ih h1 h_ty_σ0 h_ty_s0 h_ty_enter (by solve_cache_eq) h_valid_σ0 h_valid_s0
      solve_typed

  | iter_stop_iter b p tr Δσ1 Δs1 h_pc h_iter h_ch h_enter h_loop ih =>
    rcases Program.Typed_iter h_pc h_iter h_ty with ⟨h_ty_enter, _, _, h_lt⟩; subst_vars
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.loop_looping_inv_iter_stop h_pc h_iter h_run h_ch with
      ⟨levels, σ2', s2', ch2'', h1, h2, h3⟩ | ⟨σ1, s1, ch1'', h1, h2, h3⟩ <;> subst_vars
    · rcases ih h1 h_ty_σ0 h_ty_s0 h_ty_enter (by solve_cache_eq) h_valid_σ0 h_valid_s0 with ⟨h_ty_Δr, h_valid_Δr⟩
      have h_ty_old := Run.Typed h_run h_ty h_ty_σ0 h_ty_s0
      cases h_ty_Δr with | repl _ _ _ h_ty_enter =>
      have h_ty_new := Run.Typed h_loop h_ty (by cases h_ty_enter; assumption) (by cases h_ty_enter; grind)
      solve_typed
    · rcases ih h1 h_ty_σ0 h_ty_s0 h_ty_enter (by solve_cache_eq) h_valid_σ0 h_valid_s0 with ⟨ h_ty_Δr, ⟨ h_compat_s, h_compat_σ ⟩⟩
      have h_ty_old := Run.Typed h_run h_ty h_ty_σ0 h_ty_s0; cases h_ty_old
      have h_ty_new := Run.Typed h_loop h_ty
        (QStore.Compat_Typed (by assumption) h_compat_σ)
        (Stack.Typed_compat (by assumption) h_compat_s)
      solve_typed

  | iter_done b p tr Δσ1 Δs1 h_pc h_iter h_enter ih
  | iter_escalate b p tr Δσ1 Δs1 h_pc h_iter h_enter ih =>
    rcases Program.Typed_iter h_pc h_iter h_ty with ⟨h_ty_enter, _, _, h_lt⟩; subst_vars
    rcases Run.loop_looping_inv h_pc h_iter h_run with
      ⟨levels, σ2, s2, ch2'', h1, h2, h3⟩ | (⟨s2', σ2', ch1'', ch2'', h1, h2, h3⟩ | ⟨σ1, s1, ch1'', h1, h2, h3⟩) <;> subst_vars
    any_goals
      cases ih h1 h_ty_σ0 h_ty_s0 h_ty_enter (by solve_cache_eq) h_valid_σ0 h_valid_s0
      solve_typed

  | iter_cont_Δcont b p tr Δσ1 Δs1 Δr h_pc h_iter h_ch h_enter h_loop ih1 ih2
  | iter_cont_cont b p tr Δσ1 Δs1 Δr h_pc h_iter h_ch h_enter h_loop ih1 ih2 =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.loop_looping_inv_iter_cont h_pc h_iter h_run h_ch with ⟨ch1'', ch2'', h1, h2, h3⟩; subst_vars
    rcases Program.Typed_iter h_pc h_iter h_ty with ⟨ h_ty_enter, _, _, h_lt ⟩ ; subst_vars
    rcases ih1 h1 h_ty_σ0 h_ty_s0 h_ty_enter (by solve_cache_eq) h_valid_σ0 h_valid_s0 with ⟨ _, ⟨ h_valid_s, h_valid_σ ⟩⟩
    apply ih2 h2 _ _ h_ty (by solve_cache_eq) <;> solve_typed


end Validity
