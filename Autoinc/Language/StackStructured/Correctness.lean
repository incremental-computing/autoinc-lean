module
public import Autoinc.Language.StackStructured.Semantics
public import Autoinc.Language.StackStructured.Validity
@[expose] public section
section Correctness

variable {Tr : Type} [LawfulTrace Tr]

open Instruction
open Std
open ValueType Value ΔValue
open PartialDifference


theorem Run.congruence {tr : Tr} :
  Run p tr ch σ0 s0 r1 ch1 →
  Run p tr ch' σ0 s0 r2 ch2 →
  (ch ≈[p, tr] ch') →
  r1 = r2 ∧ (ch1 ≈[p, tr] ch2) := by
  intro R1 R2 E
  induction R1 generalizing r2 ch' ch2 with
  | terminate => grind
  | step p tr' σ0' σ1' s0' s1' ch0' ch1' ch2' h_pc h_step h_run ih =>
    rcases (Run.step_inv (Step.isStep h_step) R2) with ⟨σ1'', s1'', ch1'', h_step', h_run'⟩
    rcases Step.congruence h_step h_step' E with ⟨ h_eq_σ', h_eq_s, h_eq_ch ⟩; subst_vars
    rcases ih h_run' (by solve_cache_eq) with ⟨h_eq_r, h_equiv2⟩; subst_vars
    grind

  | jump p tr' σ0' s0' ch1' levels h_pc =>
    have h_run' := Run.jump_inv h_pc R2
    grind

  | jump_if_true p tr' σ0' s0' ch0' levels h_pc =>
    rcases Run.jump_if_true_inv h_pc R2 with ⟨h_r, h_cache⟩; subst_vars
    constructor; rfl
    exact Cache.equiv_insert E

  | jump_if_false p tr' σ0' s0' ch0' ch1' levels r h_pc h_run ih =>
    rcases Run.jump_if_false_inv h_pc R2 with ⟨ch1'', h_run', h_cache⟩
    rcases ih h_run' (by grind) with ⟨h_eq_r, h_equiv2⟩; cases h_eq_r; subst_vars
    constructor; rfl

    apply Cache.equiv_insert
    exact Run.jump_if_false_cache_equiv h_pc h_run' h_run E h_equiv2

  | block_done b p tr' σ0' σ1' s0' s1' ch0' ch1' ch2' h_pc h_enter h_step ih1 ih2 =>
    cases Run.block_inv h_pc R2 with | inl h => grind; | inr h =>
    rcases h with ⟨σ2, s2, ch1'', ch2'', h1, h2, h3⟩; subst_vars
    cases h1 with | inr h1 => grind | inl h1 =>
    rcases ih1 h1 (by solve_cache_eq) with ⟨h_eq_r, h_equiv2⟩; cases h_eq_r
    rcases ih2 h2 (by solve_cache_eq) with ⟨h_eq_r, h_equiv3⟩; subst_vars
    constructor; rfl

    apply Cache.equiv_insert
    apply Run.block_done_cache_equiv h_pc h1 h_enter h2 h_step E (by solve_cache_eq) h_equiv3

  | block_break b p tr' σ0' σ1' s0' s1' ch0' ch1' ch2' h_pc h_enter h_step ih1 ih2 =>
    cases Run.block_inv h_pc R2 with | inl h => grind; | inr h =>
    rcases h with ⟨σ2, s2, ch1'', ch2'', h1, h2, h3⟩; subst_vars
    cases h1 with | inl h1 => grind | inr h1 =>
    rcases ih1 h1 (by solve_cache_eq) with ⟨h_eq_r, h_equiv2⟩; cases h_eq_r
    rcases ih2 h2 (by solve_cache_eq) with ⟨h_eq_r, h_equiv3⟩; subst_vars
    constructor; rfl

    apply Cache.equiv_insert
    apply Run.block_break_cache_equiv h_pc h1 h_enter h2 h_step E (by solve_cache_eq) h_equiv3

  | block_escalate b p tr' σ0' σ1' s0' s1' ch0' ch1' n h_pc h_enter ih1 =>
    cases Run.block_inv h_pc R2 with | inr h => grind; | inl h =>
    rcases h with ⟨σ2, s2, ch1'', ch2'', h1, h2, h3⟩; subst_vars
    rcases ih1 h1 (by solve_cache_eq) with ⟨h_eq_r, h_equiv2⟩; cases h_eq_r
    rcases ih1 h1 (by grind) with ⟨h_eq_r, h_equiv3⟩
    constructor; rfl

    apply Cache.equiv_insert
    apply Run.block_escalate_cache_equiv h_pc h1 h_enter E h_equiv2 (by solve_cache_eq)

  | loop_done b p tr' σ0' σ1' s0' s1' ch0' ch1' ch2' r h_pc h_iter h_enter h_step ih1 ih2 =>
    cases Run.loop_not_looping_inv h_pc h_iter R2 with | inl h => grind; | inr h =>
    rcases h with ⟨σ2, s2, ch1'', ch2'', h1, h2, h3⟩; subst_vars

    rcases ih1 h1 (by solve_cache_eq) with ⟨h_eq_r, h_equiv2⟩; cases h_eq_r
    rcases ih2 h2 (by solve_cache_eq) with ⟨h_eq_r, h_equiv3⟩; subst_vars
    constructor; rfl

    apply Cache.equiv_insert
    apply Run.loop_done_cache_equiv h_pc h_iter h1 h_enter h2 h_step E (by solve_cache_eq) h_equiv3

  | loop_escalate b p tr' σ0' σ1' s0' s1' ch0' ch1' n h_pc h_iter h_enter ih1 =>
    cases Run.loop_not_looping_inv h_pc h_iter R2 with | inr h => grind; | inl h =>
    rcases h with ⟨σ2, s2, ch1'', ch2'', h1, h2, h3⟩; subst_vars
    rcases ih1 h1 (by solve_cache_eq) with ⟨h_eq_r, h_equiv2⟩; cases h_eq_r
    constructor; rfl

    apply Cache.equiv_insert
    apply Run.loop_escalate_cache_equiv h_pc h_iter h1 h_enter E h_equiv2 (by solve_cache_eq)

  | iter_done b p tr' σ1' σ2' s1' s2' ch1' ch2' h_pc h_iter h_enter ih1 =>
    cases Run.loop_looping_inv h_pc h_iter R2 with | inl h => grind; | inr h =>
    cases h with | inl h => grind | inr h =>
    rcases h with ⟨σ2, s2, ch1'', h1, h2, h3⟩; subst_vars
    rcases ih1 h1 (by solve_cache_eq) with ⟨h_eq_r, h_equiv2⟩; cases h_eq_r
    constructor; rfl

    apply Cache.equiv_insert
    apply Run.iter_done_cache_equiv h_pc h_iter h1 h_enter E (by solve_cache_eq) h_equiv2 (by solve_cache_eq)

  | iter_escalate b p tr' σ1' σ2' s1' s2' n ch1' ch2' h_pc h_iter h_enter ih1 =>
    cases Run.loop_looping_inv h_pc h_iter R2 with | inr h => grind; | inl h =>
    rcases h with ⟨levels, σ2, s2, ch1'', h1, h2, h3⟩; subst_vars
    rcases ih1 h1 (by solve_cache_eq) with ⟨h_eq_r, h_equiv2⟩; cases h_eq_r
    constructor; rfl

    apply Cache.equiv_insert
    apply Run.iter_escalate_cache_equiv h_pc h_iter h1 h_enter E (by solve_cache_eq) h_equiv2 (by solve_cache_eq)

  | iter_cont b p tr' σ1' σ2' s1' s2' ch1' ch2' ch3' r h_pc h_iter h_enter h_loop ih1 ih2 =>
    cases Run.loop_looping_inv h_pc h_iter R2 with | inl h => grind; | inr h =>
    cases h with | inr h => grind | inl h =>
    rcases h with ⟨s2, σ2, ch1'', ch2'', h1, h2, h3⟩; subst_vars
    rcases ih1 h1 (by solve_cache_eq) with ⟨h_eq_r, h_equiv2⟩; cases h_eq_r

    rcases ih2 h2 (by solve_cache_eq) with ⟨h_eq_r, h_equiv3⟩; cases h_eq_r
    constructor; rfl

    apply Cache.equiv_insert
    apply Run.iter_cache_equiv h_pc h_iter h1 h_enter h2 h_loop E h_equiv3 (by solve_cache_eq) (by solve_cache_eq)

set_option maxHeartbeats 2000000

theorem ΔRun.correct {tr : Tr}
    (h_run : Run p tr ch0 σ0 s0 r ch1)
    (h_ty : Program.Typed ctx lt p stk0 stk1)
    (h_ty_σ : σ0.Typed ctx)
    (h_ty_s : s0.Typed stk0)
    (h_Δrun : ΔRun p tr ch2 Δσ0 Δs0 Δr ch3)
    (h_scratch : Run p tr ch4 (σ0 ⨁ Δσ0) (s0 ⨁ Δs0) r' ch5)
    (h_equiv : ch1 ≈[p, tr] ch2)
    (h_valid_σ : σ0 ⊢ Δσ0)
    (h_valid_s : s0 ⊢ Δs0)
    (h_equiv' : ch0 ≈[p, tr] ch4) :
    r' = (r ⨁ Δr) := by
  induction h_Δrun generalizing σ0 s0 ch0 ch1 stk0 stk1 lt ch4 ch5 r r' with
  | terminate _ _ _ _ h_pc =>
    rcases Run.terminate_eq h_pc h_run with ⟨h_r, _⟩
    rcases Run.terminate_eq h_pc h_scratch with ⟨h_s, _⟩; subst_vars
    exact Result.patch_done

  | step p tr _ _ _ _ _ h_Δstep _ ih =>
    rcases Run.step_inv (ΔStep.isStep h_Δstep) h_run with ⟨σ', s', ch', h_step, h_run'⟩
    rcases Run.step_inv (ΔStep.isStep h_Δstep) h_scratch with ⟨σ_s', s_s', ch_s', h_step_s, h_run_s'⟩

    rcases Step.Typed h_ty h_ty_σ h_step h_ty_s with ⟨stk1, h_ty_s', h_ty_σ', h_ty'⟩
    rcases Step.correct h_step h_Δstep (by grind [Run.step_cache_eq_next h_run']) h_step_s; subst_vars
    apply ih h_run' h_ty' h_ty_σ' h_ty_s' h_run_s' (by solve_cache_eq) (by grind) (by grind) (by solve_cache_eq)

  | jump _ _ _ _ _ h_pc =>
    rcases Run.jump_inv h_pc h_run with ⟨h_r, _⟩
    rcases Run.jump_inv h_pc h_scratch with ⟨h_s, _⟩
    subst_vars
    exact Result.patch_br
  | jump_if_true_noc _ tr _ _ _ h_pc h_ch =>
    rcases Run.jump_if_true_inv_cache h_pc h_run (by rwa [← h_equiv tr Trace.reachable_refl] at h_ch) with ⟨h_r, _, _, _⟩; subst_vars
    rcases Run.jump_if_true_inv h_pc h_scratch with ⟨h_s, _⟩; subst r'
    exact Result.patch_br
  | jump_if_true_flip _ tr _ _ _ _ h_pc h_ch h_step =>
    rw [Result.patch_repl]
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.jump_if_true_inv_cache h_pc h_run h_ch with ⟨h_r, _, _, _⟩; subst_vars
    simp at h_scratch
    cases h_scratch with
    | jump_if_false _ _ _ _ _ _ _ _ _ h_step' =>
      rcases Run.congruence h_step h_step' (by solve_cache_eq) with ⟨h_r_eq, _⟩
      exact h_r_eq.symm
    | _ => simp_all
  | jump_if_false_noc _ tr _ _ _ _ h_pc h_ch _ ih =>
    rcases Run.jump_if_false_inv_cache h_pc h_run (by rwa [← h_equiv tr Trace.reachable_refl] at h_ch) with ⟨_, _, _, h_step, _⟩; subst_vars
    simp at h_scratch
    rcases Run.jump_if_false_inv h_pc h_scratch with ⟨_, h_step', _⟩
    rcases Program.Typed_jump_if_inv_lt h_ty h_pc with ⟨_, _, _⟩; subst_vars
    rcases Stack.Typed_cons_elim h_ty_s with ⟨_, h_ty_s⟩
    rcases Stack.valid_cons_elim h_valid_s with ⟨_, h_valid_s⟩
    exact ih h_step (Program.Typed_jump_if_false h_pc h_ty) h_ty_σ h_ty_s h_step' (by solve_cache_eq) h_valid_σ h_valid_s (by solve_cache_eq)
  | jump_if_false_flip _ tr _ _ _ h_pc h_ch =>
    rw [Result.patch_repl]
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.jump_if_false_inv_cache h_pc h_run h_ch with ⟨h_r, _, _, _⟩; subst_vars
    simp at h_scratch
    cases h_scratch <;> simp_all

  | block_done_Δdone _ _ tr _ _ _ _ _ h_pc h_ch h_enter h_step ih1 ih2
  | block_done_done _ _ tr _ _ _ h_pc h_ch h_enter h_step ih1 ih2
  | block_done_break _ _ tr _ _ _ h_pc h_ch h_enter h_step ih1 ih2 =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.block_inv_done h_pc h_run h_ch with ⟨ch1, ch2', (h1|h1), h2, h3⟩ <;> subst_vars
    all_goals
      rcases Run.block_inv h_pc h_scratch with
        ⟨σ2_s, s2_s, ch1_s'', ch2_s'', h1_s, h2_s, h3_s⟩ | ⟨σ2_s, s2_s, ch1_s'', ch2_s'', (h1_s|h1_s), h2_s, h3_s⟩ <;> subst_vars
      all_goals
        cases ih1 h1 (Program.Typed_block_enter h_pc h_ty) h_ty_σ h_ty_s h1_s (by solve_cache_eq) h_valid_σ h_valid_s (by solve_cache_eq)
      rcases ΔRun.valid h1 h_ty_σ h_ty_s (Program.Typed_block_enter h_pc h_ty) (by solve_cache_eq) h_valid_σ h_valid_s h_enter with ⟨_,⟨⟩⟩
      rcases Program.Typed_block_inv h_ty h_pc with ⟨h_ty_enter, h_ty_step⟩
      cases Run.Typed h1 h_ty_enter h_ty_σ h_ty_s
      apply ih2 h2 (by assumption) (by assumption) (by simp_all) (by (repeat rw [pdiff_correct (by grind)]); trivial) (by solve_cache_eq) (by grind) (by grind) (by solve_cache_eq)

  | block_escalate _ _ tr _ _ h_pc h_enter ih1 =>
    rcases Run.block_inv h_pc h_run with
      ⟨levels, s2', σ2', ch2'', h1, h2, h3⟩ | ⟨σ2', s2', ch1'', ch2'', (h1 | h1), h2, h3⟩ <;> subst_vars
    all_goals
      rcases Run.block_inv h_pc h_scratch with
        ⟨σ2_s, s2_s, ch1_s'', ch2_s'', h1_s, h2_s, h3_s⟩ | ⟨σ2_s, s2_s, ch1_s'', ch2_s'', (h1_s|h1_s), h2_s, h3_s⟩ <;> subst_vars
      all_goals
        cases ih1 h1 (Program.Typed_block_enter h_pc h_ty) h_ty_σ h_ty_s h1_s (by solve_cache_eq) h_valid_σ h_valid_s (by solve_cache_eq)
        try first | rfl | simp

  | block_escalate_Δbreak _ _ tr _ _ h_pc h_ch h_enter ih1
  | block_escalate_done _ _ tr _ _ h_pc h_ch h_enter h_step ih1
  | block_escalate_break _ _ tr _ _ h_pc h_ch h_enter h_step ih1 =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.block_inv_escalate h_pc h_run h_ch with ⟨levels, σ2, s2, ch2'', h1, h2, h3⟩; subst_vars
    rcases Run.block_inv h_pc h_scratch with
      ⟨σ2_s, s2_s, ch1_s'', ch2_s'', h1_s, h2_s, h3_s⟩ | ⟨σ2_s, s2_s, ch1_s'', ch2_s'', (h1_s|h1_s), h2_s, h3_s⟩ <;> subst_vars
    all_goals
      cases ih1 h1 (Program.Typed_block_enter h_pc h_ty) h_ty_σ h_ty_s h1_s (by solve_cache_eq) h_valid_σ h_valid_s (by solve_cache_eq)
      try first | rfl | rcases Run.congruence h_step h2_s (by solve_cache_eq) with ⟨⟨⟩,_⟩; rfl

  | loop_done_Δdone b p tr Δσ1 Δs1 Δr h_pc h_iter h_ch h_enter h_step ih1 ih2
  | loop_done_done b p tr Δσ1 Δs1 Δr h_pc h_iter h_ch h_enter h_step ih1 ih2 =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.loop_not_looping_inv_done h_pc h_iter h_run h_ch with ⟨ch1'', ch2'', h1, h2, h3⟩; subst_vars
    rcases Run.loop_not_looping_inv h_pc h_iter h_scratch with
      ⟨σ1_s, s1_s, ch1''_s, ch2''_s, h1_s, h2_s, h3_s⟩ | ⟨σ1_s, s1_s, ch1''_s, ch2''_s, h1_s, h2_s, h3_s⟩ <;> subst_vars
    all_goals
      cases ih1 h1 (Program.Typed_loop_start h_pc h_iter h_ty) h_ty_σ h_ty_s h1_s (by solve_cache_eq) h_valid_σ h_valid_s (by solve_cache_eq)
    rcases ΔRun.valid h1 h_ty_σ h_ty_s (Program.Typed_loop_start h_pc h_iter h_ty) (by solve_cache_eq) h_valid_σ h_valid_s h_enter with ⟨_,⟨⟩⟩
    rcases Program.Typed_loop_inv h_ty h_pc h_iter with ⟨h_ty_enter, h_ty_step, _⟩; subst_vars
    cases Run.Typed h1 h_ty_enter h_ty_σ h_ty_s
    first
    | apply ih2 h2 h_ty_step (by assumption) (by assumption) h2_s _ (by assumption) (by assumption) <;> solve_cache_eq
    | apply ih2 h2 h_ty_step (by assumption) (by assumption) (by (repeat rw [pdiff_correct (by grind)]); trivial) (by solve_cache_eq) (by grind) (by grind) (by solve_cache_eq)

  | loop_escalate b p tr Δσ1 Δs1 h_pc h_iter h_enter ih =>
    rcases Program.Typed_inv_lt h_ty with ⟨lt', h_ty_lt⟩; subst_vars
    rcases Run.loop_not_looping_inv h_pc h_iter h_run with
      ⟨levels, σ2', s2', ch2'', h1, h2, h3⟩ | ⟨σ1, s1, ch1'', ch2'', h1, h2, h3⟩ <;> subst_vars
    all_goals
      rcases Run.loop_not_looping_inv h_pc h_iter h_scratch with
        ⟨levels_s, σ2'_s, s2'_s, ch2''_s, h1_s, h2_s, h3_s⟩ | ⟨σ1_s, s1_s, ch1''_s, ch2''_s, h1_s, h2_s, h3_s⟩ <;> subst_vars
      all_goals
        cases ih h1 (Program.Typed_loop_start h_pc h_iter h_ty) h_ty_σ h_ty_s h1_s (by solve_cache_eq) h_valid_σ h_valid_s (by solve_cache_eq)
        try first | rfl | simp

  | loop_escalate_Δbr b p tr Δσ1 Δs1 h_pc h_iter h_ch h_enter ih
  | loop_escalate_done b p tr Δσ1 Δs1 h_pc h_iter h_ch h_enter h_step ih =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.loop_not_looping_inv_escalate h_pc h_iter h_run h_ch with
      ⟨levels, σ2', s2', ch2'', h1, h2, h3⟩; subst_vars
    rcases Run.loop_not_looping_inv h_pc h_iter h_scratch with
      ⟨levels_s, σ2'_s, s2'_s, ch2''_s, h1_s, h_step_s, h3_s⟩ | ⟨σ1_s, s1_s, ch1_s, ch2'_s, h1_s, h_step_s, h3_s⟩ <;> subst_vars
    all_goals
      cases ih h1 (Program.Typed_loop_start h_pc h_iter h_ty) h_ty_σ h_ty_s h1_s (by solve_cache_eq) h_valid_σ h_valid_s (by solve_cache_eq)
      try first | rfl | rcases Run.congruence h_step h_step_s (by solve_cache_eq) with ⟨⟨⟩,_⟩; rfl

  | iter_stop_Δstop b p tr Δσ1 Δσ2 Δs1 Δs2 h_pc h_iter h_ch h_enter ih
  | iter_stop_iter b p tr Δσ1 Δs1 h_pc h_iter h_ch h_enter h_loop ih =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Program.Typed_iter h_pc h_iter h_ty with ⟨ h_ty_enter, _, _, h_lt ⟩ ; subst_vars
    rcases Run.loop_looping_inv_iter_stop h_pc h_iter h_run h_ch with
      ⟨levels, σ2', s2', ch2'', h1, h2, h3⟩ | ⟨σ1, s1, ch1'', h1, h2, h3⟩ <;> subst_vars
    all_goals
      rcases Run.loop_looping_inv h_pc h_iter h_scratch with
        ⟨levels_s, σ2'_s, s2'_s, ch2''_s, h1_s, h_step_s, h3_s⟩ | (⟨levels_s, σ2'_s, s2'_s, ch2''_s, h1_s, h_step_s, h3_s⟩ | ⟨σ1_s, s1_s, ch1_s, h1_s, h2_s, h3_s⟩) <;> subst_vars
      all_goals
        cases ih h1 h_ty_enter h_ty_σ h_ty_s h1_s (by solve_cache_eq) h_valid_σ h_valid_s (by solve_cache_eq)
        try first | rfl | rcases Run.congruence h_loop h_step_s (by solve_cache_eq) with ⟨⟨⟩,_⟩; rfl

  | iter_done b p tr Δσ1 Δs1 h_pc h_iter h_enter ih
  | iter_escalate b p tr Δσ1 Δs1 h_pc h_iter h_enter ih =>
    rcases Run.loop_looping_inv h_pc h_iter h_run with
      ⟨levels, σ2, s2, ch2'', h1, h2, h3⟩ | (⟨s2', σ2', ch1'', ch2'', h1, h2, h3⟩ | ⟨σ1, s1, ch1'', h1, h2, h3⟩) <;> subst_vars
    all_goals
      rcases Program.Typed_iter h_pc h_iter h_ty with ⟨h_ty_enter, _, _, h_lt⟩; subst_vars
      rcases Run.loop_looping_inv h_pc h_iter h_scratch with
        ⟨levels_s, σ2'_s, s2'_s, ch2''_s, h1_s, h_step_s, h3_s⟩ | (⟨levels_s, σ2'_s, s2'_s, ch2''_s, h1_s, h_step_s, h3_s⟩ | ⟨σ1_s, s1_s, ch1_s, h1_s, h2_s, h3_s⟩) <;> subst_vars
      all_goals cases ih h1 h_ty_enter h_ty_σ h_ty_s h1_s (by solve_cache_eq) h_valid_σ h_valid_s (by solve_cache_eq)
      first | rfl | simp

  | iter_cont_Δcont b p tr Δσ1 Δs1 Δr h_pc h_iter h_ch h_enter h_loop ih1 ih2
  | iter_cont_cont b p tr Δσ1 Δs1 Δr h_pc h_iter h_ch h_enter h_loop ih1 ih2 =>
    rw [← h_equiv tr Trace.reachable_refl] at h_ch
    rcases Run.loop_looping_inv_iter_cont h_pc h_iter h_run h_ch with ⟨ch1'', ch2'', h1, h2, h3⟩; subst_vars
    rcases Program.Typed_iter h_pc h_iter h_ty with ⟨ h_ty_enter, _, _, h_lt ⟩ ; subst_vars

    rcases Run.loop_looping_inv h_pc h_iter h_scratch with
      ⟨levels_s, σ2'_s, s2'_s, ch2''_s, h1_s, h_step_s, h3_s⟩ | (⟨levels_s, σ2'_s, s2'_s, ch2''_s, h1_s, h_step_s, h3_s⟩ | ⟨σ1_s, s1_s, ch1_s, h1_s, h2_s, h3_s⟩); subst_vars
    all_goals cases ih1 h1 h_ty_enter h_ty_σ h_ty_s h1_s (by solve_cache_eq) h_valid_σ h_valid_s (by solve_cache_eq)
    rcases ΔRun.valid h1 h_ty_σ h_ty_s h_ty_enter (by solve_cache_eq) h_valid_σ h_valid_s h_enter with ⟨_,⟨⟩⟩
    apply ih2 h2 (by solve_typed) (by solve_typed) (by solve_typed) (by (repeat rw [pdiff_correct (by grind)]); trivial) (by solve_cache_eq) (by solve_typed) (by solve_typed) (by solve_cache_eq)

end Correctness
