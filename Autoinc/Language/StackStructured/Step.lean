module
public import Autoinc.Language.StackStructured.Syntax
public import Autoinc.Language.StackStructured.Trace
public import Autoinc.Language.StackStructured.Typing
public import Autoinc.Language.StackStructured.Values
public import Batteries.Tactic.Init

@[expose] public section

open Instruction
open ValueType Value ΔValue

inductive CacheEntry where
| mul (st : Int × Int)
| gt (d : Int)
| jump_if_true (σIn : QStore) (stkIn : Stack)
| jump_if_false (σIn : QStore) (stkIn : Stack)
| escalate
| done (stk : Stack) (σ : QStore)
| iter_stop
| iter_cont (stk : Stack) (σ : QStore)


abbrev DiffCache Tr [Trace Tr] := Cache Tr CacheEntry

variable {Tr : Type} [Trace Tr]

@[grind] inductive Step : Point → Tr → DiffCache Tr → QStore → Stack → Stack → QStore → DiffCache Tr → Prop where
| push p tr ch σ s i :
    p.inst? = some (push i) →
    Step p tr ch σ s (vint i::s) σ ch
| drop p tr ch σ s v :
    p.inst? = some drop →
    Step p tr ch σ (v::s) s σ ch
| swap p tr ch σ s v1 v2 :
    p.inst? = some swap →
    Step p tr ch σ (v1::v2::s) (v2::v1::s) σ ch
| getlocal p tr ch σ s name v :
    p.inst? = some (getlocal name) →
    σ[name]? = some v →
    Step p tr ch σ s (v::s) σ ch
| setlocal p tr ch σ s name v :
    p.inst? = some (setlocal name) →
    Step p tr ch σ (v::s) s (σ.insert name v) ch
| add p tr ch σ s i1 i2 i :
    p.inst? = some add →
    i = (ΔInt.Add.op Id).f (i1,i2) →
    Step p tr ch σ (vint i1::vint i2::s) (vint i::s) σ ch
| sub p tr ch σ s i1 i2 i :
    p.inst? = some sub →
    i = (ΔInt.Sub.op Id).f (i1,i2) →
    Step p tr ch σ (vint i1::vint i2::s) (vint i::s) σ ch
| mul p tr ch σ s i1 i2 i st :
    p.inst? = some mul →
    (i, st) = (ΔInt.Mul.op (StateM (Int × Int))).f (i1,i2) (0,0) →
    Step p tr ch σ (vint i1::vint i2::s) (vint i::s) σ (ch.insert tr  (CacheEntry.mul st))
| gt p tr ch σ s i1 i2 b st :
    p.inst? = some gt →
    (b, st) = (ΔInt.GreaterThan.op (StateM Int)).f (i1,i2) 0 →
    Step p tr ch σ (vint i1::vint i2::s) (vbool b::s) σ (ch.insert tr (CacheEntry.gt st))

@[grind .] theorem Step.isStep {tr : Tr} :
    Step p tr ch0 σ0 s0 s1 σ1 ch1 → p.isStep := by
  intro R; cases R <;> simp_all

@[grind] inductive ΔStep : Point → Tr → DiffCache Tr → ΔQStore → ΔStack → ΔStack → ΔQStore → DiffCache Tr → Prop where
| push p tr Δσ Δs :
    p.inst? = some (push _) →
    ΔStep p tr ch Δσ Δs (Δint 0::Δs) Δσ ch
| drop p tr Δσ Δs Δv :
    p.inst? = some drop →
    ΔStep p tr ch Δσ (Δv::Δs) Δs Δσ ch
| swap p tr Δσ Δs Δv1 Δv2 :
    p.inst? = some swap →
    ΔStep p tr ch Δσ (Δv1::Δv2::Δs) (Δv2::Δv1::Δs) Δσ ch
| getlocal p tr Δσ Δs name Δv :
    p.inst? = some (getlocal name) →
    Δσ[name]? = some Δv →
    ΔStep p tr ch Δσ Δs (Δv::Δs) Δσ ch
| setlocal p tr Δσ Δs name Δv :
    p.inst? = some (setlocal name) →
    ΔStep p tr ch Δσ (Δv::Δs) Δs (Δσ.insert name Δv) ch
| add p tr Δσ Δs Δi1 Δi2 Δi :
    p.inst? = some add →
    Δi = (ΔInt.Add.op Id).Δf (ΔProd._1_2 Δi1 Δi2) →
    ΔStep p tr ch Δσ (Δint Δi1::Δint Δi2::Δs) (Δint Δi.sum::Δs) Δσ ch
| sub p tr Δσ Δs Δi1 Δi2 Δi :
    p.inst? = some sub →
    Δi = (ΔInt.Sub.op Id).Δf (ΔProd._1_2 Δi1 Δi2) →
    ΔStep p tr ch Δσ (Δint Δi1::Δint Δi2::Δs) (Δint Δi.sum::Δs) Δσ ch
| mul p tr Δσ Δs Δi1 Δi2 Δi st st' :
    p.inst? = some mul →
    ch[tr]? = some (CacheEntry.mul st) →
    (Δi,st') = (ΔInt.Mul.op (StateM (Int × Int))).Δf (ΔProd._1_2 Δi1 Δi2) st →
    ΔStep p tr ch Δσ (Δint Δi1::Δint Δi2::Δs) (Δint Δi.sum::Δs) Δσ (ch.insert tr (CacheEntry.mul st'))
| gt p tr Δσ Δs Δi1 Δi2 Δb st st' :
    p.inst? = some gt →
    ch[tr]? = some (CacheEntry.gt st) →
    (Δb,st') = (ΔInt.GreaterThan.op (StateM Int)).Δf (ΔProd._1_2 Δi1 Δi2) st →
    ΔStep p tr ch Δσ (Δint Δi1::Δint Δi2::Δs) (Δbool Δb.prod::Δs) Δσ (ch.insert tr (CacheEntry.gt st'))

@[grind .] theorem ΔStep.isStep {tr : Tr} :
    ΔStep p tr ch0 Δσ0 s0 s1 Δσ1 ch1 → p.isStep := by
  intro R; cases R <;> simp_all


section Step_Properties

variable {Tr : Type} [LawfulTrace Tr]

theorem Step.congruence {tr : Tr}
  (h_step1 : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  (h_step2 : Step p tr ch0' σ0 s0 s2 σ2 ch1')
  (h_eq_ch : ch0 ≈[p, tr] ch0') :
  σ1 = σ2 ∧ s1 = s2 ∧ (ch1 ≈[p, tr] ch1') := by
    cases h_step1 with
    | mul _ _ _ _ _ _ m => cases h_step2 with
      | mul _ _ _ _ _ _ m' => split_ands
                              · rfl
                              · simp; cases m; cases m'; rfl
                              · cases m; cases m'; apply Cache.equiv_insert h_eq_ch
      | _ => simp_all
    | gt _ _ _ _ _ _ m => cases h_step2 with
      | gt _ _ _ _ _ _ m' => split_ands
                             · rfl
                             · simp; cases m; cases m'; rfl
                             · cases m; cases m'; apply Cache.equiv_insert h_eq_ch
      | _ => simp_all
    | _ => cases h_step2 <;> simp_all

@[grind .] theorem Step.cache_unreachable {tr : Tr}
    (p' : Point) (tr' : Tr)
    (h_step : Step p tr ch0 σ0 s0 s1 σ1 ch1)
    (h_unreach : ¬ Trace.Reachable tr' tr p') :
    (ch0 ≈[p', tr'] ch1) := by
  cases h_step <;> simp_all [equiv_refl] <;> symm <;> apply Cache.equiv_insert_unreachable h_unreach <;> apply equiv_refl

@[grind .] theorem Step.cache_unreachable_eq {tr : Tr}
    (h_step : Step p tr ch0 σ0 s0 s1 σ1 ch1)
    (h_unreach : ¬ Trace.Reachable tr tr' p') :
    (ch0[tr']? = ch1[tr']?) := by
  cases h_step <;> try rfl
  · symm; apply Cache.insert_diff; exact Trace.not_reachable_neq h_unreach
  · symm; apply Cache.insert_diff; exact Trace.not_reachable_neq h_unreach

theorem Step.push_eq {tr : Tr}
  (h_pc : p.inst? = some (Instruction.push i))
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : σ0 = σ1 ∧ s1 = vint i::s0
  := by cases h_run <;> simp_all
theorem Step.drop_eq {tr : Tr}
  (h_pc : p.inst? = some Instruction.drop)
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : exists v s0', σ0 = σ1 ∧ s0 = v :: s0' ∧ s1 = s0'
  := by cases h_run <;> simp_all
theorem Step.swap_eq {tr : Tr}
  (h_pc : p.inst? = some Instruction.swap)
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : exists v1 v2 s0', σ0 = σ1 ∧ s0 = v1::v2::s0' ∧ s1 = v2::v1::s0'
  := by cases h_run <;> simp_all; grind
theorem Step.getlocal_eq {tr : Tr}
  (h_pc : p.inst? = some (Instruction.getlocal name))
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : exists v, σ0 = σ1 ∧ σ0[name]? = some v ∧ s1 = v :: s0
  := by cases h_run <;> simp_all
theorem Step.setlocal_eq {tr : Tr}
  (h_pc : p.inst? = some (Instruction.setlocal name))
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : exists v s0', s0 = v :: s0' ∧ s1 = s0' ∧ σ1 = σ0.insert name v
  := by cases h_run <;> simp_all ; grind
theorem Step.add_eq {tr : Tr}
  (h_pc : p.inst? = some Instruction.add)
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : exists i1 i2 s0', σ0 = σ1 ∧ s0 = vint i1::vint i2::s0' ∧ s1 = vint ((ΔInt.Add.op Id).f (i1,i2))::s0'
  := by cases h_run <;> simp_all ; grind
theorem Step.sub_eq {tr : Tr}
  (h_pc : p.inst? = some Instruction.sub)
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : exists i1 i2 s0', σ0 = σ1 ∧ s0 = vint i1::vint i2::s0' ∧ s1 = vint ((ΔInt.Sub.op Id).f (i1,i2))::s0'
  := by cases h_run <;> simp_all ; grind
theorem Step.mul_eq {tr : Tr}
  (h_pc : p.inst? = some Instruction.mul)
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : exists i1 i2 s0',
      σ0 = σ1 ∧
      s0 = vint i1::vint i2::s0' ∧
      s1 = vint ((ΔInt.Mul.op (StateM (Int × Int))).f (i1,i2) (0,0)).1::s0' ∧
      ch1 = ch0.insert tr (CacheEntry.mul ((ΔInt.Mul.op (StateM (Int × Int))).f (i1,i2) (0,0)).2)
  := by cases h_run with
    | mul _ _ _ _ _ _ m => simp; grind
    | _ => simp_all
theorem Step.gt_eq {tr : Tr}
  (h_pc : p.inst? = some Instruction.gt)
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : exists i1 i2 s0',
      σ0 = σ1 ∧
      s0 = vint i1::vint i2::s0' ∧
      s1 = vbool ((ΔInt.GreaterThan.op (StateM Int)).f (i1,i2) 0).1::s0' ∧
      ch1 = ch0.insert tr (CacheEntry.gt ((ΔInt.GreaterThan.op (StateM Int)).f (i1,i2) 0).2)
  := by cases h_run with
    | gt _ _ _ _ _ _ m => simp; grind
    | _ => simp_all

theorem Stack.valid_1 {s : Stack} {Δs : ΔStack} :
  s ⊢ Δv1 :: Δs →
  ∃ v1 tl, s = v1 :: tl := by
  intro h; cases h; simp

theorem Stack.valid_2 {s : Stack} {Δs : ΔStack} :
  s ⊢ Δv1 :: Δv2 :: Δs →
  ∃ v1 v2 tl, s = v1 :: v2 :: tl := by
  intro h; cases h with
  | cons _ b => cases b; simp

theorem Stack.valid_2_int {s : Stack} {Δs : ΔStack} :
  s ⊢ Δint Δi1 :: Δint Δi2 :: Δs →
  ∃ i1 i2 tl, s = vint i1 :: vint i2 :: tl := by
  intro h
  rcases Stack.valid_2 h with ⟨v1, v2, tl, hs⟩; subst s
  cases v1 <;> cases v2 <;> simp [Change.valid, Stack.valid] at *

@[grind .] theorem Step.valid {tr : Tr} :
    Step p tr ch0 σ0 s0 s1 σ1 ch1 →
    ΔStep p tr ch1' Δσ0 Δs0 Δs1 Δσ1 ch2 →
    σ0 ⊢ Δσ0 →
    s0 ⊢ Δs0 →
    σ1 ⊢ Δσ1 ∧ s1 ⊢ Δs1 := by grind

theorem Step.correct {tr : Tr} :
    Step p tr ch0 σ0 s0 s1 σ1 ch1 →
    ΔStep p tr ch1' Δσ0 Δs0 Δs1 Δσ1 ch2 →
    (ch1[tr]? = ch1'[tr]?) →
    Step p tr ch0' (σ0 ⨁ Δσ0) (s0 ⨁ Δs0) s2 σ2 ch2' →
    σ2 = σ1 ⨁ Δσ1 ∧ s2 = s1 ⨁ Δs1 := by
  intros h_step h_Δstep h_equiv h_scratch
  cases h_Δstep with
  | push p pc Δσ0 ch3 h_pc =>
    simp_all [push_eq h_pc h_step]; simp_all [push_eq h_pc h_scratch]
  | drop p pc  Δσ0 Δs0 Δv h_pc =>
    obtain ⟨ v1, s0', h0, h1, h2 ⟩ := drop_eq h_pc h_step
    obtain ⟨ v1_s, s0'_s, h0_s, h1_s, h2_s ⟩ := drop_eq h_pc h_scratch
    simp_all
  | swap p pc Δσ0 Δs0 Δv1 Δv2 h_pc =>
    obtain ⟨ v1, v2, s0', h0, h1, h2 ⟩ := swap_eq h_pc h_step
    obtain ⟨ v1_s, v2_s, s0'_s, h0_s, h1_s, h2_s ⟩ := swap_eq h_pc h_scratch
    simp_all
  | getlocal p pc Δσ0 Δs0 name Δv h_pc h_Δs =>
    obtain ⟨ v,  h0, h1, h2 ⟩ := getlocal_eq h_pc h_step
    obtain ⟨ v_s, h0_s, h1_s, h2_s ⟩ := getlocal_eq h_pc h_scratch
    subst_vars; simp_all
  | setlocal p pc Δσ0 Δs0 name Δv h_pc =>
    obtain ⟨ v, s0', h0, h1, h2 ⟩ := setlocal_eq h_pc h_step
    obtain ⟨ v_s, s0'_s, h0_s, h1_s, h2_s ⟩ := setlocal_eq h_pc h_scratch
    subst_vars; simp_all
  | add p pc Δσ0 Δs0 Δi1 Δi2 Δi h_pc h_i =>
    obtain ⟨ i1, i2, s0', h0, h1, h2 ⟩ := add_eq h_pc h_step
    obtain ⟨ i1_s, i2_s, s0'_s, h0_s, h1_s, h2_s ⟩ := add_eq h_pc h_scratch
    simp_all [ΔInt.Add.op, pure, Functor.map, Seq.seq]
    grind
  | sub p pc Δσ0 Δs0 Δi1 Δi2 Δi h_pc h_i =>
    obtain ⟨ i1, i2, s0', h0, h1, h2 ⟩ := sub_eq h_pc h_step
    obtain ⟨ i1_s, i2_s, s0'_s, h0_s, h1_s, h2_s ⟩ := sub_eq h_pc h_scratch
    simp_all [ΔInt.Sub.op, pure, Functor.map, Seq.seq]; grind
  | mul p pc Δσ0 Δs0 Δi1 Δi2 Δi st st' h_pc h_cache hs =>
    obtain ⟨ i1, i2, s0', h0, h1, h2 ⟩ := mul_eq h_pc h_step
    obtain ⟨ i1_s, i2_s, s0'_s, h0_s, h1_s, h2_s ⟩ := mul_eq h_pc h_scratch
    simp_all [ΔInt.Mul.op, Functor.map, Seq.seq]
    repeat rw [LawfulMonadStateOf.modifyGet_eq] at *
    simp_all [bind, StateT.bind, Functor.map, StateT.map, get, getThe, MonadStateOf.get,
      StateT.get, pure, set, StateT.set, StateT.pure]
    grind
  | gt p pc Δσ0 Δs0 Δi1 Δi2 Δb st st' h_pc h_cache hs =>
    obtain ⟨ i1, i2, s0', h0, h1, h2 ⟩ := gt_eq h_pc h_step
    obtain ⟨ i1_s, i2_s, s0'_s, h0_s, h1_s, h2_s ⟩ := gt_eq h_pc h_scratch
    simp_all [ΔInt.GreaterThan.op, Functor.map, Seq.seq]
    repeat rw [LawfulMonadStateOf.modifyGet_eq] at *
    simp_all [bind, StateT.bind, Functor.map, StateT.map, get, getThe, MonadStateOf.get,
      StateT.get, pure, set, StateT.set, StateT.pure, Change.patch]
    split at * <;> split at * <;> split at * <;> simp_all
    · omega
    · by_cases h : i2 < i1 <;> grind
    · by_cases h : i2 < i1 <;> grind
    · omega

@[grind .] theorem ΔStep.cache_unreachable {tr : Tr}
    (p' : Point) (tr' : Tr)
    (h_step : ΔStep p tr ch0 σ0 s0 s1 σ1 ch1)
    (h_unreach : ¬ Trace.Reachable tr' tr p') :
    (ch0 ≈[p', tr'] ch1) := by
  cases h_step
  <;> have h_equiv : ch0 ≈[p', tr'] ch0 := equiv_refl ch0
  <;> symm
  <;> simp_all [Cache.equiv_insert_unreachable h_unreach h_equiv]

@[grind .] theorem Step.Typed {tr : Tr}
    (h_ty : Program.Typed ctx lt p stk1 stk2)
    (h_store : σ0.Typed ctx)
    (h_step : Step p tr ch0 σ0 s0 s1 σ1 ch1)
    (h_s0 : s0.Typed stk1) :
    ∃ stk1', s1.Typed stk1' ∧ σ1.Typed ctx ∧ Program.Typed ctx lt p.step stk1' stk2 := by
  cases h_ty with
  | nil => cases h_step <;> simp_all
  | push i _ h_inst h_ty0 => cases h_step <;> simp_all; exists tint :: stk1; simp_all [Value.Typed.vint, Stack.Typed.cons]
  | drop t stk0 h_inst h_ty0 => cases h_step <;> cases h_s0 <;> grind
  | swap t1 t2 stk0 h_inst h_ty0 =>
    cases h_step with
    | swap =>
      cases h_s0 with | cons a b c de f g =>
      cases g with | cons => exists t2 :: t1 :: stk0; grind
    | _ => simp_all
  | getlocal name t stk0 h_inst h_ctx h_ty0 =>
    exists t :: stk1
    cases h_step with
    | getlocal => simp_all; grind
    | _ => simp_all
  | setlocal name t stk0 h_inst h_ty0 => cases h_step <;> grind
  | add stk0 h_inst h_ty0 =>
    cases h_step with
    | add =>
      cases h_s0 with | cons a b c de f g =>
      cases g with | cons => exists tint :: stk0; grind
    | _ => simp_all
  | sub stk0 h_inst h_ty0 =>
    cases h_step with
    | sub =>
      cases h_s0 with | cons a b c de f g =>
      cases g with | cons => exists tint :: stk0; grind
    | _ => simp_all
  | mul stk0 h_inst h_ty0 =>
    cases h_step with
    | mul =>
      cases h_s0 with | cons a b c de f g =>
      cases g with | cons => exists tint :: stk0; grind
    | _ => simp_all
  | gt stk0 h_inst h_ty0 =>
    cases h_step with
    | gt =>
      cases h_s0 with | cons a b c de f g =>
      cases g with | cons => exists tbool :: stk0; grind
    | _ => simp_all
  | _ => cases h_step <;> grind

@[grind .] theorem ΔStep.Typed {tr : Tr}
    (h_store : Δσ0.Typed ctx)
    (h_ty : Program.Typed ctx lt p stk1 stk2)
    (h_step : ΔStep p tr ch0 Δσ0 Δs0 Δs1 Δσ1 ch1)
    (h_s0 : Δs0.Typed stk1) :
    ∃ stk1', Δs1.Typed stk1' ∧ Δσ1.Typed ctx ∧ Program.Typed ctx lt p.step stk1' stk2 := by
  cases h_ty with
  | nil => cases h_step <;> simp_all
  | push i _ h_inst h_ty0 => cases h_step <;> simp_all; exists tint :: stk1; simp_all [ΔValue.Typed.vint, ΔStack.Typed.cons]
  | drop t stk0 h_inst h_ty0 => cases h_step <;> cases h_s0 <;> grind
  | swap t1 t2 stk0 h_inst h_ty0 =>
    cases h_step with
    | swap =>
      cases h_s0 with | cons a b c de f g =>
      cases g with | cons => exists t2 :: t1 :: stk0; grind
    | _ => simp_all
  | getlocal name t stk0 h_inst h_ctx h_ty0 =>
    exists t :: stk1
    cases h_step with
    | getlocal => simp_all; grind
    | _ => simp_all
  | setlocal name t stk0 h_inst h_ty0 => cases h_step <;> grind
  | add stk0 h_inst h_ty0 =>
    cases h_step with
    | add =>
      cases h_s0 with | cons a b c de f g =>
      cases g with | cons => exists tint :: stk0; grind
    | _ => simp_all
  | sub stk0 h_inst h_ty0 =>
    cases h_step with
    | sub =>
      cases h_s0 with | cons a b c de f g =>
      cases g with | cons => exists tint :: stk0; grind
    | _ => simp_all
  | mul stk0 h_inst h_ty0 =>
    cases h_step with
    | mul =>
      cases h_s0 with | cons a b c de f g =>
      cases g with | cons => exists tint :: stk0; grind
    | _ => simp_all
  | gt stk0 h_inst h_ty0 =>
    cases h_step with
    | gt =>
      cases h_s0 with | cons a b c de f g =>
      cases g with | cons => exists tbool :: stk0; grind
    | _ => simp_all
  | _ => cases h_step <;> grind

end Step_Properties
