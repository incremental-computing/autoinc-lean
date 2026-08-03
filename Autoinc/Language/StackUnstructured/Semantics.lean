module
public import Autoinc.Language.StackUnstructured.Syntax
public import Autoinc.Language.StackUnstructured.Trace
public import Autoinc.Language.StackUnstructured.Typing
public import Autoinc.Language.StackUnstructured.Values
public import Autoinc.Data.Int.Change
public import Autoinc.Data.Int.Operator
public import Batteries.Data.List

@[expose] public section

open Instruction
open Std
open ValueType Value ΔValue
open PartialDifference


section Initialization

inductive CacheEntry where
| mul (st : Int × Int)
| gt (d : Int)
| jump_if (b : Bool) (σIn σOut : QStore) (stkIn stkOut : Stack)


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
| label p tr ch σ s :
    p.inst? = some label →
    Step p tr ch σ s s σ ch

@[grind .] theorem Step.isStep {tr : Tr} :
    Step p tr ch0 σ0 s0 s1 σ1 ch1 → p.isStep := by
  intro R; cases R <;> grind

@[grind] inductive Run : Point → Tr → DiffCache Tr → QStore → Stack → Stack → QStore → DiffCache Tr → Prop where
| terminate p tr ch σ s :
    p.inst? = none →
    Run p tr ch σ s s σ ch
| step p tr σ1 σ2 σ3 s1 s2 s3 ch1 ch2 ch3 :
    p.inst? = some _ →
    Step p tr ch1 σ1 s1 s2 σ2 ch2 →
    Run p.step (Trace.next tr) ch2  σ2 s2 s3 σ3 ch3 →
    Run p tr ch1  σ1 s1 s3 σ3 ch3
| jump p tr σ1 σ2 s1 s2 ch1 ch2 target :
    p.inst? = some (jump target) →
    Run (p.jump target) (Trace.jump target tr) ch1 σ1 s1 s2 σ2 ch2 →
    Run p tr ch1 σ1 s1 s2 σ2 ch2
| jump_if_true p tr σ1 σ2 s1 s2 ch1 ch2 target :
    p.inst? = some (jump_if target) →
    Run (p.jump target) (Trace.jump target tr) ch1 σ1 s1 s2 σ2 ch2 →
    Run p tr ch1 σ1 (vbool true::s1) s2 σ2
      (ch2.insert tr (CacheEntry.jump_if true σ1 σ2 s1 s2))
| jump_if_false p tr σ1 σ2 s1 s2 ch1 ch2 target :
    p.inst? = some (jump_if target) →
    Run p.step (Trace.next tr) ch1 σ1 s1 s2 σ2 ch2 →
    Run p tr ch1 σ1 (vbool false::s1) s2 σ2
      (ch2.insert tr (CacheEntry.jump_if false σ1 σ2 s1 s2))


end Initialization



section Differential

variable {Tr : Type} [Trace Tr]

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
| label p tr Δσ Δs :
  p.inst? = some label →
  ΔStep p tr ch Δσ Δs Δs Δσ ch

@[grind .] theorem ΔStep.isStep {tr : Tr} :
    ΔStep p tr ch0 Δσ0 s0 s1 Δσ1 ch1 → p.isStep := by
  intro R; cases R <;> grind

@[grind] inductive ΔRun : Point → Tr → DiffCache Tr →  ΔQStore → ΔStack → ΔStack → ΔQStore → DiffCache Tr → Prop where
| terminate p tr Δσ Δs :
    p.inst? = none →
    ΔRun p tr ch Δσ Δs Δs Δσ ch
| step p tr Δσ1 Δσ2 Δσ3 Δs1 Δs2 Δs3 :
    ΔStep p tr ch1 Δσ1 Δs1 Δs2 Δσ2 ch2 →
    ΔRun p.step (Trace.next tr) ch2 Δσ2 Δs2 Δs3 Δσ3 ch3 →
    ΔRun p tr ch1 Δσ1 Δs1 Δs3 Δσ3 ch3
| jump p tr Δσ1 Δσ2 Δs1 Δs2 target :
    p.inst? = some (jump target) →
    ΔRun (p.jump target) (Trace.jump target tr) ch1 Δσ1 Δs1 Δs2 Δσ2 ch2 →
    ΔRun p tr ch1 Δσ1 Δs1 Δs2 Δσ2 ch2
| jump_if_true_noc p tr Δσ1 Δσ2 Δs1 Δs2 target :
    p.inst? = some (jump_if target) →
    ch1[tr]? = some (CacheEntry.jump_if true σIn σOut stkIn stkOut) →
    ΔRun (p.jump target) (Trace.jump target tr) ch1 Δσ1 Δs1 Δs2 Δσ2 ch2 →
    ΔRun p tr ch1 Δσ1 (Δbool ΔBool.noc::Δs1) Δs2 Δσ2
      (ch2.insert tr (CacheEntry.jump_if true (σIn ⨁ Δσ1) (σOut ⨁ Δσ2) (stkIn ⨁ Δs1) (stkOut ⨁ Δs2)))
| jump_if_true_flip p tr Δσ1 σ2 Δs1 s2 target :
    p.inst? = some (jump_if target) →
    ch1[tr]? = some (CacheEntry.jump_if true σIn σOut stkIn stkOut) →
    Run p.step (Trace.next tr) ch1 (σIn ⨁ Δσ1) (stkIn ⨁ Δs1) s2 σ2 ch2 →
    ΔRun p tr ch1 Δσ1 (Δbool ΔBool.flip::Δs1) (pdiff s2 stkOut) (pdiff σ2 σOut)
      (ch2.insert tr (CacheEntry.jump_if false (σIn ⨁ Δσ1) σ2 (stkIn ⨁ Δs1) s2))
| jump_if_false_noc p tr Δσ1 Δσ2 Δs1 Δs2 target :
    p.inst? = some (jump_if target) →
    ch1[tr]? = some (CacheEntry.jump_if false σIn σOut stkIn stkOut) →
    ΔRun p.step (Trace.next tr) ch1 Δσ1 Δs1 Δs2 Δσ2 ch2 →
    ΔRun p tr ch1 Δσ1 (Δbool ΔBool.noc::Δs1) Δs2 Δσ2
      (ch2.insert tr (CacheEntry.jump_if false (σIn ⨁ Δσ1) (σOut ⨁ Δσ2) (stkIn ⨁ Δs1) (stkOut ⨁ Δs2)))
| jump_if_false_flip p tr Δσ1 σ2 Δs1 s2 target :
    p.inst? = some (jump_if target) →
    ch1[tr]? = some (CacheEntry.jump_if false σIn σOut stkIn stkOut) →
    Run (p.jump target) (Trace.jump target tr) ch1 (σIn ⨁ Δσ1) (stkIn ⨁ Δs1) s2 σ2 ch2 →
    ΔRun p tr ch1 Δσ1 (Δbool ΔBool.flip::Δs1) (pdiff s2 stkOut) (pdiff σ2 σOut)
      (ch2.insert tr (CacheEntry.jump_if false (σIn ⨁ Δσ1) σ2 (stkIn ⨁ Δs1) s2))

end Differential




section Step_Properties

variable {Tr : Type} [LawfulTrace Tr]

open Value ΔValue


@[grind .] theorem Setoid.refl' [Setoid α] {a b : α} (h : a = b) : Setoid.r a b := by subst a; apply Setoid.refl

theorem Step.congruence {tr : Tr}
  (h_step1 : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  (h_step2 : Step p tr ch0' σ0 s0 s2 σ2 ch1')
  (h_eq_ch : ch0 ≈[p, tr] ch0') :
  σ1 = σ2 ∧ s1 = s2 ∧ (ch1 ≈[p, tr] ch1') := by
    cases h_step1 <;> cases h_step2 <;> try grind

@[grind .] theorem Step.cache_unreachable {tr : Tr}
    (h_step : Step p tr ch0 σ0 s0 s1 σ1 ch1)
    (h_unreach : ¬ Trace.Reachable tr' tr p') :
    (ch0 ≈[p', tr'] ch1) := by
  cases h_step <;> grind

@[grind .] theorem Step.cache_unreachable_eq {tr : Tr}
    (h_step : Step p tr ch0 σ0 s0 s1 σ1 ch1)
    (h_unreach : ¬ Trace.Reachable tr tr' p') :
    (ch0[tr']? = ch1[tr']?) := by
  cases h_step <;> try rfl
  · simp_all only [Cache.insert, getElem?]; grind
  · simp_all only [Cache.insert, getElem?]; grind

theorem Step.push_eq {tr : Tr}
  (h_pc : p.inst? = some (Instruction.push i))
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : σ0 = σ1 ∧ s1 = vint i::s0
  := by grind
theorem Step.drop_eq {tr : Tr}
  (h_pc : p.inst? = some Instruction.drop)
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : exists v s0', σ0 = σ1 ∧ s0 = v :: s0' ∧ s1 = s0'
  := by grind
theorem Step.swap_eq {tr : Tr}
  (h_pc : p.inst? = some Instruction.swap)
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : exists v1 v2 s0', σ0 = σ1 ∧ s0 = v1::v2::s0' ∧ s1 = v2::v1::s0'
  := by grind
theorem Step.getlocal_eq {tr : Tr}
  (h_pc : p.inst? = some (Instruction.getlocal name))
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : exists v, σ0 = σ1 ∧ σ0[name]? = some v ∧ s1 = v :: s0
  := by grind
theorem Step.setlocal_eq {tr : Tr}
  (h_pc : p.inst? = some (Instruction.setlocal name))
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : exists v s0', s0 = v :: s0' ∧ s1 = s0' ∧ σ1 = σ0.insert name v
  := by grind
theorem Step.add_eq {tr : Tr}
  (h_pc : p.inst? = some Instruction.add)
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : exists i1 i2 s0', σ0 = σ1 ∧ s0 = vint i1::vint i2::s0' ∧ s1 = vint ((ΔInt.Add.op Id).f (i1,i2))::s0'
  := by grind
theorem Step.sub_eq {tr : Tr}
  (h_pc : p.inst? = some Instruction.sub)
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : exists i1 i2 s0', σ0 = σ1 ∧ s0 = vint i1::vint i2::s0' ∧ s1 = vint ((ΔInt.Sub.op Id).f (i1,i2))::s0'
  := by grind
theorem Step.mul_eq {tr : Tr}
  (h_pc : p.inst? = some Instruction.mul)
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : exists i1 i2 s0',
      σ0 = σ1 ∧
      s0 = vint i1::vint i2::s0' ∧
      s1 = vint ((ΔInt.Mul.op (StateM (Int × Int))).f (i1,i2) (0,0)).1::s0' ∧
      ch1 = ch0.insert tr (CacheEntry.mul ((ΔInt.Mul.op (StateM (Int × Int))).f (i1,i2) (0,0)).2)
  := by grind
theorem Step.gt_eq {tr : Tr}
  (h_pc : p.inst? = some Instruction.gt)
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : exists i1 i2 s0',
      σ0 = σ1 ∧
      s0 = vint i1::vint i2::s0' ∧
      s1 = vbool ((ΔInt.GreaterThan.op (StateM Int)).f (i1,i2) 0).1::s0' ∧
      ch1 = ch0.insert tr (CacheEntry.gt ((ΔInt.GreaterThan.op (StateM Int)).f (i1,i2) 0).2)
  := by grind
theorem Step.label_eq {tr : Tr}
  (h_pc : p.inst? = some Instruction.label)
  (h_run : Step p tr ch0 σ0 s0 s1 σ1 ch1)
  : σ0 = σ1 ∧ s1 = s0
  := by grind

theorem Stack.valid_1 {s : Stack} {Δs : ΔStack} :
  s ⊢ Δv1 :: Δs →
  ∃ v1 tl, s = v1 :: tl := by
  intro h; cases h; grind

theorem Stack.valid_2 {s : Stack} {Δs : ΔStack} :
  s ⊢ Δv1 :: Δv2 :: Δs →
  ∃ v1 v2 tl, s = v1 :: v2 :: tl := by
  intro h; cases h with
  | cons a b => cases b ; grind

theorem Stack.valid_2_int {s : Stack} {Δs : ΔStack} :
  s ⊢ Δint Δi1 :: Δint Δi2 :: Δs →
  ∃ i1 i2 tl, s = vint i1 :: vint i2 :: tl := by
  intro h
  rcases Stack.valid_2 h with ⟨v1, v2, tl, hs⟩; subst s
  cases v1 <;> cases v2 <;> simp_all <;> grind

@[grind .] theorem Step.valid {tr : Tr} :
    Step p tr ch0 σ0 s0 s1 σ1 ch1 →
    ΔStep p tr ch1' Δσ0 Δs0 Δs1 Δσ1 ch2 →
    σ0 ⊢ Δσ0 →
    s0 ⊢ Δs0 →
    σ1 ⊢ Δσ1 ∧ s1 ⊢ Δs1 := by grind

theorem Step.correct {tr : Tr} :
    Step p tr ch0 σ0 s0 s1 σ1 ch1 →
    ΔStep p tr ch1' Δσ0 Δs0 Δs1 Δσ1 ch2 →
    s0 ⊢ Δs0 →
    (ch1[tr]? = ch1'[tr]?) →
    Step p tr ch0' (σ0 ⨁ Δσ0) (s0 ⨁ Δs0) s2 σ2 ch2' →
    σ2 = σ1 ⨁ Δσ1 ∧ s2 = s1 ⨁ Δs1 := by
  intros h_step h_Δstep h_valid h_equiv1 h_scratch
  cases h_Δstep with
  | push p pc Δσ0 Δs0 h_pc =>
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
    simp_all [ΔInt.Add.op, pure, Functor.map, Seq.seq]; grind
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
  | label p pc Δσ0 Δs0 h_pc =>
    simp_all [label_eq h_pc h_step]; simp_all [label_eq h_pc h_scratch]

@[grind .] theorem ΔStep.cache_unreachable {tr : Tr}
    (h_step : ΔStep p tr ch0 σ0 s0 s1 σ1 ch1)
    (h_unreach : ¬ Trace.Reachable tr' tr p') :
    (ch0 ≈[p', tr'] ch1) := by
  cases h_step <;> grind

end Step_Properties


section Run_Properties

variable {Tr : Type} [LawfulTrace Tr]

theorem Run.terminate_eq {tr : Tr}
  (h_pc : p.inst? = none)
  (h_run : Run p tr ch0 σ0 s0 s1 σ1 ch1)
  : σ0 = σ1 ∧ s1 = s0 ∧ ch1 = ch0
  := by grind
theorem Run.step_inv {tr : Tr}
  (h_pc : p.isStep)
  (h_run : Run p tr ch0 σ0 s0 s2 σ2 ch2)
  : exists σ1 s1 ch1, Step p tr ch0 σ0 s0 s1 σ1 ch1 ∧ Run p.step (Trace.next tr) ch1 σ1 s1 s2 σ2 ch2
  := by grind
theorem Run.jump_inv {tr : Tr}
  (h_pc : p.inst? = some (Instruction.jump target))
  (h_run : Run p tr ch0 σ0 s0 s1 σ1 ch1)
  :  Run (p.jump target) (Trace.jump target tr) ch0 σ0 s0 s1 σ1 ch1
  := by grind
theorem Run.jump_if_true_inv {tr : Tr}
  (h_pc : p.inst? = some (Instruction.jump_if target))
  (h_run : Run p tr ch0 σ0 (Value.vbool true::s0) s1 σ1 ch1)
  : exists ch1', Run (p.jump target) (Trace.jump target tr) ch0 σ0 s0 s1 σ1 ch1' /\ ch1 = ch1'.insert tr (CacheEntry.jump_if true σ0 σ1 s0 s1)
  := by grind
theorem Run.jump_if_true_inv_cache {tr : Tr}
  (h_pc : p.inst? = some (Instruction.jump_if target))
  (h_run : Run p tr ch0 σ0 s0 s1 σ1 ch1)
  (h_cache : ch1[tr]? = some (CacheEntry.jump_if true σIn σOut stkIn stkOut))
  : exists s0' ch1', s0 = Value.vbool true :: s0' ∧ Run (p.jump target) (Trace.jump target tr) ch0 σ0 s0.tail s1 σ1 ch1' /\ ch1 = ch1'.insert tr (CacheEntry.jump_if true σ0 σ1 s0.tail s1)
  := by cases h_run with | jump_if_false => simp_all | _ => grind
theorem Run.jump_if_false_inv {tr : Tr}
  (h_pc : p.inst? = some (Instruction.jump_if target))
  (h_run : Run p tr ch0 σ0 (Value.vbool false::s0) s1 σ1 ch1)
  :  exists ch1', Run p.step (Trace.next tr) ch0 σ0 s0 s1 σ1 ch1' ∧ ch1 = ch1'.insert tr (CacheEntry.jump_if false σ0 σ1 s0 s1)
  := by grind
theorem Run.jump_if_false_inv_cache {tr : Tr}
  (h_pc : p.inst? = some (Instruction.jump_if target))
  (h_run : Run p tr ch0 σ0 s0 s1 σ1 ch1)
  (h_cache : ch1[tr]? = some (CacheEntry.jump_if false σIn σOut stkIn stkOut))
  : exists s0' ch1', s0 = Value.vbool false :: s0' ∧ Run p.step (Trace.next tr) ch0 σ0 s0.tail s1 σ1 ch1' /\ ch1 = ch1'.insert tr (CacheEntry.jump_if false σ0 σ1 s0.tail s1)
  := by cases h_run with | jump_if_true => simp_all | _ => grind

@[grind .] theorem Program.Typed_Step {tr : Tr}
    (h_ty : Program.Typed ctx lt p stk1 stk2)
    (h_store : σ0.Typed ctx)
    (h_step : Step p tr ch0 σ0 s0 s1 σ1 ch1)
    (h_s0 : s0.Typed stk1) :
    ∃ stk1', s1.Typed stk1' ∧ σ1.Typed ctx ∧ Program.Typed ctx lt p.step stk1' stk2 := by
  cases h_ty with
  | nil => grind
  | push i _ h_inst h_ty0 => cases h_step <;> grind
  | drop t stk0 h_inst h_ty0 => cases h_step <;> cases h_s0 <;> grind
  | swap t1 t2 stk0 h_inst h_ty0 =>
    cases h_step with
    | swap =>
      cases h_s0 with | cons a b c de f g =>
      cases g with | cons => exists t2 :: t1 :: stk0; grind
    | _ => grind
  | getlocal name t stk0 h_inst h_ctx h_ty0 =>
    exists t :: stk1
    cases h_step with
    | getlocal => simp_all; grind
    | _ => grind
  | setlocal name t stk0 h_inst h_ty0 => cases h_step <;> grind
  | add stk0 h_inst h_ty0 =>
    cases h_step with
    | add =>
      cases h_s0 with | cons a b c de f g =>
      cases g with | cons => exists tint :: stk0; grind
    | _ => grind
  | sub stk0 h_inst h_ty0 =>
    cases h_step with
    | sub =>
      cases h_s0 with | cons a b c de f g =>
      cases g with | cons => exists tint :: stk0; grind
    | _ => grind
  | mul stk0 h_inst h_ty0 =>
    cases h_step with
    | mul =>
      cases h_s0 with | cons a b c de f g =>
      cases g with | cons => exists tint :: stk0; grind
    | _ => grind
  | gt stk0 h_inst h_ty0 =>
    cases h_step with
    | gt =>
      cases h_s0 with | cons a b c de f g =>
      cases g with | cons => exists tbool :: stk0; grind
    | _ => grind
  | label stk0 h_lt h_ty0 => cases h_step <;> grind
  | _ => cases h_step <;> grind

theorem Run.Typed {tr : Tr}
    (h_prog : Program.WellTyped ctx lt p.prog)
    (h_ty : Program.Typed ctx lt p stk1 stk2)
    (h_run : Run p tr ch1 σ1 s1 s2 σ2 ch2)
    (h_σ1 : σ1.Typed ctx)
    (h_s1 : s1.Typed stk1) :
    s2.Typed stk2 ∧ σ2.Typed ctx := by
  induction h_run generalizing stk1 stk2 with
  | terminate p tr ch s h_inst =>
    cases h_ty <;> grind
  | step p tr σ1 σ2 σ3 s1 s2 s3 ch1 ch2 ch3 h_inst h_step h_run ih  =>
    rcases Program.Typed_Step h_ty (by grind) h_step h_s1 with ⟨ stk_mid, h_s2_ty, h_σ2_ty, h_ty_mid ⟩
    apply ih h_prog h_ty_mid h_σ2_ty h_s2_ty
  | jump p tr σ1 σ2 s1 s2 ch1 ch2 target h_inst h_run ih =>
    apply ih h_prog _ (by grind) h_s1
    apply Program.Typed_jump <;> assumption
  | jump_if_true p tr σ1 σ2 s1 s2 ch1 ch2 target h_inst h_run ih =>
    cases h_s1 with | cons _ t _ stkt h_v h_s1 =>
    cases h_v
    apply ih h_prog _ (by grind) h_s1
    apply Program.Typed_jump_if_true <;> assumption
  | jump_if_false p tr σ1 σ2 s1 s2 ch1 ch2 target h_inst h_run ih =>
    cases h_s1 with | cons _ t _ stkt h_v h_s1 =>
    cases h_v
    apply ih h_prog _ (by grind) h_s1
    apply Program.Typed_jump_if_false <;> assumption


theorem Run.jump_if_compat {tr : Tr} {s0 s0' s1 s1' : Stack}
    (h_prog : Program.WellTyped ctx lt p.prog)
    (h_ty : Program.Typed ctx lt p (tbool::stk0) stk1)
    (h_ty_s0' : s0'.Typed stk0)
    (h_ty_σ0 : σ0.Typed ctx)
    (h_ty_σ0' : σ0'.Typed ctx)
    (h_run_true : Run p tr ch0 σ0 (Value.vbool true::s0) s1 σ1 ch1)
    (h_run_false : Run p tr ch0' σ0' (Value.vbool false::s0') s1' σ1' ch1')
    (h_compat_s : s0.compat s0') :
    σ1.compat σ1' ∧ s1.compat s1' := by
  rcases h_compat_s with ⟨ stkt, h1, h2 ⟩
  have h1' := h1.cons (Value.vbool true) tbool _ _ (by grind)
  have h2' := h2.cons (Value.vbool false) tbool _ _ (by grind)
  have ⟨h_true_s, h_true_σ⟩ := Run.Typed h_prog h_ty h_run_true (by grind) (by grind)
  have ⟨h_false_s, h_false_σ⟩ := Run.Typed h_prog h_ty h_run_false (by grind) (by grind)
  constructor
  · intro name
    replace h_true_σ := QStore.Typed_name h_true_σ name
    replace h_false_σ := QStore.Typed_name h_false_σ name
    cases h1 : σ1[name]? <;> cases h1' : σ1'[name]? <;> cases h_ctx : ctx[name]? <;> simp_all
    grind
  · exists stk1

@[grind .] theorem Run.cache_independent {tr : Tr}
    (h_run : Run p tr ch0 σ0 s0 s1 σ1 ch1)
    (h_indep : Trace.Independent tr tr') :
    (ch1 ≈[p', tr'] ch0) := by
  induction h_run generalizing p' tr' with
  | terminate => grind
  | step p tr'' σ0' σ1' σ2' s0' s1' s2' ch0' ch1' ch2' h_pc h_step h_run ih =>
    have h := Quotient.sound $ Step.cache_unreachable (p' := p') (tr' := tr') h_step (by grind)
    replace ih := Quotient.sound $ ih (p' := p') (tr' := tr') (by grind [Trace.Independent_next])
    apply Quotient.exact
    grind
  | jump => grind [Trace.Independent_jump]
  | jump_if_true =>  grind [Trace.Independent_jump]
  | jump_if_false => grind [Trace.Independent_next]

@[simp, grind .] theorem Run.cache_unreachable_eq {tr : Tr} {ch0 ch1 : DiffCache Tr}
    (h_run : Run p tr ch0 σ0 s0 s1 σ1 ch1)
    (h_unreach : ¬ Trace.Reachable tr tr' p) :
    ch1[tr']? = ch0[tr']? := by
  induction h_run generalizing tr' <;> grind

@[simp] theorem Run.step_cache_eq_next {p : Point} {tr : Tr} {ch0 ch1 : DiffCache Tr}
    (h_run : Run p.step (Trace.next tr) ch0 σ0 s0 s1 σ1 ch1) :
    ch1[tr]? = ch0[tr]? := by grind

@[grind .] theorem Run.step_cache_equiv {tr' : Tr} {ch2 ch2' : DiffCache Tr}
  (h_run : Run p.step (Trace.next tr') ch1 σ1 s1 s2 σ2 ch2)
  (h_run' : Run p.step (Trace.next tr') ch1' σ1' s1' s2' σ2' ch2')
  (h_equiv1 : ch1' ≈[p, tr'] ch1)
  (h_equiv2 : ch2' ≈[p.step, Trace.next tr'] ch2)
  (h_step : p.isStep):
  ch2' ≈[p, tr'] ch2 := by
  intro tr'' h_reach
  cases h_reach with
    | init h_eq =>
      rw [Run.step_cache_eq_next h_run, Run.step_cache_eq_next h_run']
      apply h_equiv1; apply Trace.Reachable.init
    | step h_neq h_reach' => apply h_equiv2 ; assumption
    | _ => simp_all; cases h_step

@[grind .] theorem Run.jump_cache_equiv {tr' : Tr} {ch2 ch2' : DiffCache Tr}
  (h_run : Run (p.jump target) (Trace.jump target tr') ch1 σ1 s1 s2 σ2 ch2)
  (h_run' : Run (p.jump target) (Trace.jump target tr') ch1' σ1' s1' s2' σ2' ch2')
  (h_equiv1 : ch1' ≈[p, tr'] ch1)
  (h_equiv2 : ch2' ≈[p.jump target, Trace.jump target tr'] ch2)
  (h_jump : p.inst? = some (Instruction.jump target)) :
  ch2' ≈[p, tr'] ch2 := by
  intro tr'' h_reach
  cases h_reach with
    | init h_eq =>
      rw [Run.cache_unreachable_eq h_run Trace.jump_not_reachable,
          Run.cache_unreachable_eq h_run' Trace.jump_not_reachable]
      apply h_equiv1; apply Trace.Reachable.init
    | jump h_neq h_reach' => apply h_equiv2; simp_all
    | _ => simp_all; try grind

@[grind .] theorem Run.jump_if_true_cache_equiv {tr' : Tr} {ch2 ch2' : DiffCache Tr}
  (h_run : Run (p.jump target) (Trace.jump target tr') ch1 σ1 s1 s2 σ2 ch2)
  (h_run' : Run (p.jump target) (Trace.jump target tr') ch1' σ1' s1' s2' σ2' ch2')
  (h_equiv1 : ch1' ≈[p, tr'] ch1)
  (h_equiv2 : ch2' ≈[p.jump target, Trace.jump target tr'] ch2)
  (h_equiv3 : ch2' ≈[p.step, Trace.next tr'] ch2)
  (h_jump_if : p.inst? = some (Instruction.jump_if target)) :
  ch2' ≈[p, tr'] ch2 := by
  intro tr'' h_reach
  cases h_reach with
    | init h_eq =>
      rw [Run.cache_unreachable_eq h_run Trace.jump_not_reachable,
          Run.cache_unreachable_eq h_run' Trace.jump_not_reachable]
      apply h_equiv1; apply Trace.Reachable.init
    | jump_if_true h_neq h_reach' => apply h_equiv2; simp_all
    | jump_if_false h_neq h_reach' => apply h_equiv3; simp_all
    | _ => grind

@[grind .] theorem Run.jump_if_false_cache_equiv {tr' : Tr} {ch2 ch2' : DiffCache Tr}
  (h_run : Run p.step (Trace.next tr') ch1 σ1 s1 s2 σ2 ch2)
  (h_run' : Run p.step (Trace.next tr') ch1' σ1' s1' s2' σ2' ch2')
  (h_equiv1 : ch1' ≈[p, tr'] ch1)
  (h_equiv2 : ch2' ≈[p.jump target, Trace.jump target tr'] ch2)
  (h_equiv3 : ch2' ≈[p.step, Trace.next tr'] ch2)
  (h_jump_if : p.inst? = some (Instruction.jump_if target)) :
  ch2' ≈[p, tr'] ch2 := by
  intro tr'' h_reach
  cases h_reach with
    | init h_eq =>
      rw [Run.cache_unreachable_eq h_run Trace.next_not_reachable,
          Run.cache_unreachable_eq h_run' Trace.next_not_reachable] at *
      apply h_equiv1; apply Trace.Reachable.init
    | jump_if_true => apply h_equiv2; simp_all
    | jump_if_false => apply h_equiv3; simp_all
    | _ => grind

theorem Run.congruence {tr : Tr} :
  Run p tr ch σ0 s0 s1 σ1 ch1 →
  Run p tr ch' σ0 s0 s2 σ2 ch2 →
  (ch ≈[p, tr] ch') →
  σ1 = σ2 ∧ s1 = s2 ∧ (ch1 ≈[p, tr] ch2) := by
  intro R1 R2 E
  induction R1 generalizing σ2 ch' ch2 s2 with
  | terminate => grind
  | step p tr' σ0' σ1' σ2' s0' s1' s2' ch0' ch1' ch2' h_pc h_step h_run ih =>
    rcases (Run.step_inv (Step.isStep h_step) R2) with ⟨σ1'', s1'', ch1'', h_step', h_run'⟩
    rcases Step.congruence h_step h_step' E with ⟨ h_eq_σ', h_eq_s, h_eq_ch ⟩; subst_vars
    rcases ih h_run' (Cache.equiv_step (Step.isStep h_step) h_eq_ch) with ⟨h_eq_σ'', h_eq_s'', h_equiv2⟩; subst_vars
    grind

  | jump p tr' σ0' σ1' s0' s1' ch0' ch1' target h_pc h_run ih =>
    have h_run' := Run.jump_inv h_pc R2
    grind

  | jump_if_true p tr' σ0' σ1' s0' s1' ch0' ch1' target h_pc h_run ih =>
    rcases Run.jump_if_true_inv h_pc R2 with ⟨ch1'', h_run', h_cache⟩
    simp_all only [Point.inst?, Point.jump]
    rcases ih h_run' (by grind) with ⟨h_eq_σ'', h_eq_s'', h_equiv2⟩; subst_vars
    repeat (constructor; trivial)

    apply Quotient.exact
    apply Quotient.sound $ Cache.equiv_insert (Quotient.exact ?_)
    apply Quotient.sound $ Run.jump_if_true_cache_equiv h_run' h_run E h_equiv2 (Quotient.exact ?_) h_pc

    have h1 := Quotient.sound $ Run.cache_independent (p' := p.step) (tr' := Trace.next tr') h_run (by grind)
    have h2 := Quotient.sound $ Cache.equiv_jump_if_false h_pc E
    have h3 := Quotient.sound $ Run.cache_independent (p' := p.step) (tr' := Trace.next tr') h_run' (by grind)
    grind

  | jump_if_false p tr' σ0' σ1' s0' s1' ch0' ch1' target h_pc h_run ih =>
    rcases Run.jump_if_false_inv h_pc R2 with ⟨ch1'', h_run', h_cache⟩
    simp_all only [Point.inst?, Point.step]
    rcases ih h_run' (by grind) with ⟨h_eq_σ'', h_eq_s'', h_equiv2⟩; subst_vars
    repeat (constructor; trivial)

    apply Quotient.exact
    apply Quotient.sound $ Cache.equiv_insert (Quotient.exact ?_)
    apply Quotient.sound $ Run.jump_if_false_cache_equiv h_run' h_run E (Quotient.exact ?_) h_equiv2 h_pc

    have h1 := Quotient.sound $ Run.cache_independent (p' := p.jump target) (tr' := Trace.jump target tr') h_run (by grind)
    have h2 := Quotient.sound $ Cache.equiv_jump_if_true h_pc E
    have h3 := Quotient.sound $ Run.cache_independent (p' := p.jump target) (tr' := Trace.jump target tr') h_run' (by grind)
    grind


@[grind .] theorem ΔRun.cache_independent {tr : Tr}
    (h_run : ΔRun p tr ch0 σ0 s0 s1 σ1 ch1)
    (h_unreach : Trace.Independent tr tr') :
    (ch0 ≈[p', tr'] ch1) := by
  induction h_run generalizing p' tr' with
  | terminate => rfl
  | step _ _ Δσ1 Δσ2 Δσ3 Δs1 Δs2 Δs3 h_step h_run ih =>
    have h1 := Quotient.sound $ ΔStep.cache_unreachable (p' := p') (tr' := tr') h_step (by grind)
    have h2 := Quotient.sound $ ih (p' := p') (tr' := tr') (by grind [Trace.Independent_next])
    apply Quotient.exact; grind
  | jump _ _ Δs2 Δs3 target h_pc h_run ih =>
    grind [Trace.Independent_jump]
  | jump_if_true_noc =>
    grind [Trace.Independent_jump]
  | jump_if_true_flip =>
    grind [Trace.Independent_next]
  | jump_if_false_noc =>
    grind [Trace.Independent_next]
  | jump_if_false_flip =>
    grind [Trace.Independent_jump]

theorem Run.valid {tr : Tr}
    (h_prog : Program.WellTyped ctx lt p.prog)
    (h_ty : Program.Typed ctx lt p stk0 stk1)
    (h_ty_σ0 : σ0.Typed ctx)
    (h_ty_s0 : s0.Typed stk0)
    (h_run : Run p tr ch0 σ0 s0 s1 σ1 ch1)
    (h_equiv : ch1 ≈[p, tr] ch2)
    (h_valid_σ0 : σ0 ⊢ Δσ0)
    (h_valid_s0 : s0 ⊢ Δs0)
    (h_Δrun : ΔRun p tr ch2 Δσ0 Δs0 Δs1 Δσ1 ch3) :
    σ1 ⊢ Δσ1 ∧ s1 ⊢ Δs1 := by
  induction h_Δrun generalizing σ0 σ1 s0 s1 ch0 ch1 stk0 stk1 with
  | terminate p tr _ Δs0 h_pc =>
    simp_all only [Run.terminate_eq h_pc h_run]; trivial

  | @step ch1' ch2 ch3 p tr Δσ0 Δσ1 Δσ2 Δs0 Δs1 Δs2 h_step h_Δrun ih_run =>
    rcases (Run.step_inv (ΔStep.isStep h_step) h_run) with ⟨σ1'', s1'', ch1'', h_step', h_run'⟩
    rcases Program.Typed_Step h_ty h_ty_σ0 h_step' h_ty_s0 with ⟨ stk1, h_ty_s1, h_ty_σ1, h_ty'⟩
    apply ih_run h_prog h_ty' h_ty_σ1 h_ty_s1 h_run' _ (by grind) (by grind)
    have h1 := Quotient.sound $ Cache.equiv_step (ΔStep.isStep h_step) h_equiv
    have h2 := Quotient.sound $ ΔStep.cache_unreachable (p' := p.step) (tr' := Trace.next tr) h_step (by grind)
    apply Quotient.exact; grind

  | jump p tr Δσ1 Δσ2 Δs1 Δs2 target h_pc h_run ih_run =>
    have h_run' := Run.jump_inv h_pc h_run
    apply ih_run h_prog (by apply Program.Typed_jump <;> assumption) h_ty_σ0 h_ty_s0 h_run' <;> grind

  | jump_if_true_noc p tr Δσ1 Δσ2 Δs1 Δs2 target h_pc h_cache h_Δrun ih_run =>
    rw [← h_equiv tr (by grind)] at h_cache
    rcases Run.jump_if_true_inv_cache (tr := tr) h_pc h_run h_cache with ⟨s0', ch1'', _, h_run', h_cache''⟩; subst ch1
    have h : Program.Typed ctx lt (p.jump target) stk0.tail stk1 := by
      apply Program.Typed_jump_if_true <;> try assumption
      cases h_ty <;> grind
    apply ih_run h_prog h h_ty_σ0 _ h_run' _ (by grind) (by grind)
    · cases h_ty_s0 <;> grind
    · have h1 := Quotient.sound $ Cache.equiv_insert_unreachable
                                    (p := p.jump target) (root := Trace.jump target tr)
                                    (tr := tr) (e' := (CacheEntry.jump_if true σ0 σ1 (List.tail s0) s1))
                                    (by grind) (Cache.Equivalence.refl ch1'')
      have h2 := Quotient.sound $ Cache.equiv_jump_if_true h_pc h_equiv
      apply Quotient.exact; grind

  | jump_if_true_flip p tr Δσ1 σ2 Δs1 s2 target h_pc h_cache h_scratch =>
    rw [← h_equiv tr (by grind)] at h_cache
    rcases Run.jump_if_true_inv_cache (tr := tr) h_pc h_run h_cache with ⟨s0', ch1'', _, h_run', h_cache''⟩; subst_vars
    simp at h_cache; rcases h_cache with ⟨a,b,c,d,e⟩; subst_vars
    have h_run_true := Run.jump_if_true _ _ _ _ _ _ _ _ _ h_pc h_run'
    have h_run_false := Run.jump_if_false _ _ _ _ _ _ _ _ _ h_pc h_scratch
    rcases Program.Typed_jump_if_inv h_ty h_pc with ⟨ stk0', h_ty ⟩; subst stk0
    have ⟨ compat_σ, compat_s ⟩ := Run.jump_if_compat h_prog h_ty (by grind) h_ty_σ0 (by grind) h_run_true h_run_false (by grind)
    constructor
    · apply pdiff_valid
      apply compat_symm; exact compat_σ
    · apply pdiff_valid
      apply compat_symm; exact compat_s

  | jump_if_false_noc p tr Δσ1 Δσ2 Δs1 Δs2 target h_pc h_cache h_Δrun ih_run =>
    rw [← h_equiv tr (by grind)] at h_cache
    rcases Run.jump_if_false_inv_cache (tr := tr) h_pc h_run h_cache with ⟨s0', ch1'', _, h_run', h_cache'⟩; subst_vars
    have h : Program.Typed ctx lt p.step stk0.tail stk1 := by
      apply Program.Typed_jump_if_false <;> try assumption
      cases h_ty <;> grind
    apply ih_run h_prog h h_ty_σ0 _ h_run' _ (by grind) (by grind)
    · cases h_ty_s0; grind
    · have h1 := Quotient.sound $ Cache.equiv_insert_unreachable
                                    (p := p.step) (root := Trace.next tr)
                                    (tr := tr) (e' := (CacheEntry.jump_if false σ0 σ1 s0' s1))
                                    (by grind) (Cache.Equivalence.refl ch1'')
      have h2 := Quotient.sound $ Cache.equiv_jump_if_false h_pc h_equiv
      apply Quotient.exact; grind

  | jump_if_false_flip p tr Δσ1 Δσ2 Δs1 s2 target h_pc h_cache h_scratch =>
    rw [← h_equiv tr (by grind)] at h_cache
    rcases Run.jump_if_false_inv_cache (tr := tr) h_pc h_run h_cache with ⟨s0', ch1'', _, h_run', h_cache'⟩; subst s0 ch1
    simp at h_cache; rcases h_cache with ⟨a,b,c,d,e⟩; subst_vars
    have h_run_true := Run.jump_if_true _ _ _ _ _ _ _ _ _ h_pc h_scratch
    have h_run_false := Run.jump_if_false _ _ _ _ _ _ _ _ _ h_pc h_run'
    rcases Program.Typed_jump_if_inv h_ty h_pc with ⟨ stk0', h_ty ⟩; subst stk0
    have ⟨ compat_σ, compat_s ⟩ := Run.jump_if_compat h_prog h_ty (by grind) (by grind) h_ty_σ0 h_run_true h_run_false (by grind)
    constructor
    · apply pdiff_valid
      exact compat_σ
    · apply pdiff_valid
      exact compat_s


set_option maxHeartbeats 3000000 in
theorem Run.correct {tr : Tr}
    (h_prog : Program.WellTyped ctx lt p.prog)
    (h_ty : Program.Typed ctx lt p stk0 stk1)
    (h_ty_σ : σ0.Typed ctx)
    (h_ty_s : s0.Typed stk0)
    (h_run : Run p tr ch0 σ0 s0 s1 σ1 ch1)
    (h_Δrun : ΔRun p tr ch2 Δσ0 Δs0 Δs1 Δσ1 ch3)
    (h_scratch : Run p tr ch4 (σ0 ⨁ Δσ0) (s0 ⨁ Δs0) s2 σ2 ch5)
    (h_equiv : ch1 ≈[p, tr] ch2)
    (h_valid_σ : σ0 ⊢ Δσ0)
    (h_valid_s : s0 ⊢ Δs0)
    (h_equiv' : ch0 ≈[p, tr] ch4) :
    σ2 = (σ1 ⨁ Δσ1) ∧ s2 = (s1 ⨁ Δs1) := by
  induction h_Δrun generalizing σ0 σ1 σ2 s0 s1 s2 ch0 ch1 stk0 stk1 ch4 ch5 with
  | terminate p tr Δσ0 Δs0 h_pc =>
    simp_all [(Run.terminate_eq h_pc h_run).1.symm, (Run.terminate_eq h_pc h_run).2, Run.terminate_eq h_pc h_scratch]

  | step p tr Δσ0 Δσ1 Δσ2 Δs0 Δs1 Δs2 h_step h_Δrun ih_run =>
    rcases (Run.step_inv (ΔStep.isStep h_step) h_run) with ⟨σ1'', s1'', ch1'', h_step', h_run'⟩
    rcases Program.Typed_Step h_ty h_ty_σ h_step' h_ty_s with ⟨ stk1, h_s1_ty, h_ty_σ, h_ty'⟩
    rcases Stack.Typed_valid h_valid_s with ⟨ stkΔ, h_stk, h_compat ⟩
    simp only [Stack.Typed_unique h_stk h_ty_s] at *
    rcases (Run.step_inv (ΔStep.isStep h_step) h_scratch) with ⟨σ1_s'', s1_s'', ch1_s'', h_step_s', h_run_s'⟩
    rcases Program.Typed_Step h_ty (by grind) h_step_s' (by grind) with ⟨ stk1_s, h_s1_ty_s, h_ty_s'⟩
    have h_equiv_tr := h_equiv tr (by grind)
    have ⟨ h_eq_σ1, h_eq_s1 ⟩ := Step.correct h_step' h_step h_valid_s (by grind) h_step_s'; subst_vars

    have h1 := Quotient.sound $ Cache.equiv_step (ΔStep.isStep h_step) h_equiv
    have h2 := Quotient.sound $ Cache.equiv_step (ΔStep.isStep h_step) h_equiv'
    have h3 := Quotient.sound $ ΔStep.cache_unreachable (p' := p.step) (tr' := Trace.next tr) h_step (by grind)
    have h4 := Quotient.sound $ Step.cache_unreachable (p' := p.step) (tr' := Trace.next tr) h_step' (by grind)
    have h5 := Quotient.sound $ Step.cache_unreachable (p' := p.step) (tr' := Trace.next tr) h_step_s' (by grind)
    apply ih_run h_prog h_ty' h_ty_σ h_s1_ty h_run' h_run_s' _ (by grind) (by grind)
    <;> apply Quotient.exact <;> grind

  | jump p tr Δσ1 Δσ2 Δs1 Δs2 target h_pc h_run ih_run =>
    have h_run' := Run.jump_inv h_pc h_run
    have h_scratch' := Run.jump_inv h_pc h_scratch
    apply ih_run h_prog (by apply Program.Typed_jump <;> assumption) h_ty_σ h_ty_s h_run' h_scratch' <;> grind

  | jump_if_true_noc p tr Δσ1 Δσ2 Δs1 Δs2 target h_pc h_cache h_Δrun ih_run =>
    rw [← h_equiv tr (by grind)] at h_cache
    rcases Run.jump_if_true_inv_cache (tr := tr) h_pc h_run h_cache with ⟨s0', ch1'', _, h_run', h_cache'⟩; subst s0 ch1
    simp only [Stack.patch_cons, List.tail_cons] at *
    rcases Run.jump_if_true_inv (tr := tr) h_pc h_scratch with ⟨ch1_s'', h_scratch', h_cache_s'⟩
    have h_ty' : Program.Typed ctx lt (p.jump target) stk0.tail stk1 := by
      apply Program.Typed_jump_if_true <;> try assumption
      cases h_ty <;> grind
    apply ih_run h_prog h_ty' h_ty_σ _ h_run' h_scratch' _ (by grind) (by grind) (by grind)
    · cases h_ty_s ; simp_all
    · have h1 := Quotient.sound $ Cache.equiv_insert_unreachable
                                    (p := p.jump target) (root := Trace.jump target tr)
                                    (tr := tr) (e' := (CacheEntry.jump_if true σ0 σ1 s0' s1))
                                    (by grind) (Cache.Equivalence.refl ch1'')
      have h2 := Quotient.sound $ Cache.equiv_jump_if_true h_pc h_equiv
      apply Quotient.exact; grind

  | jump_if_true_flip p tr Δσ1 σ2 Δs1 s2' target h_pc h_cache h_scratch' =>
    rw [← h_equiv tr (by grind)] at h_cache
    rcases Run.jump_if_true_inv_cache (tr := tr) h_pc h_run h_cache with ⟨s0', ch1'', _, h_run', h_cache'⟩; subst s0 ch1
    simp at h_cache; rcases h_cache with ⟨a,b,c,d,e⟩; subst_vars
    simp only [Stack.patch_cons, List.tail_cons] at *
    rcases Run.jump_if_false_inv (tr := tr) h_pc h_scratch with ⟨ch1_s'', h_scratch'', h_cache_s'⟩
    have h_run_true := Run.jump_if_true _ _ _ _ _ _ _ _ _ h_pc h_run'
    have h_run_false := Run.jump_if_false _ _ _ _ _ _ _ _ _ h_pc h_scratch'
    rcases Program.Typed_jump_if_inv h_ty h_pc with ⟨ stk0', h_ty ⟩; subst stk0
    have ⟨ compat_σ, compat_s ⟩ := Run.jump_if_compat h_prog h_ty (by grind) (by grind) (by grind) h_run_true h_run_false (by grind)
    have h_congr := Run.congruence h_scratch' h_scratch'' ?_
    rcases h_congr with ⟨ h_eq_σ', h_eq_s, h_equiv' ⟩; subst_vars
    constructor
    · rw [QStore.PDiff.pdiff_correct (QStore.compat_symm compat_σ)]
    · rw [Stack.PDiff.pdiff_correct]
      apply compat_symm; simp_all [PartialDifference.compat]
    · have h1 := Quotient.sound $ Cache.equiv_jump_if_false h_pc h_equiv
      have h2 := Quotient.sound $ Cache.equiv_jump_if_false h_pc h_equiv'
      have h3 := Quotient.sound $ Run.cache_independent (p' := p.step) (tr' := Trace.next tr) h_run' (by grind)
      apply Quotient.exact; simp_all

  | jump_if_false_noc p tr Δσ1 Δσ2 Δs1 Δs2 target h_pc h_cache h_Δrun ih_run =>
    rw [← h_equiv tr (by grind)] at h_cache
    rcases Run.jump_if_false_inv_cache (tr := tr) h_pc h_run h_cache with ⟨s0', ch1'', _, h_run', h_cache'⟩; subst s0 ch1
    simp only [Stack.patch_cons, List.tail_cons] at *
    rcases Run.jump_if_false_inv (tr := tr) h_pc h_scratch with ⟨ch1_s'', h_scratch', h_cache_s'⟩
    have h_ty' : Program.Typed ctx lt p.step stk0.tail stk1 := by
      apply Program.Typed_jump_if_false <;> try assumption
      cases h_ty <;> grind
    apply ih_run h_prog h_ty' h_ty_σ _ h_run' h_scratch' _ (by grind) (by grind) (by grind)
    · cases h_ty_s ; simp_all
    · have h1 := Quotient.sound $ Cache.equiv_insert_unreachable
                                    (p := p.step) (root := Trace.next tr)
                                    (tr := tr) (e' := (CacheEntry.jump_if false σ0 σ1 s0' s1))
                                    (by grind) (Cache.Equivalence.refl ch1'')
      have h2 := Quotient.sound $ Cache.equiv_jump_if_false h_pc h_equiv
      apply Quotient.exact; grind

  | jump_if_false_flip p tr Δσ1 σ2 Δs1 s2 target h_pc h_cache h_scratch' =>
    rw [← h_equiv tr (by grind)] at h_cache
    rcases Run.jump_if_false_inv_cache (tr := tr) h_pc h_run h_cache with ⟨s0', ch1'', _, h_run', h_cache'⟩; subst s0 ch1
    simp at h_cache; rcases h_cache with ⟨a,b,c,d,e⟩; subst_vars
    simp only [Stack.patch_cons, List.tail_cons] at *
    rcases Run.jump_if_true_inv (tr := tr) h_pc h_scratch with ⟨ch1_s'', h_scratch'', h_cache_s'⟩
    have h_run_true := Run.jump_if_true _ _ _ _ _ _ _ _ _ h_pc h_scratch'
    have h_run_false := Run.jump_if_false _ _ _ _ _ _ _ _ _ h_pc h_run'
    rcases Program.Typed_jump_if_inv h_ty h_pc with ⟨ stk0', h_ty ⟩; subst stk0
    have ⟨ compat_σ, compat_s ⟩ := Run.jump_if_compat h_prog h_ty (by grind) (by grind) (by grind) h_run_true h_run_false (by grind)
    have h_congr := Run.congruence h_scratch' h_scratch'' ?_
    rcases h_congr with ⟨ h_eq_σ', h_eq_s, h_equiv' ⟩; subst_vars
    constructor
    · rw [QStore.PDiff.pdiff_correct compat_σ]
    · rw [Stack.PDiff.pdiff_correct]; simp_all [PartialDifference.compat]
    · have h1 := Quotient.sound $ Cache.equiv_jump_if_true h_pc h_equiv
      have h2 := Quotient.sound $ Cache.equiv_jump_if_true h_pc h_equiv'
      have h3 := Quotient.sound $ Run.cache_independent (p' := p.jump target) (tr' := Trace.jump target tr) h_run' (by grind)
      apply Quotient.exact; simp_all
