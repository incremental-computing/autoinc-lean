module
public import Autoinc.Language.StackUnstructured.Values
public import Std.Data.HashMap
public import Batteries.Tactic.Trans

@[expose] public section
class Trace (tr : Type) extends BEq tr, Hashable tr where
  init : tr
  next : tr → tr
  jump : PC → tr → tr

  isPrefix : tr → tr → Prop

class LawfulTrace (Tr : Type) extends Trace Tr, LawfulBEq Tr, LawfulHashable Tr where
  /-- trace is prefix relation is a preorder -/
  prefix_refl : ∀ a : Tr, isPrefix a a
  prefix_trans : ∀ {a b c : Tr}, isPrefix a b → isPrefix b c → isPrefix a c

  prefix_decidable : ∀ (a b : Tr), Decidable (isPrefix a b)

  /-- any two traces with a common extension are comparable -/
  prefix_comparability : ∀ {a b u : Tr}, isPrefix a u → isPrefix b u → isPrefix a b ∨ isPrefix b a

  /-- trace after next is an extension of the trace before -/
  next_prefix_self : ∀ (a : Tr), isPrefix a (next a)
  /-- if `a` is a proper prefix of `next b`, then `a` is a prefix of `b` -/
  next_prefix_inv : ∀ {a b : Tr}, isPrefix a (next b) → a ≠ next b → isPrefix a b
  /-- trace after next is not a prefix of the trace before -/
  next_not_prefix : ∀ a, ¬ isPrefix (next a) a
  /-- next preserves isPrefix -/
  next_prefix_congr : ∀ {a b : Tr}, isPrefix (next a) (next b) → isPrefix a b
  -- next': isPrefix a (next b) → a ≠ next b → isPrefix a b

  /-- trace after jump is an extension of the trace before -/
  jump_prefix_self : ∀ a p, isPrefix a (jump p a)
  /-- if `a` is a proper prefix of `jump b a`, then `a` is a prefix of `b` -/
  jump_prefix_inv : ∀ {a b : Tr}, isPrefix a (jump target b) → a ≠ jump target b → isPrefix a b
  /-- trace after jump is not a prefix of the trace before -/
  jump_not_prefix : ∀ a p, ¬ isPrefix (jump p a) a
  /-- jump preserves isPrefix -/
  jump_prefix_congr : ∀ {a b : Tr}, isPrefix (jump target a) (jump target b) → isPrefix a b

  not_prefix_next_jump : ∀ a p, ¬ isPrefix (next a) (jump p a)

  not_prefix_jump_next : ∀ a p, ¬ isPrefix (jump p a) (next a)


instance [T : LawfulTrace Tr] : Decidable (T.isPrefix a b) :=
  LawfulTrace.prefix_decidable a b

attribute [refl] LawfulTrace.prefix_refl
attribute [grind .]
  LawfulTrace.not_prefix_next_jump
  LawfulTrace.not_prefix_jump_next


namespace Trace

open LawfulTrace


/-- if `root` reaches `p`, then `reachable root tr p` is true for all traces `tr`
    that reach points within `p`.  -/
inductive Reachable {Tr : Type} [Trace Tr] : Tr → Tr → Point → Prop where
| init root p : Reachable root root p
| step root tr p
    (h_step : p.isStep)
    (h_reach : Reachable (next root) tr p.step) :
    Reachable root tr p
| jump root tr p target
    (h_inst : p.inst? = some (Instruction.jump target))
    (h_reach : Reachable (jump target root) tr (p.jump target)) :
    Reachable root tr p
| jump_if_true root tr p target
    (h_inst : p.inst? = some (Instruction.jump_if target))
    (h_reach : Reachable (jump target root) tr (p.jump target)) :
    Reachable root tr p
| jump_if_false root tr p target
    (h_inst : p.inst? = some (Instruction.jump_if target))
    (h_reach : Reachable (next root) tr (p.step)) :
    Reachable root tr p

theorem reachable_prefix [LawfulTrace Tr] {root tr : Tr} {p : Point} :
    Reachable root tr p →
    isPrefix root tr := by
  intro h_reach
  induction h_reach with
  | init root p => rfl
  | step root tr p h_step h_next ih =>
    apply prefix_trans (b := next root)
    apply next_prefix_self
    apply ih
  | jump root tr p target h_inst h_reach ih =>
    apply prefix_trans (b := jump target root)
    apply jump_prefix_self
    apply ih
  | jump_if_true root tr p target h_inst h_reach ih =>
    apply prefix_trans (b := jump target root)
    apply jump_prefix_self
    apply ih
  | jump_if_false root tr p target h_inst h_reach ih =>
    apply prefix_trans (b := next root)
    apply next_prefix_self
    apply ih

@[grind .] theorem not_prefix_not_reachable [LawfulTrace Tr] {root tr : Tr} :
    ¬ isPrefix root tr →
    ¬ Reachable root tr p := by
  intro h h'
  have h'' := reachable_prefix h'
  contradiction

@[simp, grind .] theorem reachable_refl [Trace Tr] {root : Tr} {p : Point} :
    Reachable root root p := Reachable.init root p

@[grind .] theorem not_reachable_inv_next [LawfulTrace Tr] {tr root : Tr} {p : Point} :
    p.isStep →
    ¬ Trace.Reachable root tr p →
    ¬ Trace.Reachable (Trace.next root) tr p.step := by
  grind [Trace.Reachable.step]

@[grind .] theorem not_reachable_inv_jump [LawfulTrace Tr] {tr root : Tr} {p : Point} (target : PC) :
    p.inst? = some (Instruction.jump target) →
    ¬ Trace.Reachable root tr p →
    ¬ Trace.Reachable (Trace.jump target root) tr (p.jump target) := by
  grind [Trace.Reachable.jump]

@[grind .] theorem not_reachable_inv_jump_if_true [LawfulTrace Tr] {tr root : Tr} {p : Point}
    (target : PC) :
    p.inst? = some (Instruction.jump_if target) →
    ¬ Trace.Reachable root tr p →
    ¬ Trace.Reachable (Trace.jump target root) tr (p.jump target) := by
  grind [Trace.Reachable.jump_if_true]

@[grind .] theorem not_reachable_inv_jump_if_false [LawfulTrace Tr] {tr root : Tr} {p : Point}
    (target : PC) :
    p.inst? = some (Instruction.jump_if target) →
    ¬ Trace.Reachable root tr p →
    ¬ Trace.Reachable (Trace.next root) tr p.step := by
  grind [Trace.Reachable.jump_if_false]

@[simp, grind .] theorem next_not_reachable [LawfulTrace tr] {tr : tr} {p : Point} :
    ¬ Reachable (next tr) tr p := by
  intro c; have h := reachable_prefix c
  grind [next_not_prefix]

@[simp, grind .] theorem jump_not_reachable [LawfulTrace Tr] {tr : Tr} {target : PC} :
    ¬ Reachable (jump target tr) tr p := by
  intro c; have h := reachable_prefix c
  grind [jump_not_prefix]

@[grind .] theorem not_reachable_neq [LawfulTrace Tr] {root tr : Tr} {p : Point} :
    ¬ Reachable root tr p →
    tr ≠ root := by
  intro h_not_reach h_eq
  subst root
  have h := h_not_reach (Reachable.init tr p)
  trivial

@[simp, grind .] theorem not_reachable_next_jump [LawfulTrace Tr] {tr : Tr} {p : Point} (target : PC) :
    ¬ Reachable (next tr) (jump target tr) p := by
  intro h_reach
  have h := LawfulTrace.not_prefix_next_jump tr target
  grind [reachable_prefix]

@[simp, grind .] theorem not_reachable_jump_next [LawfulTrace Tr] {tr : Tr} {p : Point} (target : PC) :
    ¬ Reachable (jump target tr) (next tr) p := by
  intro h_reach
  have h := LawfulTrace.not_prefix_jump_next tr target
  grind [reachable_prefix]


@[grind] structure Independent [Trace Tr] (tr tr' : Tr) where
  unreach1 : ¬ Trace.isPrefix tr tr'
  unreach2 : ¬ Trace.isPrefix tr' tr

@[grind .] theorem Independent_symm [Trace Tr] {tr tr' : Tr} :
    Independent tr tr' → Independent tr' tr := by grind

theorem Independent_next [LawfulTrace Tr] {tr tr' : Tr}
    (h : Independent tr tr') :
    Independent tr (Trace.next tr') := by
  cases h with | mk h1 h2
  constructor
  · intro a
    by_cases h : tr = next tr'; try subst tr
    · have c := next_prefix_self tr'
      contradiction
    · have b := next_prefix_inv a
      grind
  · intro a
    have b := prefix_trans a (next_prefix_self tr)
    have c := next_prefix_congr b
    contradiction

theorem Independent_jump [LawfulTrace Tr] {tr tr' : Tr}
    (h : Independent tr tr') :
    Independent tr (Trace.jump target tr') := by
  cases h with | mk h1 h2
  constructor
  · intro a
    by_cases h : tr = jump target tr'; try subst tr
    · have c := jump_prefix_self tr' target
      contradiction
    · have b := jump_prefix_inv a
      grind
  · intro a
    have b := prefix_trans a (jump_prefix_self tr target)
    have c := jump_prefix_congr b
    contradiction

end Trace


structure Cache Tr E [Trace Tr] where
  store : Std.HashMap Tr E



open Trace

def Cache.contains [Trace Tr] (ch : Cache Tr E) (tr : Tr) : Prop :=
  ch.store.contains tr

instance Cache.Membership [Trace Tr] : Membership Tr (Cache Tr E) where
  mem ch tr := ch.contains tr

instance Cache.GetElem? [Trace Tr] : GetElem? (Cache Tr E) Tr E (fun ch tr => ch.contains tr) where
  getElem ch tr h := ch.store[tr]'h
  getElem? ch tr := ch.store[tr]?

open Std.HashMap in
instance LawfulCacheGetElem [LawfulTrace Tr] : LawfulGetElem (Cache Tr E) Tr E (fun ch tr => ch.contains tr) where
  getElem?_def (c : Cache Tr E) (i : Tr) [D : Decidable ((fun ch tr => ch.contains tr) c i)] := by
    split
    · unfold_store
      rename c.contains i => h
      simp only [Cache.contains] at h
      grind only [= contains_iff_mem, = get?_eq_getElem?, = get_eq_getElem, = getElem?_pos]
    · unfold_store
      rename ¬c.contains i => h
      simp only [Cache.contains] at h
      grind only [= contains_iff_mem, = get?_eq_getElem?, = getElem?_neg]

def Cache.insert [Trace Tr] (ch : Cache Tr E) (tr : Tr) (e : E) : Cache Tr E :=
  Cache.mk (ch.store.insert tr e)

def equivalence [Trace Tr] (p : Point) (root : Tr) (ch1 ch2 : Cache Tr E) : Prop :=
  ∀ (tr : Tr), Reachable root tr p → ch1[tr]? = ch2[tr]?

theorem Cache.Equivalence [Trace Tr] {p : Point} {tr : Tr} : Equivalence (equivalence (E := E) p tr) where
  refl ch tr h_reach := by rfl
  symm {ch1 ch2} h tr h_reach := by symm; apply h tr h_reach
  trans {ch1 ch2 ch3} h1 h2 tr h_reach := by trans ch2[tr]?; apply h1 tr h_reach; apply h2 tr h_reach;

def CacheSetoid [Trace Tr] (p : Point) (tr : Tr) : Setoid (Cache Tr E) where
  r := equivalence (E := E) p tr
  iseqv := Cache.Equivalence

@[reducible] def CacheEquivHasEquiv [Trace Tr] {p : Point} {root : Tr} : HasEquiv (Cache Tr E) where
  Equiv := (CacheSetoid p root).r

def equiv [Trace Tr] (p : Point) (tr : Tr) : (Cache Tr E) → (Cache Tr E) → Prop :=
  @Setoid.r _ (CacheSetoid p tr)

notation a "≈[" p "," root "]" b => equiv p root a b


abbrev QCache {Tr} [Trace Tr] (p : Point) (tr : Tr) E :=
  Quotient (α := Cache Tr E) (s := CacheSetoid p tr)
abbrev QCache.mk {Tr} [Trace Tr] (p : Point) (tr : Tr) {E} : Cache Tr E → QCache p tr E :=
  Quotient.mk (α := Cache Tr E) (CacheSetoid p tr)

abbrev QCache.Idx {Tr} [Trace Tr] (p : Point) (root : Tr) := { tr : Tr // Reachable root tr p}

@[simp] theorem QCache.lift_mk {Tr E α} [Trace Tr] (p : Point) (tr : Tr) (ch : Cache Tr E)
  (f : Cache Tr E → α) (h :  ∀ (a b : Cache Tr E), equiv p tr a b → f a = f b) :
    (Quotient.mk (CacheSetoid p tr) ch).lift f h = f ch := by
  rfl


@[refl, grind .] theorem equiv_refl [Trace Tr] {p : Point} {root : Tr} (ch : Cache Tr E) : ch ≈[p, root] ch := by
  apply (CacheSetoid p root).refl

@[grind ., symm] theorem equiv_symm [Trace Tr] {root : Tr} {ch1 ch2 : Cache Tr E} :
    (ch1 ≈[p, root] ch2) → (ch2 ≈[p, root] ch1) := by
  intro h_equiv
  apply (CacheSetoid p root).symm
  assumption

theorem equiv_trans [Trace Tr] {root : Tr} {ch1 ch2 ch3 : Cache Tr E} :
    (ch1 ≈[p, root] ch2) →
    (ch2 ≈[p, root] ch3) →
    (ch1 ≈[p, root] ch3) := (CacheSetoid p root).trans

instance CacheEquivRefl [Trace Tr] {p : Point} {root : Tr} : Std.Refl (α := Cache Tr E) (equiv p root) where
  refl := by intros ; rfl

instance CacheEquivTrans [Trace Tr] {p : Point} {root : Tr} : Trans (γ := Cache Tr E) (equiv p root) (equiv p root) (equiv p root) where
  trans := (CacheSetoid p root).trans

variable {Tr E} [LawfulTrace Tr]

def QCache.contains {p : Point} {root : Tr} (ch : QCache p root E) (tr : Idx p root) : Prop :=
  ch.lift (·.contains tr)
    (by
      intro ch1 ch2 h_eq
      rcases tr with ⟨ tr, h ⟩
      simp [Cache.contains]
      replace h_eq := h_eq tr h
      simp_all only [getElem?]
      grind
    )


instance QCache.GetElem? : GetElem? (QCache p root E) (Idx (Tr := Tr) p root) E (fun ch tr => ch.contains tr) where
  getElem ch tr h := ch.pliftOn (fun ch1 _ => ch1[tr.val]'(by simp_all [QCache.contains]))
    (by
      intro σ1 σ2 q1 q2 h_eq
      rcases tr with ⟨ tr, h_reach ⟩
      replace h_eq := h_eq tr h_reach
      simp_all; grind
    )
  getElem? ch tr := ch.lift (fun ch1 => ch1.store[tr.val]?)
    (by
      intro σ1 σ2 h_eq
      rcases tr with ⟨ tr, h_reach ⟩
      replace h_eq := h_eq tr
      simp_all only [getElem?]
    )

@[simp] def QCache.get? {p : Point} {root : Tr} (ch : QCache p root E) (tr : Idx p root) : Option E := ch[tr]?

@[simp] theorem Cache.insert_same (ch : Cache Tr E) (tr : Tr) (e : E) :
    (ch.insert tr e)[tr]? = some e := by
  simp_all only [getElem?, insert]; grind

@[simp, grind .] theorem Cache.insert_diff (ch : Cache Tr E) {tr tr' : Tr} (e : E) (h_neq : ¬ (tr' = tr)) :
    (ch.insert tr e)[tr']? = ch[tr']? := by
  simp_all only [getElem?, insert]
  simp_all
  grind

def QCache.insert {p : Point} {root : Tr} (ch : QCache p root E) (tr : Idx p root) (e : E) : QCache p root E :=
  ch.map (·.insert tr e)
    (by
      intro ch1 ch2 h_equiv tr' h_reach
      simp_all only [Cache.insert]
      by_cases h_eq' : tr' = tr <;> subst_vars <;> simp_all only [getElem?, HasEquiv.Equiv, instHasEquivOfSetoid]
      · grind
      · unfold Setoid.r at h_equiv
        cbv at h_equiv
        specialize (h_equiv _ h_reach)
        simp only [getElem?] at h_equiv
        grind
    )

theorem QCache.insert_unlift {ch : Cache Tr E} p tr
    (h : Trace.Reachable tr tr' p) :
    ⟦ch.insert tr' e⟧ = QCache.insert ⟦ch⟧ ⟨ tr', h ⟩ e := by
  simp_all [QCache.insert, Quotient.map_mk]

@[simp] theorem QCache.insert_same {p : Point} {root : Tr} (ch : QCache p root E) (tr : Idx p root) (e : E) :
    (ch.insert tr e)[tr]? = some e := by
  have ⟨ch,_⟩ := Quotient.exists_rep ch; subst_vars
  simp_all [QCache.insert]
  apply Cache.insert_same

@[simp] theorem QCache.insert_diff {p : Point} {root : Tr} (ch : QCache p root E) {tr tr' : Idx p root} (e : E) (h_neq : ¬ (tr'.val = tr.val)) :
    (ch.insert tr e)[tr']? = ch[tr']? := by
  have ⟨ch,_⟩ := Quotient.exists_rep ch; subst_vars
  simp_all [QCache.insert]
  apply Cache.insert_diff; assumption

@[simp, grind .] theorem Cache.equiv_step {ch1 ch2 : Cache Tr E}
    (h_step : p.isStep)
    (h_equiv : ch1 ≈[p, root] ch2) :
    (ch1 ≈[p.step, next root] ch2) := by
  intro tr h_reach
  apply h_equiv
  apply Reachable.step <;> assumption

@[simp, grind] def QCache.qstep {p : Point} {root : Tr} (ch : QCache p root E)
    (h_step : p.isStep) :
    QCache p.step (next root) E :=
  ch.map id (by
    intro ch1 ch2 h_equiv tr h_reach
    apply Cache.equiv_step <;> assumption
  )


@[simp, grind .] theorem Cache.equiv_jump {ch1 ch2 : Cache Tr E}
    (h_inst : p.inst? = some (Instruction.jump target))
    (h_equiv : ch1 ≈[p, root] ch2) :
    (ch1 ≈[p.jump target, jump target root] ch2) := by
  intro tr h_reach
  apply h_equiv
  apply Reachable.jump <;> assumption

@[simp, grind] def QCache.qjump {p : Point} {root : Tr} {ch : QCache p root E}
    (h_inst : p.inst? = some (Instruction.jump target)) :
    QCache (p.jump target) (jump target root) E :=
  ch.map id (by
    intro ch1 ch2 h_equiv tr h_reach
    apply Cache.equiv_jump <;> assumption
  )

@[simp, grind .] theorem Cache.equiv_jump_if_true {ch1 ch2 : Cache Tr E}
    (h_inst : p.inst? = some (Instruction.jump_if target))
    (h_equiv : ch1 ≈[p, root] ch2) :
    (ch1 ≈[p.jump target, jump target root] ch2) := by
  intro tr h_reach
  apply h_equiv
  apply Reachable.jump_if_true <;> assumption

@[simp, grind] def QCache.qjump_if_true {p : Point} {root : Tr} {ch : QCache p root E}
    (h_inst : p.inst? = some (Instruction.jump_if target)) :
    QCache (p.jump target) (jump target root) E :=
  ch.map id (by
    intro ch1 ch2 h_equiv tr h_reach
    apply Cache.equiv_jump_if_true <;> assumption
  )

@[simp, grind .] theorem Cache.equiv_jump_if_false {ch1 ch2 : Cache Tr E}
    (h_inst : p.inst? = some (Instruction.jump_if target))
    (h_equiv : ch1 ≈[p, root] ch2) :
    (ch1 ≈[p.step, next root] ch2) := by
  intro tr h_reach
  apply h_equiv
  apply Reachable.jump_if_false <;> assumption

@[simp, grind] def QCache.qjump_if_false {p : Point} {root : Tr} {ch : QCache p root E}
    (h_inst : p.inst? = some (Instruction.jump_if target)) :
    QCache p.step (next root) E :=
  ch.map id (by
    intro ch1 ch2 h_equiv tr h_reach
    apply Cache.equiv_jump_if_false <;> assumption
  )

@[simp, grind .] theorem Cache.equiv_insert {ch1 ch2 : Cache Tr E} :
    (ch1 ≈[p, root] ch2) →
    (ch1.insert tr e) ≈[p, root] (ch2.insert tr e) := by
  intro h_equiv tr' h_reach
  simp_all only [getElem?, insert, equiv]
  cbv at h_equiv
  specialize (h_equiv _ h_reach)
  simp only [getElem?] at h_equiv
  grind

theorem Cache.equiv_insert_self {ch : Cache Tr E} :
    (ch[tr]? = some e) →
    (ch.insert tr e) ≈[p, root] ch := by
  intro h_eq tr' h_reach
  simp_all only [getElem?, insert]
  grind

theorem QCache.equiv_insert_self {ch : QCache p root E} {tr : Idx (Tr := Tr) p root} {e : E}
    (h : ch[tr]? = some e) :
    ch.insert tr e = ch := by
  have ⟨ch,_⟩ := Quotient.exists_rep ch; subst_vars
  simp_all [QCache.insert]
  apply Quotient.sound
  apply Cache.equiv_insert_self; assumption

@[simp, grind .] theorem Cache.equiv_insert_unreachable {ch1 ch2 : Cache Tr E} :
    ¬ Reachable root tr p →
    (ch1 ≈[p, root] ch2) →
    (ch1.insert tr e') ≈[p, root] ch2 := by
  intro h_not_reach h_equiv  tr' h_reach
  cases h : tr == tr'
  · simp_all only [getElem?, insert]
    cbv at h_equiv
    specialize (h_equiv _ h_reach)
    simp_all only [getElem?]
    grind
  · grind

@[simp, grind .] theorem QCache.insert_unreach {ch : Cache Tr E} p tr
    (h : ¬ Trace.Reachable tr tr' p) :
    QCache.mk p tr (ch.insert tr' e) = ⟦ch⟧ := by
  apply Quotient.sound
  intro tr'' h_reach
  grind

@[simp, grind .] theorem QCache.equiv_insert_unreachable {ch : QCache p root E} {tr : Idx (Tr := Tr) p root}
    (h : ¬ Reachable root tr.val p) :
    ch.insert tr e' = ch := by
  have ⟨ch,_⟩ := Quotient.exists_rep ch; subst_vars
  simp_all [QCache.insert]

@[grind .] theorem Cache.eq_get? {ch1 ch2 : Cache Tr E} {tr : Tr} :
    (ch1 ≈[p, root] ch2) →
    Reachable root tr p →
    ch1[tr]? = ch2[tr]? := by
  intro h_equiv h_reach
  apply h_equiv; assumption

theorem Cache.eq_get?_trans {ch1 ch2 : Cache Tr E} {tr : Tr} {e : E}
    (h_equiv : ch1 ≈[p, root] ch2)
    (h_eq : ch2[tr]? = e)
    (h_reach : Reachable root tr p) :
    ch1[tr]? = e := by
  grind

@[simp] theorem QCache.insert_twice {p : Point} {root : Tr} (ch : QCache p root E) {tr tr' : Idx p root} (e : E) (h : tr.val = tr'.val) :
    (ch.insert tr e).insert tr' e' = ch.insert tr e' := by
  have ⟨ch,_⟩ := Quotient.exists_rep ch; subst_vars
  simp_all [QCache.insert]
  apply Quotient.sound
  intro tr'' h_reach
  by_cases h_eq : tr.val = tr''
  · subst_vars; simp_all
  · repeat rw [Cache.insert_diff]
    all_goals grind

theorem QCache.inserted_eq {p : Point} {root : Tr} {ch : QCache p root E} {tr tr' : Idx p root} (h_tr : tr.val = tr'.val)
    (h : ch.insert tr e = ch.insert tr' e') :
    e = e' := by
  have ⟨ch,_⟩ := Quotient.exists_rep ch; subst_vars
  simp_all [QCache.insert]
  rcases tr' with ⟨tr', h_reach'⟩
  have h' := Quotient.exact h tr' h_reach'
  simp_all
