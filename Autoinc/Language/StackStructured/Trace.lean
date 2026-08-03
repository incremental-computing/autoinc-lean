module
public import Autoinc.Language.StackStructured.Values
public import Std.Data.HashMap
public import Batteries.Tactic.Trans

@[expose] public section
class Trace (tr : Type) extends BEq tr, Hashable tr where
  init : tr
  next : tr → tr
  enter : tr → tr
  iter : tr → tr
  isPrefix : tr → tr → Prop

class LawfulTrace (Tr : Type) extends Trace Tr, LawfulBEq Tr, LawfulHashable Tr where
  /-- trace is prefix relation is a preorder -/
  prefix_refl : ∀ a : Tr, isPrefix a a
  prefix_trans : ∀ {a b c : Tr}, isPrefix a b → isPrefix b c → isPrefix a c
  prefix_antisymm : ∀ {a b : Tr}, isPrefix a b → isPrefix b a → a = b

  prefix_decidable : ∀ (a b : Tr), Decidable (isPrefix a b)

  /-- any two traces with a common extension are comparable -/
  prefix_comparability : ∀ {a b u : Tr}, isPrefix a u → isPrefix b u → isPrefix a b ∨ isPrefix b a

  init_prefix : ∀ a : Tr, isPrefix init a

  /-- trace after next is an extension of the trace before -/
  next_prefix_self : ∀ (a : Tr), isPrefix a (next a)
  /-- if `a` is a proper prefix of `next b`, then `a` is a prefix of `b` -/
  next_prefix_inv : ∀ {a b : Tr}, isPrefix a (next b) → a ≠ next b → isPrefix a b
  /-- trace after next is not a prefix of the trace before -/
  next_not_prefix : ∀ a, ¬ isPrefix (next a) a
  /-- next preserves isPrefix -/
  next_prefix_congr : ∀ {a b : Tr}, isPrefix (next a) (next b) → isPrefix a b
  next_inj : ∀ {a b : Tr}, next a = next b → a = b

  /-- trace after enter is an extension of the trace before -/
  enter_prefix_self : ∀ (a : Tr), isPrefix a (enter a)
  /-- if `a` is a proper prefix of `enter b`, then `a` is a prefix of `b` -/
  enter_prefix_inv : ∀ {a b : Tr}, isPrefix a (enter b) → a ≠ enter b → isPrefix a b
  /-- trace after enter is not a prefix of the trace before -/
  enter_not_prefix : ∀ a, ¬ isPrefix (enter a) a
  /-- enter preserves isPrefix -/
  enter_prefix_congr : ∀ {a b : Tr}, isPrefix (enter a) (enter b) → isPrefix a b
  enter_inj : ∀ {a b : Tr}, enter a = enter b → a = b

  /-- trace after iter is an extension of the trace before -/
  iter_prefix_self : ∀ (a : Tr), isPrefix a (iter a)
  /-- if `a` is a proper prefix of `iter b`, then `a` is a prefix of `b` -/
  iter_prefix_inv : ∀ {a b : Tr}, isPrefix a (iter b) → a ≠ iter b → isPrefix a b
  /-- trace after iter is not a prefix of the trace before -/
  iter_not_prefix : ∀ a, ¬ isPrefix (iter a) a
  /-- iter preserves isPrefix -/
  iter_prefix_congr : ∀ {a b : Tr}, isPrefix (iter a) (iter b) → isPrefix a b
  iter_inj : ∀ {a b : Tr}, iter a = iter b → a = b

  not_prefix_next_init : ∀ a, ¬ isPrefix (next a) init
  not_prefix_next_enter : ∀ a, ¬ isPrefix (next a) (enter a)
  not_prefix_next_iter : ∀ a, ¬ isPrefix (next a) (iter a)
  not_prefix_enter_init : ∀ a, ¬ isPrefix (enter a) init
  not_prefix_enter_next : ∀ a, ¬ isPrefix (enter a) (next a)
  not_prefix_enter_iter : ∀ a, ¬ isPrefix (enter a) (iter a)
  not_prefix_iter_init : ∀ a, ¬ isPrefix (iter a) init
  not_prefix_iter_next : ∀ a, ¬ isPrefix (iter a) (next a)
  not_prefix_iter_enter : ∀ a, ¬ isPrefix (iter a) (enter a)

instance [T : LawfulTrace Tr] : Decidable (T.isPrefix a b) :=
  LawfulTrace.prefix_decidable a b

attribute [refl] LawfulTrace.prefix_refl
attribute [grind .]
  LawfulTrace.init_prefix
  LawfulTrace.not_prefix_next_init
  LawfulTrace.not_prefix_next_enter
  LawfulTrace.not_prefix_next_iter
  LawfulTrace.not_prefix_enter_init
  LawfulTrace.not_prefix_enter_next
  LawfulTrace.not_prefix_enter_iter
  LawfulTrace.not_prefix_iter_init
  LawfulTrace.not_prefix_iter_next
  LawfulTrace.not_prefix_iter_enter


namespace Trace

open LawfulTrace

/-- if `root` reaches `p`, then `reachable root tr p` is true for all traces `tr`
    that reach points within `p`.  -/
inductive Reachable {Tr : Type} [Trace Tr] : Tr → Tr → Point → Prop where
| init root p : Reachable root root p
| step root tr p
    (h_reach : Reachable (next root) tr p.step) :
    Reachable root tr p
| block_enter root tr p body
    (h_inst : p.inst? = some (Instruction.block body stkIn stkOut))
    (h_reach : Reachable (enter root) tr (p.enter body)) :
    Reachable root tr p
| loop_start root tr p body
    (h_inst : p.inst? = some (Instruction.loop body stkIn stkOut))
    (h_tr : ¬ p.looping)
    (h_reach : Reachable (iter root) tr p.loop) :
    Reachable root tr p
| loop_body root tr p body
    (h_inst : p.inst? = some (Instruction.loop body stkIn stkOut))
    (h_tr : p.looping)
    (h_reach : Reachable (enter root) tr (p.enter body)) :
    Reachable root tr p
| iter root tr p body
    (h_inst : p.inst? = some (Instruction.loop body stkIn stkOut))
    (h_tr : p.looping)
    (h_reach : Reachable (iter root) tr p) :
    Reachable root tr p

theorem reachable_prefix [LawfulTrace Tr] {root tr : Tr} {p : Point} :
    Reachable root tr p →
    isPrefix root tr := by
  intro h_reach
  induction h_reach with
  | init root p => rfl
  | step root tr p h_step ih =>
    exact prefix_trans (b := next root) (next_prefix_self root) ih
  | block_enter root tr p body h_inst h_reach ih =>
    exact prefix_trans (b := enter root) (enter_prefix_self root) ih
  | loop_start root tr p body h_inst h_tr h_reach ih =>
    exact prefix_trans (b := iter root) (iter_prefix_self root) ih
  | loop_body root tr p body h_inst h_tr h_reach ih =>
    exact prefix_trans (b := enter root) (enter_prefix_self root) ih
  | iter root tr p body h_inst h_tr h_reach ih =>
    apply prefix_trans (b := iter root) (iter_prefix_self root) ih

@[grind .] theorem not_prefix_not_reachable [LawfulTrace Tr] {root tr : Tr} :
    ¬ isPrefix root tr →
    ¬ Reachable root tr p := by
  intro h h'
  have h'' := reachable_prefix h'
  contradiction

@[simp, grind .] theorem reachable_refl [Trace Tr] {root : Tr} {p : Point} :
    Reachable root root p := Reachable.init root p

@[grind .] theorem not_reachable_inv_step [LawfulTrace Tr] {tr root : Tr} {p : Point} :
    ¬ Trace.Reachable root tr p →
    ¬ Trace.Reachable (Trace.next root) tr p.step := by
  grind [Trace.Reachable.step]

@[grind .] theorem not_reachable_inv_block_enter [LawfulTrace Tr] {tr root : Tr} {p : Point} (body : Prog) :
    p.inst? = some (Instruction.block body stkIn stkOut) →
    ¬ Trace.Reachable root tr p →
    ¬ Trace.Reachable (Trace.enter root) tr (p.enter body) := by
  grind [Trace.Reachable.block_enter]

@[grind .] theorem not_reachable_inv_loop_start [LawfulTrace Tr] {tr root : Tr} {p : Point} (body : Prog)
    (h_inst : p.inst? = some (Instruction.loop body stkIn stkOut))
    (h_iter : ¬ p.looping)
    (h_r : ¬ Trace.Reachable root tr p) :
    ¬ Trace.Reachable (Trace.iter root) tr p.loop := by
  grind [Trace.Reachable.loop_start]

@[grind .] theorem not_reachable_inv_loop_body [LawfulTrace Tr] {tr root : Tr} {p : Point} (body : Prog)
    (h_inst : p.inst? = some (Instruction.loop body stkIn stkOut))
    (h_iter : p.looping )
    (h_r : ¬ Trace.Reachable root tr p) :
    ¬ Trace.Reachable (enter root) tr (p.enter body) := by
  grind [Trace.Reachable.loop_body]

@[grind .] theorem not_reachable_inv_iter [LawfulTrace Tr] {tr root : Tr} {p : Point} (body : Prog)
    (h_inst : p.inst? = some (Instruction.loop body stkIn stkOut))
    (h_iter : p.looping)
    (h_r : ¬ Trace.Reachable root tr p) :
    ¬ Trace.Reachable (iter root) tr p := by
  grind [Trace.Reachable.iter]

@[simp, grind .] theorem next_not_reachable [LawfulTrace tr] {tr : tr} {p : Point} :
    ¬ Reachable (next tr) tr p := by
  intro c; have h := reachable_prefix c
  grind [next_not_prefix]

@[grind .] theorem not_reachable_neq [LawfulTrace Tr] {root tr : Tr} {p : Point} :
    ¬ Reachable root tr p →
    tr ≠ root := by
  intro h_not_reach h_eq
  subst root
  have h := h_not_reach (Reachable.init tr p)
  trivial

@[simp, grind .] theorem not_reachable_next_enter [LawfulTrace Tr] {tr : Tr} {p : Point} :
    ¬ Reachable (next tr) (enter tr) p := by
  intro h_reach
  have h := LawfulTrace.not_prefix_next_enter tr
  grind [reachable_prefix]

@[simp, grind .] theorem not_reachable_enter_next [LawfulTrace Tr] {tr : Tr} {p : Point} :
    ¬ Reachable (enter tr) (next tr) p := by
  intro h_reach
  have h := LawfulTrace.not_prefix_enter_next tr
  grind [reachable_prefix]

@[simp, grind .] theorem enter_not_reachable [LawfulTrace tr] {tr : tr} {p : Point} :
    ¬ Reachable (enter tr) tr p := by
  intro c; have h := reachable_prefix c
  grind [enter_not_prefix]

@[simp, grind .] theorem iter_not_reachable [LawfulTrace tr] {tr : tr} {p : Point} :
    ¬ Reachable (iter tr) tr p := by
  intro c; have h := reachable_prefix c
  grind [iter_not_prefix]


@[grind] structure Independent [Trace Tr] (tr tr' : Tr) where
  unreach1 : ¬ Trace.isPrefix tr tr'
  unreach2 : ¬ Trace.isPrefix tr' tr

@[grind .] theorem Independent_symm [Trace Tr] {tr tr' : Tr}
    (h : Independent tr tr') :
    Independent tr' tr := by
  cases h with | mk h1 h2
  constructor <;> assumption

@[grind .] theorem Independent_next [LawfulTrace Tr] {tr tr' : Tr}
    (h : Independent tr tr') :
    Independent tr (Trace.next tr') := by
  cases h with | mk h1 h2
  constructor <;> intro a
  · by_cases h : tr = next tr'; subst tr
    · have c := next_prefix_self tr'
      contradiction
    · have b := next_prefix_inv a h
      contradiction
  · have b := prefix_trans a (next_prefix_self tr)
    have c := next_prefix_congr b
    contradiction

@[grind .] theorem Independent_enter [LawfulTrace Tr] {tr tr' : Tr}
    (h : Independent tr tr') :
    Independent tr (Trace.enter tr') := by
  cases h with | mk h1 h2
  constructor <;> intro a
  · by_cases h : tr = enter tr'; subst tr
    · have c := enter_prefix_self tr'
      contradiction
    · have b := enter_prefix_inv a h
      contradiction
  · have b := prefix_trans a (enter_prefix_self tr)
    have c := enter_prefix_congr b
    contradiction

@[grind .] theorem Independent_iter [LawfulTrace Tr] {tr tr' : Tr}
    (h : Independent tr tr') :
    Independent tr (Trace.iter tr') := by
  cases h with | mk h1 h2
  constructor <;> intro a
  · by_cases h : tr = iter tr'; subst tr
    · have c := iter_prefix_self tr'
      contradiction
    · have b := iter_prefix_inv a h
      contradiction
  · have b := prefix_trans a (iter_prefix_self tr)
    have c := iter_prefix_congr b
    contradiction

end Trace

open Trace

structure Cache Tr E [Trace Tr] where
  store : Std.HashMap Tr E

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
    · simp only [getElem, getElem?]
      rename c.contains i => h
      simp only [Cache.contains] at h
      grind only [= contains_iff_mem, = get?_eq_getElem?, = get_eq_getElem, = getElem?_pos]
    · simp only [getElem?]
      rename ¬c.contains i => h
      simp only [Cache.contains] at h
      grind only [= contains_iff_mem, = get?_eq_getElem?, = getElem?_neg]

def Cache.insert [Trace Tr] (ch : Cache Tr E) (tr : Tr) (e : E) : Cache Tr E :=
  Cache.mk (ch.store.insert tr e)

def equivalence [Trace Tr] (p : Point) (root : Tr) (ch1 ch2 : Cache Tr E) : Prop :=
  ∀ (tr : Tr), Reachable root tr p → ch1[tr]? = ch2[tr]?

theorem Cache.Equivalence [Trace Tr] {p : Point} {tr : Tr} : Equivalence (equivalence (E := E) p tr) where
  refl ch tr h_reach := by rfl
  symm {ch1 ch2} h tr h_reach := by symm; exact h tr h_reach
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

@[grind ., simp] theorem Cache.insert_diff (ch : Cache Tr E) {tr tr' : Tr} (e : E) (h_neq : ¬ (tr' = tr)) :
    (ch.insert tr e)[tr']? = ch[tr']? := by
  simp only [getElem?, insert]
  -- rw [Std.HashMap.getElem?_insert]
  simp
  grind

def QCache.insert {p : Point} {root : Tr} (ch : QCache p root E) (tr : Idx p root) (e : E) : QCache p root E :=
  ch.map (·.insert tr e)
    (by
      intro ch1 ch2 h_equiv tr' h_reach
      by_cases h_eq' : tr' = tr <;> subst_vars <;> simp_all ; apply h_equiv; assumption
    )

theorem QCache.insert_unlift {ch : Cache Tr E} p tr
    (h : Trace.Reachable tr tr' p) :
    ⟦ch.insert tr' e⟧ = QCache.insert ⟦ch⟧ ⟨ tr', h ⟩ e := by
  simp [QCache.insert, Quotient.map_mk]

@[simp] theorem QCache.insert_same {p : Point} {root : Tr} (ch : QCache p root E) (tr : Idx p root) (e : E) :
    (ch.insert tr e)[tr]? = some e := by
  have ⟨ch,_⟩ := Quotient.exists_rep ch; subst_vars
  simp [QCache.insert]
  apply Cache.insert_same

@[simp] theorem QCache.insert_diff {p : Point} {root : Tr} (ch : QCache p root E) {tr tr' : Idx p root} (e : E) (h_neq : ¬ (tr'.val = tr.val)) :
    (ch.insert tr e)[tr']? = ch[tr']? := by
  have ⟨ch,_⟩ := Quotient.exists_rep ch; subst_vars
  simp [QCache.insert]
  apply Cache.insert_diff; assumption

@[simp, grind .] theorem Cache.equiv_step {ch1 ch2 : Cache Tr E}
    (h_equiv : ch1 ≈[p, root] ch2) :
    (ch1 ≈[p.step, next root] ch2) := by
  intro tr h_reach
  apply h_equiv
  apply Reachable.step ; assumption

@[simp, grind] def QCache.qstep {p : Point} {root : Tr} (ch : QCache p root E) :
    QCache p.step (next root) E :=
  ch.map id (by
    intro ch1 ch2 h_equiv tr h_reach
    apply Cache.equiv_step <;> assumption
  )

@[simp, grind .] theorem Cache.equiv_block_enter {ch1 ch2 : Cache Tr E}
    (h_step : p.inst? = some (Instruction.block body stkIn stkOut))
    (h_equiv : ch1 ≈[p, root] ch2) :
    (ch1 ≈[p.enter body, enter root] ch2) := by
  intro tr h_reach
  apply h_equiv
  apply Reachable.block_enter <;> assumption

@[simp, grind] def QCache.qblock_enter {p : Point} {root : Tr} (ch : QCache p root E)
    (h_step : p.inst? = some (Instruction.block body stkIn stkOut)) :
    QCache (p.enter body) (enter root) E :=
  ch.map id (by
    intro ch1 ch2 h_equiv tr h_reach
    apply Cache.equiv_block_enter <;> assumption
  )

@[simp, grind .] theorem Cache.equiv_loop_start {ch1 ch2 : Cache Tr E}
    (h_step : p.inst? = some (Instruction.loop body stkIn stkOut))
    (h_iter : ¬ p.looping)
    (h_equiv : ch1 ≈[p, root] ch2) :
    (ch1 ≈[p.loop, iter root] ch2) := by
  intro tr h_reach
  apply h_equiv
  apply Reachable.loop_start <;> assumption

@[simp, grind .] theorem Cache.equiv_iter {ch1 ch2 : Cache Tr E}
    (h_step : p.inst? = some (Instruction.loop body stkIn stkOut))
    (h_iter : p.looping)
    (h_equiv : ch1 ≈[p, root] ch2) :
    (ch1 ≈[p, iter root] ch2) := by
  intro tr h_reach
  apply h_equiv
  apply Reachable.iter <;> assumption

@[simp, grind .] theorem Cache.equiv_loop_enter {ch1 ch2 : Cache Tr E}
    (h_step : p.inst? = some (Instruction.loop body stkIn stkOut))
    (h_iter : p.looping)
    (h_equiv : ch1 ≈[p, root] ch2) :
    (ch1 ≈[p.enter body, enter root] ch2) := by
  intro tr h_reach
  apply h_equiv
  apply Reachable.loop_body <;> assumption

@[simp, grind] def QCache.qloop_start {p : Point} {root : Tr}
    (ch : QCache p root E)
    (h_iter : ¬ p.looping)
    (h_step : p.inst? = some (Instruction.loop body stkIn stkOut)) :
    QCache p.loop (iter root) E :=
  ch.map id (by
    intro ch1 ch2 h_equiv tr h_reach
    apply Cache.equiv_loop_start <;> assumption
  )

@[simp, grind] def QCache.qiter {p : Point} {root : Tr}
    (ch : QCache p root E)
    (h_iter : p.looping)
    (h_step : p.inst? = some (Instruction.loop body stkIn stkOut)) :
    QCache p (iter root) E :=
  ch.map id (by
    intro ch1 ch2 h_equiv tr h_reach
    apply Cache.equiv_iter <;> assumption
  )

@[simp, grind] def QCache.qloop_enter {p : Point} {root : Tr}
    (ch : QCache p root E)
    (h_iter : p.looping)
    (h_step : p.inst? = some (Instruction.loop body stkIn stkOut)) :
    QCache (p.enter body) (enter root) E :=
  ch.map id (by
    intro ch1 ch2 h_equiv tr h_reach
    apply Cache.equiv_loop_enter <;> assumption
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
  simp [QCache.insert]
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
  exact h_equiv tr h_reach

theorem Cache.eq_get?_trans {ch1 ch2 : Cache Tr E} {tr : Tr} {e : E}
    (h_equiv : ch1 ≈[p, root] ch2)
    (h_eq : ch2[tr]? = e)
    (h_reach : Reachable root tr p) :
    ch1[tr]? = e := by
  rwa [h_equiv tr h_reach]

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
