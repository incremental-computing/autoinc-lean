module

public import Autoinc.Language.StackUnstructured.Trace

@[expose] public section
namespace TraceInstance

/- An instance of Trace -/

abbrev ITrace := Trace

inductive Trace where
| init
| next (tr : Trace)
| jump (target : PC) (tr : Trace)
deriving BEq, Hashable

namespace Trace

set_option linter.unusedSectionVars false
variable [LawfulBEq Trace]

def isPrefix (tr1 tr2 : Trace) : Bool :=
  tr1 == tr2 || match tr2 with
  | init => false
  | next tr2' => isPrefix tr1 tr2'
  | jump _ tr2' => isPrefix tr1 tr2'


@[simp, grind .] theorem prefix_refl : ∀ a : Trace, isPrefix a a
  | init => rfl
  | next tr => by simp [isPrefix]
  | jump target tr => by simp [isPrefix]

@[simp] theorem prefix_init_l : ∀ tr : Trace, isPrefix init tr
  | init => rfl
  | next tr => by simp [isPrefix, prefix_init_l tr]
  | jump _ tr => by simp [isPrefix, prefix_init_l tr]

theorem prefix_init_r : ∀ tr : Trace, isPrefix tr init → tr = init
  | init => by simp
  | next tr => by simp [isPrefix]
  | jump _ tr => by simp [isPrefix]

@[simp] theorem next_prefix_self : ∀ (a : Trace), isPrefix a (next a)
  | init => rfl
  | next tr => by simp [isPrefix]
  | jump target tr => by simp [isPrefix]

@[simp] theorem jump_prefix_self : ∀ (a : Trace) (target : PC), isPrefix a (jump target a)
  | init, _ => rfl
  | next tr, target => by simp [isPrefix]
  | jump target' tr, target => by simp [isPrefix]

/-- if `a` is a proper prefix of `next b`, then `a` is a prefix of `b` -/
theorem next_prefix_inv : ∀ {a b : Trace}, isPrefix a (next b) → a ≠ next b → isPrefix a b
  | init, _, _ => by simp
  | next tr1, tr2, h => by simp_all [isPrefix]; grind
  | jump _ _, _, _ => by simp_all [isPrefix]

/-- if `a` is a proper prefix of `next b`, then `a` is a prefix of `b` -/
theorem jump_prefix_inv : ∀ {a b : Trace}, isPrefix a (jump target b) → a ≠ jump target b → isPrefix a b
  | init, _, _ => by simp
  | next tr1, tr2, h => by simp_all [isPrefix]
  | jump _ _, _, _ => by simp_all [isPrefix]; grind

@[grind .] theorem next_prefix_congr : ∀ {a b : Trace}, isPrefix (next a) (next b) → isPrefix a b
  | tr1, init, h => by simp_all [isPrefix]
  | tr1, next tr2, h => by
    by_cases h1 : tr1 = tr2 ; simp_all
    by_cases h2 : tr1 = tr2.next ; simp_all
    simp [isPrefix]; right; apply next_prefix_congr; grind [isPrefix]
  | tr1, jump target2 tr2, h => by
    by_cases h1 : tr1 = tr2 ; simp_all
    by_cases h2 : tr1 = tr2.jump target2 ; simp_all
    simp [isPrefix]; right; apply next_prefix_congr; grind [isPrefix]

@[grind .] theorem jump_prefix_congr : ∀ {a b : Trace}, isPrefix (jump target1 a) (jump target2 b) → isPrefix a b
  | tr1, init, h => by simp_all [isPrefix]
  | tr1, next tr2, h => by
    by_cases h1 : tr1 = tr2 ; simp_all
    by_cases h2 : tr1 = tr2.next ; simp_all
    simp [isPrefix]; right; apply jump_prefix_congr (target1 := target1) (target2 := target2); grind [isPrefix]
  | tr1, jump target2 tr2, h => by
    by_cases h1 : tr1 = tr2 ; simp_all
    by_cases h2 : tr1 = tr2.jump target2 ; simp_all
    simp [isPrefix]; right; apply jump_prefix_congr (target1 := target1) (target2 := target2); grind [isPrefix]

@[grind .] theorem next_prefix_congr' : ∀ {a b : Trace}, isPrefix (next a) b → isPrefix a b := by
  intro a b
  have h := @next_prefix_congr _ a b
  simp_all [isPrefix]

@[grind .] theorem jump_prefix_congr' : ∀ {a b : Trace} {target: PC}, isPrefix (jump target a) b → isPrefix a b := by
  intro a b target
  have h := @jump_prefix_congr _ target target a b
  simp_all [isPrefix]

/-- trace after next is not a prefix of the trace before -/
@[grind .] theorem constructor_not_prefix : ∀ a target, ¬ isPrefix (next a) a ∧ ¬ isPrefix (jump target a) a := by
  intro tr target
  induction tr generalizing target with
  | init => simp_all [isPrefix]
  | next tr ih => replace ih := @ih target; grind [isPrefix]
  | jump target' tr' ih => grind [isPrefix]

@[grind .] theorem not_prefix_next_jump : ∀ a p, ¬ isPrefix (next a) (jump p a) := by
  intro tr target h
  apply (constructor_not_prefix tr target).1
  simp_all [isPrefix]

@[grind .] theorem not_prefix_jump_next : ∀ a p, ¬ isPrefix (jump p a) (next a) := by
  intro tr target h
  apply (constructor_not_prefix tr target).2
  simp_all [isPrefix]

@[grind .] theorem prefix_trans : ∀ {a b c : Trace}, isPrefix a b → isPrefix b c → isPrefix a c
  | init, _, _ => by simp
  | next _, init, _ => by simp [isPrefix]
  | next _, next _, init => by simp [isPrefix]
  | next tr1, next tr2, next tr3 => by
    intro h1 h2
    by_cases tr1 = tr2 ; simp_all
    by_cases tr2 = tr3 ; simp_all
    simp [isPrefix]; right; apply prefix_trans h1 (c := tr3); grind [isPrefix]
  | next tr1, next tr2, jump target tr3 => by
    intro h1 h2
    by_cases tr1 = tr2 ; simp_all
    by_cases tr2 = tr3 ; simp_all
    all_goals apply prefix_trans h1 (c := tr3); grind [isPrefix]
  | next tr1, jump target tr2, init => by simp [isPrefix]
  | next tr1, jump target tr2, next tr3 => by
    intro h1 h2
    by_cases tr1 = tr2 ; simp_all
    by_cases tr2 = tr3 ; simp_all
    all_goals simp [isPrefix]; right; apply prefix_trans h1 (c := tr3); grind [isPrefix]
  | next tr1, jump target1 tr2, jump target2 tr3 => by
    intro h1 h2
    by_cases target1 = target2 ∧ tr2 = tr3 ; simp_all [isPrefix]
    by_cases tr1 = tr2
    all_goals simp [isPrefix]; apply prefix_trans h1 (c := tr3); grind [isPrefix]
  | jump _ _, init, _ => by simp [isPrefix]
  | jump target1 tr1, next _, init => by simp [isPrefix]
  | jump target1 tr1, next tr2, next tr3 => by
    intro h1 h2
    by_cases tr2 = tr3 ; simp_all
    by_cases tr1 = tr2
    all_goals simp [isPrefix]; apply prefix_trans h1 (c := tr3); grind [isPrefix]
  | jump target1 tr1, next tr2, jump target2 tr3 => by
    intro h1 h2
    by_cases tr2 = tr3 ; simp_all [isPrefix]
    by_cases tr1 = tr2
    all_goals simp [isPrefix]; right; apply prefix_trans h1 (c := tr3); grind [isPrefix]
  | jump target1 tr1, jump target2 tr2, init => by simp [isPrefix]
  | jump target1 tr1, jump target2 tr2, next tr3 => by
    intro h1 h2
    by_cases tr2 = tr3 ; simp_all
    by_cases tr1 = tr2
    all_goals simp [isPrefix]; apply prefix_trans h1 (c := tr3); grind [isPrefix]
  | jump target1 tr1, jump target2 tr2, jump target3 tr3 => by
    intro h1 h2
    by_cases target1 = target2 ∧ tr1 = tr2 ; simp_all [isPrefix]
    by_cases target2 = target3 ∧ tr2 = tr3 ; simp_all [isPrefix]
    simp [isPrefix]; right; apply prefix_trans h1 (c := tr3); grind [isPrefix]

/-- any two traces with a common extension are comparable -/
theorem prefix_comparability : ∀ {a b u : Trace}, isPrefix a u → isPrefix b u → isPrefix a b ∨ isPrefix b a := by
  intro a b u h1 h2
  induction u generalizing a b with
  | init => simp_all [isPrefix]
  | next u ih => grind [isPrefix]
  | jump _ u ih => grind [isPrefix]

@[simp] instance ITraceImpl : ITrace Trace where
  init := init
  next := next
  jump := jump
  isPrefix tr₁ tr₂ := isPrefix tr₁ tr₂

instance LawfulTraceImpl : LawfulTrace Trace where
  prefix_refl := prefix_refl
  prefix_trans := prefix_trans
  prefix_decidable a b : Decidable (isPrefix a b = true) :=
    if h: isPrefix a b then isTrue h else isFalse h
  prefix_comparability := prefix_comparability
  next_prefix_self := next_prefix_self
  jump_prefix_self := jump_prefix_self
  next_prefix_inv := next_prefix_inv
  jump_prefix_inv := jump_prefix_inv
  next_prefix_congr := next_prefix_congr
  jump_prefix_congr := jump_prefix_congr
  next_not_prefix a := (constructor_not_prefix a 0).1
  jump_not_prefix a target := (constructor_not_prefix a target).2
  not_prefix_next_jump := not_prefix_next_jump
  not_prefix_jump_next := not_prefix_jump_next

end Trace


end TraceInstance
