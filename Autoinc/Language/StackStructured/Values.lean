module
public import Autoinc.Language.StackStructured.Typing
public import Autoinc.Data.Int.Change
public import Autoinc.Data.Int.Operator
public import Autoinc.Language.PartialChange
public import Batteries.Data.List
public import Batteries.Data.HashMap
public import Quot.Data.Quot

@[expose] public section
open ValueType

inductive Value where
| vint (i : Int)
| vbool (b : Bool)
deriving Inhabited

instance Value.BEq : BEq Value where
  beq v1 v2 := match v1, v2 with
    | vint i1, vint i2 => i1 == i2
    | vbool b1, vbool b2 => b1 == b2
    | _, _ => false

instance : LawfulBEq Value where
  rfl {a} := by cases a <;> simp [BEq.beq]
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp_all [BEq.beq]

open Value

@[grind] inductive Value.Typed : Value → ValueType → Prop where
| vint : (vint i).Typed tint
| vbool : (vbool b).Typed tbool

@[simp, grind] def Value.compat (v1 v2 : Value) := ∃ t, v1.Typed t ∧ v2.Typed t

@[grind .] theorem Value.Typed_unique {v : Value} {t1 t2 : ValueType}
    (h1 : v.Typed t1)
    (h2 : v.Typed t2) :
    t1 = t2 := by
  cases v <;> cases h1 <;> cases h2 <;> rfl


abbrev Stack := List Value

@[grind] inductive Stack.Typed : Stack → StackType → Prop where
| nil : Stack.Typed [] []
| cons (v : Value) (t : ValueType) (stk : Stack) (stkt : StackType) :
    v.Typed t →
    stk.Typed stkt →
    Stack.Typed (v::stk) (t::stkt)

@[grind .] theorem Stack.Typed_cons_elim {v : Value} {t : ValueType} {stk : Stack} {stkt : StackType}
    (h_ty : Stack.Typed (v::stk) (t::stkt)) :
    v.Typed t ∧ stk.Typed stkt := by
  cases h_ty; grind

@[simp] theorem Stack.Typed_cons_tail_elim {stk : Stack} {stkt : StackType}
    (h_ty : Stack.Typed stk stkt) :
    Stack.Typed stk.tail stkt.tail := by
  cases h_ty <;> grind

@[grind .] theorem Stack.Typed_unique {s : Stack} {stkt1 stkt2 : StackType}
    (h1 : s.Typed stkt1)
    (h2 : s.Typed stkt2) :
    stkt1 = stkt2 := by
  induction s generalizing stkt1 stkt2 with
  | nil => grind
  | cons v stk ih => cases h1; cases h2; grind

inductive ΔValue where
| Δint (i : ΔInt)
| Δbool (b : ΔBool)
deriving Inhabited

instance ΔValue.BEq : BEq ΔValue where
  beq v1 v2 := match v1, v2 with
    | Δint i1, Δint i2 => i1 == i2
    | Δbool b1, Δbool b2 => b1 == b2
    | _, _ => false

instance : LawfulBEq ΔValue where
  rfl {a} := by
    cases a <;> simp [BEq.beq, instBEqΔBool.beq]
  eq_of_beq {a b} h := by
    cases a with
    | Δint => cases b <;> simp_all [BEq.beq]
    | Δbool b1 => cases b with
      | Δint => simp at h
      | Δbool b2 => simp; simp [BEq.beq, instBEqΔBool.beq] at h; cases b1 <;> cases b2 <;> grind

open Value ΔValue

@[grind] inductive ΔValue.Typed : ΔValue → ValueType → Prop where
| vint i : (Δint i).Typed tint
| vbool b : (Δbool b).Typed tbool


instance : Change Value ΔValue where
  patch v Δv := match v, Δv with
    | vint i, Δint di => vint (i ⨁ di)
    | vbool b, Δbool db => vbool (b ⨁ db)
    | _, _ => v
  valid v Δv := match v, Δv with
    | vint _, Δint _ => True
    | vbool _, Δbool _ => True
    | _, _ => False

@[simp, grind .] theorem Value.valid_int (i : Int) (Δi : ΔInt) :
    vint i ⊢ Δint Δi := by simp [Change.valid]
@[simp, grind .] theorem Value.valid_bool (b : Bool) (Δb : ΔBool) :
    vbool b ⊢ Δbool Δb := by simp [Change.valid]
@[simp, grind .] theorem Value.valid_elim₁
    : ¬ vbool b ⊢ Δint Δi := by simp [Change.valid]
@[simp, grind .] theorem Value.valid_elim₂
    : ¬ vint i ⊢ Δbool Δb := by simp [Change.valid]

@[simp] theorem Value.patch_int (i : Int) (Δi : ΔInt) :
    Change.patch (vint i) (Δint Δi) = vint (i ⨁ Δi) := rfl
@[simp] theorem Value.patch_bool (b : Bool) (Δb : ΔBool) :
    Change.patch (vbool b) (Δbool Δb) = vbool (b ⨁ Δb) := rfl

@[simp] theorem Value.Typed_patch
    {v : Value} {Δv : ΔValue} {t : ValueType}
    (h_vty : v.Typed t)
    (h_Δvty : Δv.Typed t) :
    (v ⨁ Δv).Typed t := by
  cases h_vty with
  | vint => cases h_Δvty with | vint => simp; grind
  | vbool => cases h_Δvty with | vbool => simp; grind

@[grind .] theorem Value.Typed_valid
    {v : Value} {Δv : ΔValue} {t : ValueType}
    (h_vty : v.Typed t)
    (h_valid : v ⊢ Δv) :
    Δv.Typed t := by
  simp [Change.valid] at h_valid
  cases h_vty <;> grind

instance Value.PDiff : PartialDifference Value ΔValue where
  pdiff new old := match new, old with
    | vint new, vint old => Δint (new ⊖ old)
    | vbool new, vbool old => Δbool (new ⊖ old)
    | _, _ => Δint 0
  compat := Value.compat
  compat_symm := by grind
  pdiff_valid {new old} h := by
    rcases h with ⟨ a,b,c ⟩ ; cases b <;> cases c <;> simp_all [Change.valid]
  pdiff_correct {new old} h := by
    cases old <;> cases new <;> simp_all [Difference.diff]
    · grind
    · grind
    · grind
    · rename_i b1 b2; cases b1 <;> cases b2 <;> simp_all

@[simp, grind .] theorem Value.pdiff_int
    (new old : Int) :
    PartialDifference.pdiff (vint new) (vint old) = Δint (new ⊖ old) := rfl
@[simp, grind .] theorem Value.pdiff_bool
    (new old : Bool) :
    PartialDifference.pdiff (vbool new) (vbool old) = Δbool (new ⊖ old) := rfl

abbrev ΔStack := List ΔValue

@[grind] inductive ΔStack.Typed : ΔStack → StackType → Prop where
| nil : ΔStack.Typed [] []
| cons (Δv : ΔValue) (t : ValueType) (Δstk : ΔStack) (stkt : StackType) :
    Δv.Typed t →
    Δstk.Typed stkt →
    ΔStack.Typed (Δv::Δstk) (t::stkt)

@[grind .] theorem ΔStack.Typed_cons_elim {v : ΔValue} {t : ValueType} {stk : ΔStack} {stkt : StackType}
    (h_ty : ΔStack.Typed (v::stk) (t::stkt)) :
    v.Typed t ∧ stk.Typed stkt := by
  cases h_ty; grind


@[grind .] theorem List.Forall₂_cons1 (h : List.Forall₂ R (x0 :: xs) y) :
   y ≠ nil := by cases h; simp
@[grind .] theorem List.Forall₂_cons2 (h : List.Forall₂ R x (y0 :: ys)) :
   x ≠ nil := by cases h; simp

@[simp, grind .] theorem List.Forall₂_tail_1 (h : List.Forall₂ R x (y0 :: y)) :
   List.Forall₂ R x.tail y := by cases x <;> simp_all ; grind
@[simp, grind .] theorem List.Forall₂_tail_2 (h : List.Forall₂ R (x0 :: x) y) :
   List.Forall₂ R x y.tail := by cases y <;> simp_all ; grind

def Stack.valid (stk : Stack) (Δstk : ΔStack) := List.Forall₂ Change.valid stk Δstk

instance : Change Stack ΔStack where
  patch stk Δstk := stk.zipWith Change.patch Δstk
  valid stk Δstk := Stack.valid stk Δstk

@[simp, grind .] theorem Stack.valid_nil :
    ([] : Stack) ⊢ ([] : ΔStack) := by simp [Change.valid, Stack.valid]
@[simp, grind .] theorem Stack.valid_cons {v : Value} {Δv : ΔValue} {stk : Stack} {Δstk : ΔStack} :
    (v ⊢ Δv) ∧ (stk ⊢ Δstk) → (v::stk ⊢ Δv::Δstk) := by simp [Change.valid, Stack.valid]
@[simp, grind .] theorem Stack.valid_cons_elim {v : Value} {Δv : ΔValue} {stk : Stack} {Δstk : ΔStack} :
    (v::stk ⊢ Δv::Δstk) →
    (v ⊢ Δv) ∧ (stk ⊢ Δstk) := by simp [Change.valid, Stack.valid]

@[simp] theorem Stack.patch_nil₁ (Δstk : ΔStack) :
    ([] : Stack) ⨁ Δstk = [] := by simp [Change.patch]
@[simp] theorem Stack.patch_nil₂ (stk : Stack) :
    stk ⨁ ([] : ΔStack) = [] := by simp [Change.patch]

@[simp, grind .] theorem Stack.Typed_patch (stk : Stack) (Δstk : ΔStack) (stkt : StackType)
    (h_s : stk.Typed stkt)
    (h_Δs : Δstk.Typed stkt) :
    (stk ⨁ Δstk).Typed stkt := by
  induction h_s generalizing Δstk with
  | nil => simp; grind
  | cons v t stk stkt h_vty h_sty ih =>
      cases h_Δs with | cons Δv _ Δstk' _ h_Δvty h_Δsty =>
      apply Stack.Typed.cons; apply Value.Typed_patch <;> assumption
      apply ih; assumption

@[grind .] theorem Stack.Typed_valid {stk : Stack} {Δstk : ΔStack} {stkt : StackType}
    (h_s : stk.Typed stkt)
    (h_valid : stk ⊢ Δstk) :
    Δstk.Typed stkt := by
  induction h_s generalizing Δstk with
  | nil => simp_all [Change.valid, Stack.valid]; cases Δstk <;> grind
  | cons v t stk stkt h_vty h_sty ih =>
      cases h_valid with | cons h_vvalid h_stkvalid =>
      constructor; grind
      apply ih; assumption

@[grind .] theorem Stack.Typed_valid' {s : Stack} {Δs : ΔStack}
    (h_valid : s ⊢ Δs) :
    ∃ stkt, s.Typed stkt ∧ Δs.Typed stkt := by
  induction h_valid with
  | nil => exists []; grind
  | @cons v Δv s Δs v_valid stk_valid ih  =>
      rcases ih with ⟨ stkt, h3, h4 ⟩
      cases v <;> cases Δv <;> simp_all [Change.valid]
      · exists (tint::stkt); grind
      · exists (tbool::stkt); grind

@[simp, grind .] theorem Stack.Typed_valid_patch (stk : Stack) (Δstk : ΔStack) (stkt : StackType)
    (h_s : stk.Typed stkt)
    (h_Δs : stk ⊢ Δstk) :
    (stk ⨁ Δstk).Typed stkt := by
  have ⟨ stkt', h_Δs_ty, h_stk_ty ⟩ := Stack.Typed_valid' h_Δs
  apply Stack.Typed_patch stk Δstk stkt <;> grind

@[simp] theorem Stack.patch_cons (v : Value) (stk : Stack) (Δv : ΔValue) (Δstk : ΔStack) :
    (v::stk) ⨁ (Δv::Δstk) =
    (v ⨁ Δv) :: (stk ⨁ Δstk) := by simp [Change.patch]

def Stack.compat (s1 s2 : Stack) := ∃ stkt, s1.Typed stkt ∧ s2.Typed stkt

@[simp, grind .] theorem Stack.compat_refl {s : Stack} :
    Stack.compat s s := by
  induction s with
  | nil => exists []; grind
  | cons v stk ih =>
      cases ih with | intro stkt h1 =>
        cases v with
        | vint _ => exists (tint::stkt); grind
        | vbool _ => exists (tbool::stkt); grind

@[grind .] theorem Stack.compat_symm (s1 s2 : Stack) :
    Stack.compat s1 s2 →
    Stack.compat s2 s1 := by
  intro h_compat
  cases h_compat with | intro stkt _ ; exists stkt ; grind

@[simp, grind .] theorem Stack.compat_patch {s1 s2 : Stack} {Δs : ΔStack} :
    Stack.compat s1 s2 →
    s2 ⊢ Δs →
    Stack.compat s1 (s2 ⨁ Δs) := by
  intro h_compat h_valid
  rcases h_compat with ⟨ stkt, h1, h2 ⟩
  rcases Stack.Typed_valid' h_valid with ⟨ stkt', h3, h4 ⟩
  simp only [Stack.Typed_unique h2 h3] at *
  exists stkt'
  constructor; assumption
  apply Stack.Typed_patch <;> assumption

@[grind .] theorem Stack.Typed_compat {s1 s2 : Stack} :
    s1.Typed t →
    s1.compat s2 →
    s2.Typed t := by
  intro h1 h_compat
  rcases h_compat with ⟨ stkt, h2, h3 ⟩
  grind

instance Stack.PDiff : PartialDifference Stack ΔStack where
  pdiff new old := new.zipWith PartialDifference.pdiff old
  compat := Stack.compat
  compat_symm {new old} := by simp [Stack.compat]; grind
  pdiff_valid {new old} h := by
    rcases h with ⟨ stkt, h1, h2 ⟩
    induction old generalizing new stkt with
    | nil => simp
    | cons v_old old' ih =>
      cases new with
      | nil => grind
      | cons v_new new' =>
        cases h1 with | cons _ _ _ _ h_vty h_sty =>
        cases h2 with | cons _ _ _ _ h_vty' h_sty' =>
        constructor
        · apply PartialDifference.pdiff_valid
          simp [PartialDifference.compat]; grind
        · apply ih <;> assumption
  pdiff_correct {new old} h := by
    rcases h with ⟨ stkt, h1, h2 ⟩
    induction old generalizing new stkt with
    | nil => cases h1 <;> cases h2 ; simp_all
    | cons v_old old' ih =>
      cases new with
      | nil => grind
      | cons v_new new' =>
        cases h1 with | cons _ _ _ _ h_vty h_sty =>
        cases h2 with | cons _ _ _ _ h_vty' h_sty' =>
        simp; constructor
        · cases v_new <;> cases v_old <;> try simp_all
          grind; grind; grind
          rename_i b1 b2; cases b1 <;> cases b2 <;> simp_all
        · apply ih <;> assumption




structure Store where
  store : Std.HashMap String Value

section Store_Ops

def Store.contains (σ : Store) (name : String) : Prop :=
  σ.store.contains name

instance StoreMembership : Membership String Store where
  mem σ name := σ.contains name

instance StoreGetElem? : GetElem? Store String Value (fun σ name => σ.contains name) where
  getElem σ name _ := σ.store[name]
  getElem? σ name := σ.store[name]?

open Std.HashMap in
instance LawfulStoreGetElem : LawfulGetElem Store String Value (fun σ name => σ.contains name) where
  getElem?_def (c : Store) (i : String) [Decidable ((fun σ name => σ.contains name) c i)] := by
    split
    · simp only [getElem, getElem?]
      rename c.contains i => h
      simp only [Store.contains] at h
      grind only [= contains_iff_mem, = get?_eq_getElem?, = get_eq_getElem, = getElem?_pos]
    · simp only [getElem?]
      rename ¬c.contains i => h
      simp only [Store.contains] at h
      grind only [= contains_iff_mem, = get?_eq_getElem?, = getElem?_neg]



  -- getElem!_def (c : Store) (i : String) := by
  --   simp [StoreGetElem?, outOfBounds]

def Store.insert (σ : Store) (name : String) (v : Value) : Store :=
  { store := σ.store.insert name v }

@[simp] theorem Store.insert_same (σ : Store) (name : String) (v : Value) :
    (σ.insert name v)[name]? = v := by
  simp only [Store.insert, getElem?]
  grind

@[simp] theorem Store.insert_diff {name1 name2 : String} (σ : Store) (v : Value)
    (h_neq : ¬ (name2 = name1)) :
    (σ.insert name1 v)[name2]? = σ[name2]? := by
  simp only [Store.insert, getElem?]
  grind

def Store.map (σ : Store) (f : String → Value → Value) : Store :=
  { store := σ.store.map f }

@[simp] theorem Store.map_getElem?_none
    (σ : Store) (f : String → Value → Value) (name : String)
    (h : σ[name]? = none) :
    (σ.map f)[name]? = none := by
  simp_all only [Store.map, getElem?]; grind

@[simp] theorem Store.map_getElem?
    (σ : Store) (f : String → Value → Value) (name : String) :
    (σ.map f)[name]? =
    match σ[name]? with
    | some v => some (f name v)
    | none => none := by
  simp only [Store.map, getElem?]
  grind

def Store.Typed (ctx : Ctx) (σ : Store) : Prop :=
  ∀ (name : String),
    match ctx[name]?, σ[name]? with
    | none, none => True
    | some t, some v => v.Typed t
    | _, _ => False

@[simp, grind .] theorem Store.Typed_lookup {ctx : Ctx} {σ : Store} {name : String} {v : Value}
    (h_store : σ.Typed ctx)
    (h_t : ctx[name]? = some t)
    (h : σ[name]? = some v) :
    v.Typed t := by
  simp_all [Store.Typed]; grind

@[simp, grind .] theorem Store.Typed_insert {ctx : Ctx} {σ : Store} {name : String} {v : Value}
    (h_store : σ.Typed ctx)
    (h_t : ctx[name]? = some t)
    (h_vty : v.Typed t) :
    (σ.insert name v).Typed ctx := by
  simp_all [Store.Typed]
  intro name'
  by_cases h_eq : name' = name <;> subst_vars
  · simp_all
  · simp_all

end Store_Ops




section Store_Setoid

instance Store.setoid : Setoid Store where
  r σ1 σ2 := Std.HashMap.Equiv σ1.store σ2.store
  iseqv := by
    constructor
    · intro σ; simp [Std.HashMap.Equiv.refl]
    · intro σ1 σ2 h; simp [Std.HashMap.Equiv.symm h]
    · intro σ1 σ2 σ3 h1 h2; simp [Std.HashMap.Equiv.trans h1 h2]

@[simp] theorem Std.HashMap.toList_count_none {α β} [BEq α] [BEq β] [Hashable α] [LawfulBEq α] [LawfulBEq β]
    {m : Std.HashMap α β} {a : α}
    (h : m[a]? = none) :
    ∀ (b : β), List.count (a,b) (m.toList) = 0 := by
  intro b; apply List.count_eq_zero.mpr; simp_all

@[simp] theorem Std.HashMap.toList_count_none_inv {α β} [BEq α] [BEq β] [Hashable α] [LawfulBEq α] [LawfulBEq β]
    {m : Std.HashMap α β} {a : α}
    (h : ∀ b, List.count (a,b) (m.toList) = 0) :
    m[a]? = none := by
  cases hm : m[a]? with
  | none => rfl
  | some b =>
      have hp := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hm
      have hn := List.not_mem_of_count_eq_zero (h b)
      contradiction

@[simp] theorem Std.HashMap.toList_count_some_eq {α β} [BEq α] [BEq β] [Hashable α] [LawfulBEq α] [LawfulBEq β]
    {m : Std.HashMap α β} {a : α} {b : β}
    (h : m[a]? = some b) :
    List.count (a,b) (m.toList) = 1 := by
  have hp := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h
  have hn : m.toList.Nodup := by
    apply (Std.HashMap.distinct_keys_toList (m := m)).imp
    intro x y hxy hEq
    subst hEq
    simp at hxy
  rw [List.Nodup.count hn]
  simp [hp]

@[simp] theorem Std.HashMap.toList_count_some_eq_inv {α β} [BEq α] [BEq β] [Hashable α] [LawfulBEq α] [LawfulBEq β]
    {m : Std.HashMap α β} {a : α} {b : β}
    (h : List.count (a,b) (m.toList) = 1) :
    m[a]? = some b := by
  grind [List.count_eq_zero]

@[simp] theorem Std.HashMap.toList_count_some_neq {α β} [BEq α] [BEq β] [Hashable α]  [LawfulBEq α] [LawfulBEq β]
    {m : Std.HashMap α β} {a : α} {b b' : β}
    (h : m[a]? = some b)
    (h_neq : ¬ b' = b) :
    List.count (a,b') (m.toList) = 0 := by
  apply List.count_eq_zero.mpr; grind

theorem Store.Equiv_iff {σ1 σ2 : Store} :
    (∀ (name : String), σ1[name]? = σ2[name]?) ↔ σ1 ≈ σ2 := by
  simp [HasEquiv.Equiv, instHasEquivOfSetoid, Setoid.r]
  simp [Std.HashMap.equiv_iff_toList_perm, List.perm_iff_count]
  constructor <;> intro h
  · simp only [getElem?] at h
    intro name v
    replace h := h name
    cases h1 : σ1.store[name]? with
    | none => simp_all
    | some v1 =>
      cases h2 : σ2.store[name]? with
      | none => simp_all
      | some v2 =>
        simp_all
        by_cases h_eq : v = v2 <;> simp_all
  · intro name
    replace h := h name
    cases h1 : σ1.store[name]? with
    | none =>
      have x := Std.HashMap.toList_count_none h1
      symm; apply Std.HashMap.toList_count_none_inv; intro b
      grind
    | some v1 =>
      cases h2 : σ2.store[name]? with
      | none =>
        replace h := h v1
        simp_all
      | some v2 =>
        simp_all
        have h1' : σ1.store[name]? = some v2 := by
          apply Std.HashMap.toList_count_some_eq_inv; simp_all
        simp_all

end Store_Setoid




abbrev QStore := Quotient Store.setoid
abbrev QStore.mk := Quotient.mk Store.setoid

@[simp] theorem QStore.lift_mk :
    (Quotient.mk Store.setoid σ).lift f h = f σ := by
  rfl


section QStore_Ops

def QStore.empty : QStore := Quotient.mk Store.setoid { store := Std.HashMap.emptyWithCapacity 0 }

def QStore.contains (σ : QStore) (name : String) :=
  σ.lift (·.contains name)
    (by
      intro σ1 σ2 h_eq
      simp [Store.contains]
      have h := Store.Equiv_iff.mpr h_eq name
      simp only [getElem?] at h
      grind
    )

instance QStoreMembership : Membership String QStore where
  mem σ name := σ.contains name

instance QStoreGetElem? : GetElem? QStore String Value (fun σ name => σ.contains name) where
  getElem σ name h := σ.pliftOn (fun σ1 _ => σ1[name]'(by simp_all [QStore.contains]))
    (by
      intro σ1 σ2 q1 q2 h_eq
      have h := Store.Equiv_iff.mpr h_eq name
      grind
    )
  getElem? σ name := σ.lift (fun σ1 => σ1.store[name]?)
    (by
      intro σ1 σ2 h_eq
      have h := Store.Equiv_iff.mpr h_eq name
      simp only [getElem?] at h
      grind
    )

@[simp] theorem QStoreGetElem?_def (σ : Store) (name : String) :
    (⟦σ⟧ : QStore)[name]? = σ[name]? := by
  rfl

def QStore.insert (σ : QStore) (name : String) (v : Value) : QStore :=
  σ.map (·.insert name v)
    (by
      intro σ1 σ2 h_eq
      apply Store.Equiv_iff.mp; intro name'
      by_cases h_eq' : name' = name <;> subst_vars <;> simp_all
      apply Store.Equiv_iff.mpr h_eq
    )

@[simp] theorem QStore.insert_same (σ : QStore) (name : String) (v : Value) :
    (σ.insert name v)[name]? = v := by
  have ⟨σ,_⟩ := Quotient.exists_rep σ; subst_vars
  simp_all [QStore.insert]

@[simp] theorem QStore.insert_diff {name1 name2 : String} (σ : QStore) (v : Value)
    (h_neq : ¬ (name2 = name1)) :
    (σ.insert name1 v)[name2]? = σ[name2]? := by
  have ⟨σ,_⟩ := Quotient.exists_rep σ; subst_vars
  simp_all [QStore.insert]

def QStore.map (σ : QStore) (f : String → Value → Value) : QStore :=
  Quotient.map (·.map f)
    (by
      intro σ1 σ2 h_eq
      apply Store.Equiv_iff.mp; intro name
      have h := Store.Equiv_iff.mpr h_eq name
      cases h1 : σ1.store[name]? <;> cases h2 : σ2.store[name]? <;> simp_all
    )
    σ

@[simp] theorem QStore.map_getElem?_none
    (σ : QStore) (f : String → Value → Value) (name : String)
    (h : σ[name]? = none) :
    (σ.map f)[name]? = none := by
  have ⟨σ,_⟩ := Quotient.exists_rep σ; subst_vars
  simp_all [QStore.map]

@[simp] theorem QStore.map_getElem?
    (σ : QStore) (f : String → Value → Value) (name : String) :
    (σ.map f)[name]? =
    match σ[name]? with
    | some v => some (f name v)
    | none => none := by
  have ⟨σ,_⟩ := Quotient.exists_rep σ; subst_vars
  simp_all [QStore.map]

def QStore.Typed (ctx : Ctx) (σ : QStore) : Prop :=
  σ.lift (·.Typed ctx)
    (by
      intro σ1 σ2 h_eq
      simp [Store.Typed]; constructor
      · intro h name
        replace h := h name
        have h' := Store.Equiv_iff.mpr h_eq name
        simp_all
      · intro h name
        replace h := h name
        have h' := Store.Equiv_iff.mpr h_eq name
        simp_all
    )

theorem QStore.Typed_name {ctx : Ctx} {σ : QStore} (h : σ.Typed ctx) (name : String) :
    match ctx[name]?, σ[name]? with
    | none, none => True
    | some t, some v => v.Typed t
    | _, _ => False := by
  have ⟨σ,_⟩ := Quotient.exists_rep σ; subst_vars
  simp_all [QStore.Typed, Store.Typed]

@[simp, grind .] theorem QStore.Typed_lookup {ctx : Ctx} {σ : QStore} {name : String} {v : Value}
    (h_store : σ.Typed ctx)
    (h_t : ctx[name]? = some t)
    (h : σ[name]? = some v) :
    v.Typed t := by
  have ⟨σ,_⟩ := Quotient.exists_rep σ; subst_vars
  simp_all [QStore.Typed]; grind

@[simp, grind .] theorem QStore.Typed_insert {ctx : Ctx} {σ : QStore} {name : String} {v : Value}
    (h_store : σ.Typed ctx)
    (h_t : ctx[name]? = some t)
    (h_vty : v.Typed t) :
    (σ.insert name v).Typed ctx := by
  have ⟨σ,_⟩ := Quotient.exists_rep σ; subst_vars
  simp_all [QStore.Typed, QStore.insert]

end QStore_Ops


section ΔStore_Ops

structure ΔStore where
  store : Std.HashMap String ΔValue

def ΔStore.contains (σ : ΔStore) (name : String) : Prop :=
  σ.store.contains name

instance ΔStoreMembership : Membership String ΔStore where
  mem σ name := σ.contains name

instance ΔStoreGetElem? : GetElem? ΔStore String ΔValue (fun σ name => σ.contains name) where
  getElem σ name _ := σ.store[name]
  getElem? σ name := σ.store[name]?

instance LawfulΔStoreGetElem : LawfulGetElem ΔStore String ΔValue (fun σ name => σ.contains name) where
  getElem?_def (c : ΔStore) (i : String) [Decidable ((fun σ name => σ.contains name) c i)] := by
    split
    · simp only [getElem?, getElem]
      rename c.contains i => h
      simp only [ΔStore.contains] at h
      grind
    · simp only [getElem?]
      rename ¬c.contains i => h
      simp only [ΔStore.contains] at h
      grind
def ΔStore.insert (σ : ΔStore) (name : String) (Δv : ΔValue) : ΔStore :=
  { store := σ.store.insert name Δv }

@[simp] theorem ΔStore.insert_same (σ : ΔStore) (name : String) (v : ΔValue) :
    (σ.insert name v)[name]? = v := by
  simp only [ΔStore.insert, getElem?]
  grind

@[simp] theorem ΔStore.insert_diff {name1 name2 : String} (σ : ΔStore) (v : ΔValue)
    (h_neq : name2 ≠ name1) :
    (σ.insert name1 v)[name2]? = σ[name2]? := by
  simp only [ΔStore.insert, getElem?]
  grind

instance ΔStore.setoid : Setoid ΔStore where
  r σ1 σ2 := Std.HashMap.Equiv σ1.store σ2.store
  iseqv := by
    constructor
    · intro σ; simp [Std.HashMap.Equiv.refl]
    · intro σ1 σ2 h; simp [Std.HashMap.Equiv.symm h]
    · intro σ1 σ2 σ3 h1 h2; simp [Std.HashMap.Equiv.trans h1 h2]

theorem ΔStore.Equiv_iff {σ1 σ2 : ΔStore} :
    (∀ (name : String), σ1[name]? = σ2[name]?) ↔ σ1 ≈ σ2 := by
  simp [HasEquiv.Equiv]
  simp only [List.perm_iff_count, instHasEquivOfSetoid, Std.HashMap.equiv_iff_toList_perm, Setoid.r]
  constructor <;> intro h
  · simp only [getElem?] at h
    intro ⟨name, v⟩
    replace h := h name
    cases h1 : σ1.store[name]? with
    | none => simp_all
    | some v1 =>
      cases h2 : σ2.store[name]? with
      | none => simp_all
      | some v2 =>
        simp_all
        by_cases h_eq : v = v2 <;> simp_all
  · intro name
    -- replace h := h name
    cases h1 : σ1.store[name]? with
    | none =>
      have x := Std.HashMap.toList_count_none h1
      symm; apply Std.HashMap.toList_count_none_inv; intro b
      grind
    | some v1 =>
      cases h2 : σ2.store[name]? with
      | none =>
        simp_all
      | some v2 =>
        simp_all
        have h1' : σ1.store[name]? = some v2 := by
          apply Std.HashMap.toList_count_some_eq_inv; simp_all
        simp_all

def ΔStore.Typed (ctx : Ctx) (σ : ΔStore) : Prop :=
  ∀ (name : String),
    match ctx[name]?, σ[name]? with
    | _, none => True
    | some t, some dv => dv.Typed t
    | _, _ => False

@[simp, grind .] theorem ΔStore.Typed_lookup {ctx : Ctx} {σ : ΔStore} {name : String} {dv : ΔValue}
    (h_store : σ.Typed ctx)
    (h_t : ctx[name]? = some t)
    (h : σ[name]? = some dv) :
    dv.Typed t := by
  simp_all [ΔStore.Typed]; grind

@[simp, grind .] theorem ΔStore.Typed_insert {ctx : Ctx} {σ : ΔStore} {name : String} {dv : ΔValue}
    (h_store : σ.Typed ctx)
    (h_t : ctx[name]? = some t)
    (h_vty : dv.Typed t) :
    (σ.insert name dv).Typed ctx := by
  simp_all [ΔStore.Typed]
  intro name'
  by_cases h_eq : name' = name <;> subst_vars
  · simp_all
  · simp_all


end ΔStore_Ops



abbrev ΔQStore := Quotient ΔStore.setoid
abbrev ΔQStore.mk := Quotient.mk ΔStore.setoid

@[simp] theorem ΔQStore.lift_mk :
    (Quotient.mk Store.setoid σ).lift f h = f σ := by
  rfl

section ΔQStore_Ops

def ΔQStore.empty : ΔQStore := Quotient.mk ΔStore.setoid { store := Std.HashMap.emptyWithCapacity 0 }

def ΔQStore.contains (σ : ΔQStore) (name : String) :=
  Quotient.lift (·.contains name)
    (by
      intro σ1 σ2 h_eq
      simp
      have h := ΔStore.Equiv_iff.mpr h_eq name
      simp_all [ΔStore.contains]
      grind
    )
    σ

instance ΔQStoreMembership : Membership String ΔQStore where
  mem σ name := σ.contains name

instance ΔQStoreGetElem? : GetElem? ΔQStore String ΔValue (fun σ name => σ.contains name) where
  getElem σ name h := σ.pliftOn (fun σ1 _ => σ1[name]'(by simp_all [ΔQStore.contains]))
    (by
      intro σ1 σ2 q1 q2 h_eq
      have h := ΔStore.Equiv_iff.mpr h_eq name
      grind
    )
  getElem? σ name := σ.lift (fun σ1 => σ1.store[name]?)
    (by
      intro σ1 σ2 h_eq
      have h := ΔStore.Equiv_iff.mpr h_eq name
      simp_all only [getElem?]
    )

@[simp] theorem ΔStoreGetElem?_def (σ : ΔStore) (name : String) :
    (⟦σ⟧ : ΔQStore)[name]? = σ[name]? := rfl

def ΔQStore.insert (σ : ΔQStore) (name : String) (v : ΔValue) : ΔQStore :=
  σ.map (·.insert name v)
    (by
      intro σ1 σ2 h_eq
      apply ΔStore.Equiv_iff.mp; intro name'
      by_cases h_eq' : name' = name <;> subst_vars <;> simp_all ; apply ΔStore.Equiv_iff.mpr h_eq
    )

@[simp] theorem ΔQStore.insert_same (σ : ΔQStore) (name : String) (v : ΔValue) :
    (σ.insert name v)[name]? = v := by
  have ⟨σ,_⟩ := Quotient.exists_rep σ; subst_vars
  simp_all [ΔQStore.insert]

@[simp] theorem ΔQStore.insert_diff {name1 name2 : String} (σ : ΔQStore) (v : ΔValue)
    (h_neq : ¬ (name2 = name1)) :
    (σ.insert name1 v)[name2]? = σ[name2]? := by
  have ⟨σ,_⟩ := Quotient.exists_rep σ; subst_vars
  simp_all [ΔQStore.insert]

def ΔQStore.Typed (ctx : Ctx) (σ : ΔQStore) : Prop :=
  σ.lift (·.Typed ctx)
    (by
      intro σ1 σ2 h_eq
      simp; constructor
      · intro h name
        replace h := h name
        have h' := ΔStore.Equiv_iff.mpr h_eq name
        simp_all
      · intro h name
        replace h := h name
        have h' := ΔStore.Equiv_iff.mpr h_eq name
        simp_all
    )

theorem ΔQStore.Typed_name {ctx : Ctx} {σ : ΔQStore} (h : σ.Typed ctx) (name : String) :
    match ctx[name]?, σ[name]? with
    | _, none => True
    | some t, some v => v.Typed t
    | _, _ => False := by
  have ⟨σ,_⟩ := Quotient.exists_rep σ; subst_vars
  simp_all [ΔQStore.Typed, ΔStore.Typed]

@[simp, grind .] theorem ΔQStore.Typed_lookup {ctx : Ctx} {σ : ΔQStore} {name : String} {v : ΔValue}
    (h_store : σ.Typed ctx)
    (h_t : ctx[name]? = some t)
    (h : σ[name]? = some v) :
    v.Typed t := by
  have ⟨σ,_⟩ := Quotient.exists_rep σ; subst_vars
  simp_all [ΔQStore.Typed]; grind

@[simp, grind .] theorem ΔQStore.Typed_insert {ctx : Ctx} {σ : ΔQStore} {name : String} {v : ΔValue}
    (h_store : σ.Typed ctx)
    (h_t : ctx[name]? = some t)
    (h_vty : v.Typed t) :
    (σ.insert name v).Typed ctx := by
  have ⟨σ,_⟩ := Quotient.exists_rep σ; subst_vars
  simp_all [ΔQStore.Typed, ΔQStore.insert]


end ΔQStore_Ops



section QStore_Change

instance QStore.Change : Change QStore ΔQStore where
  patch σ Δσ := σ.map (fun name v => match Δσ[name]? with | none => v | some Δv => v ⨁ Δv)
  valid σ Δσ := ∀ (name : String),
    match σ[name]?, Δσ[name]? with
    | none, none => True
    | some v, some Δv => v ⊢ Δv
    | _, _ => False

@[simp] theorem QStore.empty_patch (Δσ : ΔQStore) :
    QStore.empty ⨁ Δσ = QStore.empty := by
  apply Quotient.sound
  apply Store.Equiv_iff.mp
  intro name
  simp only [Store.map]
  cbv




@[grind .] theorem QStore.valid_getElem {name : String} {σ : QStore} {Δσ : ΔQStore} {v : Value} {Δv : ΔValue}
    (h_valid : σ ⊢ Δσ)
    (h_get : σ[name]? = some v)
    (h_Δget : Δσ[name]? = some Δv) :
    v ⊢ Δv := by
  have h := h_valid name
  grind

@[grind .] theorem QStore.insert_valid {σ : QStore} {Δσ : ΔQStore} {name : String} {v : Value} {Δv : ΔValue}
    (h_store : σ ⊢ Δσ)
    (h_val : v ⊢ Δv) :
    (σ.insert name v) ⊢ (Δσ.insert name Δv) := by
  intro name'
  have h := h_store name'
  by_cases h_eq : name' = name <;> simp_all

def Store.Δmap (σ : Store) (f : String → Value → ΔValue) : ΔStore :=
  { store := σ.store.map f }

@[simp] theorem Store.Δmap_getElem?_none
    (σ : Store) (f : String → Value → ΔValue) (name : String)
    (h : σ[name]? = none) :
    (σ.Δmap f)[name]? = none := by
  simp_all only [Store.Δmap, getElem?]
  grind

@[simp] theorem Store.Δmap_getElem?
    (σ : Store) (f : String → Value → ΔValue) (name : String) :
    (σ.Δmap f)[name]? =
    match σ[name]? with
    | some v => some (f name v)
    | none => none := by
  simp only [Store.Δmap, getElem?] ; grind

def QStore.Δmap (σ : QStore) (f : String → Value → ΔValue) : ΔQStore :=
  Quotient.map (·.Δmap f)
    (by
      intro σ1 σ2 h_eq
      apply ΔStore.Equiv_iff.mp; intro name
      have x1 := Store.Δmap_getElem? σ1 f name
      have x2 := Store.Δmap_getElem? σ2 f name
      simp_all only [getElem?]
      have h := Store.Equiv_iff.mpr h_eq name
      cases h1 : σ1.store[name]? <;> cases h2 : σ2.store[name]? <;> simp_all only [getElem?]
    )
    σ

@[simp] theorem QStore.Δmap_getElem?_none
    {σ : QStore} (f : String → Value → ΔValue) {name : String}
    (h : σ[name]? = none) :
    (σ.Δmap f)[name]? = none := by
  have ⟨σ,_⟩ := Quotient.exists_rep σ; subst_vars
  have x := Store.Δmap_getElem?_none σ f name h
  simp_all [QStore.Δmap]

@[simp] theorem QStore.Δmap_getElem?
    (σ : QStore) (f : String → Value → ΔValue) (name : String) :
    (σ.Δmap f)[name]? =
    match σ[name]? with
    | some v => some (f name v)
    | none => none := by
  have ⟨σ,_⟩ := Quotient.exists_rep σ; subst_vars
  simp_all [QStore.Δmap]

@[simp, grind] def QStore.compat (σ1 σ2 : QStore) : Prop :=
  ∀ (name : String),
    match σ1[name]? with
    | none => σ2[name]? = none
    | some v1 => exists v2, σ2[name]? = some v2 ∧ Value.compat v1 v2

@[grind .] theorem QStore.compat_symm
    (h : QStore.compat σ1 σ2) :
    QStore.compat σ2 σ1 := by grind

@[grind .] theorem QStore.Compat_Typed {ctx : Ctx} {σ1 σ2 : QStore}
    (h1 : σ1.Typed ctx)
    (h_compat : QStore.compat σ1 σ2) :
    σ2.Typed ctx := by
  have ⟨σ1,_⟩ := Quotient.exists_rep σ1; subst_vars
  have ⟨σ2,_⟩ := Quotient.exists_rep σ2; subst_vars
  simp_all [QStore.Typed]
  intro name
  replace h1 := h1 name
  replace h_compat := h_compat name
  cases hc : ctx[name]? <;> grind

@[grind .] theorem QStore.Typed_Compat {ctx : Ctx} {σ1 σ2 : QStore}
    (h1 : σ1.Typed ctx)
    (h2 : σ2.Typed ctx) :
    QStore.compat σ1 σ2 := by
  have ⟨σ1,_⟩ := Quotient.exists_rep σ1; subst_vars
  have ⟨σ2,_⟩ := Quotient.exists_rep σ2; subst_vars
  simp_all [QStore.Typed]
  intro name
  replace h1 := h1 name
  replace h2 := h2 name
  cases hc : ctx[name]? <;> grind

def QStore.PDiff.f (new : QStore) (name : String) (oldv : Value) :=
  match new[name]? with
  | none => ΔValue.Δint 0
  | some newv => PartialDifference.pdiff newv oldv

instance QStore.PDiff : PartialDifference QStore ΔQStore where
  pdiff new old := old.Δmap (PDiff.f new)
  compat := QStore.compat
  compat_symm {new old} h := by grind
  pdiff_valid {new old} h name := by
    replace h := h name
    cases h' : old[name]? with
    | none => rw [QStore.Δmap_getElem?_none _ h']; simp
    | some oldv =>  cases h'' : new[name]? <;> simp_all [PDiff.f]; grind
  pdiff_correct {new old} h_compat := by
    have ⟨new, _⟩ := Quotient.exists_rep new; subst_vars
    have ⟨old, _⟩ := Quotient.exists_rep old; subst_vars
    apply Quotient.sound; apply Store.Equiv_iff.mp; intro name
    replace h_compat := h_compat name
    simp_all
    cases h' : old[name]? with
    | none => grind
    | some oldv =>
      cases h'' : new[name]? with | none => simp_all | some newv =>
      simp_all [PDiff.f]
      rcases h_compat with ⟨ t, h_ty_new, h_ty_old⟩
      cases h_ty_new with
      | @vint i => cases h_ty_old with | @vint j => simp; grind
      | @vbool b1 => cases h_ty_old with | @vbool b2 => cases b1 <;> cases b2 <;> simp_all


@[simp] theorem QStore.empty_diff :
    PartialDifference.pdiff QStore.empty QStore.empty = ΔQStore.empty := by
  apply Quotient.sound
  apply ΔStore.Equiv_iff.mp
  simp only [getElem?, Store.Δmap]
  intro name
  grind


@[simp, grind .] theorem QStore.getElem?_patch {σ0 : QStore} {Δσ0 : ΔQStore} {name : String} {v0 : Value} {Δv0 : ΔValue}
    (h1_s : σ0[name]? = some v0)
    (h_Δ : Δσ0[name]? = some Δv0) :
    (σ0 ⨁ Δσ0)[name]? = v0 ⨁ Δv0 := by
  simp_all [Change.patch]

theorem QStore.getElem?_patch_none {σ0 : QStore} {Δσ0 : ΔQStore} {name : String}
    (h1_s : σ0[name]? = none) :
    (σ0 ⨁ Δσ0)[name]? = none := by
  simp_all [Change.patch]

theorem QStore.getElem?_patch_some_none {σ0 : QStore} {Δσ0 : ΔQStore} {name : String} {v0 : Value}
    (h1_s : σ0[name]? = some v0)
    (h_Δ : Δσ0[name]? = none) :
    (σ0 ⨁ Δσ0)[name]? = v0 := by
  simp_all [Change.patch]

@[simp, grind .] theorem QStore.Typed_patch {ctx : Ctx} {σ : QStore} {Δσ : ΔQStore}
    (h_store : σ.Typed ctx)
    (h_valid : σ ⊢ Δσ) :
    (σ ⨁ Δσ).Typed ctx := by
  have ⟨ σ, _ ⟩ := Quotient.exists_rep σ; subst_vars
  have ⟨ Δσ, _ ⟩ := Quotient.exists_rep Δσ; subst_vars
  simp_all [QStore.Typed, Change.patch, Change.valid]
  intro name
  replace h_valid := h_valid name
  replace h_store := h_store name
  cases h1 : σ[name]? with
  | none => cases h2 : ctx[name]? <;> simp_all
  | some v =>
    simp_all
    cases h2 : ctx[name]? <;> cases h3 : Δσ[name]? <;> simp_all
    cases v <;> grind

@[simp, grind .] theorem QStore.insert_patch {σ : QStore} {Δσ : ΔQStore} {name : String} {v : Value} {Δv : ΔValue} :
    (σ.insert name v) ⨁ (Δσ.insert name Δv) = (σ ⨁ Δσ).insert name (v ⨁ Δv) := by
  have ⟨ σ, _ ⟩ := Quotient.exists_rep σ; subst_vars
  have ⟨ Δσ, _ ⟩ := Quotient.exists_rep Δσ; subst_vars
  apply Quotient.sound; apply Store.Equiv_iff.mp; intro name'
  by_cases h_eq : name' = name <;> subst_vars <;> simp_all

@[grind .] theorem QStore.Typed_valid {ctx : Ctx} {σ : QStore} {Δσ : ΔQStore}
    (h_store : σ.Typed ctx)
    (h_valid : σ ⊢ Δσ) :
    Δσ.Typed ctx := by
  have ⟨ σ, _ ⟩ := Quotient.exists_rep σ; subst_vars
  have ⟨ Δσ, _ ⟩ := Quotient.exists_rep Δσ; subst_vars
  simp_all [QStore.Typed, Change.valid, ΔQStore.Typed]
  intro name
  replace h_valid := h_valid name
  replace h_store := h_store name
  cases h0 : ctx[name]? <;> cases h1 : σ[name]? <;> cases h2 : Δσ[name]? <;> simp_all
  cases h_store; grind; grind

end QStore_Change
