module
public import Autoinc.Change
public import Autoinc.Data.Nat.Change
public import Batteries.Data.List
public import Autoinc.Data.Tactic -- avoid importing this file in each operator's file

@[expose] public section
/-- change representation for List -/
inductive ΔList α Δα : Type where
  | ins : Nat → List α → ΔList α Δα
  | del : Nat → Nat → ΔList α Δα
  | upd : Nat → List Δα → ΔList α Δα
  deriving Repr, BEq

instance [ToString α] [ToString Δα] : ToString (ΔList α Δα) where
  toString
    | ΔList.ins i ts => s!"ins {i} [{String.intercalate ", " (ts.map ToString.toString)}]"
    | ΔList.del i n => s!"del {i} {n}"
    | ΔList.upd i ds => s!"upd {i} [{String.intercalate ", " (ds.map ToString.toString)}]"

namespace ΔList
variable {α Δα : Type} [Change α Δα]

instance : Inhabited (ΔList α Δα) where
  default := .ins 0 []

/-- change class for List -/
instance ListChange : Change (List α) (ΔList α Δα) where
patch xs d := match d with
| .ins i ys =>
  let (xs₁, xs₂) := List.splitAt i xs
  xs₁ ++ ys ++ xs₂
| .del i n =>
  let (xs₁, xs₂) := List.splitAt i xs
  xs₁ ++ xs₂.drop n
| .upd i ds =>
  let (xs₁, xs₂) := List.splitAt i xs
  let (ys, zs) := List.splitAt ds.length xs₂
  xs₁ ++ ys.zipWith Change.patch ds ++ zs
valid xs ds := match ds with
| .ins i ys => ys.isEmpty ∨ i ≤ xs.length
| .del i n => n = 0 ∨ i + n ≤ xs.length
| .upd i ds => ds.isEmpty ∨
    i + ds.length ≤ xs.length ∧
      let ys := (xs.drop i).take ds.length
      List.Forall₂ Change.valid ys ds

@[simp] theorem ListChange.valid_ins {α Δα : Type} [Change α Δα]
  (xs ys : List α) (i : Nat) :
  xs ⊢ (ΔList.ins i ys : ΔList α Δα) ↔ ys.isEmpty ∨ i ≤ xs.length := by simp [Change.valid]
@[simp] theorem ListChange.valid_del {α Δα : Type} [Change α Δα]
  (xs : List α) (i n : Nat) :
  xs ⊢ (ΔList.del i n : ΔList α Δα) ↔ n = 0 ∨ i + n ≤ xs.length := by simp [Change.valid]
@[simp] theorem ListChange.valid_upd {α Δα : Type} [Change α Δα]
  (xs : List α) (i : Nat) (ds : List Δα) :
  xs ⊢ (ΔList.upd i ds : ΔList α Δα) ↔ ds.isEmpty ∨
    (i + ds.length ≤ xs.length ∧
      let ys := (xs.drop i).take ds.length
      List.Forall₂ Change.valid ys ds) := by simp [Change.valid]

@[simp] theorem ListChange.patch_ins {α Δα : Type} [Change α Δα]
  (xs ys : List α) (i : Nat) :
  xs ⨁ (ΔList.ins i ys : ΔList α Δα) =
    let (xs₁, xs₂) := List.splitAt i xs
    xs₁ ++ ys ++ xs₂ := by simp [Change.patch]
@[simp] theorem ListChange.patch_del {α Δα : Type} [Change α Δα]
  (xs : List α) (i n : Nat) :
  xs ⨁ (ΔList.del i n : ΔList α Δα) =
    let (xs₁, xs₂) := List.splitAt i xs
    xs₁ ++ xs₂.drop n := by simp [Change.patch]
@[simp] theorem ListChange.patch_upd {α Δα : Type} [Change α Δα]
  (xs : List α) (i : Nat) (ds : List Δα) :
  xs ⨁ (ΔList.upd i ds : ΔList α Δα) =
    let (xs₁, xs₂) := List.splitAt i xs
    let (ys, zs) := List.splitAt ds.length xs₂
    xs₁ ++ ys.zipWith Change.patch ds ++ zs := by simp [Change.patch]


@[simp] def asDeltaNat : ΔList α Δα → ΔNat
  | .ins _ l => .inc l.length
  | .del _ n => .dec n
  | .upd _ _ => .inc 0

@[simp] def length : ΔList α Δα → Nat
  | .ins _ l => l.length
  | .del _ n => n
  | .upd _ Δxs => Δxs.length

@[simp] def getPos : ΔList α Δα → Nat
  | .ins i _ => i
  | .del i _ => i
  | .upd i _ => i

@[simp] def setPos (k : Nat) : ΔList α Δα → ΔList α Δα
  | .ins _ l => .ins k l
  | .del _ n => .del k n
  | .upd _ l => .upd k l

@[simp] def changePosWith (f : Nat → Nat) : ΔList α Δα → ΔList α Δα
  | .ins i l => .ins (f i) l
  | .del i n => .del (f i) n
  | .upd i l => .upd (f i) l
end ΔList

namespace Forall₂

theorem append {R : α → β → Prop}
    {xs ys : List α} {xs' ys' : List β}
    (h₁ : List.Forall₂ R xs xs')
    (h₂ : List.Forall₂ R ys ys') :
    List.Forall₂ R (xs ++ ys) (xs' ++ ys') := by
  induction h₁ with
  | nil =>
      simpa using h₂
  | cons hxy hxs ih =>
      simpa using List.Forall₂.cons hxy ih

theorem reverse {R : α → β → Prop}
    {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) :
    List.Forall₂ R xs.reverse ys.reverse := by
  induction h with
  | nil =>
      simp
  | cons hxy hxs ih =>
      simpa [List.reverse_cons] using
        append ih (List.Forall₂.cons hxy List.Forall₂.nil)

theorem valid_zipWith_diff
    [Change α Δα] [Difference α Δα]
    (xs ys : List α)
    (h : xs.length = ys.length) :
    List.Forall₂ Change.valid xs
      (List.zipWith (fun (old new : α) => (new ⊖ old : Δα)) xs ys) := by
  revert ys
  induction xs with
  | nil =>
      intro ys h
      cases ys with
      | nil =>
          simp
      | cons y ys =>
          simp at h

  | cons x xs ih =>
      intro ys h
      cases ys with
      | nil =>
          simp at h
      | cons y ys =>
          simp at h
          constructor
          · exact Difference.diff_valid x y
          · exact ih ys h

theorem zipWith_patch_diff_eq
    [Change α Δα] [Difference α Δα]
    (old new : List α)
    (h : old.length = new.length) :
    List.zipWith Change.patch old
      (List.zipWith (fun old new => (new ⊖ old : Δα)) old new) = new := by
  revert new
  induction old with
  | nil =>
      intro new h
      cases new with
      | nil =>
          simp
      | cons y ys =>
          simp at h

  | cons x xs ih =>
      intro new h
      cases new with
      | nil =>
          simp at h
      | cons y ys =>
          simp at h
          simp [Difference.diff_correct x y, ih ys h]


end Forall₂


instance [Change α Δα] [Difference α Δα] :
    Difference (List α) (List (ΔList α Δα)) where
  diff new old :=
    if h : old.length = new.length then
      [.upd 0 (old.zipWith (fun old new => Difference.diff new old) new)]
    else
      [.del 0 old.length, .ins 0 new]

  diff_valid := by
    intro old new
    by_cases h : old.length = new.length
    · simp [h, Change.valid]
      rcases h₁:old with _ | ⟨hd₁, tl₁⟩ <;>
      rcases h₂:new with _ | ⟨hd₂, tl₂⟩ <;> simp_all
      constructor
      · apply Difference.diff_valid
      · rw [List.take_of_length_le] <;> try omega
        apply Forall₂.valid_zipWith_diff ; grind
    · simp [h]
  diff_correct := by
    intro old new
    by_cases h : old.length = new.length
    · simp [h, Change.patch]
      -- use zipWith patch/diff_correct pointwise
      rw [List.take_of_length_le, List.drop_of_length_le] <;> try omega
      simp
      apply Forall₂.zipWith_patch_diff_eq
      grind
    · simp [h]



theorem take_prefix_add
    (pre suf : List α) (i : Nat) :
    (pre ++ suf).take (pre.length + i) =
      pre ++ suf.take i := by
  rw [List.take_append]
  rw [List.take_of_length_le (Nat.le_add_right pre.length i)]
  simp

theorem drop_prefix_add
    (pre suf : List α) (i : Nat) :
    (pre ++ suf).drop (pre.length + i) =
      suf.drop i := by
  rw [List.drop_append]
  rw [List.drop_eq_nil_of_le (Nat.le_add_right pre.length i)]
  simp

theorem drop_prefix_add_add
    (pre suf : List α) (i n : Nat) :
    (pre ++ suf).drop (pre.length + i + n) =
      suf.drop (i + n) := by
  rw [List.drop_append]
  rw [List.drop_eq_nil_of_le (by omega : pre.length ≤ pre.length + i + n)]
  have h : pre.length + i + n - pre.length = i + n := by omega
  rw [h]
  simp

def shiftChange : Nat → ΔList α Δα → ΔList α Δα
  | k, .ins i xs => .ins (k + i) xs
  | k, .del i n  => .del (k + i) n
  | k, .upd i ds => .upd (k + i) ds

def shiftChanges (j : Nat) (ds : List (ΔList α Δα)) :
    List (ΔList α Δα) :=
  ds.map (shiftChange j)


theorem list_three_part
    (x : List α) (i n : Nat) :
    x = x.take i ++ (x.drop i).take n ++ x.drop (i + n) := by
  calc
    x = x.take i ++ x.drop i := by
      rw [List.take_append_drop]
    _ = x.take i ++ ((x.drop i).take n ++ (x.drop i).drop n) := by
      rw [List.take_append_drop n (x.drop i)]
    _ = x.take i ++ (x.drop i).take n ++ x.drop (i + n) := by
      rw [List.drop_drop]
      simp [List.append_assoc]



theorem patch_shiftChange
    [Change α Δα]
    (pre suf : List α) (d : ΔList α Δα) :
    (pre ++ suf) ⨁ shiftChange pre.length d =
      pre ++ (suf ⨁ d) := by
  cases d with
  | ins i ys =>
      simp [shiftChange, Change.patch, List.splitAt_eq,
        take_prefix_add, List.append_assoc]
  | del i n =>
      simp [shiftChange, Change.patch, List.splitAt_eq,
        take_prefix_add, List.append_assoc]
  | upd i ds =>
      simp [shiftChange, Change.patch, List.splitAt_eq,
        take_prefix_add,
        List.append_assoc]

theorem patch_shiftChanges_prefix
    [Change α Δα]
    {pre suf : List α}
    {ds : List (ΔList α Δα)}
    (hv : Change.valid suf ds) :
    (pre ++ suf) ⨁ (shiftChanges pre.length ds) =
      pre ++ (suf ⨁ ds) := by
  induction ds generalizing pre suf with
  | nil =>
      simp [shiftChanges, Change.patch]

  | cons d ds ih =>
      simp only [Change.valid] at hv
      have hvds : Change.valid (suf ⨁ d) ds := by
        exact ChangeSeq.valid_seq_cons_elim _ _ hv |>.2
      change
        ((pre ++ suf) ⨁ shiftChange pre.length d) ⨁
          (shiftChanges pre.length ds)
        =
        pre ++ ((suf ⨁ d) ⨁ ds)
      rw [patch_shiftChange]
      exact ih (pre := pre) (suf := suf ⨁ d) hvds



theorem patch_valid_preserves_suffix_one
    [Change α Δα]
    {old suf : List α}
    {d : ΔList α Δα}
    (hv : old ⊢ d) :
    (old ++ suf) ⨁ d = (old ⨁ d) ++ suf := by
  match d with
  | .ins i ys =>
    simp [Change.patch];
    simp at hv
    rcases hv; simp_all; rw [←List.append_assoc, List.take_append_drop]
    rw [List.take_append, List.drop_append]
    simp (disch := grind only)
  | .del i n =>
    simp [Change.patch]
    rcases hv; simp_all; rw [←List.append_assoc, List.take_append_drop]
    rw [List.take_append, List.drop_append]
    simp (disch := grind only)
  | .upd i dxs =>
    simp [Change.patch]
    rcases hv with hv | ⟨hv₁, hv₂⟩
    · simp_all; rw [←List.append_assoc, List.take_append_drop]
    · simp [List.take_append, List.drop_append]
      simp (disch := grind only)

theorem patch_valid_preserves_suffix
    [Change α Δα]
    {old suf : List α}
    {ds : List (ΔList α Δα)}
    (hv : Change.valid old ds) :
    (old ++ suf) ⨁ ds = (old ⨁ ds) ++ suf := by
    induction ds generalizing old suf with
    | nil => simp
    | cons d ds ih =>
      congr 1
      obtain ⟨hv₁, hv₂⟩ := ChangeSeq.valid_seq_cons_elim _ _ hv
      have hhead :
          (old ++ suf) ⨁ d = (old ⨁ d) ++ suf :=
        patch_valid_preserves_suffix_one (old := old) (suf := suf) (d := d) hv₁
      have h₂ := ih (old := old ⨁ d) (suf := suf) hv₂
      conv => rhs; rw [ChangeSeq.patch_seq_cons]
      rw [←h₂]
      grind only [= ChangeSeq.patch_seq_cons]


theorem valid_append_suffix
    [Change α Δα]
    {old suf : List α}
    {ds : List (ΔList α Δα)}
    (hv : old ⊢ ds) :
    old ++ suf ⊢ ds := by
    induction ds generalizing old suf with
    | nil => simp
    | cons d ds ih =>
      simp only [Change.valid]
      dsimp
      constructor
      · match d with
        | .ins i ys => simp_all [Change.valid, ChangeSeq.go]; grind
        | .del i n => simp_all [Change.valid, ChangeSeq.go]; grind
        | .upd i dys =>
          simp_all [Change.valid, ChangeSeq.go]
          rcases hv with ⟨hv₁, hv₂⟩
          rcases hv₁ with hv₁ | hv₁
          · grind only
          · right; constructor
            · grind only
            · simp [List.take_append, List.drop_append]
              have : dys.length - (old.length - i) = 0 := by omega
              grind only [= List.take_zero]
      · rw [patch_valid_preserves_suffix_one]
        · apply ih ; grind
        · grind


theorem patch_shiftChanges
    [Change α Δα]
    {pre old suf : List α}
    {ds : List (ΔList α Δα)}
    (hv : Change.valid old ds) :
    (pre ++ old ++ suf) ⨁ (shiftChanges pre.length ds) =
      pre ++ (old ⨁ ds) ++ suf := by
  have hprefix :
      Change.patch (pre ++ (old ++ suf)) (shiftChanges pre.length ds) =
        pre ++ Change.patch (old ++ suf) ds := by
    apply patch_shiftChanges_prefix
    exact valid_append_suffix hv

  rw [← List.append_assoc] at hprefix
  rw [hprefix]

  have hlocal :
      Change.patch (old ++ suf) ds =
        Change.patch old ds ++ suf := by
    exact patch_valid_preserves_suffix hv

  rw [hlocal]
  simp [List.append_assoc]


theorem valid_shiftChange_prefix
    [Change α Δα]
    {pre suf : List α}
    {d : ΔList α Δα}
    (hv : suf ⊢ d) :
    pre ++ suf ⊢ shiftChange pre.length d := by
  rcases d with ⟨i, xs⟩ | ⟨i, n⟩ | ⟨i, dxs⟩
  · simp_all [shiftChange]
  · simp_all [shiftChange]; grind
  · simp_all [shiftChange]; grind

theorem valid_shiftChanges_prefix
    [Change α Δα]
    {pre suf : List α}
    {ds : List (ΔList α Δα)}
    (hv : suf ⊢ ds) :
    pre ++ suf ⊢ shiftChanges pre.length ds := by
  induction ds generalizing pre suf with
  | nil =>
      simp [shiftChanges, Change.valid]
  | cons d ds ih =>
      obtain ⟨hv₁, hv₂⟩ := ChangeSeq.valid_seq_cons_elim _ _ hv
      apply ChangeSeq.valid_seq_cons
      constructor
      · apply valid_shiftChange_prefix; grind
      · rw [patch_shiftChange]
        exact ih (by grind)

theorem valid_shiftChanges
    [Change α Δα]
    {pre old suf : List α}
    {ds : List (ΔList α Δα)}
    (hv : old ⊢ ds) :
    (pre ++ old ++ suf) ⊢ (shiftChanges pre.length ds) := by
      have hv' : old ++ suf ⊢ ds :=
        valid_append_suffix (old := old) (suf := suf) hv
      have h :=
        valid_shiftChanges_prefix
          (pre := pre)
          (suf := old ++ suf)
          (ds := ds)
          hv'
      simpa [List.append_assoc] using h


instance : Noc (ΔList α Δα) where
  noc := .ins 0 []

instance [Change α Δα] : LawfulNoChange (List α) (ΔList α Δα) where
  valid_noc t := by simp [Noc.noc, nocThe, Change.valid]
  correct_noc t := by simp [Noc.noc, nocThe]
