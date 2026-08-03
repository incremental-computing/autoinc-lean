import Autoinc.Data.List.Transformation.Change
import Autoinc.Data.List.Transformation.Tactic
import Autoinc.Data.List.Transformation.Swap
import Autoinc.Operator
open ΔList ΔNat


theorem rev_list_ind (p : List α → Prop) :
  p [] →
  (∀ a (l : List α), p l.reverse → p (a :: l).reverse) →
  ∀ l : List α, p l.reverse := by
  intro h₁ h₂ l
  induction l; grind; grind

theorem rev_ind (p : List α → Prop) :
    p [] →
    (∀ x l, p l → p (l ++ [x])) →
    ∀ l : List α, p l := by
    intro h₁ h₂ l;
    induction l; grind;
    rename_i head tail tail_ih
    have : (head :: tail = (tail.reverse ++ [head]).reverse) := by simp_all
    rw [this]
    apply rev_list_ind
    grind
    grind


attribute [simp] ΔList.shift
@[grind .] theorem ΔList.shift_get_pos (hd : ΔList α) (dn : ΔNat) : (hd.shift dn).getPos = hd.getPos ⨁ dn := by cases hd <;> simp_all

@[grind .] theorem ΔNat.patch_add (x y : Nat) (dx : ΔNat) : x ⊢ dx → (x ⨁ dx) + y = (x + y) ⨁ dx := by grind [cases ΔNat]

@[grind .] theorem ΔNat.patch_le (x y : Nat) (dx : ΔNat) (h : x ≤ y) : x ⨁ dx ≤ y ⨁ dx := by grind [cases ΔNat]

@[grind .] theorem ΔNat.valid_le (x y : Nat) (dx : ΔNat) (h₁ : x ≤ y) (h₂ : x ⊢ dx) : y ⊢ dx := by grind [cases ΔNat]

theorem patch_none [Change α Δα] (x : α) : x ⨁ (none : Option Δα) = x := by simp
theorem patch_some [Change α Δα] (x : α) : x ⨁ some (dx : Δα) = x ⨁ dx := by simp

section
variable {α : Type}




@[simp] def add (lcl : List (ΔList α)) (pr : Option (ΔList α)) (dn : ΔNat) : List (ΔList α) :=
  match lcl, pr with
  | _, none => lcl.map (fun x => x.shift dn)
  | [], some d => [d]
  | pr₁ :: ds, some pr₂ =>
    let ⟨cpr, d, offset⟩ := swap (pr₁.shift dn) pr₂
    cpr ++ (add ds d (dn <++> offset))

@[simp] def compress (lcl : List (ΔList α)) : (List (ΔList α)) :=
  lcl.foldl (fun acc d => add acc (some d) (inc 0)) []

def op : Operator (List α) (List α) (List (ΔList α)) (List (ΔList α)) Id where
  f x := pure x
  Δf := compress





@[grind] inductive LCLInv : List (ΔList α) → Prop where
  | lcl_empty : LCLInv []
  | lcl_singleton : ∀ d, LCLInv [d]
  | lcl_sorted_ins :
    ∀ (i : Nat) (t : List α) (d₂ : ΔList α) (ds : List (ΔList α)),
    i + t.length ≤ d₂.getPos →
    LCLInv (d₂ :: ds) →
    LCLInv (ins i t :: d₂ :: ds)
  | lcl_sorted_del :
    ∀ (i len : Nat) (d₂ : ΔList α) (ds : List (ΔList α)),
    i ≤ d₂.getPos →
    LCLInv (d₂ :: ds) →
    LCLInv (del i len :: d₂ :: ds)




@[simp] theorem compress_append :
  compress (l ++ [x_1]) = add (compress l) (some x_1) (inc 0) := by simp_all



@[grind] inductive ShiftInv : ΔNat → List (ΔList α) → Prop where
  | empty : ∀ dn, ShiftInv dn []
  | lcl_singleton : ∀ dn hd tl,
    hd.getPos ⊢ dn → ShiftInv dn (hd :: tl)


@[grind .] theorem LCLInv.lcl_sorted (dx head : ΔList α) tail :
  LCLInv (dx :: head :: tail) → dx.getPos ≤ head.getPos := by
  intro h ; cases h <;> grind [ΔList.getPos]


theorem LCLInv.elim (hd : ΔList α) tl :
  LCLInv (hd :: tl) →
  LCLInv tl := by
  intro h ; cases h <;> grind only [lcl_empty]

theorem ShiftInv.elim (dn : ΔNat) dx (lcl : List (ΔList α)) :
  LCLInv (dx :: lcl) →
  ShiftInv dn (dx :: lcl) →
  ShiftInv dn lcl := by
  intro hv₁ hv₂
  cases hv₂
  rcases lcl with _ | ⟨head, tail⟩
  · grind
  · constructor;
    apply ΔNat.valid_le (x:=dx.getPos)
    apply LCLInv.lcl_sorted
    apply hv₁
    assumption




theorem LCLInv.map (lcl : List (ΔList α)) dn :
  ShiftInv dn lcl →
  LCLInv lcl →
  LCLInv (lcl.map (fun x => x.shift dn)) := by
  intro hv₁ hv₂
  induction lcl generalizing dn with
  | nil => simp; grind
  | cons x xs ih =>
  rcases xs with _ | ⟨hd, tl⟩; simp; grind
  rcases x with ⟨i, t⟩ | ⟨i, n⟩
  · rcases hv₂
    rename_i h₁ h₂
    simp_all only [List.map_cons]
    rw [ΔList.shift]
    apply LCLInv.lcl_sorted_ins (t:=t) <;> try grind
    rw [ΔNat.patch_add, ΔList.shift_get_pos]
    apply ΔNat.patch_le; grind
    rcases hv₁
    · simp_all only [ΔList.getPos]
    · apply ih
      · apply ShiftInv.elim (dx:=ins i t)
        constructor <;> grind
        grind
      · trivial
  · rcases hv₂
    rename_i h₁ h₂
    simp_all only [List.map_cons]
    rw [ΔList.shift]
    apply LCLInv.lcl_sorted_del <;> try grind
    rw [ΔList.shift_get_pos]
    apply ΔNat.patch_le; grind
    apply ih
    · apply ShiftInv.elim (dx:=del i n)
      constructor <;> grind
      grind
    · trivial

abbrev LCL.beginIdx : List (ΔList α) → Nat
  | [] => 0
  | hd :: _ => hd.getPos

abbrev LCL.endIdx : List (ΔList α) → Nat
  | [] => 0
  | ins i t :: _ => i + t.length
  | del i _ :: _ => i

@[simp] def LCL.shift (lcl : List (ΔList α)) (dn : ΔNat) : (List (ΔList α)) :=
  lcl.map (fun x => x.shift dn)

theorem LCLInv.inv_append (lcl₁ lcl₂ : List (ΔList α)) :
  LCLInv lcl₁ →
  LCLInv lcl₂ →
  LCL.endIdx lcl₁ ≤ LCL.beginIdx lcl₂ →
  LCLInv (lcl₁ ++ lcl₂) := by
  intro h₁ h₂ h₃
  rcases lcl₁ with _ | ⟨head₁, tail₁⟩ <;>
  rcases lcl₂ with _ | ⟨head₂, tail₂⟩ <;> simp_all
  sorry





theorem add_inv (lcl : List (ΔList α)) d dn:
  ShiftInv dn lcl →
  LCLInv lcl →
  LCLInv (add lcl d dn) := by
  induction lcl generalizing d dn with
  | nil => intro h; cases d <;> simp ; grind
  | cons head tail ih =>
    intro h_inv₁ h_inv₂
    rcases d with _ | ⟨dx⟩ <;> simp only [add]
    · apply LCLInv.map <;> grind
    · apply LCLInv.inv_append
      · sorry -- provable
      · apply ih; sorry; grind
      · sorry

theorem Swap.valid_arbitrary (dx dy : ΔList α) (x : List α) :
  x ⊢ dx →
  x ⊢ (swap dx dy).compressed := by sorry

@[grind .] theorem LCL.shift_valid_cons (x : List α) (head : ΔList α) tail (dn : ΔNat) :
  x ⊢ LCL.shift (head :: tail) dn →
  x ⊢ head.shift dn := by simp_all

theorem ShiftInv.swap_offset (head : ΔList α) (tail : List (ΔList α)) (dn : ΔNat) (d : ΔList α) :
  LCLInv (head :: tail) →
  ShiftInv dn (head :: tail) →
  ShiftInv (dn <++> (swap (head.shift dn) d).offset) tail := by sorry

@[grind ., simp] theorem swap_add_valid_correct (x : List α) (lcl : List (ΔList α)) (d : Option (ΔList α)) dn :
  LCLInv lcl →
  ShiftInv dn lcl →
  x ⊢ (LCL.shift lcl dn)  →
  x ⨁ LCL.shift lcl dn ⊢ d →
  x ⊢ add lcl d dn ∧
  x ⨁ (LCL.shift lcl dn) ⨁ d = x ⨁ add lcl d dn := by
  induction lcl generalizing x d dn
  · intros; cases d <;> simp_all
  · rename_i head tail tail_ih
    intro h₁ h₂ h₃ h₄; apply And.intro
    · have h₅ : LCLInv tail := by grind only [LCLInv.lcl_empty]
      rcases d with _ | ⟨d⟩ <;> simp only [add, List.map]
      · apply ChangeSeq.valid_seq_cons; apply And.intro <;> simp_all only [LCL.shift, List.map_cons] <;> grind only [ChangeSeq.valid_seq_cons,
          ChangeSeq.valid_seq_cons_elim]
      · apply ChangeSeq.valid_seq_append_elim
        · apply Swap.valid_arbitrary
          grind
        · obtain tail_ih₁ := tail_ih
            (x ⨁ (swap (head.shift dn) d).compressed)
            ((swap (head.shift dn) d).residue)
            (dn:=dn <++> (swap (head.shift dn) d).offset)
            h₅
            (ShiftInv.swap_offset _ _ _ _ h₁ h₂)
          have h₅ :  x ⨁ (swap (head.shift dn) d).compressed ⊢ LCL.shift tail (dn <++> (swap (head.shift dn) d).offset) := by sorry
          have h₆ : x ⨁ (swap (head.shift dn) d).compressed ⨁ LCL.shift tail (dn <++> (swap (head.shift dn) d).offset) ⊢ (swap (head.shift dn) d).residue := by sorry
          specialize (tail_ih₁ h₅ h₆)
          grind
    · rcases d with _ | ⟨d⟩ <;> simp only [add, List.map]
      · rw [patch_none]; unfold LCL.shift
        rw [List.map_cons]
      · rw [patch_some]; unfold LCL.shift
        rw [List.map_cons, ChangeSeq.patch_seq_cons, ←ChangeSeq.patch_seq_append]
        sorry



@[grind .] theorem swap_add_correct (x : List α) (lcl : List (ΔList α)) (d : ΔList α) :
  LCLInv lcl →
  x ⊢ lcl ++ [d] →
  x ⨁ lcl ++ [d] = x ⨁ add lcl (some d) (inc 0) := by
  sorry


@[grind .] theorem swap_add_valid (x : List α) (lcl : List (ΔList α)) (d : ΔList α) :
  LCLInv lcl →
  x ⊢ lcl ++ [d] →
  x ⊢ add lcl (some d) (inc 0):= by sorry

theorem compress_inv (lcl : List (ΔList α)) :
  LCLInv (compress lcl) := by
  revert lcl
  apply rev_ind
  · simp; grind
  · simp
    intro dx dxs h
    apply add_inv <;> grind




theorem compress_valid_correct (x : List α) (dxs : List (ΔList α)) :
  x ⊢ dxs →
  x ⨁ dxs = x ⨁ (compress dxs) ∧ x ⊢ compress dxs := by
  intro h
  revert dxs
  apply rev_ind
  · simp_all
  · intro l dl h₁ h₂
    have h₃ : x ⊢ dl := by grind
    obtain ⟨h₄, h₅⟩ := h₁ h₃
    clear h₁
    apply And.intro
    · rw [compress_append, ←swap_add_correct]
      conv => rhs; rw [←ChangeSeq.patch_seq_append]
      · rw [←h₄]
        grind;
      · apply compress_inv
      · apply ChangeSeq.valid_seq_append_elim
        grind
        grind
    · rw [compress_append]
      apply swap_add_valid
      apply compress_inv
      grind
