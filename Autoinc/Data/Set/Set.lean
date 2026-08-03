import Mathlib.Data.Set.Basic

@[simp] theorem Set.diff_cancel {b db : Set α} (h : b ∩ db = ∅) : b \ db = b := by
  ext x
  constructor
  · grind
  · intro hx
    have : x ∉ db := by
      intro hx_db
      have : x ∈ b ∩ db := ⟨hx, hx_db⟩
      grind
    grind

@[simp] theorem Set.inter_diff_cancel_left {a b da : Set α} (h : a ∩ da = ∅) : (a ∩ b) \ da = a ∩ b := by
  ext x
  constructor
  · grind
  · intro hx
    have : x ∉ da := by
      intro hx_da
      have : x ∈ (a ∩ b) ∩ da := ⟨hx, hx_da⟩
      rw [Set.inter_comm, ← Set.inter_assoc] at this
      grind
    grind

@[simp] theorem Set.inter_diff_cancel_right {a b db : Set α} (h : b ∩ db = ∅) : (a ∩ b) \ db = a ∩ b := by
  ext x
  constructor
  · grind
  · intro hx
    have : x ∉ db := by
      intro hx_db
      have : x ∈ (a ∩ b) ∩ db := ⟨hx, hx_db⟩
      rw [Set.inter_assoc] at this
      grind
    grind
