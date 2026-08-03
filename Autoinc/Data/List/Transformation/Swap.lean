import Autoinc.Data.List.Transformation.Change
import Autoinc.Data.List.Transformation.Tactic

open ΔList ΔNat

structure SwapRes α where
  compressed : List (ΔList α)
  residue : Option (ΔList α)
  offset : ΔNat


@[simp] def swap (d1 d2 : ΔList α) : SwapRes (α:=α) :=
  match d1, d2 with
  | ins i t1, ins j t2 =>
    if j == i + t1.length then
      match t1 with
      | [] =>  ⟨[], some (ins j t2), inc 0⟩
      | _ :: _ => ⟨[ins i (t1 ++ t2)], none, inc t2.length⟩ -- keep invariant
    else if j > i + t1.length then ⟨[ins i t1], some (ins j t2), inc 0⟩ -- keep invariant
    else if j == i then ⟨[ins i (t2 ++ t1)], none, inc t2.length⟩ -- keep invariant
    else if j < i then
      match t1 with
      | [] => ⟨[], some (ins j t2), inc 0⟩ -- keep invariant
      | _ :: _ => ⟨[ins j t2, ins (i + t2.length) t1], none, inc t2.length⟩ -- keep invariant
    else -- if j > i && j < i + t1.length then
      ⟨[ins i ((t1.take (j - i)) ++ t2 ++ (t1.drop (j - i)))], none, inc t2.length⟩ -- keep invariant
  | ins i t, del j n =>
    -- deletion happens after the inserted string
    if j >= i + t.length then ⟨[ins i t], some (del j n), inc 0⟩ -- keep invariant
    -- deletion happens before the inserted string
    else if j + n <= i then
      match t with
      | [] => ⟨[], some (del j n), inc 0⟩ -- keep invariant
      | _ :: _ => ⟨[del j n, ins (i - n) t], none, dec n⟩ -- keep invariant
    -- deletion happens at the same index of insertion
    else if j == i && j + n < i + t.length then
      ⟨[ins i (t.drop n)], none, dec n⟩ -- keep invariant
    else if j == i && n == t.length then
      ⟨[], none, dec n⟩ -- keep invariant
    else if j == i && n > t.length then
      -- ⟨[del i (n - t.length)], none, dec n)
      ⟨[], some (del j (n - t.length)), dec t.length⟩ -- keep invariant
    -- deletion happens before the insertion
    else if j < i && j + n < i + t.length then
      ⟨[del j (i - j), ins j (t.drop (j + n - i))], none, dec n⟩ -- keep invariant
    else if j < i && j + n == i + t.length then
      ⟨[del j (i - j)], none, dec n⟩ -- keep invariant
    else if j < i && j + n > i + t.length then
      -- dbg_trace "j < i && j + n > i + t.length"
      -- ⟨[del j k], none, dec k⟩ -- keep invariant
      ⟨[del j (i - j)], some (del j (n - (i + t.length - j))), dec t.length⟩ -- keep invariant
    -- deletion happens inside the inserted string
    else if j > i && j + n <= i + t.length then
      ⟨[ins i (t.take (j - i) ++ t.drop (j - i + n))], none, dec n⟩ -- keep invariant
    else -- if j > i && j + n > i + t.length then
      let k := t.length + i - j
      -- ⟨[ins i (t.take (j - i)), del j k], some (del j (n - k)), dec k⟩ -- keep invariant
      ⟨[ins i (t.take (j - i))], some (del j (n - (i + t.length - j))), dec k⟩ -- keep invariant
  | del i n, ins j t =>
    if j >= i then ⟨[del i n], some (ins j t), inc 0⟩ -- keep invariant
    else ⟨[ins j t, del (i + t.length) n], none, inc t.length⟩ -- keep invariant
  | del i n₁, del j n₂ =>
    if j >= i then
      ⟨[del i n₁], some (del j n₂), dec 0⟩ -- keep invariant
    else if j < i && j + n₂ >= i then
      ⟨[del j (n₁ + i - j)], some (del j (n₂ - (i - j))), dec (i - j)⟩ -- keep invariant
    else -- j < i && j + n₂ < i
      ⟨[del j n₂, del (i - n₂) n₁], none, dec n₂⟩ -- keep invariant


instance : Change (List α) (SwapRes (α := α)) where
  patch xs : SwapRes (α := α) → List α
    | ⟨c, r, _⟩ => xs ⨁ c ⨁ r
  valid xs : SwapRes (α := α) → Prop
    | ⟨c, none, _⟩ => xs ⊢ c
    | ⟨c, some d, _⟩ => xs ⊢ (c ++ [d])

attribute [simp] Change.valid Change.patch

theorem swap_valid_ins_ins₁ (x t1 t2 : List α) (i j : Nat) (heq : j = i + t1.length) :
  x ⊢ [ins i t1, ins j t2] →
  x ⊢ (swap (ins i t1) (ins j t2)) := by
  intro h
  simp_all; split_and_cases h <;> my_simp
  · by_cases h1 : i ≤ x.length <;> my_simp ; omega
  · rcases t1 with _ | ⟨hd, tl⟩ <;> simp_all
  · rcases t1 with _ | ⟨hd, tl⟩ <;> simp_all

theorem swap_valid_ins_ins₂ (x t1 t2 : List α) (i j : Nat) (heq : j < i) :
  x ⊢ [ins i t1, ins j t2] →
  x ⊢ (swap (ins i t1) (ins j t2)) := by
  intro h
  have h1 : (j == i + t1.length) = false := by grind
  have h3 : ((j == i) = true) = false := by grind
  have h2 : (j > i + t1.length) = false := by grind
  simp only [swap]
  simp_all only; simp
  rcases t1 with _ | ⟨hd, tl⟩ <;> simp_all
  grind


theorem swap_valid_ins_ins (x t1 t2 : List α) (i j : Nat) :
  x ⊢ [ins i t1, ins j t2] →
  x ⊢ (swap (ins i t1) (ins j t2)) := by
  intro h
  if j = i + t1.length then
    -- simp_all; split; split at *; grind; my_simp;
    grind only [swap_valid_ins_ins₁]
  else if j > i + t1.length then
    simp_all
  else if j = i then
    simp_all [-Change.valid]
    split <;> simp_all
  else if j < i then
    grind only [swap_valid_ins_ins₂]
  else -- if j > i && j < i + t1.length then
    simp_all [-Change.valid]
    split
    · simp_all
    · split; grind
      simp_all ; grind
set_option maxHeartbeats 1000000
theorem swap_valid_ins_del (x t : List α) (i j : Nat) (n : Nat) :
  x ⊢ [ins i t, del j n] →
  x ⊢ (swap (ins i t) (del j n)) := by
  intro h
  if j >= i + t.length then
    simp_all
  else if j + n <= i then
    simp_all [-Change.valid]
    split
    · simp_all
    · simp_all ; rcases t with _ | ⟨hd, tl⟩ <;> simp_all <;> grind only [= Nat.min_def]
  else if j = i && j + n < i + t.length then
    simp_all [-Change.valid]
    split
    · simp_all
    · split
      · simp_all; grind
      · split; simp_all; grind; split; grind; split; grind; simp_all
  else if j = i && n = t.length then
    simp_all [-Change.valid]
    split <;> simp_all
  else if j = i && n > t.length then
    simp_all [-Change.valid]
    split
    · simp_all
    · split; simp; grind; split; simp_all; grind; simp_all; grind
  else if j < i && j + n < i + t.length then
    simp_all [-Change.valid]
    split; grind;
    split; grind;
    split; grind
    apply And.intro
    · simp_all; grind
    · simp_all; grind
  else if j < i && j + n = i + t.length then
    simp_all [-Change.valid]
    split
    · simp_all
    · split; grind; split; grind; split; grind;
      simp_all
      rcases h with ⟨left, right⟩
      cases left <;> cases right <;> simp_all; grind
  else if j < i && j + n > i + t.length then
    simp_all [-Change.valid]
    split; grind; split; grind; split; grind;
    split; grind
    split; grind; split; grind;
    simp;
    by_cases h : j ≤ x.length <;> simp_all; grind; grind
  else
    simp_all [-Change.valid, -swap]
    simp only [swap]
    split; grind
    split; grind
    split; grind
    split; grind
    split; grind
    split; grind
    split; grind
    split; grind
    split
    · simp_all; grind
    · simp_all;
      rcases h with ⟨left, right⟩
      cases left <;> cases right
      · grind only [= List.length_nil]
        -- apply And.intro; grind; by_cases h : i ≤ x.length <;> simp_all only
      · grind only [NatChange.valid_dec_elim, = List.length_nil, NatChange.valid_dec]
      · grind only [NatChange.valid_dec_elim, NatChange.valid_dec]
      · apply And.intro; grind; grind


theorem swap_del_ins_valid (x t : List α) (i j n : Nat) :
  x ⊢ [del i n, ins j t] →
  x ⊢ (swap (del i n) (ins j t)) := by
  intro h
  if j >= i then
    simp_all
  else
    simp_all [-Change.valid]
    split; grind; simp_all; grind


theorem swap_valid_del_del (x : List α) (i j m n : Nat) :
  x ⊢ [del (α:=α) i n, del j m] →
  x ⊢ (swap (del (α:=α) i n) (del j m)) := by
  intro h
  if j >= i then
    simp_all
  else if j < i && j + n <= i then
    simp_all [-Change.valid]
    split; grind
    split; simp_all; grind
    simp_all; grind
  else
    simp_all [-Change.valid]
    split; grind
    split; simp_all; grind
    simp_all; grind




theorem swap_valid (d1 d2 : ΔList α) (x : List α) :
  x ⊢ [d1, d2] →
  x ⊢ swap d1 d2 := by
  match d1, d2 with
  | ins _ _, ins _ _ => apply swap_valid_ins_ins
  | ins _ _, del _ _ => apply swap_valid_ins_del
  | del _ _, ins _ _ => apply swap_del_ins_valid
  | del _ _, del _ _ => apply swap_valid_del_del



attribute [simp] List.take_take List.take_append List.drop_append List.drop_take List.take_append_drop Nat.min_comm

attribute [grind .] List.take_take List.take_append List.drop_append List.take_zero List.take_append_drop List.drop_of_length_le List.take_of_length_le


theorem swap_correct_ins_ins₁ (x t1 t2 : List α) (i j : Nat) (heq : j = i + t1.length) :
  x ⊢ [ins i t1, ins j t2] →
  x ⨁ [ins i t1, ins j t2] = x ⨁ (swap (ins i t1) (ins j t2)) := by
  intro h
  simp_all; split_and_cases h <;> my_simp <;> by_cases h1 : i ≤ x.length <;> my_simp <;> try omega
  · split; simp; grind
  · split <;> simp

@[grind .] theorem List.take_minus_append_drop (_ : j ≤ i) :
  List.take (i - j) (List.drop j x) ++ List.drop i x = List.drop j x := by
  have h1 : x.drop i = (x.drop j).drop (i - j) := by grind [List.drop_drop]
  rw [h1]; grind;


theorem swap_correct_ins_ins₂ (x t1 t2 : List α) (i j : Nat) (hcond : j < i) :
  x ⊢ [ins i t1, ins j t2] →
  x ⨁ [ins i t1, ins j t2] = x ⨁ (swap (ins i t1) (ins j t2)) := by
  intro h
  simp_all only [swap, Change.valid, ChangeSeq.go]
  have _ : (j == i + t1.length) = false := by grind
  have _ : (j > i + t1.length) = false := by grind
  have _ : (j == i) = false := by grind
  simp_all only; split; trivial
  split_and_cases h <;> my_simp <;> by_cases h1 : i ≤ x.length <;> my_simp <;> try omega
  rcases t1 with _ | ⟨hd, tl⟩ <;> simp_all;
  · grind
  · my_simp; congr 1; grind; grind


  -- · split; simp; grind
  -- · split <;> simp

theorem swap_correct_ins_ins (x t1 t2 : List α) (i j : Nat) :
  x ⊢ [ins i t1, ins j t2] →
  x ⨁ [ins i t1, ins j t2] = x ⨁ (swap (ins i t1) (ins j t2)) := by
  intro h
  if j = i + t1.length then
    grind only [swap_correct_ins_ins₁]
  else if j > i + t1.length then
    simp_all
  else if j = i then
    simp_all [-Change.valid]
    split <;> simp_all
  else if j < i then
    grind only [swap_correct_ins_ins₂]
  else
    simp_all; split <;> simp_all
    split_and_cases h <;> my_simp <;> grind only [usr List.append_assoc, = List.foldl_cons,
      = Option.elim_none, List.take_append_drop, = List.foldl_nil]


theorem swap_correct_del_ins (x t : List α) (i j n : Nat) :
  x ⊢ [del i n, ins j t] →
  x ⨁ [del i n, ins j t] = x ⨁ (swap (del i n) (ins j t)) := by
  intro h
  if j >= i then
    simp_all
  else
    simp_all [-Change.valid]
    split <;> simp_all
    split_and_cases h <;> my_simp <;> grind only [= Nat.min_def, NatChange.valid_dec_elim,
      NatChange.valid_dec]




@[grind =] theorem take_drop_sub (h : j ≤ i) : List.take j x ++ List.take (i - j) (List.drop j x) = List.take i x := by
  conv => rhs; arg 2; rw [←List.take_append_drop (i:=j) (l:=x)]
  rw [List.take_append]
  grind

theorem swap_correct_del_del₁ (x : List α) (i j m n : Nat) (h₁ : j ≥ i) :
  x ⊢ [del (α:=α) i n, del j m] →
  x ⨁ [del (α:=α) i n, del j m] = x ⨁ (swap (del (α:=α) i n) (del j m)) := by
  intro h
  simp_all
  have : List.take (i - (j + m)) (List.drop (j + m) x) = [] := by rw [Nat.sub_eq_zero_of_le] <;> grind
  rw [this]
  rcases h with ⟨left, right⟩ ; rcases left <;> rcases right <;> grind only [List.take_of_length_le,
    = Nat.min_def, NatChange.valid_dec_elim, = List.length_drop, NatChange.valid_dec]

set_option maxHeartbeats 10000000 in
theorem swap_correct_del_del₂ (x : List α) (i j m n : Nat) (h₁ : j < i && j + n <= i) :
  x ⊢ [del (α:=α) i n, del j m] →
  x ⨁ [del (α:=α) i n, del j m] = x ⨁ (swap (del (α:=α) i n) (del j m)) := by
  intro h
  simp_all
  have : x.take (min i j) = x.take j := by grind
  simp_all only
  split <;> try grind only
  split_and_cases h <;> split
  · my_simp; grind
  · my_simp; grind
  · my_simp; grind
  · my_simp;
  · my_simp; by_cases h : j ≤ x.length <;> my_simp ; grind only [= Nat.min_def]
  · my_simp; by_cases h : j ≤ x.length <;> my_simp ; grind only
  · my_simp; grind only [= Nat.min_def]
  · my_simp; by_cases h : j ≤ x.length <;> my_simp
  · my_simp; grind only
  · my_simp; grind only [usr List.append_assoc, = take_drop_sub]
  · my_simp; grind only
  · my_simp; grind only
  · my_simp; by_cases h : j ≤ x.length <;> my_simp ; grind only
  · simp; simp_min; simp_take_drop₁; congr 1
    simp; congr 1; grind; grind
  · simp; simp_min; congr 1; grind; grind
  · simp_min; simp only [Option.elim]; simp;
    by_cases h : j ≤ x.length
    grind; grind




theorem swap_correct_del_del₃ (x : List α) (i j m n : Nat) (h₁ : j < i) (h₂ : j + n > i) :
  x ⊢ [del (α:=α) i n, del j m] →
  x ⨁ [del (α:=α) i n, del j m] = x ⨁ (swap (del (α:=α) i n) (del j m)) := by
  intro h
  simp_all
  have : x.take (min i j) = x.take j := by grind
  simp_all only; clear this
  split <;> try grind only
  split <;> simp_all
  · congr 1 <;> grind
  · congr 1; grind
    split_and_cases h <;> my_simp <;> grind only [= Nat.min_def, NatChange.valid_dec_elim,
      NatChange.valid_dec]


theorem swap_correct_del_del (x : List α) (i j m n : Nat) :
  x ⊢ [del (α:=α) i n, del j m] →
  x ⨁ [del (α:=α) i n, del j m] = x ⨁ (swap (del (α:=α) i n) (del j m)) := by
  intro h
  if j >= i then
    grind only [swap_correct_del_del₁]
  else if j < i && j + n <= i then
    grind only [swap_correct_del_del₂]
  else
    grind only [swap_correct_del_del₃]

theorem swap_correct_ins_del₁ (x t : List α) (i j : Nat) (h₁ : j >= i + t.length) :
  x ⊢ [ins i t, del j n] →
  x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
  intro h
  simp_all
  split_and_cases h <;> my_simp <;> grind



theorem swap_correct_ins_del₂ (x t : List α) (i j : Nat) (h₁ : j + n <= i) :
  x ⊢ [ins i t, del j n] →
  x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
  intro h
  simp_all
  split_and_cases h
  · split <;> my_simp ; grind
  · split <;> my_simp
  · split <;> my_simp
    grind only [NatChange.valid_dec_elim, List.take_append_drop]
    by_cases h : j ≤ x.length
    · grind
    · grind
  · split <;> my_simp; grind
  · split <;> my_simp; grind
    grind [cases List]
  · grind
  · split <;> my_simp
    · my_simp; have : t.length = 0 := by grind
      simp_all
    · split <;> my_simp
      · grind
      · my_simp; congr 1; grind; grind
  · split <;> my_simp


theorem swap_correct_ins_del₃ (x t : List α) (i j : Nat) (h₁ : j = i && j + n < i + t.length) :
  x ⊢ [ins i t, del j n] →
  x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
  intro h
  simp_all
  split_and_cases h <;> simp_all <;> try split <;> my_simp <;> try grind
  · grind
  · grind
  · repeat' split <;> my_simp ; repeat split <;> my_simp <;> grind




theorem swap_correct_ins_del₄ (x t : List α) (i j n : Nat) (h : j = i && n = t.length) :
  x ⊢ [ins i t, del j n] →
  x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
  intro h
  simp_all
  split_and_cases h <;> simp_all <;> try split <;> my_simp <;> try grind
  · grind
  · grind
  · repeat' split
    have : t = [] := by cases t <;> grind
    grind


theorem swap_correct_ins_del₅ (x t : List α) (i j n : Nat) (h : j = i && n > t.length) :
  x ⊢ [ins i t, del j n] →
  x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
  intro h
  simp_all
  split_and_cases h <;> simp_all <;> try split <;> my_simp <;> try grind
  grind


theorem swap_correct_ins_del₆ (x t : List α) (i j n : Nat) (h : j < i && j + n < i + t.length) :
  x ⊢ [ins i t, del j n] →
  x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
  intro h
  simp_all
  split_and_cases h <;> simp_all <;> try split <;> my_simp <;> try grind
  · split <;> my_simp
    · by_cases h : j ≤ x.length <;> grind
    · split <;> by_cases h : j ≤ x.length <;> my_simp; grind; grind
  · split <;> my_simp
    · by_cases h : j ≤ x.length
      · rcases t with _ | ⟨hd, tl⟩
        · my_simp; grind
        · my_simp; congr 1; grind; congr 1; grind; congr 1;
          congr;
          have _ : j + n + (i - n - j) = i := by omega
          simp_all; grind
      · my_simp
        rcases t with _ | ⟨hd, tl⟩
        · my_simp; grind
        · my_simp; congr 1; grind;
    · split <;> by_cases h : j ≤ x.length <;> my_simp; grind; grind


theorem swap_correct_ins_del₇ (x t : List α) (i j n : Nat) (h : j < i && j + n = i + t.length) :
  x ⊢ [ins i t, del j n] →
  x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
  intro h
  simp_all
  split_and_cases h <;> simp_all <;> try split <;> my_simp <;> try grind
  · my_simp
  -- · split <;> my_simp
  --   · by_cases h : j ≤ x.length <;> my_simp
  --     · have : t = [] := by cases t <;> grind
  --       grind
  --     · grind
  --   · split <;> my_simp ; split <;> by_cases h : j ≤ x.length <;> my_simp; grind


@[grind .] theorem List.drop_take_sub (h : j ≤ i) : List.drop i x = List.drop (i - j) (x.drop j) := by simp only [List.drop_drop]; grind

set_option maxHeartbeats 1000000000 in
theorem swap_correct_ins_del₈ (x t : List α) (i j n : Nat) (h : j < i && j + n > i + t.length) :
  x ⊢ [ins i t, del j n] →
  x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
  intro h
  split_and_cases h <;> simp only [swap] <;> try split <;> my_simp <;> try grind
  repeat split
  · my_simp
  · repeat split <;> my_simp
    · grind
    · split <;> my_simp; by_cases h : j ≤ x.length
      · simp_min; my_simp; grind
      · simp_min; grind
  · repeat split <;> my_simp
    · grind
    · grind
    · split; my_simp; split; my_simp; split; my_simp; split; my_simp; grind;
      split; simp; grind; simp;
      by_cases h : j ≤ x.length
      · simp_min; my_simp; grind
      · simp_min; grind







set_option maxHeartbeats 1000000000 in
theorem swap_correct_ins_del₉ (x t : List α) (i j n : Nat) (h : j > i && j + n <= i + t.length) :
  x ⊢ [ins i t, del j n] →
  x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
  intro h
  split_and_cases h <;> simp only [swap] <;> repeat split <;> my_simp
  · grind
  · split
    · simp; my_simp; grind
    · split <;> my_simp
      · grind
      · my_simp
        split
        · my_simp
        · split;
          · my_simp
          · split; my_simp; split; my_simp; grind
            split; my_simp; grind; split; my_simp; grind
            my_simp;
            congr 1; grind; grind



set_option maxHeartbeats 1000000000 in
theorem swap_correct_ins_del₁₀ (x t : List α) (i j n : Nat) (h : j > i && j + n > i + t.length) :
  x ⊢ [ins i t, del j n] →
  x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
  intro h
  split_and_cases h <;> simp only [swap] <;> repeat split <;> my_simp
  · grind
  · split
    · simp; my_simp; grind
    · split
      · grind
      · split
        · my_simp
        · split;
          · my_simp
          · split; my_simp; split; my_simp; grind
            split; my_simp;
            split; my_simp; grind; split; my_simp; grind
            my_simp;
            congr 1; grind;
            congr 1; my_simp; grind



theorem swap_correct_ins_del (x t : List α) (i j n : Nat) :
  x ⊢ [ins i t, del j n] →
  x ⨁ [ins i t, del j n] = x ⨁ (swap (ins i t) (del j n)) := by
  if j >= i + t.length then
    grind only [swap_correct_ins_del₁]
  -- deletion happens before the inserted string
  else if j + n <= i then
    grind only [swap_correct_ins_del₂]
  -- deletion happens at the same index of insertion
  else if j = i && j + n < i + t.length then
    grind only [swap_correct_ins_del₃]
  else if j = i && n = t.length then
    grind only [swap_correct_ins_del₄]
  else if j = i && n > t.length then
    grind only [swap_correct_ins_del₅]
  -- deletion happens before the insertion
  else if j < i && j + n < i + t.length then
    grind only [swap_correct_ins_del₆]
  else if j < i && j + n = i + t.length then
    grind only [swap_correct_ins_del₇]
  else if j < i && j + n > i + t.length then
    grind only [swap_correct_ins_del₈]
  -- deletion happens inside the inserted string
  else if j > i && j + n <= i + t.length then
    grind only [swap_correct_ins_del₉]
  else -- if j > i && j + n > i + t.length then
    grind [swap_correct_ins_del₁₀]

theorem swap_correct (d1 d2 : ΔList α) (x : List α) :
  x ⊢ [d1, d2] →
  x ⨁ [d1, d2] = x ⨁ (swap d1 d2) := by
  match d1, d2 with
  | ins _ _, ins _ _ => apply swap_correct_ins_ins
  | ins _ _, del _ _ => apply swap_correct_ins_del
  | del _ _, ins _ _ => apply swap_correct_del_ins
  | del _ _, del _ _ => apply swap_correct_del_del

theorem Swap.valid_arb_ins_ins₁ (x t1 t2 : List α) (i j : Nat) (heq : j = i + t1.length) :
  x ⊢ ins i t1 →
  x ⊢ (swap (ins i t1) (ins j t2)).compressed := by
  intro h
  simp_all; rcases h with h | h
  · simp_all
  · rcases t1 <;> simp_all




theorem Swap.valid_arb_ins_ins (x t1 t2 : List α) (i j : Nat) :
  x ⊢ ins i t1 →
  x ⊢ (swap (ins i t1) (ins j t2)).compressed := by
  intro h
  if j = i + t1.length then
    grind only [Swap.valid_arb_ins_ins₁]
  else if j > i + t1.length then
    simp_all
  else if j = i then
    simp_all [-Change.valid]
    split <;> simp_all
  else if j < i then
    simp_all [-Change.valid]
    split <;> simp_all ; cases h
    · simp_all;
    · rcases t1 with _ | ⟨hd, tl⟩ <;> simp_all
      grind
  else -- if j > i && j < i + t1.length then
    simp_all [-Change.valid]
    split
    · simp_all
    · split; grind
      simp_all ; grind

theorem Swap.valid_arb_ins_del (x t : List α) (i j : Nat) (n : Nat) :
  x ⊢ ins i t →
  x ⊢ (swap (ins i t) (del j n)).compressed := by
  intro h
  if j >= i + t.length then
    simp_all
  else if j + n ≤ i then
    simp_all [-Change.valid]
    split; grind
    simp;
    by_cases h : j ≤ x.length <;> my_simp <;> cases t
    · grind;
    · my_simp; grind
    simp_all; grind
  else
    sorry





theorem Swap.valid_arb (dx dy : ΔList α) (x : List α) :
  x ⊢ dx →
  x ⊢ (swap dx dy).compressed := by sorry
