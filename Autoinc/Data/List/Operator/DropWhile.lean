module
public import Autoinc.Operator
public import Autoinc.Monad
public import Autoinc.Lazy
public import Autoinc.Data.List.Change
public import Autoinc.Data.List.Lemmas

namespace ΔList

namespace DropWhile
variable {α Δα : Type} [Change α Δα]
variable (f : α → Bool)

variable (m : Type → Type) [ChangeMonad m] [MonadStateOf Nat m] [LazyMonadStateOf (List α) m]

@[simp] public abbrev dropCount (xs : List α) : Nat :=
  (xs.takeWhile f).length

def replaceOutput (oldOut newOut : List α) : List (ΔList α Δα) :=
  [ΔList.del 0 oldOut.length, ΔList.ins 0 newOut]

public def op : Operator (List α) (List α) (ΔList α Δα) (List (ΔList α Δα)) m where
  f x := do
    let n := dropCount f x
    set n
    set x
    pure (x.drop n)

  Δf dx := do
    let n ← getThe Nat
    match dx with
    | ins i xs =>
      if i > n then
        lazyModify (fun x : List α => x ⨁ dx)
        pure [ΔList.ins (i - n) xs]
      else
        let dropped := dropCount f xs
        if dropped = xs.length then
          set (n + xs.length)
          lazyModify (fun x : List α => x ⨁ dx)
          pure []
        else
          let oldInput ← getThe (List α)
          let newInput := oldInput ⨁ dx
          let newN := i + dropped
          set newN
          set newInput
          let restored := (oldInput.drop i).take (n - i)
          pure [ΔList.ins 0 (xs.drop dropped ++ restored)]

    | del i k =>
      if i > n then
        lazyModify (fun x : List α => x ⨁ dx)
        pure [ΔList.del (i - n) k]
      else if i + k ≤ n then
        set (n - k)
        lazyModify (fun x : List α => x ⨁ dx)
        pure []
      else
        let oldInput ← getThe (List α)
        let newInput := oldInput ⨁ dx
        let skipped := dropCount f (oldInput.drop (i + k))
        let newN := i + skipped
        set newN
        set newInput
        pure [ΔList.del 0 (i + k - n + skipped)]

    | upd i ds =>
      if i > n then
        lazyModify (fun x : List α => x ⨁ dx)
        pure [ΔList.upd (i - n) ds]
      else
        let oldInput ← getThe (List α)
        let oldOut := oldInput.drop n
        let newInput := oldInput ⨁ dx
        let newN := dropCount f newInput
        let newOut := newInput.drop newN
        set newN
        set newInput
        if newN = n then
          pure [ΔList.upd 0 (ds.drop (n - i))]
        else
          pure (replaceOutput oldOut newOut)

theorem replaceOutput_valid (oldOut newOut : List α) :
    oldOut ⊢ replaceOutput (α:=α) (Δα:=Δα) oldOut newOut := by
  simp [replaceOutput, Change.valid, Change.patch]

theorem replaceOutput_correct (oldOut newOut : List α) :
    oldOut ⨁ replaceOutput (α:=α) (Δα:=Δα) oldOut newOut = newOut := by
  simp [replaceOutput, Change.patch]

theorem takeWhile_length_le (x : List α) :
    (List.takeWhile f x).length ≤ x.length := by
  induction x with
  | nil => simp
  | cons a as ih =>
      by_cases ha : f a
      · simpa [List.takeWhile, ha] using ih
      · simp [List.takeWhile, ha]

theorem valid_ins_after_arith (x xs : List α) (i : Nat)
    (hi : i ≤ x.length)
    (_hn : (List.takeWhile f x).length < i) :
    xs = [] ∨
      i ≤ x.length - (List.takeWhile f x).length +
        (List.takeWhile f x).length := by
  right
  have hle := takeWhile_length_le (f:=f) x
  omega

theorem valid_del_after_arith (x : List α) (i k : Nat)
    (hv : k = 0 ∨ i + k ≤ x.length)
    (hn : (List.takeWhile f x).length < i) :
    k = 0 ∨
      i - (List.takeWhile f x).length + k ≤
        x.length - (List.takeWhile f x).length := by
  rcases hv with hzero | hlen
  · left
    exact hzero
  · right
    have hle := takeWhile_length_le (f:=f) x
    omega

theorem valid_upd_after (x : List α) (i : Nat) (ds : List Δα)
    (hv : x ⊢ (ΔList.upd i ds : ΔList α Δα))
    (hn : (List.takeWhile f x).length < i) :
    List.drop (List.takeWhile f x).length x ⊢
      (ΔList.upd (i - (List.takeWhile f x).length) ds :
        ΔList α Δα) := by
  rcases hv with hds | hv
  · left
    exact hds
  · right
    rcases hv with ⟨hlen, hforall⟩
    constructor
    · have hle := takeWhile_length_le (f:=f) x
      simp [List.length_drop]
      omega
    · have hidx :
        (List.takeWhile f x).length +
            (i - (List.takeWhile f x).length) = i := by
        omega
      simpa [Change.valid, List.drop_drop, hidx] using hforall


variable [LawfulChangeMonad m] [LawfulLazyMonadStateOf (List α) m]  [LawfulMonadStateOf Nat m] [IndependentStates Nat (List α) m]

open LawfulChangeMonad LawfulMonadStateOf LawfulLazyMonadStateOf

syntax "dropwhile_valid_start" : tactic
macro_rules
| `(tactic| dropwhile_valid_start) =>
  `(tactic|
    (intro hv;
     monad_simp;
     simp only [op, Change.valid];
     rcases hv <;> cmsimp <;> repeat' split))

syntax "valid_seq_nil" : tactic
macro_rules
| `(tactic| valid_seq_nil) =>
  `(tactic|
    (simp only [bind_pure_comp, Functor.map_map, ChangeSeq.valid_seq_nil, set_bind_map_set];
     cmsimp;
     done))

syntax "valid_pure_list_change" : tactic
macro_rules
| `(tactic| valid_pure_list_change) =>
  `(tactic|
    (try simp only [bind_assoc, set_set_get₁, set_set_get₂, set_getThe];
     try cmsimp;
     try simp only [← bind_assoc];
     first
     | apply LawfulChangeMonad.mprop_pure
     | apply LawfulChangeMonad.mprop_bind_const_pure;
     simp [Change.valid];
     try unhygienic have h_dropCount_le_length_auto := dropCount_le_length (f:=f) x;
     try unhygienic have h_takeWhile_length_le_auto := takeWhile_length_le (f:=f) x;
     try simp [dropCount] at h_dropCount_le_length_auto;
     first
     | unhygienic exact valid_ins_after_arith (f:=f) x xs i (by assumption) (by assumption)
     | omega
     | grind [takeWhile_length_le]
     | grind;
     done))

syntax "valid_replace_output" : tactic
macro_rules
| `(tactic| valid_replace_output) =>
  `(tactic|
    (try simp only [bind_assoc, set_set_get₁, set_set_get₂, set_getThe];
     try cmsimp;
     try simp only [← bind_assoc];
     first
     | apply LawfulChangeMonad.mprop_pure
     | apply LawfulChangeMonad.mprop_bind_const_pure;
     apply replaceOutput_valid;
     done))

syntax "valid_shifted_list_change" : tactic
macro_rules
| `(tactic| valid_shifted_list_change) =>
  `(tactic|
    (try simp only [bind_assoc, set_set_get₁, set_set_get₂, set_getThe];
     try cmsimp;
     try simp only [← bind_assoc];
     first
     | apply LawfulChangeMonad.mprop_pure
     | apply LawfulChangeMonad.mprop_bind_const_pure;
     simp [Change.valid];
     unhygienic exact valid_ins_after_arith (f:=f) x xs i (by assumption) (by assumption);
     done))

syntax "valid_shifted_ins_arith" : tactic
macro_rules
| `(tactic| valid_shifted_ins_arith) =>
  `(tactic|
    (unhygienic exact valid_ins_after_arith (f:=f) x xs i (by assumption) (by assumption);
     done))

syntax "dropwhile_valid_close" : tactic
macro_rules
| `(tactic| dropwhile_valid_close) =>
  `(tactic|
    first
    | valid_seq_nil
    | valid_shifted_list_change
    | valid_pure_list_change
    | valid_shifted_ins_arith
    | valid_replace_output)

syntax "swap_sets_clean" : tactic
macro_rules
| `(tactic| swap_sets_clean) =>
  `(tactic|
    (swap_sets;
     cmsimp))

syntax "cmsimp_swap_sets" : tactic
macro_rules
| `(tactic| cmsimp_swap_sets) =>
  `(tactic|
    (cmsimp;
     swap_sets;
     cmsimp))

syntax "dropwhile_valid_cleanup" : tactic
macro_rules
| `(tactic| dropwhile_valid_cleanup) =>
  `(tactic|
    (try simp only [bind_assoc, set_set_get₁, set_set_get₂, set_getThe];
     try rw [set_set_get₁];
     try rw [set_set_get₂];
     try cmsimp;
     try swap_sets;
     try simp only [bind_assoc, set_set_get₁, set_set_get₂, set_getThe];
     try rw [set_set_get₁];
     try rw [set_set_get₂];
     try cmsimp;
     try swap_sets;
     try cmsimp))

syntax "dropwhile_valid_branch" : tactic
macro_rules
| `(tactic| dropwhile_valid_branch) =>
  `(tactic|
    first
    | (dropwhile_valid_cleanup; dropwhile_valid_close)
    | dropwhile_valid_close
    | (dropwhile_valid_cleanup; done)
    | (dropwhile_valid_cleanup; split <;>
        first
        | (dropwhile_valid_cleanup; dropwhile_valid_close)
        | (dropwhile_valid_cleanup; done)
        | dropwhile_valid_close))

syntax "dropwhile_valid_prepare_branch" : tactic
macro_rules
| `(tactic| dropwhile_valid_prepare_branch) =>
  `(tactic|
    (dropwhile_valid_cleanup;
     try (split <;> dropwhile_valid_cleanup)))

omit [LawfulLazyMonadStateOf (List α) m] in
theorem setNat_setList_getNat {β} (n : Nat) (xs : List α) (k : Nat → m β) :
    (do
      set n
      set xs
      let n' ← (get : m Nat)
      k n') =
    (do
      set n
      set xs
      k n) := by
  change
    (do
      set n
      set xs
      let n' ← getThe Nat
      k n') =
    (do
      set n
      set xs
      k n)
  rw [set_set_get₁]

omit [LawfulMonadStateOf Nat m] in
theorem setList_setNat_getList {β} (xs : List α) (n : Nat) (k : List α → m β) :
    (do
      set xs
      set n
      let xs' ← (MonadStateOf.get : m (List α))
      k xs') =
    (do
      set xs
      set n
      k xs) := by
  change
    (do
      set xs
      set n
      let xs' ← getThe (List α)
      k xs') =
    (do
      set xs
      set n
      k xs)
  rw [set_set_get₁]

@[grind .] theorem dropCount_le_length (x : List α) :
    dropCount f x ≤ x.length := by
  induction x with
  | nil => simp [dropCount]
  | cons a as ih =>
      by_cases ha : f a
      · simpa [dropCount, List.takeWhile, ha] using ih
      · simp [dropCount, List.takeWhile, ha]

@[grind .] theorem dropCount_lt_length_of_ne {x : List α}
    (h : dropCount f x ≠ x.length) :
    dropCount f x < x.length := by
  have hle := dropCount_le_length (f:=f) x
  omega

@[simp] theorem dropCount_append_all (xs ys : List α)
    (hall : dropCount f xs = xs.length) :
    dropCount f (xs ++ ys) = xs.length + dropCount f ys := by
  induction xs with
  | nil =>
      simp [dropCount]
  | cons a as ih =>
      by_cases ha : f a
      · simp [dropCount, List.takeWhile, ha] at hall ⊢
        have hih := ih hall
        simp [dropCount] at hih
        omega
      · simp [dropCount, List.takeWhile, ha] at hall

theorem dropCount_append_not_all (xs ys : List α)
    (hnot : dropCount f xs ≠ xs.length) :
    dropCount f (xs ++ ys) = dropCount f xs := by
  induction xs with
  | nil =>
      simp [dropCount] at hnot
  | cons a as ih =>
      by_cases ha : f a
      · simp [dropCount, List.takeWhile, ha] at hnot ⊢
        have hih := ih hnot
        simp [dropCount] at hih
        omega
      · simp [dropCount, List.takeWhile, ha]

public theorem dropCount_ins_after (x xs : List α) (i : Nat)
    (hv : xs = [] ∨ i ≤ x.length)
    (h : dropCount f x < i) :
    dropCount f (List.take i x ++ (xs ++ List.drop i x)) =
      dropCount f x := by
  induction x generalizing i with
  | nil =>
      rcases hv with rfl | hi
      · simp [dropCount]
      · simp at hi
        omega
  | cons a as ih =>
      cases i with
      | zero =>
          simp at h
      | succ i =>
          by_cases ha : f a
          · have hv' : xs = [] ∨ i ≤ as.length := by
              rcases hv with rfl | hi
              · left; rfl
              · right
                exact Nat.le_of_succ_le_succ hi
            simp [dropCount, List.takeWhile, ha] at h ⊢
            have h' : dropCount f as < i := by
              simpa [dropCount] using h
            exact ih i hv' h'
          · simp [dropCount, List.takeWhile, ha]

public theorem drop_ins_after (x xs : List α) (i n : Nat)
    (hv : xs = [] ∨ i ≤ x.length)
    (h : n < i) :
    List.drop n (List.take i x ++ (xs ++ List.drop i x)) =
      List.take (i - n) (List.drop n x) ++
        (xs ++ List.drop (n + (i - n)) x) := by
  induction x generalizing i n with
  | nil =>
      rcases hv with rfl | hi
      · simp
      · simp at hi
        omega
  | cons a as ih =>
      cases n with
      | zero =>
          simp
      | succ n =>
          cases i with
          | zero =>
              omega
          | succ i =>
              have hv' : xs = [] ∨ i ≤ as.length := by
                rcases hv with rfl | hi
                · left; rfl
                · right
                  exact Nat.le_of_succ_le_succ hi
              have h' : n < i := by omega
              simpa [Nat.succ_sub_succ_eq_sub, List.drop_drop, Nat.succ_add]
                using ih i n hv' h'

theorem dropCount_ins_inside_all (x xs : List α) (i : Nat)
    (hi : i ≤ dropCount f x)
    (hall : dropCount f xs = xs.length) :
    dropCount f (List.take i x ++ (xs ++ List.drop i x)) =
      dropCount f x + xs.length := by
  induction x generalizing i with
  | nil =>
      have hi0 : i = 0 := by
        simp [dropCount] at hi
        omega
      subst hi0
      simpa using dropCount_append_all (f:=f) xs ([] : List α) hall
  | cons a as ih =>
      cases i with
      | zero =>
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
            using dropCount_append_all (f:=f) xs (a :: as) hall
      | succ i =>
          by_cases ha : f a
          · simp [dropCount, List.takeWhile, ha] at hi ⊢
            have hih := ih i hi
            simp [dropCount] at hih
            omega
          · simp [dropCount, List.takeWhile, ha] at hi

theorem drop_ins_inside_all (x xs : List α) (i : Nat)
    (hi : i ≤ dropCount f x) :
    List.drop (dropCount f x + xs.length)
      (List.take i x ++ (xs ++ List.drop i x)) =
    List.drop (dropCount f x) x := by
  induction x generalizing i with
  | nil =>
      have hi0 : i = 0 := by
        simp [dropCount] at hi
        omega
      subst hi0
      simp [dropCount]
  | cons a as ih =>
      cases i with
      | zero =>
          simp [List.drop_append]
      | succ i =>
          by_cases ha : f a
          · simp [dropCount, List.takeWhile, ha] at hi ⊢
            grind [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
          · simp [dropCount, List.takeWhile, ha] at hi

theorem dropCount_ins_inside_boundary (x xs : List α) (i : Nat)
    (hi : i ≤ dropCount f x)
    (hnot : dropCount f xs ≠ xs.length) :
    dropCount f (List.take i x ++ (xs ++ List.drop i x)) =
      i + dropCount f xs := by
  induction x generalizing i with
  | nil =>
      have hi0 : i = 0 := by
        simp [dropCount] at hi
        omega
      subst hi0
      simp
  | cons a as ih =>
      cases i with
      | zero =>
          simpa using dropCount_append_not_all (f:=f) xs (a :: as) hnot
      | succ i =>
          by_cases ha : f a
          · simp [dropCount, List.takeWhile, ha] at hi ⊢
            have hih := ih i hi
            simp [dropCount] at hih
            omega
          · simp [dropCount, List.takeWhile, ha] at hi

theorem drop_ins_inside_boundary (x xs : List α) (i : Nat)
    (hi : i ≤ dropCount f x)
    (hnot : dropCount f xs ≠ xs.length) :
    List.drop (i + dropCount f xs)
      (List.take i x ++ (xs ++ List.drop i x)) =
    List.drop (dropCount f xs) xs ++
      (List.take (dropCount f x - i) (List.drop i x) ++
        List.drop (dropCount f x) x) := by
  induction x generalizing i with
  | nil =>
      have hi0 : i = 0 := by
        simp [dropCount] at hi
        omega
      subst hi0
      simp
  | cons a as ih =>
      cases i with
      | zero =>
          have hlt := dropCount_lt_length_of_ne (f:=f) hnot
          simp only [Nat.zero_add, List.take_zero, List.drop_zero, List.nil_append, Nat.sub_zero]
          rw [List.drop_append_of_le_length (Nat.le_of_lt hlt)]
          simp [List.take_append_drop]
      | succ i =>
          by_cases ha : f a
          · simp [dropCount, List.takeWhile, ha] at hi ⊢
            grind [Nat.succ_add, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
          · simp [dropCount, List.takeWhile, ha] at hi

theorem dropCount_take_of_lt (x : List α) (i : Nat)
    (h : dropCount f x < i) :
    dropCount f (List.take i x) = dropCount f x := by
  induction x generalizing i with
  | nil =>
      simp [dropCount]
  | cons a as ih =>
      cases i with
      | zero =>
          simp at h
      | succ i =>
          by_cases ha : f a
          · simp [dropCount, List.takeWhile, ha] at h ⊢
            have h' : dropCount f as < i := by
              simpa [dropCount] using h
            exact ih i h'
          · simp [dropCount, List.takeWhile, ha]

public theorem dropCount_take_of_le (x : List α) (i : Nat)
    (h : i ≤ dropCount f x) :
    dropCount f (List.take i x) = i := by
  induction x generalizing i with
  | nil =>
      simp [dropCount] at h ⊢
      omega
  | cons a as ih =>
      cases i with
      | zero =>
          simp [dropCount]
      | succ i =>
          by_cases ha : f a
          · simp [dropCount, List.takeWhile, ha] at h ⊢
            exact ih i h
          · simp [dropCount, List.takeWhile, ha] at h

theorem dropCount_drop_of_le (x : List α) (i : Nat)
    (h : i ≤ dropCount f x) :
    dropCount f (List.drop i x) = dropCount f x - i := by
  induction x generalizing i with
  | nil =>
      simp [dropCount] at h ⊢
  | cons a as ih =>
      cases i with
      | zero =>
          simp [dropCount]
      | succ i =>
          by_cases ha : f a
          · simp [dropCount, List.takeWhile, ha] at h ⊢
            exact ih i h
          · simp [dropCount, List.takeWhile, ha] at h

public theorem dropCount_del_after (x : List α) (i k : Nat)
    (hv : k = 0 ∨ i + k ≤ x.length)
    (h : dropCount f x < i) :
    dropCount f (List.take i x ++ List.drop (i + k) x) =
      dropCount f x := by
  rcases hv with rfl | hlen
  · simp [List.take_append_drop]
  · have htake := dropCount_take_of_lt (f:=f) x i h
    have hlen_take : (List.take i x).length = i := by
      simp [List.length_take]
      omega
    have hnot : dropCount f (List.take i x) ≠ (List.take i x).length := by
      omega
    have happ := dropCount_append_not_all (f:=f)
      (List.take i x) (List.drop (i + k) x) hnot
    simpa [htake] using happ

theorem drop_del_after (x : List α) (i k n : Nat)
    (h : n < i) :
    List.drop n (List.take i x ++ List.drop (i + k) x) =
      List.take (i - n) (List.drop n x) ++
        List.drop (n + (i - n) + k) x := by
  induction x generalizing i n with
  | nil =>
      simp
  | cons a as ih =>
      cases n with
      | zero =>
          simp
      | succ n =>
          cases i with
          | zero =>
              omega
          | succ i =>
              have h' : n < i := by omega
              grind [Nat.succ_sub_succ_eq_sub, Nat.succ_add, List.drop_drop,
                Nat.add_assoc]

theorem dropCount_del_inside_all (x : List α) (i k : Nat)
    (h : i + k ≤ dropCount f x) :
    dropCount f (List.take i x ++ List.drop (i + k) x) =
      dropCount f x - k := by
  have hi : i ≤ dropCount f x := by omega
  have htake := dropCount_take_of_le (f:=f) x i hi
  have hilen : i ≤ x.length := by
    exact Nat.le_trans hi (dropCount_le_length (f:=f) x)
  have hlen_take : (List.take i x).length = i := by
    simp [List.length_take, hilen]
  have hall : dropCount f (List.take i x) = (List.take i x).length := by
    omega
  have happ := dropCount_append_all (f:=f)
    (List.take i x) (List.drop (i + k) x) hall
  have hdrop := dropCount_drop_of_le (f:=f) x (i + k) h
  calc
    dropCount f (List.take i x ++ List.drop (i + k) x)
        = (List.take i x).length + dropCount f (List.drop (i + k) x) := happ
    _ = i + (dropCount f x - (i + k)) := by rw [hlen_take, hdrop]
    _ = dropCount f x - k := by omega

theorem drop_del_inside_all (x : List α) (i k : Nat)
    (h : i + k ≤ dropCount f x) :
    List.drop (dropCount f x - k)
      (List.take i x ++ List.drop (i + k) x) =
    List.drop (dropCount f x) x := by
  have hi : i ≤ dropCount f x := by omega
  have hilen : i ≤ x.length := by
    exact Nat.le_trans hi (dropCount_le_length (f:=f) x)
  have hlen_take : (List.take i x).length = i := by
    simp [List.length_take, hilen]
  calc
    List.drop (dropCount f x - k)
        (List.take i x ++ List.drop (i + k) x)
        = List.drop (dropCount f x - k - i)
            (List.drop (i + k) x) := by
          have hidx :
              dropCount f x - k =
                (List.take i x).length + (dropCount f x - k - i) := by
            rw [hlen_take]
            omega
          have hsub :
              (List.take i x).length + (dropCount f x - k - i) - i =
                dropCount f x - k - i := by
            rw [hlen_take]
            omega
          rw [hidx]
          rw [hsub]
          exact List.drop_length_add_append
            (l₁ := List.take i x)
            (l₂ := List.drop (i + k) x)
            (i := dropCount f x - k - i)
    _ = List.drop (i + k + (dropCount f x - k - i)) x := by
          rw [List.drop_drop]
    _ = List.drop (dropCount f x) x := by
          congr 1
          omega

theorem dropCount_del_boundary (x : List α) (i k : Nat)
    (hi : i ≤ dropCount f x) :
    dropCount f (List.take i x ++ List.drop (i + k) x) =
      i + dropCount f (List.drop (i + k) x) := by
  have htake := dropCount_take_of_le (f:=f) x i hi
  have hilen : i ≤ x.length := by
    exact Nat.le_trans hi (dropCount_le_length (f:=f) x)
  have hlen_take : (List.take i x).length = i := by
    simp [List.length_take, hilen]
  have hall : dropCount f (List.take i x) = (List.take i x).length := by
    omega
  have happ := dropCount_append_all (f:=f)
    (List.take i x) (List.drop (i + k) x) hall
  simpa [hlen_take] using happ

public theorem drop_del_boundary (x : List α) (i k : Nat)
    (hi : i ≤ dropCount f x)
    (hcross : dropCount f x < i + k) :
    List.drop (i + dropCount f (List.drop (i + k) x))
      (List.take i x ++ List.drop (i + k) x) =
    List.drop
      (dropCount f x + (i + k - dropCount f x +
        dropCount f (List.drop (i + k) x))) x := by
  have hilen : i ≤ x.length := by
    exact Nat.le_trans hi (dropCount_le_length (f:=f) x)
  have hlen : (List.take i x).length = i := by
    simp [List.length_take, hilen]
  calc
    List.drop (i + dropCount f (List.drop (i + k) x))
        (List.take i x ++ List.drop (i + k) x)
        = List.drop (dropCount f (List.drop (i + k) x))
            (List.drop (i + k) x) := by
          have hidx :
              i + dropCount f (List.drop (i + k) x) =
                (List.take i x).length + dropCount f (List.drop (i + k) x) := by
            rw [hlen]
          rw [hidx, List.drop_length_add_append]
    _ = List.drop (i + k + dropCount f (List.drop (i + k) x)) x := by
          rw [List.drop_drop]
    _ = List.drop
          (dropCount f x + (i + k - dropCount f x +
            dropCount f (List.drop (i + k) x))) x := by
          congr 1
          omega

public theorem dropCount_upd_after (x : List α) (i : Nat) (ds : List Δα)
    (hv : x ⊢ (ΔList.upd i ds : ΔList α Δα))
    (h : dropCount f x < i) :
    dropCount f (x ⨁ (ΔList.upd i ds : ΔList α Δα)) =
      dropCount f x := by
  rcases hv with hds | hv
  · rw [List.isEmpty_iff] at hds
    subst ds
    simp [Change.patch, List.take_append_drop]
  · obtain ⟨hlen, _⟩ := hv
    have htake := dropCount_take_of_lt (f:=f) x i h
    have hlen_take : (List.take i x).length = i := by
      simp [List.length_take]
      omega
    have hnot : dropCount f (List.take i x) ≠ (List.take i x).length := by
      omega
    have happ := dropCount_append_not_all (f:=f)
      (List.take i x)
      (List.zipWith Change.patch (List.take ds.length (List.drop i x)) ds ++
        List.drop (i + ds.length) x)
      hnot
    simpa [Change.patch, htake] using happ

theorem drop_upd_after (x : List α) (i n : Nat) (ds : List Δα)
    (hv : x ⊢ (ΔList.upd i ds : ΔList α Δα))
    (h : n < i) :
    List.drop n (x ⨁ (ΔList.upd i ds : ΔList α Δα)) =
      List.drop n x ⨁ (ΔList.upd (i - n) ds : ΔList α Δα) := by
  symm
  simp_all [Change.patch]
  cases hv with
  | inl hv =>
      simp_all
      have : List.drop (n + (i - n)) x =
          List.drop (i - n) (List.drop n x) := by simp_all
      rw [this, List.take_append_drop]
  | inr hv =>
      obtain ⟨h₁, h₂⟩ := hv
      simp only [List.drop_append, List.length_take, List.drop_take]
      congr 1
      have : min i x.length = i := by omega
      have hnsub : n - i = 0 := by omega
      simp_all
      congr 1
      · congr 3
        omega
      · congr 1
        omega

theorem drop_upd_inside (x : List α) (i n : Nat) (ds : List Δα)
    (hv : x ⊢ (ΔList.upd i ds : ΔList α Δα))
    (h : i ≤ n) :
    List.drop n (x ⨁ (ΔList.upd i ds : ΔList α Δα)) =
      List.drop n x ⨁ (ΔList.upd 0 (ds.drop (n - i)) : ΔList α Δα) := by
  symm
  simp_all [Change.patch]
  cases hv with
  | inl hv =>
      simp_all
  | inr hv =>
      obtain ⟨h₁, h₂⟩ := hv
      simp only [List.drop_append, List.length_take, List.drop_take]
      have : min i x.length = i := by omega
      simp_all
      congr 1
      · simp only [List.drop_zipWith, List.drop_take, List.drop_drop]
        congr 3
        omega
      · congr 1
        omega

theorem valid_upd_inside_same_count (x : List α) (i : Nat) (ds : List Δα)
    (hvalid :
      i + ds.length ≤ x.length ∧
        List.Forall₂ Change.valid (List.take ds.length (List.drop i x)) ds)
    (hi : i ≤ dropCount f x) :
    List.drop (dropCount f x) x ⊢
      (ΔList.upd 0 (ds.drop (dropCount f x - i)) : ΔList α Δα) := by
  rcases hvalid with ⟨hlen, hforall⟩
  simp only [Change.valid]
  by_cases hds : ds.length ≤ dropCount f x - i
  · left
    rw [List.isEmpty_iff]
    exact List.drop_eq_nil_of_le hds
  · right
    constructor
    · simp [List.length_drop]
      have hcount := dropCount_le_length (f:=f) x
      omega
    · obtain hdrop := List.forall₂_drop (dropCount f x - i) hforall
      have htake :
          List.drop (dropCount f x - i) (List.take ds.length (List.drop i x)) =
            List.take (List.drop (dropCount f x - i) ds).length
              (List.drop (dropCount f x) x) := by
        have hidx : i + (dropCount f x - i) = dropCount f x := by
          omega
        rw [List.drop_take, List.drop_drop, hidx]
        simp only [List.length_drop]
      simpa only [htake, List.drop_zero] using hdrop

theorem valid_ins (x : List α) (i : Nat) (xs : List α) :
    x ⊢ (ΔList.ins i xs : ΔList α Δα) →
      (op (α:=α) (Δα:=Δα) f m).f x ⊢
        (op (α:=α) (Δα:=Δα) f m).Δf (ΔList.ins i xs) := by
  dropwhile_valid_start <;> try dropwhile_valid_prepare_branch
  all_goals
    first
    | valid_seq_nil
    | valid_pure_list_change
    | (simp only [← bind_assoc];
       apply LawfulChangeMonad.mprop_bind_const_pure;
       exact valid_ins_after_arith (f:=f) x xs i (by assumption) (by assumption))



theorem valid_del (x : List α) (i k : Nat) :
    x ⊢ (ΔList.del i k : ΔList α Δα) →
      (op (α:=α) (Δα:=Δα) f m).f x ⊢
        (op (α:=α) (Δα:=Δα) f m).Δf (ΔList.del i k) := by
  dropwhile_valid_start <;> try dropwhile_valid_prepare_branch
  · first
    | valid_pure_list_change
    | (simp only [← bind_assoc];
       apply LawfulChangeMonad.mprop_bind_const_pure;
       exact valid_del_after_arith (f:=f) x i k
        (by first | left; assumption | right; assumption)
        (by assumption))
  · dropwhile_valid_prepare_branch
    apply pure_2;
    try simp [Change.valid]
    right
    have htail :
        dropCount f (x.drop (i + k)) ≤ (x.drop (i + k)).length := by
      induction (x.drop (i + k)) with
      | nil => simp [dropCount]
      | cons a as ih =>
          simp [dropCount, List.takeWhile]
          split <;> simp_all

    simp [List.length_drop] at htail
    omega


theorem valid_upd (x : List α) (i : Nat) (ds : List Δα) :
    x ⊢ (ΔList.upd i ds : ΔList α Δα) →
      (op (α:=α) (Δα:=Δα) f m).f x ⊢
        (op (α:=α) (Δα:=Δα) f m).Δf (ΔList.upd i ds) := by
  dropwhile_valid_start <;> try dropwhile_valid_prepare_branch
  · first
    | valid_pure_list_change
    | (have hv' : x ⊢ (ΔList.upd i ds : ΔList α Δα) := by
        simp [Change.valid]
        first | left; assumption | right; assumption
       simp only [← bind_assoc]
       apply LawfulChangeMonad.mprop_bind_const_pure
       simpa [Change.valid, dropCount] using
        valid_upd_after (f:=f) x i ds hv' (by assumption))
  · dropwhile_valid_prepare_branch
    · apply pure_2
      try simp only [Change.valid, ChangeSeq.go]
      rename_i hvalid hi hnew
      simpa [Change.valid, dropCount] using
        valid_upd_inside_same_count (f:=f) x i ds hvalid (by simpa [dropCount] using hi)
    · dropwhile_valid_cleanup
      valid_replace_output



theorem correct_ins (x : List α) (i : Nat) (xs : List α) :
    x ⊢ (ΔList.ins i xs : ΔList α Δα) →
      (op (α:=α) (Δα:=Δα) f m).f
          (x ⨁ (ΔList.ins i xs : ΔList α Δα)) =
          (op (α:=α) (Δα:=Δα) f m).f x ⨁
          (op (α:=α) (Δα:=Δα) f m).Δf (ΔList.ins i xs) := by
  intro hv
  conv => rhs; unfold Change.patch
  simp only [ChangeMonad.ChangeMonad.Change]
  monad_simp
  simp only [op]
  cmsimp
  conv =>
    rhs
    rw [setNat_setList_getNat]
  try cmsimp
  repeat' split <;> try cmsimp
  · have hcount := dropCount_ins_after (f:=f) x xs i hv (by simpa [dropCount])
    have hdrop := drop_ins_after x xs i (dropCount f x) hv (by simpa [dropCount])
    simp [dropCount] at hcount hdrop
    rw [hcount, hdrop]
  · conv =>
      rhs
      rw [set_set_swap]
    cmsimp
    have hcount := dropCount_ins_inside_all (f:=f) x xs i (by simpa [dropCount]) (by simpa [dropCount])
    have hdrop := drop_ins_inside_all (f:=f) x xs i (by assumption)
    simp [dropCount] at hcount hdrop
    rw [hcount, hdrop]
  · have hcount := dropCount_ins_inside_boundary (f:=f) x xs i (by simpa [dropCount]) (by simpa [dropCount])
    have hdrop := drop_ins_inside_boundary (f:=f) x xs i (by simpa [dropCount]) (by simpa [dropCount])
    simp [dropCount] at hcount hdrop
    rw [hcount, hdrop]

theorem correct_del (x : List α) (i k : Nat) :
    x ⊢ (ΔList.del i k : ΔList α Δα) →
      (op (α:=α) (Δα:=Δα) f m).f
          (x ⨁ (ΔList.del i k : ΔList α Δα)) =
        (op (α:=α) (Δα:=Δα) f m).f x ⨁
          (op (α:=α) (Δα:=Δα) f m).Δf (ΔList.del i k) := by
  intro hv
  conv => rhs; unfold Change.patch
  simp only [ChangeMonad.ChangeMonad.Change]
  monad_simp
  simp only [op]
  cmsimp
  conv =>
    rhs
    rw [setNat_setList_getNat]
  try cmsimp
  repeat' split <;> try cmsimp
  · have hcount := dropCount_del_after (f:=f) x i k hv (by simpa [dropCount])
    have hdrop := drop_del_after x i k (dropCount f x) (by simpa [dropCount])
    simp [dropCount] at hcount hdrop
    rw [hcount, hdrop]
  · let newInput := List.take i x ++ List.drop (i + k) x
    conv =>
      rhs
      rw [set_set_swap]
      rw [set_bind_get_bind]
    cmsimp
    have hcount := dropCount_del_inside_all (f:=f) x i k (by simpa [dropCount])
    have hdrop := drop_del_inside_all (f:=f) x i k (by simpa [dropCount])
    simp [dropCount] at hcount hdrop
    rw [hcount, hdrop]
  · have hcount := dropCount_del_boundary (f:=f) x i k
      (by simpa [dropCount])
    have hdrop := drop_del_boundary (f:=f) x i k
      (by simpa [dropCount]) (by simpa [dropCount])
    simp [dropCount] at hcount hdrop
    rw [hcount, hdrop]









theorem correct_upd (x : List α) (i : Nat) (ds : List Δα) :
    x ⊢ (ΔList.upd i ds : ΔList α Δα) →
      (op (α:=α) (Δα:=Δα) f m).f
          (x ⨁ (ΔList.upd i ds : ΔList α Δα)) =
        (op (α:=α) (Δα:=Δα) f m).f x ⨁
          (op (α:=α) (Δα:=Δα) f m).Δf (ΔList.upd i ds) := by
  intro hv
  conv => rhs; unfold Change.patch
  simp only [ChangeMonad.ChangeMonad.Change]
  monad_simp
  simp only [op]
  cmsimp
  conv =>
    rhs
    rw [setNat_setList_getNat]
  try cmsimp
  repeat' split <;> try cmsimp
  · have hv' : x ⊢ (ΔList.upd i ds : ΔList α Δα) := by
      simpa [Change.valid] using hv
    have hcount := dropCount_upd_after (f:=f) x i ds hv' (by simpa [dropCount])
    have hdrop := drop_upd_after x i (dropCount f x) ds hv' (by simpa [dropCount])
    simp [dropCount, Change.patch] at hcount hdrop
    rw [hcount, hdrop]
  · have hv' : x ⊢ (ΔList.upd i ds : ΔList α Δα) := by
      simpa [Change.valid] using hv
    have hdrop := drop_upd_inside x i (dropCount f x) ds hv' (by simpa [dropCount])
    simp [dropCount, Change.patch] at hdrop
    rw [hdrop]
  · rw [replaceOutput_correct]

theorem op_valid : (op (α:=α) (Δα:=Δα) f m).valid := by
  intro x dx hv
  cases dx with
  | ins i xs => exact valid_ins (f:=f) (m:=m) x i xs hv
  | del i k => exact valid_del (f:=f) (m:=m) x i k hv
  | upd i ds => exact valid_upd (f:=f) (m:=m) x i ds hv

theorem op_correct : (op (α:=α) (Δα:=Δα) f m).correct := by
  intro x dx hv
  cases dx with
  | ins i xs => exact correct_ins (f:=f) (m:=m) x i xs hv
  | del i k => exact correct_del (f:=f) (m:=m) x i k hv
  | upd i ds => exact correct_upd (f:=f) (m:=m) x i ds hv

public theorem spec : (op (α:=α) (Δα:=Δα) f m).spec where
  valid := op_valid (f:=f) m
  correct := op_correct (f:=f) m

end DropWhile

end ΔList
