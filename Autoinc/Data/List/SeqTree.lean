module
public import Autoinc.Data.List.Tactic.NormTakeDrop
public import Autoinc.Change

@[expose] public section
structure Measure (α σ : Type) where
  empty : σ
  elem : α → σ
  append : σ → σ → σ

@[grind] class LawfulMeasure {α σ} (m : Measure α σ) where
  append_left s : m.append s m.empty = s
  append_right s : m.append m.empty s = s
  append_assoc : ∀ x y z, m.append (m.append x y) z = m.append x (m.append y z)



structure Info (σ : Type) where
  summary : σ
  size : Nat
  height : Nat




inductive SeqTree (α σ : Type) where
  | empty
  | leaf (s : σ) (x : α)
  | node2 (info : Info σ) (l r : SeqTree α σ)
  | node3 (info : Info σ) (l mid r : SeqTree α σ)








namespace SeqTree
variable {α σ : Type}
variable (spec : Measure α σ)

def size : SeqTree α σ → Nat
  | .empty => 0
  | .leaf _ _ => 1
  | .node2 info _ _ => info.size
  | .node3 info _ _ _ => info.size

def height : SeqTree α σ → Nat
  | .empty => 0
  | .leaf _ _ => 0
  | .node2 info _ _ => info.height
  | .node3 info _ _ _ => info.height

def summary  : SeqTree α σ → σ
  | .empty => spec.empty
  | .leaf s _ => s
  | .node2 info _ _ => info.summary
  | .node3 info _ _ _ => info.summary


section WF

@[simp, grind] def NonEmpty : SeqTree α σ → Prop
  | .empty => False
  | _ => True


@[grind] inductive Balanced : SeqTree α σ → Prop where
  | empty :
      Balanced .empty

  | leaf (s : σ) (x : α) :
      Balanced (.leaf s x)

  | node2
      {s : σ} {n h : Nat} {l r : SeqTree α σ}
      (hl : Balanced l)
      (hr : Balanced r)
      (hln : NonEmpty l)
      (hrn : NonEmpty r)
      (heq : height l = height r)
      (hh : h = height l + 1) :
      Balanced (.node2 ⟨s, n, h⟩ l r)

  | node3
      {s : σ} {n h : Nat} {l m r : SeqTree α σ}
      (hl : Balanced l)
      (hm : Balanced m)
      (hr : Balanced r)
      (hln : NonEmpty l)
      (hmn : NonEmpty m)
      (hrn : NonEmpty r)
      (heq₁ : height l = height m)
      (heq₂ : height m = height r)
      (hh : h = height l + 1) :
      Balanced (.node3 ⟨s, n, h⟩ l m r)


@[grind] inductive SizeOK : SeqTree α σ → Prop where
  | empty : SizeOK empty

  | leaf (s : σ) (x : α) :
      SizeOK (leaf s x)

  | node2
      {s : Info σ}
      (l r : SeqTree α σ)
      (hl : SizeOK l)
      (hr : SizeOK r)
      (hsize : s.size = l.size + r.size) :
      SizeOK (node2 s l r)

  | node3
      {s : Info σ}
      (l m r : SeqTree α σ)
      (hl : SizeOK l)
      (hm : SizeOK m)
      (hr : SizeOK r)
      (hsize : s.size = l.size + m.size + r.size) :
      SizeOK (node3 s l m r)



@[grind] inductive SummaryOK  : SeqTree α σ → Prop where
  | empty :
      SummaryOK empty

  | leaf
      {s : σ} {x : α}
      (hs : s = spec.elem x) :
      SummaryOK (leaf s x)

  | node2
      {s : Info σ}
      (l r : SeqTree α σ)
      (hl : SummaryOK l)
      (hr : SummaryOK r)
      (hsummary : s.summary = spec.append (summary spec l) (summary spec r)) :
      SummaryOK (node2 s l r)

  | node3
      {s : Info σ}
      (l m r : SeqTree α σ)
      (hl : SummaryOK l)
      (hm : SummaryOK m)
      (hr : SummaryOK r)
      (hsummary :
        s.summary =
          spec.append
            (spec.append (summary spec l) (summary spec m))
            (summary spec r)) :
      SummaryOK (node3 s l m r)



@[grind] structure WF (t : SeqTree α σ) : Prop where
  sizeOK : t.SizeOK
  summaryOk : t.SummaryOK spec
  balanced : t.Balanced
-- section
-- variable (t : SeqTree α σ)
-- @[grind] theorem WF_SizeOK (wf : WF spec t) : t.SizeOK :=
--   by exact wf.sizeOK

-- @[grind] theorem WF_summaryOk (wf : WF spec t) : t.SummaryOK spec :=
--   by exact wf.summaryOk

-- @[grind] theorem WF_balanced (wf : WF spec t) : t.Balanced :=
--   by exact wf.balanced



-- end
end WF





def mkLeaf  (x : α) : SeqTree α σ :=
  .leaf (spec.elem x) x


def mkNode2
    (l r : SeqTree α σ) : SeqTree α σ :=
  .node2
    { summary := spec.append (l.summary spec) (r.summary spec)
      size := l.size + r.size
      height := Nat.max l.height r.height + 1 }
    l r

def mkNode3
    (l m r : SeqTree α σ) : SeqTree α σ :=
  .node3
    { summary :=
        spec.append
          (spec.append (l.summary spec) (m.summary spec))
          (r.summary spec)
      size := size l + size m + size r
      height := Nat.max (Nat.max (height l) (height m)) (height r) + 1 }
    l m r



@[grind ., simp] theorem nonEmpty_mkNode2 :
    NonEmpty (mkNode2 spec l r) := by simp [mkNode2]

@[grind ., simp] theorem nonEmpty_mkNode3 :
    NonEmpty (mkNode3 spec l m r) := by simp [mkNode3]


section fromList

@[simp] def buildLevel  :
    List (SeqTree α σ) → List (SeqTree α σ)
  | [] => []
  | [t] => [t]
  | [a, b] => [mkNode2 spec a b]
  | [a, b, c] => [mkNode3 spec a b c]
  | [a, b, c, d] =>
      [mkNode2 spec a b, mkNode2 spec c d]
  | a :: b :: c :: rest =>
      mkNode3 spec a b c :: buildLevel rest

@[grind .] private theorem buildLevel_length_le  :
    ∀ ts : List (SeqTree α σ),
      (buildLevel spec ts).length ≤ ts.length
  | [] => by
      simp [buildLevel]
  | [a] => by
      simp [buildLevel]
  | [a, b] => by
      simp [buildLevel]
  | [a, b, c] => by
      simp [buildLevel]
  | [a, b, c, d] => by
      simp [buildLevel]
  | a :: b :: c :: d :: e :: rest => by
      have h := buildLevel_length_le (d :: e :: rest)
      simp [buildLevel]
      grind
termination_by ts => ts.length


def buildAll
    (ts : List (SeqTree α σ)) : SeqTree α σ :=
  match ts with
  | [] => .empty
  | [t] => t
  | a :: b :: ts => buildAll (buildLevel spec (a :: b :: ts))
termination_by ts.length
decreasing_by
  induction ts with
  | nil => simp_all [buildLevel]
  | cons t ts _ =>
    unfold buildLevel
    grind only [= List.length_cons, = List.length_nil, buildLevel_length_le spec ts]


def fromList (xs : List α) : SeqTree α σ :=
  buildAll spec (xs.map (mkLeaf spec))





@[grind .] theorem mkLeaf_height

  (x : α) : Balanced (mkLeaf spec x) := by
  unfold mkLeaf
  exact Balanced.leaf _ x


@[grind .] theorem mkNode2_balanced
    {l r : SeqTree α σ}
    (hl : Balanced l)
    (hr : Balanced r)
    (hnl : NonEmpty l)
    (hnr : NonEmpty r)
    (hh : height l = height r) :
    Balanced (mkNode2 spec l r) := by
  unfold mkNode2
  apply Balanced.node2 hl hr hnl hnr hh
  simp [height]
  rcases l <;> rcases r <;> simp_all [SeqTree.height]

@[grind .] theorem mkNode3_balanced
    {l m r : SeqTree α σ}
    (hl : Balanced l) (hm : Balanced m) (hr : Balanced r)
    (hnl : NonEmpty l) (hnm : NonEmpty m) (hnr : NonEmpty r)
    (hlm : height l = height m)
    (hmr : height m = height r) :
    Balanced (mkNode3 spec l m r) := by
    unfold mkNode3
    apply Balanced.node3 hl hm hr hnl hnm hnr hlm hmr
    simp [height]
    rcases l <;> rcases m <;> rcases r <;> simp_all [SeqTree.height]

@[grind .] theorem mkNode2_SummaryOK
  (l r : SeqTree α σ) :
  SummaryOK spec l →
  SummaryOK spec r →
  SummaryOK spec (mkNode2 spec l r) := by
  intro hl hr
  simp [mkNode2]
  constructor <;> grind

@[grind .] theorem mkNode3_SummaryOK
  (l m r : SeqTree α σ) :
  SummaryOK spec l →
  SummaryOK spec m →
  SummaryOK spec r →
  SummaryOK spec (mkNode3 spec l m r) := by
  intro hl hm hr
  simp [mkNode3]
  constructor <;> grind

@[grind .] theorem mkNode2_SizeOK
  (l r : SeqTree α σ) :
  SizeOK l →
  SizeOK r →
  SizeOK (mkNode2 spec l r) := by
  intro hl hr
  simp [mkNode2]
  constructor <;> grind

@[grind .] theorem mkNode3_SizeOK
  (l m r : SeqTree α σ) :
  SizeOK l →
  SizeOK m →
  SizeOK r →
  SizeOK (mkNode3 spec l m r) := by
  intro hl hm hr
  simp [mkNode3]
  constructor <;> grind

@[grind .] theorem mkNode2_wf
    (spec : Measure α σ)
    {l r : SeqTree α σ}
    (hl : WF spec l)
    (hr : WF spec r)
    (hnl : NonEmpty l)
    (hnr : NonEmpty r)
    (hh : height l = height r) :
    WF spec (mkNode2 spec l r) := by grind

@[grind .] theorem mkNode3_wf
    (spec : Measure α σ)
    {l m r : SeqTree α σ}
    (hl : WF spec l)
    (hm : WF spec m)
    (hr : WF spec r)
    (hnl : NonEmpty l)
    (hnm : NonEmpty m)
    (hnr : NonEmpty r)
    (hlm : height l = height m)
    (hmr : height m = height r) :
    WF spec (mkNode3 spec l m r) := by grind

@[grind .] theorem mkLeaf_wf
    (spec : Measure α σ)
    (x : α) :
    WF spec (mkLeaf spec x) := by
    unfold mkLeaf
    repeat' constructor

@[grind .] theorem leaf_wf
    (x : α) :
    WF spec (leaf (spec.elem x) x) := by
    repeat' constructor <;> try grind


@[grind .] theorem WF_node2_left
  (h : WF spec (node2 s l r)) :
  WF spec l := by
    rcases h with ⟨h₁, h₂, h₃⟩
    constructor <;> grind [cases SizeOK, cases SummaryOK]


@[grind .] theorem WF_node2_right
  (h : WF spec (node2 s l r)) :
  WF spec r := by
    rcases h with ⟨h₁, h₂, h₃⟩
    constructor <;> grind





@[simp] theorem mkNode2_height
  {l r : SeqTree α σ}
  (hl : l.height = r.height) :
  height (mkNode2 spec l r) = l.height + 1 := by
  simp_all [height, mkNode2]

@[simp] theorem mkNode3_height
  {l m r : SeqTree α σ}
  (hl : l.height = m.height)
  (hm : m.height = r.height) :
  height (mkNode3 spec l m r) = l.height + 1 := by
  simp_all [height, mkNode3]

@[simp] theorem mkNode2_size
  {l r : SeqTree α σ} :
  (mkNode2 spec l r).size = l.size + r.size := by
  simp only [size, mkNode2]

@[simp] theorem mkNode3_size
  {l m r : SeqTree α σ} :
  (mkNode3 spec l m r).size = l.size + m.size + r.size := by
  simp only [size, mkNode3]


theorem wf_node2_size_inv
    (h : WF spec (.node2 info l r)) :
    WF spec l ∧ WF spec r ∧
    size (.node2 info l r) = size l + size r := by
  induction l with
  | empty => grind
  | leaf s x => grind [size]
  | node2 info₂ l r => grind [size]
  | node3 info₃ l m r => grind [size]


-- theorem wf_node3_size_inv
--     (h : WF spec (.node3 info l m r)) :
--     WF spec l ∧ WF spec m ∧ WF spec r ∧
--     size (.node3 info l m r) = size l + size m + size r := by
--   induction l with
--   | empty => grind
--   | leaf s x => grind [size]
--   | node2 info₂ l r => grind [size]
--   | node3 info₃ l m r => grind [size]



@[grind .] theorem wf_node2_inv
    (h : WF spec (.node2 info l r)) :
    WF spec l ∧ WF spec r ∧
    NonEmpty l ∧ NonEmpty r ∧
    height l = height r ∧
    height (.node2 info l r) = height l + 1 ∧
    size (.node2 info l r) = size l + size r := by
  repeat' apply And.intro <;> try grind
  rcases h with ⟨h₁, h₂, h₃⟩
  rcases h₁ <;> rcases h₂ <;> rcases h₃
  · grind [height]
  · grind [size]


@[grind .] theorem wf_node3_inv
    (h : WF spec (.node3 info l m r)) :
    WF spec l ∧ WF spec m ∧ WF spec r ∧
    NonEmpty l ∧ NonEmpty m ∧ NonEmpty r ∧
    height l = height m ∧ height m = height r ∧
    height (.node3 info l m r) = height l + 1 ∧
    size (.node3 info l m r) = size l + size m + size r := by
  repeat' apply And.intro <;> try grind
  rcases h with ⟨h₁, h₂, h₃⟩
  rcases h₁ <;> rcases h₂ <;> rcases h₃
  · simp_all [height]
  · grind [size]


@[grind] def LevelBalanced (h : Nat) (ts : List (SeqTree α σ)) : Prop :=
  ∀ t, t ∈ ts → Balanced t ∧ NonEmpty t ∧ height t = h

attribute [local simp] LevelBalanced height

macro "dest_conj" : tactic =>
  `(tactic | repeat' apply And.intro)

theorem buildLevel_balanced

    {h : Nat} :
    ∀ ts : List (SeqTree α σ),
      LevelBalanced h ts →
      2 ≤ ts.length →
      LevelBalanced (h + 1) (buildLevel spec ts)
  | [], hb, hlen => by
      simp at hlen
  | [a], hb, hlen => by
      simp at hlen
  | [a, b], hb, hlen => by
      simp [buildLevel, -height, -NonEmpty]
      dest_conj
      · grind
      · rw [mkNode2_height] <;> grind
  | [a, b, c], hb, hlen => by
      simp [buildLevel, -height, -NonEmpty]
      dest_conj
      · grind
      · rw [mkNode3_height] <;> grind
  | [a, b, c, d], hb, hlen => by
      simp [buildLevel, -height, -NonEmpty]
      dest_conj <;> try (first | grind | {simp [mkNode2]} | {rw [mkNode2_height] <;> grind})
  | a :: b :: c :: d :: e :: rest, hb, hlen => by
    simp [buildLevel, -height, -NonEmpty]
    dest_conj
    · grind
    · rw [mkNode3_height] <;> grind
    · have h₁ : LevelBalanced h (d :: e :: rest) := by
        simp only [LevelBalanced]
        intro t hh
        dest_conj
        · grind
        · simp; grind
        · grind
      have h₂ := buildLevel_balanced (d :: e :: rest) h₁ (by simp)
      exact h₂


theorem buildAll_balanced
     :
    ∀ {h : Nat} (ts : List (SeqTree α σ)),
      LevelBalanced h ts →
      (buildAll spec ts).Balanced := by
  intro h ts hb
  induction ts using buildAll.induct (spec := spec) generalizing h with
  | case1 =>
      simp [buildAll]; grind
  | case2 t =>
      simpa [buildAll] using (hb t (by simp)).1
  | case3 a b rest ih =>
      simp [buildAll]
      apply ih
      apply buildLevel_balanced spec
      · exact hb
      · simp

theorem levelmkLeaf_height_map
     (xs : List α) :
    LevelBalanced 0 (xs.map (mkLeaf spec)) := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  constructor
  · exact mkLeaf_height spec x
  constructor
  · simp [mkLeaf]
  · simp [mkLeaf, height]

theorem fromList_balanced
    (xs : List α) :
    Balanced (fromList spec xs) := by
  unfold fromList
  apply buildAll_balanced spec
  apply levelmkLeaf_height_map




def LevelSizeOK (ts : List (SeqTree α σ)) : Prop :=
  ∀ t, t ∈ ts → SizeOK t


theorem buildLevel_SizeOK
  (ts : List (SeqTree α σ)) :
  LevelSizeOK ts →
  LevelSizeOK (buildLevel spec ts) := by
  induction ts using buildLevel.induct with
  | case1 =>
      simp [buildLevel]
  | case2 t =>
    simp [buildLevel]
  | case3 a b =>
    simp [buildLevel, LevelSizeOK, mkNode2]
    intro h₁ h₂
    constructor <;> grind
  | case4 a b c =>
    simp [buildLevel, LevelSizeOK, mkNode3]
    intro h₁ h₂ h₃
    constructor <;> grind
  | case5 a b c d =>
    simp [buildLevel, LevelSizeOK, mkNode2]
    intro h₁ h₂ h₃ h₄
    constructor <;> constructor <;> grind
  | case6 a b c d e _ ih =>
    simp [buildLevel, LevelSizeOK, mkNode3]
    intro h₁ h₂ h₃ h₄
    apply And.intro
    · constructor <;> grind
    · intro t ht
      apply ih
      · apply h₄
      · grind



theorem buildAll_SizeOK
  (ts : List (SeqTree α σ)) :
  LevelSizeOK ts →
  SizeOK (buildAll spec ts) := by
  induction ts using buildAll.induct (spec := spec) with
  | case1 =>
    simp [buildAll, LevelSizeOK]; constructor
  | case2 t =>
    simp [buildAll, LevelSizeOK]
  | case3 a b rest ih =>
    simp [buildAll, LevelSizeOK]
    intro h₁ h₂ h₃
    apply ih
    apply buildLevel_SizeOK
    grind [LevelSizeOK]



theorem LevelSizeOK_mkLeaf_map
     (xs : List α) :
    LevelSizeOK (xs.map (mkLeaf spec)) := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  constructor


theorem fromList_SizeOK
  (xs : List α) :
  SizeOK (fromList spec xs) := by
  unfold fromList
  apply buildAll_SizeOK
  apply LevelSizeOK_mkLeaf_map


section
def LevelSummaryOK (ts : List (SeqTree α σ)) : Prop :=
  ∀ t, t ∈ ts → SummaryOK spec t




theorem buildLevel_SummaryOK
  (ts : List (SeqTree α σ)) :
  LevelSummaryOK spec ts →
  LevelSummaryOK spec (buildLevel spec ts) := by
  induction ts using buildLevel.induct with
  | case1 => simp [buildLevel]
  | case2 t =>
    simp [buildLevel]
  | case3 a b =>
    simp [buildLevel]
    intro h₁ t h₂
    simp_all
    apply mkNode2_SummaryOK <;> simp_all [LevelSummaryOK]
  | case4 a b c =>
    simp [buildLevel]
    intro h₁ t h₃
    simp_all
    apply mkNode3_SummaryOK <;> simp_all [LevelSummaryOK]
  | case5 a b c d =>
    simp [buildLevel]
    intro h₁ t h₃
    simp_all
    rcases h₃ <;> simp_all
    <;> apply mkNode2_SummaryOK <;> simp_all [LevelSummaryOK]
  | case6 a b c d e _ ih =>
    simp [buildLevel]
    intro h₁ t h₃
    simp_all; rcases h₃
    · simp_all; apply mkNode3_SummaryOK <;> grind [LevelSummaryOK]
    · apply ih <;> grind [LevelSummaryOK]





theorem buildAll_SummaryOK
  (ts : List (SeqTree α σ)) :
  LevelSummaryOK spec ts →
  SummaryOK spec (buildAll spec ts) := by
  induction ts using buildAll.induct (spec := spec) with
  | case1 =>
      simp [buildAll, LevelSummaryOK]; constructor
  | case2 t =>
    simp [buildAll, LevelSummaryOK]
  | case3 a b rest ih =>
    simp [buildAll, LevelSummaryOK]
    intro h₁ h₂ h₃
    apply ih
    apply buildLevel_SummaryOK
    grind [LevelSummaryOK]



theorem LevelSummaryOK_mkLeaf_map
     (xs : List α) :
    LevelSummaryOK spec (xs.map (mkLeaf spec)) := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  constructor
  rfl
end




theorem fromList_SummaryOK
  (xs : List α) :
  SummaryOK spec (fromList spec xs) := by
  unfold fromList
  apply buildAll_SummaryOK
  apply LevelSummaryOK_mkLeaf_map


theorem fromList_WF  (xs : List α) : WF spec (fromList spec xs) := by
  constructor
  · exact fromList_SizeOK spec xs
  · exact fromList_SummaryOK spec xs
  · exact fromList_balanced spec xs



end fromList


section ToList

def toList (tree : SeqTree α σ) : List α :=
  match tree with
  | .empty => []
  | .leaf _ x => [x]
  | .node2 _ l r =>
    toList l ++ toList r
  | .node3 _ l m r =>
    toList l ++ toList m ++ toList r


def toListMany : List (SeqTree α σ) → List α
  | [] => []
  | t :: ts => toList t ++ toListMany ts


@[simp] theorem toList_mkLeaf
     (x : α) :
    toList (mkLeaf spec x) = [x] := by
  simp [mkLeaf, toList]

@[simp] theorem toList_mkNode2
     (l r : SeqTree α σ) :
    toList (mkNode2 spec l r) = toList l ++ toList r := by
  simp [mkNode2, toList]

@[simp] theorem toList_mkNode3
   (l m r : SeqTree α σ) :
  toList (mkNode3 spec l m r) =
    toList l ++ toList m ++ toList r := by
  simp [mkNode3, toList, List.append_assoc]

theorem toListMany_buildLevel
     (ts : List (SeqTree α σ)) :
    toListMany (buildLevel spec ts) = toListMany ts := by
  induction ts using buildLevel.induct with
  | case1 => simp [buildLevel, toListMany]
  | case2 t => simp [buildLevel, toListMany]
  | case3 a b => simp [buildLevel, toListMany]
  | case4 a b c => simp [buildLevel, toListMany]
  | case5 a b c d => simp [buildLevel, toListMany]
  | case6 a b c d e _ ih => simp [buildLevel, toListMany]; apply ih


theorem toList_buildAll
     (ts : List (SeqTree α σ)) :
    toList (buildAll spec ts) = toListMany ts := by
  induction ts using buildAll.induct (spec := spec) with
  | case1 => simp [buildAll, toListMany, toList]
  | case2 t => simp [buildAll, toListMany]
  | case3 a b rest ih =>
    simp [buildAll, toListMany]
    rw [ih, toListMany_buildLevel]
    grind [toListMany]


theorem toListMany_map_mkLeaf
     (xs : List α) :
    toListMany (xs.map (mkLeaf spec)) = xs := by
  induction xs with
  | nil => simp [toListMany]
  | cons x xs ih =>
      simp [toListMany, mkLeaf, toList, ih]


theorem toList_fromList
     (xs : List α) :
    toList (fromList spec xs) = xs := by
  unfold fromList
  rw [toList_buildAll]
  exact toListMany_map_mkLeaf spec xs



theorem toList_length
    (t : SeqTree α σ)
    (h : SizeOK t) :
    t.size = (toList t).length := by
    induction t <;> try grind [toList, size, cases SizeOK]


section SummarizeList
variable [LawfulMeasure spec]
def summarizeList : List α → σ
  | [] => spec.empty
  | x :: xs => spec.append (spec.elem x) (summarizeList xs)

attribute [local simp] summary summarizeList toList
attribute [local grind cases] SummaryOK
attribute [local grind] LawfulMeasure

@[local grind .] theorem summarizeList_append (l₁ l₂ : List α)  :
  summarizeList spec (l₁ ++ l₂) =
  spec.append (summarizeList spec l₁) (summarizeList spec l₂) := by
  induction l₁ generalizing l₂ <;> simp_all <;> grind

theorem toList_summarize
  [LawfulMeasure spec]
  (t : SeqTree α σ)
  (h : SummaryOK spec t) :
  summary spec t = summarizeList spec (toList t) := by
  induction t with
  | empty => simp;
  | leaf _ x => simp; cases h; grind
  | node2 s l r ih₁ ih₂ =>
    simp
    cases h
    rename_i hl hr hsummary
    rw [hsummary, ih₁, ih₂] <;> grind
  | node3 s l m r ih₁ ih₂ ih₃ =>
    simp
    cases h
    rename_i hl hm hr hsummary
    rw [hsummary, ih₁, ih₂, ih₃] <;> grind

end SummarizeList




end ToList


section Get?


def get? : SeqTree α σ → Nat → Option α
  | .empty, _ => none

  | .leaf _ x, i =>
      if i = 0 then some x else none

  | .node2 _ l r, i =>
      if i < size l then
        get? l i
      else
        get? r (i - size l)

  | .node3 _ l mid r, i =>
      if i < size l then
        get? l i
      else
        let i' := i - size l
        if i' < size mid then
          get? mid i'
        else
          get? r (i' - size mid)
attribute [local simp] get? toList
attribute [grind cases] SizeOK
attribute [grind .] toList_length

theorem get?_correct
    (t : SeqTree α σ) (i : Nat)
    (h : SizeOK t) :
    get? t i = (toList t)[i]? := by
    induction t generalizing i with
    | empty => simp
    | leaf _ x => simp; split <;> grind
    | node2 _ l r ih₁ ih₂ =>
      simp ; split <;> rw [List.getElem?_append] <;> split <;> grind
    | node3 _ l m r ih₁ ih₂ ih₃ =>
      simp ; split <;> rw [List.getElem?_append] <;> split <;> grind
end Get?



section PrefixSummary

def prefixSummary : SeqTree α σ → Nat → σ
  | .empty, _ =>
      spec.empty

  | .leaf s _, i =>
      if i = 0 then spec.empty else s

  | .node2 _ l r, i =>
      if i = 0 then
        spec.empty
      else if i < size l then
        prefixSummary l i
      else if i = size l then
        summary spec l
      else
        spec.append
          (summary spec l)
          (prefixSummary r (i - size l))

  | .node3 _ l mid r, i =>
      if i = 0 then
        spec.empty
      else if i < size l then
        prefixSummary l i
      else
        let i' := i - size l
        if i' = 0 then
          summary spec l
        else if i' < size mid then
          spec.append
            (summary spec l)
            (prefixSummary mid i')
        else if i' = size mid then
          spec.append
            (summary spec l)
            (summary spec mid)
        else
          spec.append
            (spec.append (summary spec l) (summary spec mid))
            (prefixSummary r (i' - size mid))

attribute [local simp] prefixSummary summarizeList toList
attribute [local grind .] List.take_append toList_length toList_summarize List.take_of_length_le summarizeList_append
attribute [local grind cases] SummaryOK


theorem prefixSummary_correct
  [LawfulMeasure spec]
  (t : SeqTree α σ) (i : Nat)
  (h₁ : SummaryOK spec t)
  (h₂ : SizeOK t) :
  prefixSummary spec t i =
  summarizeList spec ((toList t).take i) := by
  induction t generalizing i with
  | empty => simp
  | leaf s x =>
    simp; split
    · simp_all
    · rw [List.take_of_length_le] <;> simp_all <;> grind
  | node2 s l r ih₁ ih₂ =>
    simp; split
    · simp_all
    · split
      · rw [List.take_append]
        have : i - l.toList.length = 0 := by grind
        grind
      · split <;> simp_all
        · rw [List.take_append, toList_length] <;> grind
        · rw [List.take_append, toList_summarize, summarizeList_append] <;> grind
  | node3 s l m r ih₁ ih₂ ih₃ =>
    simp; split
    · simp_all
    · split
      · rw [List.take_append]
        have : i - l.toList.length = 0 := by grind
        grind
      · repeat' split <;> try grind only
        · rw [List.take_append] <;> grind
        · rw [List.take_append, List.take_append, toList_length] <;> norm_take_drop <;> grind
        · rw [List.take_append, List.take_append]
          norm_take_drop; grind
        · rw [List.take_append, List.take_append]
          norm_take_drop; grind

end PrefixSummary


section Append

inductive AppendResult (α σ : Type) where
  | one : SeqTree α σ → AppendResult α σ
  | two : SeqTree α σ → SeqTree α σ → AppendResult α σ


def nodeCount : SeqTree α σ → Nat
  | .empty => 0
  | .leaf _ _ => 1
  | .node2 _ l r => nodeCount l + nodeCount r + 1
  | .node3 _ l m r => nodeCount l + nodeCount m + nodeCount r + 1

def appendAux (spec : Measure α σ)
    (t₁ t₂ : SeqTree α σ) : AppendResult α σ :=
  match t₁, t₂ with
  | .empty, t =>
      .one t

  | t, .empty =>
      .one t

  | t₁, t₂ =>
      if height t₁ = height t₂ then
        .two t₁ t₂

      else if height t₂ < height t₁ then
        match t₁ with
        | .empty =>
            .one t₂

        | .leaf _ _ =>
            .two t₁ t₂

        | .node2 _ l r =>
            match appendAux spec r t₂ with
            | .one r' =>
                .one (mkNode2 spec l r')
            | .two r₁ r₂ =>
                .one (mkNode3 spec l r₁ r₂)

        | .node3 _ l m r =>
            match appendAux spec r t₂ with
            | .one r' =>
                .one (mkNode3 spec l m r')
            | .two r₁ r₂ =>
                .two
                  (mkNode2 spec l m)
                  (mkNode2 spec r₁ r₂)

      else
        match t₂ with
        | .empty =>
            .one t₁

        | .leaf _ _ =>
            .two t₁ t₂

        | .node2 _ l r =>
            match appendAux spec t₁ l with
            | .one l' =>
                .one (mkNode2 spec l' r)
            | .two l₁ l₂ =>
                .one (mkNode3 spec l₁ l₂ r)

        | .node3 _ l m r =>
            match appendAux spec t₁ l with
            | .one l' =>
                .one (mkNode3 spec l' m r)
            | .two l₁ l₂ =>
                .two
                  (mkNode2 spec l₁ l₂)
                  (mkNode2 spec m r)
termination_by nodeCount t₁ + nodeCount t₂
decreasing_by
  all_goals simp [nodeCount]; omega

def append (spec : Measure α σ)
    (t₁ t₂ : SeqTree α σ) : SeqTree α σ :=
  match appendAux spec t₁ t₂ with
  | .one t => t
  | .two l r => mkNode2 spec l r

def AppendResult.toList : AppendResult α σ → List α
  | .one t => SeqTree.toList t
  | .two l r => SeqTree.toList l ++ SeqTree.toList r

@[simp] theorem appendResult_toList_two_mkNode2
    (spec : Measure α σ) (l r : SeqTree α σ) :
    toList (mkNode2 spec l r) =
      AppendResult.toList (.two l r) := by
  simp [AppendResult.toList, toList_mkNode2]


attribute [local simp] appendAux toList AppendResult.toList
attribute [local grind =] not_false_eq_true toList appendAux toList_mkNode3 List.append_assoc toList_mkNode2


theorem toList_appendAux
    (l r : SeqTree α σ) :
    AppendResult.toList (appendAux spec l r) =
      toList l ++ toList r := by
    induction l, r using appendAux.induct (spec := spec) <;> simp_all <;> try grind
    · rename_i t₁ t₂ h₁ h₂ h₃; grind [cases SeqTree]
    · rename (SeqTree α σ) => t₂
      grind [cases SeqTree]
    · rename_i t₃ info l r r' x₁ x₂ h₁ h₂ ih₁
      rcases t₃ <;> grind
    · rename_i t₃ info l r r₁ r₂ x₁ x₂ h₁ h₂ ih₁
      rcases t₃ <;> grind
    · rename_i t₃ info l r r₁ r₂ x₁ x₂ h₁ h₂ ih₁
      rcases t₃ <;> grind
    · rename_i t₃ info l mid r r₁ r₂ x₁ x₂ h₁ h₂ ih₁
      rcases t₃ <;> grind
    · rename_i t₁ s t₂ h₁ h₂ h₃
      rcases t₁ <;> grind
    · rename_i t₃ info l r r' x₁ x₂ h₁ h₂ ih₁
      rcases t₃ <;> grind
    · rename_i t₃ info l r r₁ r₂ x₁ x₂ h₁ h₂ ih₁
      rcases t₃ <;> grind
    · rename_i t₁ info l mid r r' x x' h h' ih
      rcases t₁ <;> grind
    · rename_i t₃ info l mid r r₁ r₂ x₁ x₂ h₁ h₂ ih₁
      rcases t₃ <;> grind

theorem toList_append
    (spec : Measure α σ) (l r : SeqTree α σ) :
    toList (append spec l r) = toList l ++ toList r := by
  unfold append
  have h := toList_appendAux spec l r
  cases hres : appendAux spec l r with
  | one t =>
      simp [AppendResult.toList, hres] at h
      simpa [hres] using h
  | two a b =>
      simp [AppendResult.toList, hres] at h
      simp_all



@[grind, simp] def AppendResult.OK (expected : Nat) : AppendResult α σ → Prop
  | .one t =>
      WF spec t ∧ NonEmpty t ∧ height t = expected
  | .two l r =>
      WF spec l ∧ WF spec r ∧
      NonEmpty l ∧ NonEmpty r ∧
      height l = expected ∧ height r = expected

attribute [local grind] height mkNode2 mkNode3

theorem appendAux_WF
    (spec : Measure α σ)
    {l r : SeqTree α σ}
    (hl : WF spec l) (hr : WF spec r)
    (hnl : NonEmpty l) (hnr : NonEmpty r) :
    AppendResult.OK spec (Nat.max (height l) (height r))
      (appendAux spec l r) := by
  induction l, r using appendAux.induct (spec := spec) <;> simp_all
  · rename_i t₁ t₂ x₁ x₂ h
    rcases t₁ <;> rcases t₂ <;> grind
  · rename_i t₂ s x x₁ h₁ h₂
    rcases t₂ <;> grind
  · rename_i t₃ info l r r' x₁ x₂ h₁ h₂ ih₁
    rcases t₃ <;> grind only [WF.mk, appendAux, height, SizeOK.leaf, Balanced.leaf, mkNode2,
      = Nat.max_def, mkNode2_wf, WF_node2_left, NonEmpty]
  · rename_i t₃ info l r r₁ r₂ x₁ x₂ h₁ h₂ ih₁
    rcases t₃ <;> grind
  · rename_i t₃ info l mid r r₁ r₂ x₁ x₂ h₁ h₂
    rcases t₃ <;> grind
  · rename_i t₁ s t₂ h₁ h₂ h₃
    rcases t₁ <;> grind
  · rename_i t₁ s t₂ h₁ h₂ h₃
    rcases t₁ <;> grind
  · rename_i t₃ info l r r' x₁ x₂ h₁ h₂ ih₁
    rcases t₃ <;> grind
  · rename_i t₃ info l r r₁ r₂ x₁ x₂ h₁ h₂ ih₁
    rcases t₃ <;> grind
  · rename_i t₁ info l mid r r' x x' h h' ih
    rcases t₁ <;> grind
  · rename_i t₃ info l mid r r₁ r₂ x₁ x₂ h₁ h₂ ih₁
    rcases t₃ <;> grind




theorem append_WF
    (spec : Measure α σ)
    (hl : WF spec l) (hr : WF spec r) :
    WF spec (append spec l r) := by
  unfold append
  by_cases hle : NonEmpty l
  · by_cases hre : NonEmpty r
    · have hok := appendAux_WF spec hl hr hle hre
      cases hres : appendAux spec l r with
      | one t =>
          simp_all [AppendResult.OK]
      | two a b =>
          simp; grind
    · rcases l <;> rcases r <;> grind
  · rcases l <;> rcases r <;> grind

theorem size_append
    (spec : Measure α σ)
    (hl : WF spec l) (hr : WF spec r) :
    (append spec l r).size = l.size + r.size := by
  rw [toList_length, toList_length, toList_length, toList_append]
  · simp
  · grind
  · grind
  · have h := append_WF spec hl hr
    grind




end Append


section SplitAt

def concat3 (spec : Measure α σ)
    (a b c : SeqTree α σ) : SeqTree α σ :=
  append spec (append spec a b) c


theorem toList_concat3
    (spec : Measure α σ) (a b c : SeqTree α σ) :
    toList (concat3 spec a b c) =
      toList a ++ toList b ++ toList c := by
  simp [concat3, toList_append, List.append_assoc]



def splitAt (spec : Measure α σ) :
    SeqTree α σ → Nat → SeqTree α σ × SeqTree α σ
  | .empty, _ =>
      (.empty, .empty)

  | .leaf s x, i =>
      if i = 0 then
        (.empty, .leaf s x)
      else
        (.leaf s x, .empty)

  | .node2 _ l r, i =>
      if i < size l then
        let (l₁, l₂) := splitAt spec l i
        (l₁, append spec l₂ r)
      else if i = size l then
        (l, r)
      else
        let (r₁, r₂) := splitAt spec r (i - size l)
        (append spec l r₁, r₂)

  | .node3 _ l m r, i =>
      if i < size l then
        let (l₁, l₂) := splitAt spec l i
        (l₁, concat3 spec l₂ m r)
      else
        let i' := i - size l
        if i' = 0 then
          (l, append spec m r)
        else if i' < size m then
          let (m₁, m₂) := splitAt spec m i'
          (append spec l m₁, append spec m₂ r)
        else if i' = size m then
          (append spec l m, r)
        else
          let (r₁, r₂) := splitAt spec r (i' - size m)
          (concat3 spec l m r₁, r₂)

attribute [local simp] toList splitAt toList_concat3 List.take_append List.drop_append
attribute [local grind .] toList splitAt toList_append toList_length toList_concat3

theorem splitAt_correct
    (spec : Measure α σ)
    (t : SeqTree α σ) (i : Nat)
    (ht : WF spec t) :
    let (l, r) := splitAt spec t i
    toList l = (toList t).take i ∧
    toList r = (toList t).drop i := by
    obtain ht₁ : SizeOK t := by grind
    clear ht
    induction t generalizing i with
    | empty => simp
    | leaf _ _ => simp; apply And.intro <;> split <;> simp_all; norm_take_drop; omega
    | node2 info l r ih₁ ih₂ =>
      simp; split <;> apply And.intro <;> norm_take_drop
      · grind
      · grind
      · split <;> simp_all <;> grind
      · split <;> simp_all
        · rw [←toList_length] <;> grind
        · grind
    | node3 info l m r ih₁ ih₂ ih₃ =>
      simp; repeat' split <;> repeat' apply And.intro
      all_goals simp_all
      all_goals (repeat' rw [←toList_length])
      all_goals (try norm_take_drop)
      all_goals (try grind only [toList_append])




theorem concat3_WF
    (spec : Measure α σ)
    {a b c : SeqTree α σ}
    (ha : WF spec a)
    (hb : WF spec b)
    (hc : WF spec c) :
    WF spec (concat3 spec a b c) := by
  unfold concat3
  exact append_WF spec (append_WF spec ha hb) hc


attribute [local grind .] append_WF concat3_WF

theorem splitAt_WF
    (spec : Measure α σ)
    {t : SeqTree α σ} (i : Nat)
    (ht : WF spec t) :
    WF spec (splitAt spec t i).1 ∧
    WF spec (splitAt spec t i).2 := by
  induction t generalizing i
  · grind only [splitAt]
  · grind only [WF.mk, splitAt, Balanced.empty, SummaryOK.empty, SizeOK.empty]
  · grind only [splitAt, WF_node2_left, append_WF, WF_node2_right]
  · simp; split <;> apply And.intro <;> norm_take_drop <;> grind



theorem summary_splitAt_left
    [LawfulMeasure spec]
    {t : SeqTree α σ} (i : Nat)
    (ht : WF spec t) :
    summary spec (splitAt spec t i).1 =
      summarizeList spec ((toList t).take i) := by
  grind [splitAt_WF, splitAt_correct, toList_summarize]

theorem summary_splitAt_right
    [LawfulMeasure spec]
    {t : SeqTree α σ} (i : Nat)
    (ht : WF spec t) :
    summary spec (splitAt spec t i).2 =
      summarizeList spec ((toList t).drop i) := by
  grind [splitAt_WF, splitAt_correct, toList_summarize]


theorem size_splitAt_left
    [LawfulMeasure spec]
    {t : SeqTree α σ} (i : Nat)
    (ht : WF spec t) :
    size (splitAt spec t i).1 = Nat.min i (size t) := by
  grind [splitAt_WF, splitAt_correct]


theorem size_splitAt_right
    [LawfulMeasure spec]
    {t : SeqTree α σ} (i : Nat)
    (ht : WF spec t) :
    size (splitAt spec t i).2 = size t - i := by
  grind [splitAt_WF, splitAt_correct]


end SplitAt


section MapTree

def mapTree (f : α → α) :
    SeqTree α σ → SeqTree α σ
  | .empty =>
      .empty
  | .leaf _ x =>
      mkLeaf spec (f x)
  | .node2 _ l r =>
      mkNode2 spec (mapTree f l) (mapTree f r)
  | .node3 _ l m r =>
      mkNode3 spec (mapTree f l) (mapTree f m) (mapTree f r)


theorem toList_mapTree
    (spec : Measure α σ) (f : α → α) (t : SeqTree α σ) :
    toList (mapTree spec f t) = (toList t).map f := by
  induction t with
  | empty =>
      simp [mapTree, toList]
  | leaf s x =>
      simp [mapTree, mkLeaf, toList]
  | node2 info l r ihl ihr =>
      simp [mapTree, toList, ihl, ihr, List.map_append]
  | node3 info l m r ihl ihm ihr =>
      simp [mapTree, toList, ihl, ihm, ihr, List.map_append, List.append_assoc]


attribute [local simp] mapTree
attribute [local grind .] toList_mapTree mapTree mkNode2_height mkNode3_height
theorem height_mapTree
  {t : SeqTree α σ}
  (h : WF spec t) :
  height (mapTree spec f t) = height t := by
    induction t with
    | empty => simp
    | leaf s x => simp [mkLeaf, height]
    | node2 info l r ihl ihr => grind
    | node3 info l m r ihl ihm ihr => grind



theorem nonEmpty_mapTree
  {t : SeqTree α σ}
  (h : WF spec t) :
    NonEmpty t → NonEmpty (mapTree spec f t) := by
  induction t with
  | empty => simp
  | leaf s x => simp [mkLeaf]
  | node2 info l r ihl ihr =>
      intro h₁
      rcases wf_node2_inv spec h with ⟨hwl, hwr, hnl, hnr, hlr, right⟩
      grind
  | node3 info l m r ihl ihm ihr =>
      intro h₁
      rcases wf_node3_inv spec h with ⟨hwl, hwr, hnl, hnr, hlr, right⟩
      grind

attribute [local grind .] height_mapTree nonEmpty_mapTree



theorem mapTree_WF
    (spec : Measure α σ)
    (f : α → α)
    {t : SeqTree α σ}
    (ht : WF spec t) :
    WF spec (mapTree spec f t) := by
  induction t with
  | empty =>
      simp [mapTree]; grind
  | leaf s x =>
      simp [mapTree]; grind
  | node2 info l r ihl ihr =>
      rcases wf_node2_inv spec ht with ⟨hwl, hwr, hnl, hnr, hlr, right⟩
      apply mkNode2_wf spec
      · exact ihl hwl
      · exact ihr hwr
      · exact nonEmpty_mapTree spec hwl hnl
      · exact nonEmpty_mapTree spec hwr hnr
      · grind only [= height_mapTree]
  | node3 info l m r ihl ihm ihr =>
      rcases wf_node3_inv spec ht with ⟨hwl, hwm, hwr, hnl, hnm, hnr, hlm, hmr, right⟩
      apply mkNode3_wf spec <;> grind

theorem size_mapTree
    (spec : Measure α σ)
    (f : α → α)
    {t : SeqTree α σ}
    (ht : WF spec t) :
    (mapTree spec f t).size = t.size := by
  induction t with
  | empty =>
      simp [mapTree]
  | leaf s x =>
      simp [mapTree]; grind [mkLeaf, size]
  | node2 info l r ihl ihr =>
    simp only [mapTree, mkNode2_size]
    grind [wf_node2_inv]
  | node3 info l m r _ _ _ =>
    simp only [mapTree, mkNode3_size]
    grind [wf_node3_inv]






end MapTree

section SplitRange

def splitRange t i n :=
  let (l, rest) := splitAt spec t i
  let (mid, r) := splitAt spec rest n
  (l, mid, r)

attribute [local grind .] splitAt_correct
theorem splitRange_correct
    (t : SeqTree α σ) (i n : Nat)
    (ht : WF spec t) :
    let (l, mid, r) := splitRange spec t i n
    toList l = (toList t).take i ∧
    toList mid = ((toList t).drop i).take n ∧
    toList r = ((toList t).drop i).drop n := by
    obtain hcorrect₁ := splitAt_correct spec t i ht
    obtain ⟨hwf₁, hwf₂⟩ := splitAt_WF spec i ht
    unfold splitRange
    rcases h₁:splitAt spec t i with ⟨l, rest⟩
    simp_all
    obtain hcorrect₂ := splitAt_correct spec rest n hwf₂
    rcases h₂:splitAt spec rest n with ⟨mid, r⟩
    simp_all

theorem splitRange_correct_right
    (t : SeqTree α σ) (i n : Nat)
    (ht : WF spec t) :
    let (_, _, r) := splitRange spec t i n
    toList r = (toList t).drop (i + n) := by
    obtain hcorrect := splitRange_correct spec t i n ht
    repeat' split at * <;> simp_all


theorem splitRange_WF
    {t : SeqTree α σ} (i n : Nat)
    (ht : WF spec t) :
    let (l, mid, r) := splitRange spec t i n
    WF spec l ∧ WF spec mid ∧ WF spec r := by
    obtain hcorrect₁ := splitAt_correct spec t i ht
    obtain ⟨hwf₁, hwf₂⟩ := splitAt_WF spec i ht
    unfold splitRange
    rcases h₁:splitAt spec t i with ⟨l, rest⟩
    simp_all
    obtain ⟨hwf₁, hwf₂⟩ := splitAt_WF spec n hwf₂
    grind

theorem size_splitRange_left
    [LawfulMeasure spec]
    {t : SeqTree α σ} (i n : Nat)
    (ht : WF spec t) :
    let (l, _, _) := splitRange spec t i n
    size l = Nat.min i (size t) := by
  grind [splitAt_WF, splitAt_correct, splitRange]

theorem size_splitRange_mid
    [LawfulMeasure spec]
    {t : SeqTree α σ} (i n : Nat)
    (ht : WF spec t) :
    let (_, mid, _) := splitRange spec t i n
    size mid = Nat.min n (size t - i) := by
  grind [splitAt_WF, splitAt_correct, splitRange]


theorem size_splitRange_right
    [LawfulMeasure spec]
    {t : SeqTree α σ} (i n : Nat)
    (ht : WF spec t) :
    let (_, _, r) := splitRange spec t i n
    size r = size t - i - n := by
  grind [splitAt_WF, splitAt_correct, splitRange]


theorem splitRange_fromList_left_toList
    [LawfulMeasure spec]
    (xs : List α) (i n : Nat) :
    (splitRange spec (fromList spec xs) i n).1.toList =
      xs.take i := by
  have h := splitRange_correct spec (fromList spec xs) i n
    (fromList_WF spec xs)
  simpa [splitRange, toList_fromList] using h.1

theorem splitRange_fromList_mid_toList
    [LawfulMeasure spec]
    (xs : List α) (i n : Nat) :
    (splitRange spec (fromList spec xs) i n).2.1.toList =
      (xs.drop i).take n := by
  have h := splitRange_correct spec (fromList spec xs) i n
    (fromList_WF spec xs)
  simpa [toList_fromList, splitRange] using h.2.1

theorem splitRange_fromList_right_toList
    [LawfulMeasure spec]
    (xs : List α) (i n : Nat) :
    (splitRange spec (fromList spec xs) i n).2.2.toList =
      (xs.drop i).drop n := by
  have h := splitRange_correct spec (fromList spec xs) i n
    (fromList_WF spec xs)
  simpa [splitRange, toList_fromList] using h.2.2


end SplitRange



section InsertAt

def insertAt t i xs :=
  let (l, r) := splitAt spec t i
  append spec (append spec l (fromList spec xs)) r


theorem insertAt_correct
    (t : SeqTree α σ) (i : Nat) (xs : List α)
    (ht : WF spec t) :
    toList (insertAt spec t i xs) =
      (toList t).take i ++ xs ++ (toList t).drop i := by
  unfold insertAt
  rcases h:splitAt spec t i with ⟨l, r⟩
  simp_all only [toList_append, toList_fromList, List.append_assoc]
  obtain hcorrect := splitAt_correct spec t i ht
  simp_all only

theorem insertAt_WF
    {t : SeqTree α σ} (i : Nat) (xs : List α)
    (ht : WF spec t) :
    WF spec (insertAt spec t i xs) := by
  unfold insertAt
  rcases h:splitAt spec t i with ⟨l, r⟩
  obtain ⟨hwf₁, hwf₂⟩ := splitAt_WF spec i ht
  obtain hwf₃ := append_WF spec hwf₁ hwf₂
  apply append_WF <;> simp_all
  apply append_WF; grind; apply fromList_WF


theorem size_insertAt
    {t : SeqTree α σ} (i : Nat) (xs : List α)
    [LawfulMeasure spec]
    (ht : WF spec t) :
    size (insertAt spec t i xs) =
      size t + xs.length := by
  unfold insertAt
  rcases h₁:splitAt spec t i with ⟨l, r⟩
  simp_all
  rw [size_append, size_append]
  obtain h₂ := size_splitAt_left spec i ht
  obtain h₃ := size_splitAt_right spec i ht
  simp_all
  rw [toList_length, toList_length, toList_fromList] <;> grind [splitAt_WF, fromList_SizeOK]
  all_goals (try grind [splitAt_WF, fromList_WF, append_WF])

end InsertAt

section DeleteRange


def deleteRange t i n :=
  let (l, _, r) := splitRange spec t i n
  append spec l r


theorem deleteRange_correct
    (t : SeqTree α σ) (i n : Nat)
    (ht : WF spec t) :
    toList (deleteRange spec t i n) =
      (toList t).take i ++ (toList t).drop (i + n) := by
  unfold deleteRange
  obtain h := splitRange_correct spec t i n ht
  rcases h:splitRange spec t i n with ⟨l, m, r⟩
  simp_all [toList_append]



theorem deleteRange_WF
    {t : SeqTree α σ} (i n : Nat)
    (ht : WF spec t) :
    WF spec (deleteRange spec t i n) := by
  unfold deleteRange
  obtain h := splitRange_WF spec i n ht
  rcases h:splitRange spec t i n with ⟨l, m, r⟩
  grind [append_WF]



theorem size_deleteRange
    [LawfulMeasure spec]
    {t : SeqTree α σ} (i n : Nat)
    (ht : WF spec t) :
    size (deleteRange spec t i n) =
      size t - Nat.min n (size t - i) := by
  unfold deleteRange
  obtain ⟨h₁, h₂, h₃⟩ := splitRange_correct spec t i n ht
  rcases h₄:splitRange spec t i n with ⟨l, m, r⟩
  unfold splitRange at *
  rcases h₄ with ⟨h₄, h₅, h₆⟩
  simp_all
  rw [size_append, size_splitAt_left, size_splitAt_right, size_splitAt_right]
  all_goals (grind [splitAt_WF, append_WF])


end DeleteRange

section UpdateRange

def updateRange
    (t : SeqTree α σ) (i n : Nat)
    (f : α → α) :
    SeqTree α σ :=
  let (l, mid, r) := splitRange spec t i n
  append spec (append spec l (mapTree spec f mid)) r

theorem updateRange_correct
    (t : SeqTree α σ) (i n : Nat)
    (f : α → α)
    (ht : WF spec t) :
    toList (updateRange spec t i n f) =
      (toList t).take i ++
      (((toList t).drop i).take n).map f ++
      (toList t).drop (i + n) := by
  unfold updateRange
  obtain h := splitRange_correct spec t i n ht
  rcases h:splitRange spec t i n with ⟨l, m, r⟩
  simp_all [toList_append, toList_mapTree]


theorem updateRange_WF
    {t : SeqTree α σ} (i n : Nat)
    (f : α → α)
    (ht : WF spec t) :
    WF spec (updateRange spec t i n f) := by
  unfold updateRange
  obtain h₁ := splitRange_WF spec i n ht
  rcases h₂:splitRange spec t i n with ⟨l, m, r⟩
  simp_all
  grind [append_WF, mapTree_WF]

theorem size_updateRange
    [LawfulMeasure spec]
    {t : SeqTree α σ} (i n : Nat)
    (f : α → α)
    (ht : WF spec t) :
    size (updateRange spec t i n f) = size t := by
  unfold updateRange
  obtain ⟨h₁, h₂, h₃⟩ := splitRange_correct spec t i n ht
  rcases h₄:splitRange spec t i n with ⟨l, m, r⟩
  unfold splitRange at *
  rcases h₄ with ⟨h₄, h₅, h₆⟩
  simp_all
  rw [size_append, size_append, size_mapTree]
  all_goals (grind [splitAt_WF, append_WF, mapTree_WF, size_splitAt_left, size_splitAt_right])

end UpdateRange


section RangeSummary



def rangeSummary :
    SeqTree α σ → Nat → Nat → σ
  | .empty, _, _ =>
      spec.empty

  | .leaf s _, i, n =>
      if n = 0 then
        spec.empty
      else if i = 0 then
        s
      else
        spec.empty

  | .node2 _ l r, i, n =>
      if n = 0 then
        spec.empty
      else if i < size l then
        let leftLen := Nat.min n (size l - i)
        let leftSum := rangeSummary l i leftLen
        let restLen := n - leftLen
        if restLen = 0 then
          leftSum
        else
          spec.append leftSum (prefixSummary spec r restLen)
      else
        rangeSummary r (i - size l) n

  | .node3 _ l m r, i, n =>
      if n = 0 then
        spec.empty
      else if i < size l then
        let leftLen := Nat.min n (size l - i)
        let leftSum := rangeSummary l i leftLen
        let rest₁ := n - leftLen
        if rest₁ = 0 then
          leftSum
        else
          let midLen := Nat.min rest₁ (size m)
          let midSum := prefixSummary spec m midLen
          let rest₂ := rest₁ - midLen
          if rest₂ = 0 then
            spec.append leftSum midSum
          else
            spec.append
              (spec.append leftSum midSum)
              (prefixSummary spec r rest₂)
      else
        let i' := i - size l
        if i' < size m then
          let midLen := Nat.min n (size m - i')
          let midSum := rangeSummary m i' midLen
          let rest := n - midLen
          if rest = 0 then
            midSum
          else
            spec.append midSum (prefixSummary spec r rest)
        else
          rangeSummary r (i' - size m) n

theorem take_drop_append_left
    (xs ys : List α) (i n : Nat)
    (hi : i ≤ xs.length) :
    ((xs ++ ys).drop i).take n =
      (xs.drop i).take (Nat.min n (xs.length - i)) ++
      ys.take (n - Nat.min n (xs.length - i)) := by
  rw [List.drop_append_of_le_length hi]
  rw [List.take_append]
  rw [List.length_drop]

  by_cases hn : n ≤ xs.length - i
  · have hmin : Nat.min n (xs.length - i) = n :=
      Nat.min_eq_left hn
    rw [hmin]
    simp [Nat.sub_eq_zero_of_le hn]

  · have hle : xs.length - i ≤ n :=
      Nat.le_of_not_ge hn
    have hmin : Nat.min n (xs.length - i) = xs.length - i :=
      Nat.min_eq_right hle
    rw [hmin]

    have htake : (xs.drop i).take n = xs.drop i := by
      apply List.take_of_length_le
      simpa [List.length_drop] using hle

    have htake_len : (xs.drop i).take (xs.length - i) = xs.drop i := by
      simpa [List.length_drop] using
        (List.take_length (l := xs.drop i))

    rw [htake, htake_len]


theorem take_drop_append_right
    (xs ys : List α) (i n : Nat)
    (hi : xs.length ≤ i) :
    ((xs ++ ys).drop i).take n =
      (ys.drop (i - xs.length)).take n := by
  rw [List.drop_append]
  rw [List.drop_eq_nil_of_le hi]
  simp

theorem take_append_min
    (xs ys : List α) (n : Nat) :
    (xs ++ ys).take n =
      xs.take (Nat.min n xs.length) ++
      ys.take (n - Nat.min n xs.length) := by
  rw [List.take_append]
  by_cases hn : n ≤ xs.length
  · have hmin : Nat.min n xs.length = n := Nat.min_eq_left hn
    rw [hmin]
    simp [Nat.sub_eq_zero_of_le hn]
  · have hle : xs.length ≤ n := Nat.le_of_not_ge hn
    have hmin : Nat.min n xs.length = xs.length := Nat.min_eq_right hle
    rw [hmin]
    have htake : xs.take n = xs := List.take_of_length_le hle
    rw [htake]
    rw [List.take_length]

attribute [local simp] summarizeList rangeSummary summarizeList_append List.take_append List.drop_append LawfulMeasure.append_left toList_length
attribute [local grind .] summarizeList rangeSummary summarizeList_append List.take_append List.drop_append LawfulMeasure.append_left toList_length
set_option maxHeartbeats 500000
theorem rangeSummary_correct
    [LawfulMeasure spec]
    (t : SeqTree α σ) (i n : Nat)
    (ht : WF spec t) :
    rangeSummary spec t i n =
      summarizeList spec (((toList t).drop i).take n) := by
  induction t generalizing i n with
  | empty =>
      simp [rangeSummary, toList, summarizeList]
  | leaf s x =>
      -- split on n = 0 and i = 0
      -- use SummaryOK from ht to rewrite s = spec.elem x
      simp only [rangeSummary]
      split
      · simp_all [summarizeList]
      · split <;> simp_all [toList];
        · cases n; omega; simp; grind [LawfulMeasure]
        · cases i; omega; simp
  | node2 info l r ihl ihr =>
      -- unpack ht into child WF and size facts
      rcases wf_node2_inv spec ht with ⟨hwl, hwr, hne_l, hne_r, hheight, hsize⟩

      unfold rangeSummary
      by_cases hn : n = 0
      · simp [hn, toList, summarizeList]

      · simp [hn]
        by_cases hi : i < size l
        · simp [hi]
          have hi_le_len : i ≤ (toList l).length := by
            grind
          rw [toList]
          rw [take_drop_append_left (toList l) (toList r) i n hi_le_len]
          split <;> simp_all
          · rw [toList_length] at * <;> try grind
          · rw [prefixSummary_correct, toList_length] at * <;> grind

        · -- range starts in right child
          have hi_ge : size l ≤ i := Nat.le_of_not_gt hi
          have hi_len : (toList l).length ≤ i := by
            grind

          simp [hi]
          rw [toList]
          rw [take_drop_append_right (toList l) (toList r) i n hi_len]

          rw [ihr (i - size l) n hwr]
          congr 2
          grind

  | node3 info l m r ihl ihm ihr =>
      -- same pattern, but use take_append_min to split the remaining prefix
      -- across m and r.
      rcases wf_node3_inv spec ht with
        ⟨hwl, hwm, hwr, hne_l, hne_m, hne_r, hlm, hmr, hsize⟩

      unfold rangeSummary
      by_cases hn : n = 0
      · simp [hn, toList, summarizeList]

      · simp [hn]
        by_cases hil : i < size l

        · -- range starts in l, may continue into m/r
          simp [hil]

          have hi_le_len : i ≤ (toList l).length := by
            grind

          rw [toList]
          repeat' split <;> simp_all <;> try grind only
          · rw [toList_length] at * <;> try grind
            norm_take_drop
            grind
          · split <;> try grind only
            rw [toList_length, prefixSummary_correct] at *
            all_goals (try grind)
            · norm_take_drop
              grind only [toList_length, = Nat.min_def]
            · rw [toList_length, toList_length, toList_length, toList_length, prefixSummary_correct, prefixSummary_correct] at *
              all_goals (try grind)
              let A := l.toList.length - i
              have hA_lt_n : A < n := by grind
              have hmin_l : Nat.min n A = A :=
                Nat.min_eq_right (Nat.le_of_lt hA_lt_n)
              have hm_lt_rest : m.toList.length < n - A := by grind
              have hmin_m :
                  Nat.min (n - Nat.min n A) m.toList.length = m.toList.length := by
                rw [hmin_l]
                exact Nat.min_eq_right (Nat.le_of_lt hm_lt_rest)
              have htake_l_min :
                  List.take (Nat.min n A) (List.drop i l.toList) =
                    List.drop i l.toList := by
                rw [hmin_l]
                simpa [A, List.length_drop] using
                  (List.take_length (l := List.drop i l.toList))
              have htake_l_n :
                  List.take n (List.drop i l.toList) =
                    List.drop i l.toList := by
                apply List.take_of_length_le
                simpa [A, List.length_drop] using Nat.le_of_lt hA_lt_n
              have htake_m_min :
                  List.take
                    (Nat.min (n - Nat.min n A) m.toList.length)
                    m.toList =
                  m.toList := by
                rw [hmin_m]
                exact List.take_length
              have htake_m_rest :
                  List.take (n - A) m.toList = m.toList := by
                apply List.take_of_length_le
                exact Nat.le_of_lt hm_lt_rest
              subst A
              rw [htake_l_min, htake_l_n, htake_m_min, htake_m_rest]
              rw [LawfulMeasure.append_assoc]
              norm_take_drop

        · -- range does not start in l
          have hil_ge : size l ≤ i := Nat.le_of_not_gt hil
          have hil_len : (toList l).length ≤ i := by
            grind

          simp [hil]

          by_cases him : i - size l < size m

          · simp [him]

            have him_len : i - l.size ≤ m.toList.length := by
              grind

            rw [toList]
            rw [List.append_assoc]
            rw [take_drop_append_right
                (l.toList) (m.toList ++ r.toList) i n hil_len]

            have hlen_l : l.toList.length = l.size := by
              grind
            rw [hlen_l]

            rw [take_drop_append_left
              (m.toList) (r.toList) (i - l.size) n him_len]

            split <;> simp_all
            · -- range stops inside m
              grind

            · -- range continues into r
              rw [prefixSummary_correct spec r
                (n - Nat.min n (m.size - (i - l.size)))]
              · grind
              · grind
              · grind
          · have him_ge : m.size ≤ i - l.size := Nat.le_of_not_gt him
            have him_len : m.toList.length ≤ i - l.size := by
              grind

            simp [him]

            rw [toList]

            -- expose the append as l ++ (m ++ r)
            conv =>
              rhs
              rw [List.append_assoc]

            rw [take_drop_append_right
              (l.toList) (m.toList ++ r.toList) i n hil_len]

            have hlen_l : l.toList.length = l.size := by
              grind
            rw [hlen_l]

            have him_ge : m.size ≤ i - l.size := Nat.le_of_not_gt him
            have him_len : m.toList.length ≤ i - l.size := by
              grind

            rw [take_drop_append_right
              (m.toList) (r.toList) (i - l.size) n him_len]

            rw [ihr (i - l.size - m.size) n hwr]

            have hlen_m : m.toList.length = m.size := by
              grind
            rw [hlen_m]

end RangeSummary


section Equiv

@[grind] structure WFTree (spec : Measure α σ) where
  tree : SeqTree α σ
  wf : WF spec tree

def WFTree.Equiv (a b : WFTree spec) : Prop :=
  a.tree.toList = b.tree.toList


instance WFTSetoid : Setoid (WFTree spec) where
  r := WFTree.Equiv spec
  iseqv := by
    constructor
    · intro a; rfl
    · intro a b h; exact h.symm
    · intro a b c h₁ h₂; exact h₁.trans h₂

abbrev SeqState (spec : Measure α σ) :=
  Quotient (WFTSetoid spec)


def SeqState.fromList
    (spec : Measure α σ)
    (xs : List α) : SeqState spec :=
  Quotient.mk _ ⟨SeqTree.fromList spec xs, fromList_WF spec xs⟩

attribute [local simp] HasEquiv.Equiv Setoid.r WFTree.Equiv instHasEquivOfSetoid
def SeqState.insertAt
    [LawfulMeasure spec]
    (s : SeqState spec) (i : Nat) (xs : List α) :
    SeqState spec :=
  Quotient.liftOn s
    (fun t : WFTree spec =>
      Quotient.mk _
        { tree := SeqTree.insertAt spec t.tree i xs
          wf := SeqTree.insertAt_WF spec i xs t.wf })
    (by
      intro a b h
      apply Quotient.sound
      simp
      rw [insertAt_correct spec a.tree i xs]
      rw [insertAt_correct spec b.tree i xs]
      rw [h]
      grind only
      grind only)

def SeqState.prefixSummary
    [LawfulMeasure spec]
    (s : SeqState spec) (i : Nat) : σ :=
  Quotient.liftOn s
    (fun t : WFTree spec =>
      SeqTree.prefixSummary spec t.tree i)
    (by
      intro a b h
      rw [prefixSummary_correct spec a.tree i]
      rw [prefixSummary_correct spec b.tree i]
      rw [h]
      all_goals grind only
      )


def SeqState.toList
    (s : SeqState spec) : List α :=
  Quotient.liftOn s
    (fun t : WFTree spec => t.tree.toList)
    (by
      intro a b h
      simpa using h)

def SeqState.size
    [LawfulMeasure spec]
    (s : SeqState spec) : Nat :=
  Quotient.liftOn s
    (fun t : WFTree spec => t.tree.size)
    (by
      intro a b h
      simp_all
      grind)

def SeqState.summary
    [LawfulMeasure spec]
    (s : SeqState spec) : σ :=
  Quotient.liftOn s
    (fun t : WFTree spec => SeqTree.summary spec t.tree)
    (by
      intro a b h
      simp_all
      grind [toList_summarize])


def SeqState.get?
    [LawfulMeasure spec]
    (s : SeqState spec) (i : Nat) : Option α :=
  Quotient.liftOn s
    (fun t : WFTree spec => SeqTree.get? t.tree i)
    (by
      intro a b h
      rw [get?_correct a.tree i]
      rw [get?_correct b.tree i]
      rw [h]
      all_goals grind only)

def SeqState.deleteRange
    [LawfulMeasure spec]
    (s : SeqState spec) (i n : Nat) :
    SeqState spec :=
  Quotient.liftOn s
    (fun t : WFTree spec =>
      Quotient.mk _
        { tree := SeqTree.deleteRange spec t.tree i n
          wf := SeqTree.deleteRange_WF spec i n t.wf })
    (by
      intro a b h
      apply Quotient.sound
      simp
      rw [deleteRange_correct spec a.tree i n]
      rw [deleteRange_correct spec b.tree i n]
      rw [h]
      all_goals grind only)


def SeqState.mapTree
    [LawfulMeasure spec]
    (s : SeqState spec) (f : α → α) :
    SeqState spec :=
  Quotient.liftOn s
    (fun t : WFTree spec =>
      Quotient.mk _
        { tree := SeqTree.mapTree spec f t.tree
          wf := SeqTree.mapTree_WF spec f t.wf })
    (by
      intro a b h
      apply Quotient.sound
      simp
      rw [toList_mapTree spec f a.tree]
      rw [toList_mapTree spec f b.tree]
      rw [h])

def SeqState.updateRange
    [LawfulMeasure spec]
    (s : SeqState spec) (i n : Nat)
    (f : α → α) :
    SeqState spec :=
  Quotient.liftOn s
    (fun t : WFTree spec =>
      Quotient.mk _
        { tree := SeqTree.updateRange spec t.tree i n f
          wf := SeqTree.updateRange_WF spec i n f t.wf })
    (by
      intro a b h
      apply Quotient.sound
      simp
      rw [updateRange_correct spec a.tree i n f]
      rw [updateRange_correct spec b.tree i n f]
      rw [h]
      all_goals grind only)

def SeqState.deleteRangeInfo
    [LawfulMeasure spec]
    (s : SeqState spec) (i n : Nat) :
    σ × σ × SeqState spec :=
  Quotient.liftOn s
    (fun t : WFTree spec =>
      let (l, mid, _) := SeqTree.splitRange spec t.tree i n
      ( SeqTree.summary spec l
      , SeqTree.summary spec mid
      , SeqState.deleteRange spec s i n ))
    (by
      intro a b h
      simp_all
      grind [splitRange_correct, toList_summarize, splitRange_WF])

def SeqState.updateRangeInfo
    [LawfulMeasure spec]
    (s : SeqState spec) (i n : Nat)
    (f : α → α) :
    σ × List α × List α × SeqState spec :=
  Quotient.liftOn s
    (fun t : WFTree spec =>
      let (l, mid, _) := SeqTree.splitRange spec t.tree i n
      let oldXs := mid.toList
      let newXs := oldXs.map f
      ( SeqTree.summary spec l
      , oldXs
      , newXs
      , SeqState.updateRange spec s i n f ))
    (by
      intro a b h
      simp_all
      grind [splitRange_correct, toList_summarize, splitRange_WF]
    )

def SeqState.append
    [LawfulMeasure spec]
    (s₁ s₂ : SeqState spec) :
    SeqState spec :=
  Quotient.liftOn s₁
    (fun t₁ : WFTree spec =>
      Quotient.liftOn s₂
        (fun t₂ : WFTree spec =>
          Quotient.mk _
            { tree := SeqTree.append spec t₁.tree t₂.tree
              wf := SeqTree.append_WF spec t₁.wf t₂.wf })
        (by
          intro b₁ b₂ h₂
          apply Quotient.sound
          simp
          rw [SeqTree.toList_append spec t₁.tree b₁.tree]
          rw [SeqTree.toList_append spec t₁.tree b₂.tree]
          rw [h₂]))
    (by
      intro a₁ a₂ h₁
      refine Quotient.inductionOn
        (q := s₂)
        (motive := fun q =>
          Quotient.liftOn q
            (fun t₂ : WFTree spec =>
              Quotient.mk (α:=WFTree spec) _
                { tree := SeqTree.append spec a₁.tree t₂.tree
                  wf := SeqTree.append_WF spec a₁.wf t₂.wf })
            (by
              intro b₁ b₂ h₂
              apply Quotient.sound
              simp
              rw [SeqTree.toList_append spec a₁.tree b₁.tree]
              rw [SeqTree.toList_append spec a₁.tree b₂.tree]
              rw [h₂])
          =
          Quotient.liftOn q
            (fun t₂ : WFTree spec =>
              Quotient.mk _
                { tree := SeqTree.append spec a₂.tree t₂.tree
                  wf := SeqTree.append_WF spec a₂.wf t₂.wf })
            (by
              intro b₁ b₂ h₂
              apply Quotient.sound
              simp
              rw [SeqTree.toList_append spec a₂.tree b₁.tree]
              rw [SeqTree.toList_append spec a₂.tree b₂.tree]
              rw [h₂]))
        ?_

      intro b
      apply Quotient.sound
      simp
      rw [SeqTree.toList_append spec a₁.tree b.tree]
      rw [SeqTree.toList_append spec a₂.tree b.tree]
      rw [h₁])


def SeqState.updateRangeWithDeltas {Δα}
    [LawfulMeasure spec]
    [Change α Δα]
    (s : SeqState spec) (i : Nat) (dxs : List Δα) :
    σ × List α × SeqState spec :=
  Quotient.liftOn s
    (fun t : WFTree spec =>
  let parts := SeqTree.splitRange spec t.tree i dxs.length
  let l := parts.1
  let mid := parts.2.1
  let r := parts.2.2

  let oldXs := mid.toList
  let newXs := oldXs.zipWith Change.patch dxs
  let mid' := SeqTree.fromList spec newXs
  let t' := SeqTree.append spec (SeqTree.append spec l mid') r

  ( SeqTree.summary spec l
  , oldXs
  , Quotient.mk _
      { tree := t'
        wf := by
          have hsplit := SeqTree.splitRange_WF spec i dxs.length t.wf
          -- hsplit already talks about parts projections
          -- after dsimp, it should give WF l, WF mid, WF r
          dsimp only [parts, l, mid, r] at hsplit ⊢

          have hwl : WF spec l := hsplit.1
          have hwm : WF spec mid := hsplit.2.1
          have hwr : WF spec r := hsplit.2.2

          dsimp only [t', mid']
          apply SeqTree.append_WF
          · apply SeqTree.append_WF
            · exact hwl
            · exact SeqTree.fromList_WF spec newXs
          · exact hwr }))
    (by
      intro a b h
      simp_all [HasEquiv.Equiv, Setoid.r, WFTree.Equiv]
      repeat' constructor
      · grind [splitRange, summary_splitAt_left]
      · grind [splitRange, splitAt_correct, splitAt_WF]
      · apply Quotient.sound
        simp_all [HasEquiv.Equiv, Setoid.r, WFTree.Equiv]
        simp [toList_append, toList_fromList]
        grind [splitRange_correct]
        )


end Equiv


syntax "wf_tree_eq" : tactic
macro_rules
| `(tactic| wf_tree_eq) => `(tactic| simp only [HasEquiv.Equiv, Setoid.r, SeqTree.WFTree.Equiv])

syntax "quotient_simp" : tactic
macro_rules
| `(tactic| quotient_simp) => `(tactic| simp only [Quotient.liftOn, Quot.liftOn, Quotient.mk])



macro "seqtree_toList" : tactic =>
  `(tactic|
    simp
      (disch := first
        | assumption
        | grind [
            SeqTree.fromList_WF,
            SeqTree.append_WF,
            SeqTree.insertAt_WF,
            SeqTree.deleteRange_WF,
            SeqTree.updateRange_WF,
            SeqTree.mapTree_WF,
            SeqTree.splitAt_WF,
            SeqTree.splitRange_WF
          ])
      only [
        SeqTree.toList_fromList,
        SeqTree.toList_append,
        SeqTree.insertAt_correct,
        SeqTree.deleteRange_correct,
        SeqTree.updateRange_correct,
        SeqTree.toList_mapTree,
        SeqTree.toList_mkLeaf,
        SeqTree.toList_mkNode2,
        SeqTree.toList_mkNode3,
        SeqTree.prefixSummary_correct,
        SeqTree.toList_summarize,
        SeqTree.splitRange_fromList_left_toList,
        SeqTree.splitRange_fromList_mid_toList,
        SeqTree.splitRange_fromList_right_toList,
        List.map_append,
        List.filter_append,
        List.append_assoc
      ])

open SeqTree in
macro "seqstate_simp" : tactic =>
  `(tactic|
    simp only [
      SeqState.prefixSummary,
      SeqState.fromList,
      SeqState.insertAt,
      SeqState.deleteRange,
      SeqState.updateRange,
      SeqState.deleteRangeInfo,
      SeqState.updateRangeInfo,
      SeqState.updateRangeWithDeltas,
      SeqState.mapTree
    ])

end SeqTree
