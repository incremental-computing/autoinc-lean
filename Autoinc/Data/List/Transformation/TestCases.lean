-- import Autoinc.Data.List.Transformation.Swap
import Autoinc.Data.List.Transformation.Change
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



@[simp] def add [ToString α] (lcl : List (ΔList α)) (pr : Option (ΔList α)) (dn : ΔNat) : List (ΔList α) :=
  -- dbg_trace s!"lcl: {lcl}, pr: {pr}, dn: {dn}"
  match lcl, pr with
  | _, none => lcl.map (fun x => x.shift dn)
  | [], some d => [d]
  | pr₁ :: ds, some pr₂ =>
    let ⟨cpr, d, offset⟩ := swap (pr₁.shift dn) pr₂
    -- dbg_trace s!"cpr: {cpr}, d: {d}, offset: {offset}"
    cpr ++ (add ds d (dn <++> offset))

@[simp] def compress[ToString α] (lcl : List (ΔList α)) : (List (ΔList α)) :=
  lcl.foldl (fun acc d => add acc (some d) (inc 0)) []

abbrev sins (n : Nat) (s : String) : ΔList Char := ins n (s.toList)

def compression_test_cases : List (String × (List (ΔList Char))) :=
  [ ("1234567", [sins 0 "abc", del 2 1, sins 1 "def", sins 5 "ghi"]),
    ("1234567", [sins 5 "abc", del 2 1]),
    ("1234567", [sins 5 "abc", del 6 2]),
    ("1234567", [sins 5 "abc", del 6 2, sins 5 "xyz"]),
    ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz"]),
    ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5]),
    ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1]),
    ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def"]),
    ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def", del 3 4]),
    ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def", del 3 4, sins 3 "ghi"]),
    ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def", del 3 4, sins 3 "ghi", del 1 2]),
    ("1234567", [sins 5 "abc", sins 6 "xyz"]),
    ("abcdef", [sins 3 "X", del 2 4, sins 2 "Y"]), -- 26. Insert, Delete spanning insert, Insert in gap
    ("abcdef", [del 0 2, del 0 2, del 0 2]),       -- 27. Cascading deletes from start
    ("abcdef", [sins 0 "1", sins 1 "2", sins 2 "3"]), -- 28. Cascading inserts at start
    ("abcdef", [sins 6 "A", sins 7 "B", sins 8 "C"]), -- 29. Cascading inserts at end
    ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def", del 3 4, sins 3 "ghi", del 1 2]), -- 30. Your complex chain
    ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz"]), -- 31. Medium chain
    ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5]), -- 32. Medium chain 2
    ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1]), -- 33. Medium chain 3
    ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def"]), -- 34. Medium chain 4
    ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def", del 3 4]), -- 35. Medium chain 5
    ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def", del 3 4, sins 3 "ghi"]), -- 36. Medium chain 6
    ("1234567", [sins 5 "abc", del 6 2, sins 6 "xyz", del 2 5, del 0 1, sins 0 "def", del 3 4, sins 3 "ghi", del 1 2]), -- 37. Medium chain 7
    ("1234567", [sins 5 "abc", sins 6 "xyz"]), -- 38. Two inserts nearby
    ("1234567", [del 2 1, del 2 1, del 2 1]), -- 39. Repeated delete same index
    ("1234567", [sins 3 "A", sins 3 "B", sins 3 "C"]), -- 40. Repeated insert same index
    ("1234567", [del 0 7, sins 0 "NEW"]),    -- 41. Clear all and replace
    ("1234567", [sins 7 "A", sins 7 "B", del 7 1]), -- 42. Insert at end x2, delete one
    ("1234567", [sins 2 "A", sins 4 "B", del 0 7]), -- 43. Insert at end x2, delete two
    ("1234567", [sins 3 "A", del 4 2, sins 2 "abcdefg"])
]



def print_compression_trace (s : List Char) (ds : List (ΔList Char)) : IO Unit := do
  let ds' := (compress ds)
  let before := s ⨁ ds
  let after := s ⨁ ds'
  IO.println s!"Before compression: {ds}"
  IO.println s!"After compression: {ds'}"
  IO.println s!""
  if before == after then
    IO.println "success\n"
  else
    IO.println "failure\n"

#eval! compression_test_cases.forM (fun (s, ds) => print_compression_trace s.toList ds)
