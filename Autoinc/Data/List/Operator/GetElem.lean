module
public import Autoinc.Operator
public import Autoinc.Monad
public import Autoinc.Lazy
public import Autoinc.Data.List.Change
public import Autoinc.Data.Nat.Change
public import Autoinc.Data.Option.Change
public import Autoinc.Data.Product.Change
namespace ΔList
namespace GetElem

structure Cache (α : Type) where
  idx : Nat
  res? : Option α
  deriving Repr

instance [Inhabited α] : Inhabited (Cache α) where
  default := ⟨0, none⟩

variable {α Δα : Type}
variable [Change α Δα] [Difference α Δα]

@[simp] def output (idx : Nat) (xs : List α) : Option α :=
  xs[idx]?

def cacheOf (idx : Nat) (xs : List α) : Cache α :=
  ⟨idx, output idx xs⟩

def getElemAfterListChange
    (xs : List α) (dx : ΔList α Δα) (idx : Nat) : Option α :=
  match dx with
  | .ins i ys =>
      if idx < i then
        xs[idx]?
      else if idx < i + ys.length then
        ys[idx - i]?
      else
        xs[idx - ys.length]?
  | .del i n =>
      if idx < i then
        xs[idx]?
      else
        xs[idx + n]?
  | .upd i dxs =>
      if idx < i then
        xs[idx]?
      else
        match dxs[idx - i]? with
        | some dx => (xs[idx]?).map (fun x => x ⨁ dx)
        | none => xs[idx]?

variable (m : Type → Type)
variable [ChangeMonad m]
variable [MonadStateOf (Cache α) m]
variable [LazyMonadStateOf (List α) m]

public def op : Operator (Nat × List α) (Option α)
    (ΔProd ΔNat (ΔList α Δα)) (ΔOption α Δα) m where
  f x := do
    let st := cacheOf x.1 x.2
    set x.2
    set st
    pure st.res?

  Δf dx := do
    let st ← getThe (Cache α)
    let xs ← getThe (List α)
    match dx with
    | ._1 dIdx =>
        let newIdx := st.idx ⨁ dIdx
        let newRes := output newIdx xs
        set ({ idx := newIdx, res? := newRes } : Cache α)
        pure (newRes ⊖ st.res?)
    | ._2 dXs =>
        let newRes := getElemAfterListChange xs dXs st.idx
        lazyModify (fun x : List α => x ⨁ dXs)
        set ({ idx := st.idx, res? := newRes } : Cache α)
        pure (newRes ⊖ st.res?)
    | ._1_2 dIdx dXs =>
        let newIdx := st.idx ⨁ dIdx
        let newRes := getElemAfterListChange xs dXs newIdx
        lazyModify (fun x : List α => x ⨁ dXs)
        set ({ idx := newIdx, res? := newRes } : Cache α)
        pure (newRes ⊖ st.res?)

omit [Difference α Δα] in
theorem getElemAfterListChange_correct
    {xs : List α} {dx : ΔList α Δα} {idx : Nat}
    (hv : xs ⊢ dx) :
    getElemAfterListChange xs dx idx = output idx (xs ⨁ dx) := by
  cases dx with
  | ins i ys =>
      simp only [getElemAfterListChange, output]
      rcases hv with hys | hi
      · simp_all [Change.patch]
      · simp only [Change.patch]
        have htake : (List.take i xs).length = i := by
          simp [List.length_take, hi]
        by_cases hidx : idx < i
        · simp [hidx, List.getElem?_append, htake]
        · by_cases hysidx : idx < i + ys.length
          · have hysidx' : idx - i < ys.length := by omega
            simp [hidx, hysidx, hysidx', List.getElem?_append, htake]
          · have hright : ys.length ≤ idx - i := by omega
            have hidx_eq : i + (idx - i - ys.length) = idx - ys.length := by omega
            simp [hidx, hysidx, hright, List.getElem?_append, htake,
              List.getElem?_drop, hidx_eq]
            omega
  | del i n =>
      simp only [getElemAfterListChange, output]
      rcases hv with hn | hi
      · simp_all [Change.patch]
      · simp only [Change.patch]
        have htake : (List.take i xs).length = i := by
          simp [List.length_take]
          omega
        by_cases hidx : idx < i
        · simp [hidx, List.getElem?_append, htake]
        · have hidx_eq : i + (idx - i) = idx := by omega
          simp [hidx, List.getElem?_append, htake, List.getElem?_drop,
            Nat.add_assoc]
          congr 1
          omega
  | upd i dxs =>
      simp only [getElemAfterListChange, output]
      rcases hv with hdxs | hv
      · simp_all [Change.patch]
      · simp only [Change.patch]
        have hlenDropTake :
            (List.take dxs.length (List.drop i xs)).length = dxs.length := by
          simp [List.length_take]
          omega
        have htake : (List.take i xs).length = i := by
          simp [List.length_take]
          omega
        by_cases hidx : idx < i
        · simp [hidx, List.getElem?_append, htake]
        · by_cases hrange : idx < i + dxs.length
          · have hsub : idx - i < dxs.length := by omega
            have hdrop_eq : i + (idx - i) = idx := by omega
            have hidxlen : idx < xs.length := by omega
            simp [hidx, hsub, List.getElem?_append, htake,
              hlenDropTake, hdrop_eq, List.getElem?_eq_getElem hidxlen]
          · have hright : dxs.length ≤ idx - i := by omega
            have hdrop_eq : i + dxs.length + (idx - i - dxs.length) = idx := by omega
            simp [hidx, hright, List.getElem?_append, htake,
              hlenDropTake, List.getElem?_drop, hdrop_eq]
            omega

omit [Difference α Δα] in
theorem output_patch_2
    {x : Nat × List α} {dXs : ΔList α Δα}
    (hv : x.2 ⊢ dXs) :
    getElemAfterListChange x.2 dXs x.1 =
      output (x ⨁ (ΔProd._2 dXs :
        ΔProd ΔNat (ΔList α Δα))).1
        (x ⨁ (ΔProd._2 dXs :
        ΔProd ΔNat (ΔList α Δα))).2 := by
  simpa using getElemAfterListChange_correct (α:=α) (Δα:=Δα)
    (xs:=x.2) (dx:=dXs) (idx:=x.1) hv

omit [Difference α Δα] in
theorem output_patch_1_2
    {x : Nat × List α} {dIdx : ΔNat} {dXs : ΔList α Δα}
    (hv : x.2 ⊢ dXs) :
    getElemAfterListChange x.2 dXs (x.1 ⨁ dIdx) =
      output (x ⨁ (ΔProd._1_2 dIdx dXs :
        ΔProd ΔNat (ΔList α Δα))).1
        (x ⨁ (ΔProd._1_2 dIdx dXs :
        ΔProd ΔNat (ΔList α Δα))).2 := by
  simpa using getElemAfterListChange_correct (α:=α) (Δα:=Δα)
    (xs:=x.2) (dx:=dXs) (idx:=x.1 ⨁ dIdx) hv

@[simp] theorem option_patch_diff (old new : Option α) :
    (match (new ⊖ old : ΔOption α Δα) with
      | ΔOption.noc => old
      | ΔOption.to_none => none
      | ΔOption.to_some t => some t
      | ΔOption.change_some dt =>
          match old with
          | none => none
          | some t => some (t ⨁ dt)) = new := by
  obtain h := Difference.diff_correct (α:=Option α) (Δα:=ΔOption α Δα)
      (old:=old) (new:=new)
  split <;> simp_all [Change.patch]
  split <;> simp_all


variable [LawfulChangeMonad m]
variable [LawfulMonadStateOf (Cache α) m]
variable [LawfulLazyMonadStateOf (List α) m]
variable [IndependentStates (Cache α) (List α) m]

open LawfulChangeMonad LawfulMonadStateOf LawfulLazyMonadStateOf

omit [LawfulMonadStateOf (Cache α) m] in
theorem setList_setCache_getList {β : Type} (xs : List α) (st : Cache α)
    (k : List α → m β) :
    (do
      set xs
      set st
      let xs' ←
        (@MonadState.get (List α) m
          (@instMonadStateOfMonadStateOf (List α) m
            (@LazyMonadStateOf.toMonadStateOf (List α) m
              (inferInstance : LazyMonadStateOf (List α) m))))
      k xs') =
    (do
      set xs
      set st
      k xs) := by
  change
    (do
      set xs
      set st
      let xs' ← (MonadStateOf.get : m (List α))
      k xs') =
    (do
      set xs
      set st
      k xs)
  simpa using
    (set_set_get₁ (m:=m) (σ₁:=List α) (σ₂:=Cache α) xs st k)


theorem valid_1
    (_hv : x ⊢ (ΔProd._1 dIdx :
        ΔProd ΔNat (ΔList α Δα))) :
    (op (α:=α) (Δα:=Δα) m).f x ⊢
      (op (α:=α) (Δα:=Δα) m).Δf (._1 dIdx) := by
  simp only [op]
  monad_simp
  cmsimp
  unfold Change.valid
  simp only [ChangeMonad.ChangeMonad.Change]
  cmsimp
  conv =>
    arg 1
    rw [setList_setCache_getList (m:=m)]
  simp [cacheOf, output]
  simp only [← bind_pure_comp, ← bind_assoc]
  apply LawfulChangeMonad.mprop_bind_const_pure
  exact Difference.diff_valid _ _

theorem valid_2
    (_hv : x ⊢ (ΔProd._2 dXs :
        ΔProd ΔNat (ΔList α Δα))) :
    (op (α:=α) (Δα:=Δα) m).f x ⊢
      (op (α:=α) (Δα:=Δα) m).Δf (._2 dXs) := by
  simp only [op]
  monad_simp
  cmsimp
  unfold Change.valid
  simp only [ChangeMonad.ChangeMonad.Change]
  cmsimp
  conv =>
    arg 1
    rw [setList_setCache_getList (m:=m)]
  simp [cacheOf]
  simp only [← bind_pure_comp, ← bind_assoc]
  apply LawfulChangeMonad.mprop_bind_const_pure
  exact Difference.diff_valid _ _

theorem valid_1_2
    (_hv : x ⊢ (ΔProd._1_2 dIdx dXs :
        ΔProd ΔNat (ΔList α Δα))) :
    (op (α:=α) (Δα:=Δα) m).f x ⊢
      (op (α:=α) (Δα:=Δα) m).Δf (._1_2 dIdx dXs) := by
  simp only [op]
  monad_simp
  cmsimp
  unfold Change.valid
  simp only [ChangeMonad.ChangeMonad.Change]
  cmsimp
  conv =>
    arg 1
    rw [setList_setCache_getList (m:=m)]
  simp [cacheOf]
  simp only [← bind_pure_comp, ← bind_assoc]
  apply LawfulChangeMonad.mprop_bind_const_pure
  exact Difference.diff_valid _ _

theorem correct_1
    (_hv : x ⊢ (ΔProd._1 dIdx :
        ΔProd ΔNat (ΔList α Δα))) :
    (op (α:=α) (Δα:=Δα) m).f
        (x ⨁ (ΔProd._1 dIdx :
          ΔProd ΔNat (ΔList α Δα))) =
      (op (α:=α) (Δα:=Δα) m).f x ⨁
        (op (α:=α) (Δα:=Δα) m).Δf (._1 dIdx) := by
  simp only [op, Change.patch]
  monad_simp
  cmsimp
  conv =>
    rhs
    rw [setList_setCache_getList (m:=m)]
  cmsimp
  simp only [← bind_assoc]
  solve_monad_eq; try simp [cacheOf, output]
  symm
  simpa [cacheOf, output, Change.patch] using
    (Difference.diff_correct (α:=Option α) (Δα:=ΔOption α Δα)
      (old:=output x.1 x.2) (new:=output (x.1 ⨁ dIdx) x.2))

theorem correct_2
    (hv : x ⊢ (ΔProd._2 dXs :
        ΔProd ΔNat (ΔList α Δα))) :
    (op (α:=α) (Δα:=Δα) m).f
        (x ⨁ (ΔProd._2 dXs :
          ΔProd ΔNat (ΔList α Δα))) =
      (op (α:=α) (Δα:=Δα) m).f x ⨁
        (op (α:=α) (Δα:=Δα) m).Δf (._2 dXs) := by
  have hvList : x.2 ⊢ dXs := ProdChange.valid_2_elim x dXs hv
  simp only [op, Change.patch]
  monad_simp
  cmsimp
  conv =>
    rhs
    rw [setList_setCache_getList (m:=m)]
  cmsimp
  have hnew := output_patch_2 (α:=α) (Δα:=Δα)
    (x:=x) (dXs:=dXs) hvList
  simp [output, Change.patch] at hnew
  simp only [← bind_assoc]
  solve_monad_eq; try simp [cacheOf, output, hnew]
  symm
  simpa [cacheOf, output, Change.patch, hnew] using
    (Difference.diff_correct (α:=Option α) (Δα:=ΔOption α Δα)
      (old:=output x.1 x.2)
      (new:=getElemAfterListChange x.2 dXs x.1))

theorem correct_1_2
    (hv : x ⊢ (ΔProd._1_2 dIdx dXs :
        ΔProd ΔNat (ΔList α Δα))) :
    (op (α:=α) (Δα:=Δα) m).f
        (x ⨁ (ΔProd._1_2 dIdx dXs :
          ΔProd ΔNat (ΔList α Δα))) =
      (op (α:=α) (Δα:=Δα) m).f x ⨁
        (op (α:=α) (Δα:=Δα) m).Δf (._1_2 dIdx dXs) := by
  have hvList : x.2 ⊢ dXs := (ProdChange.valid_1_2_elim x dIdx dXs hv).2
  simp only [op, Change.patch]
  monad_simp
  cmsimp
  conv =>
    rhs
    rw [setList_setCache_getList (m:=m)]
  cmsimp
  have hnew := output_patch_1_2 (α:=α) (Δα:=Δα)
    (x:=x) (dIdx:=dIdx) (dXs:=dXs) hvList
  simp [output, Change.patch] at hnew
  simp only [← bind_assoc]
  solve_monad_eq; try simp [cacheOf, output, hnew]
  symm
  simpa [cacheOf, output, Change.patch, hnew] using
    (Difference.diff_correct (α:=Option α) (Δα:=ΔOption α Δα)
      (old:=output x.1 x.2)
      (new:=getElemAfterListChange x.2 dXs (x.1 ⨁ dIdx)))

theorem op_valid : (op (α:=α) (Δα:=Δα) m).valid := by
  intro x dx hv
  cases dx with
  | _1 dIdx => exact valid_1 (m:=m) hv
  | _2 dXs => exact valid_2 (m:=m) hv
  | _1_2 dIdx dXs => exact valid_1_2 (m:=m) hv

theorem op_correct : (op (α:=α) (Δα:=Δα) m).correct := by
  intro x dx hv
  cases dx with
  | _1 dIdx => exact correct_1 (m:=m) hv
  | _2 dXs => exact correct_2 (m:=m) hv
  | _1_2 dIdx dXs => exact correct_1_2 (m:=m) hv

public theorem spec : (op (α:=α) (Δα:=Δα) m).spec where
  valid := op_valid m
  correct := op_correct m

abbrev get_elem?_op
    (m : Type → Type) [ChangeMonad m]
    [MonadStateOf (Cache α) m] [LazyMonadStateOf (List α) m] :=
  op (α:=α) (Δα:=Δα) m

end GetElem
end ΔList
