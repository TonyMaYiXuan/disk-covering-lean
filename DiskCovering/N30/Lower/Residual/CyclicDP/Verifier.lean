module

public import DiskCovering.N30.Lower.Residual.Interface
public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
public import DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
public import DiskCovering.N30.Lower.Residual.Frontend.CandidateExit

@[expose] public section

/-!
Unified Fixed-Skeleton Cyclic DP, Binary Partition-Tree, and Direct Physical-Price
Leaf verifiers with complete kernel-checked soundness proofs:

1. **Inherit-not-zero mother tables & sparse / transposed column deltas**
   (`applySparseDelta`, `resolvePriceTable`, `decodeColDeltas`), preserving
   unmentioned base entries verbatim and enforcing the `7 N - 5` physical slot cap.
2. **Multi-table Pareto frontier pruning** (`paretoPrune`) with exact upward
   soundness (`pareto_prune_upward_sound`: `∀ x ∈ S, ∃ y ∈ paretoPrune S, ∀ j, x[j] ≤ y[j]`).
3. **Unified Fixed-Skeleton Cyclic DP checker** (`checkFixedSkeletonDP`) covering:
   - Schema `301` (`mode ∈ {oPort, pos}`, per-vertex `g_bounds`, `e1` `2×2` max-plus
     and 6-state Eq. `(17)` `cut_ep` phase automaton, `c2` `2×2` max-plus single-`C6`
     cap in `pos` mode, inherit-not-zero mother tables; omitting inactive `m0`/`m2`
     and `oPort + c2` branches), and
   - `k = 3` Engine `0` (`c_SS = 0`, `d ∈ {2, 3, 4, 5}`) and Engine `3` (`c_SS = 1`,
     `d ∈ {3, 4}`) multi-table Pareto DP (omitting inactive Engine `1`/`2`).
4. **Binary Partition-Tree checker** (`checkPartitionTree`, `partition_tree_excluded`)
   covering `SPLIT` (all nine predicates including `PRED_POS_GE = 9`), `LEAF`,
   `EMPTY` (verified by exact reachability DP `checkEmptyObligation`), `CAND`
   (dispatched directly to `Frontend.CandidateExit.candidate_leaf_excluded`), and `K5`
   (dispatched to an explicit K5 leaf predicate without sibling module imports).
5. **Direct Physical-Price Leaf checker** (`checkPhysLeaf`, `phys_leaf_excluded`)
   covering both partition-tree `LEAF_MODE_PHYS` leaves and standalone schema-`31`
   explicit small word lists with exact physical-edge-first conservation.
-/

namespace DiskCovering.N30.Lower.Residual.CyclicDP.Verifier

open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec BoundaryDomain boundaryObj betaOfS)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec FaceDomain faceObj)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit
  (MatchesCandidateLeaf candidate_leaf_excluded)
open scoped BigOperators

/-! ### Section 1: Exact `π`-Rounding, Oracle Summation & Inherit-Not-Zero Mother Tables -/

/-- Upper-rounded integer enclosure of `(num / den) * π` at fixed-point scale `S = 2^64`. -/
def upperPiRat (num den : Int) : Int :=
  (FixedIv.mul (FixedIv.ofFrac num den) FixedIv.pi).hi

theorem upperPiRat_ge {num den : Int} (hden : den ≠ 0) :
    ((num : ℝ) / (den : ℝ)) * Real.pi ≤ (upperPiRat num den : ℝ) / (S : ℝ) := by
  unfold upperPiRat
  exact (FixedIv.mul_contains (FixedIv.ofFrac_contains hden) FixedIv.pi_contains).2

/-- Sum of raw certified upper bounds indexed by `idxs` from `bounds`. -/
def sumBoundIdxs (bounds : Array Int) : List Nat → Option Int
  | [] => some 0
  | idx :: rest =>
      if bounds.size ≤ idx then none
      else match sumBoundIdxs bounds rest with
           | none => none
           | some acc => some (bounds.getD idx 0 + acc)

theorem sumBoundIdxs_sound {bounds : Array Int} {vals : Nat → ℝ}
    (hb : ∀ idx < bounds.size, vals idx ≤ (bounds.getD idx 0 : ℝ) / (S : ℝ)) :
    ∀ {idxs : List Nat} {acc : Int},
      sumBoundIdxs bounds idxs = some acc →
      (idxs.map vals).sum ≤ (acc : ℝ) / (S : ℝ) := by
  intro idxs
  induction idxs with
  | nil =>
    intro acc h
    simp only [sumBoundIdxs, Option.some.injEq] at h
    subst h; simp
  | cons idx rest ih =>
    intro acc h
    simp only [sumBoundIdxs] at h
    by_cases hlt : bounds.size ≤ idx
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte] at h
      cases hrec : sumBoundIdxs bounds rest with
      | none => simp [hrec] at h
      | some sub =>
        simp only [hrec, Option.some.injEq] at h
        subst h
        have h1 := hb idx (Nat.lt_of_not_ge hlt)
        have h2 := ih hrec
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
        linarith

/-- Inherit-not-zero sparse delta decoder (rejects out-of-range or duplicate indices;
every unmentioned index keeps its base value verbatim). -/
def applySparseDeltaAux (seen : List Nat) (cur : Array Int) :
    List (Nat × Int) → Option (Array Int)
  | [] => some cur
  | (idx, dv) :: rest =>
      if cur.size ≤ idx || seen.contains idx then none
      else
        let cur' := cur.set! idx (cur.getD idx 0 + dv)
        applySparseDeltaAux (idx :: seen) cur' rest

def applySparseDelta (base : Array Int) (deltas : List (Nat × Int)) : Option (Array Int) :=
  applySparseDeltaAux [] base deltas

theorem applySparseDeltaAux_size :
    ∀ (deltas : List (Nat × Int)) (seen : List Nat) (cur out : Array Int),
      applySparseDeltaAux seen cur deltas = some out → out.size = cur.size := by
  intro deltas
  induction deltas with
  | nil =>
    intro seen cur out h
    simp only [applySparseDeltaAux, Option.some.injEq] at h
    subst h; rfl
  | cons p rest ih =>
    intro seen cur out h
    rcases p with ⟨idx, dv⟩
    unfold applySparseDeltaAux at h
    split at h
    · cases h
    · have hsz := ih (idx :: seen) (cur.set! idx (cur.getD idx 0 + dv)) out h
      simpa [Array.size_set!] using hsz

theorem array_set!_getD_eq {α : Type*} (a : Array α) (i j : Nat) (v d : α) :
    (a.set! i v).getD j d = if i = j ∧ i < a.size then v else a.getD j d := by
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i < a.size
    · simp [hi]
    · simp [hi]
  · simp [hij]

theorem applySparseDeltaAux_inherit :
    ∀ (deltas : List (Nat × Int)) (seen : List Nat) (cur out : Array Int) (j : Nat),
      applySparseDeltaAux seen cur deltas = some out →
      j ∉ deltas.map Prod.fst →
      out.getD j 0 = cur.getD j 0 := by
  intro deltas
  induction deltas with
  | nil =>
    intro seen cur out j h _
    simp only [applySparseDeltaAux, Option.some.injEq] at h
    subst h; rfl
  | cons p rest ih =>
    intro seen cur out j h hj
    rcases p with ⟨idx, dv⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hj
    unfold applySparseDeltaAux at h
    split at h
    · cases h
    · have hrec := ih (idx :: seen) (cur.set! idx (cur.getD idx 0 + dv)) out j h hj.2
      rw [hrec, array_set!_getD_eq]
      have hne : idx ≠ j := fun heq => hj.1 heq.symm
      simp [hne]

/-- **Inherit-Not-Zero Guarantee**: any index omitted from `deltas` inherits its exact
base value from `base` without zero-filling. -/
theorem applySparseDelta_inherit {base out : Array Int} {deltas : List (Nat × Int)} {j : Nat}
    (h : applySparseDelta base deltas = some out) (hj : j ∉ deltas.map Prod.fst) :
    out.getD j 0 = base.getD j 0 :=
  applySparseDeltaAux_inherit deltas [] base out j h hj

/-- Active `psi` boundary-phase modes in schema `301` (`0 = off`, `3 = cut_ep`). -/
inductive PsiMode where
  | off
  | cutEp
  deriving DecidableEq, Repr

/-- Shared mother price table `[L0, p0, lx0, le0, p10, p20, psi0]`. -/
structure MotherPriceTable where
  L : Int
  p : Array Int
  lx : Array Int
  le : Array Int
  p1 : Array Int
  p2 : Array Int
  psi : Array Int
  deriving DecidableEq, Repr

/-- Sparse item diff `[dL, dp, dlx, dle, dp1, dp2, dpsi]` against a shared mother table. -/
structure PriceTableDiff where
  dL : Int
  dp : List (Nat × Int)
  dlx : List (Nat × Int)
  dle : List (Nat × Int)
  dp1 : List (Nat × Int)
  dp2 : List (Nat × Int)
  dpsi : List (Nat × Int)
  deriving DecidableEq, Repr

/-- Materialized integer price table after applying sparse inherit-not-zero diffs. -/
structure PriceTable where
  L : Int
  p : Array Int
  lx : Array Int
  le : Array Int
  p1 : Array Int
  p2 : Array Int
  psi : Array Int
  deriving DecidableEq, Repr

/-- Check `psi` array shape compatibility for a mother table and sparse diff. -/
def checkPsiModeShape (psiMode : PsiMode) (m : MotherPriceTable) (d : PriceTableDiff) : Bool :=
  match psiMode with
  | .off => m.psi.isEmpty && d.dpsi.isEmpty
  | .cutEp => m.psi.size == m.p1.size

/-- Resolve a shared mother table plus sparse diff with strict shape checks. -/
def resolvePriceTable (psiMode : PsiMode) (m : MotherPriceTable) (d : PriceTableDiff) :
    Option PriceTable :=
  if m.lx.size != m.le.size || m.p1.size != m.p2.size then none
  else if !checkPsiModeShape psiMode m d then none
  else
    match applySparseDelta m.p d.dp,
          applySparseDelta m.lx d.dlx,
          applySparseDelta m.le d.dle,
          applySparseDelta m.p1 d.dp1,
          applySparseDelta m.p2 d.dp2,
          applySparseDelta m.psi d.dpsi with
    | some p', some lx', some le', some p1', some p2', some psi' =>
        some ⟨m.L + d.dL, p', lx', le', p1', p2', psi'⟩
    | _, _, _, _, _, _ => none

theorem resolvePriceTable_inherit {psiMode : PsiMode} {m : MotherPriceTable}
    {d : PriceTableDiff} {tb : PriceTable}
    (h : resolvePriceTable psiMode m d = some tb) :
    (∀ j, j ∉ d.dp.map Prod.fst → tb.p.getD j 0 = m.p.getD j 0) ∧
    (∀ j, j ∉ d.dlx.map Prod.fst → tb.lx.getD j 0 = m.lx.getD j 0) ∧
    (∀ j, j ∉ d.dle.map Prod.fst → tb.le.getD j 0 = m.le.getD j 0) ∧
    (∀ j, j ∉ d.dp1.map Prod.fst → tb.p1.getD j 0 = m.p1.getD j 0) ∧
    (∀ j, j ∉ d.dp2.map Prod.fst → tb.p2.getD j 0 = m.p2.getD j 0) ∧
    (∀ j, j ∉ d.dpsi.map Prod.fst → tb.psi.getD j 0 = m.psi.getD j 0) := by
  unfold resolvePriceTable at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hp : applySparseDelta m.p d.dp with
      | none => simp [hp] at h
      | some p' =>
        cases hlx : applySparseDelta m.lx d.dlx with
        | none => simp [hp, hlx] at h
        | some lx' =>
          cases hle : applySparseDelta m.le d.dle with
          | none => simp [hp, hlx, hle] at h
          | some le' =>
            cases hp1 : applySparseDelta m.p1 d.dp1 with
            | none => simp [hp, hlx, hle, hp1] at h
            | some p1' =>
              cases hp2 : applySparseDelta m.p2 d.dp2 with
              | none => simp [hp, hlx, hle, hp1, hp2] at h
              | some p2' =>
                cases hps : applySparseDelta m.psi d.dpsi with
                | none => simp [hp, hlx, hle, hp1, hp2, hps] at h
                | some psi' =>
                  simp only [hp, hlx, hle, hp1, hp2, hps, Option.some.injEq] at h
                  subst h
                  exact ⟨fun j hj => applySparseDelta_inherit hp hj,
                         fun j hj => applySparseDelta_inherit hlx hj,
                         fun j hj => applySparseDelta_inherit hle hj,
                         fun j hj => applySparseDelta_inherit hp1 hj,
                         fun j hj => applySparseDelta_inherit hp2 hj,
                         fun j hj => applySparseDelta_inherit hps hj⟩

/-- Enforce the `FG5` physical direct-price slot cap `nSlots ≤ 7 N - 5`. -/
def checkPhysSlotCap (nTarget nSlots : Nat) : Bool :=
  5 ≤ 7 * nTarget && nSlots ≤ 7 * nTarget - 5

/-- Cumulative prefix sums of one transposed column delta vector. -/
def prefixSumsAux (acc : Int) : List Int → List Int
  | [] => []
  | dv :: rest =>
      let acc' := acc + dv
      acc' :: prefixSumsAux acc' rest

/-- Decode transposed column deltas (`enc_mode = 1`): `colDeltas.size = nSlots`,
each column of length `nWords`, returning `nWords` slot-offset vectors. -/
def decodeColDeltas (nSlots nWords : Nat) (colDeltas : Array (Array Int)) :
    Option (Array (Array Int)) :=
  if colDeltas.size != nSlots || nWords == 0 then none
  else if !(colDeltas.toList.all fun c => c.size == nWords) then none
  else
    let cols : Array (Array Int) :=
      colDeltas.map fun c => (prefixSumsAux 0 c.toList).toArray
    some ((List.range nWords).toArray.map fun wi =>
      (List.range nSlots).toArray.map fun s => (cols.getD s #[]).getD wi 0)

/-! ### Section 2: Multi-Table Pareto Frontier & Upward Soundness -/

/-- Componentwise integer dominance relation on length-`k` vectors:
`VecLe k x y` means `x.length = k ∧ y.length = k ∧ ∀ j < k, x[j] ≤ y[j]`. -/
def VecLe (k : Nat) (x y : List Int) : Prop :=
  x.length = k ∧ y.length = k ∧ ∀ j < k, x.getD j 0 ≤ y.getD j 0

theorem vecLe_refl {k : Nat} {x : List Int} (hx : x.length = k) : VecLe k x x :=
  ⟨hx, hx, fun _ _ => le_rfl⟩

theorem vecLe_trans {k : Nat} {x y z : List Int}
    (hxy : VecLe k x y) (hyz : VecLe k y z) : VecLe k x z :=
  ⟨hxy.1, hyz.2.1, fun j hj => le_trans (hxy.2.2 j hj) (hyz.2.2 j hj)⟩

/-- Computable componentwise dominance check (`vecDom y x = true ↔ ∀ j, x[j] ≤ y[j]`). -/
def vecDom : List Int → List Int → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (b ≤ a) && vecDom as bs
  | _, _ => false

theorem vecDom_iff_vecLe :
    ∀ (y x : List Int),
      vecDom y x = true ↔ y.length = x.length ∧ ∀ j < x.length, x.getD j 0 ≤ y.getD j 0 := by
  intro y
  induction y with
  | nil =>
    intro x
    cases x with
    | nil => simp [vecDom]
    | cons _ _ => simp [vecDom]
  | cons a as ih =>
    intro x
    cases x with
    | nil => simp [vecDom]
    | cons b bs =>
      simp only [vecDom, Bool.and_eq_true, decide_eq_true_eq, List.length_cons, Nat.succ.injEq, ih]
      constructor
      · rintro ⟨hab, hlen, hrest⟩
        refine ⟨hlen, fun j hj => ?_⟩
        cases j with
        | zero => simpa using hab
        | succ j' => exact hrest j' (Nat.lt_of_succ_lt_succ hj)
      · rintro ⟨hlen, hall⟩
        refine ⟨by simpa using hall 0 (Nat.zero_lt_succ _), hlen, fun j' hj' => ?_⟩
        exact hall (j' + 1) (Nat.succ_lt_succ hj')

theorem vecDom_sound {k : Nat} {y x : List Int}
    (hy : y.length = k) (hdom : vecDom y x = true) : VecLe k x y := by
  obtain ⟨hlen, hle⟩ := (vecDom_iff_vecLe y x).mp hdom
  have hx : x.length = k := hlen.symm.trans hy
  exact ⟨hx, hy, fun j hj => hle j (hx ▸ hj)⟩

/-- Componentwise addition of two equal-length integer vectors. -/
def vecAdd : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: vecAdd as bs
  | _, _ => []

theorem vecAdd_length :
    ∀ (a b : List Int), a.length = b.length → (vecAdd a b).length = a.length := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp [vecAdd] at h ⊢
  | cons x xs ih =>
    intro b h
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [vecAdd, ih ys h]

theorem vecAdd_getD :
    ∀ (a b : List Int) (j : Nat), a.length = b.length → j < a.length →
      (vecAdd a b).getD j 0 = a.getD j 0 + b.getD j 0 := by
  intro a
  induction a with
  | nil => intro _ _ _ hj; cases hj
  | cons x xs ih =>
    intro b j hlen hj
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases j with
      | zero => simp [vecAdd]
      | succ j' =>
        simpa [vecAdd] using ih ys j' hlen (Nat.lt_of_succ_lt_succ hj)

theorem vecAdd_mono {k : Nat} {x y d : List Int}
    (hxy : VecLe k x y) (hd : d.length = k) :
    VecLe k (vecAdd x d) (vecAdd y d) := by
  have hxd : (vecAdd x d).length = k := (vecAdd_length x d (hxy.1.trans hd.symm)).trans hxy.1
  have hyd : (vecAdd y d).length = k := (vecAdd_length y d (hxy.2.1.trans hd.symm)).trans hxy.2.1
  refine ⟨hxd, hyd, fun j hj => ?_⟩
  rw [vecAdd_getD x d j (hxy.1.trans hd.symm) (hxy.1.symm ▸ hj),
      vecAdd_getD y d j (hxy.2.1.trans hd.symm) (hxy.2.1.symm ▸ hj)]
  linarith [hxy.2.2 j hj]

/-- True iff at least one coordinate of `v` is strictly negative (`min_j v[j] < 0`). -/
def vecHasNeg (v : List Int) : Bool :=
  v.any fun z => decide (z < 0)

theorem vecHasNeg_iff (v : List Int) :
    vecHasNeg v = true ↔ ∃ j < v.length, v.getD j 0 < 0 := by
  induction v with
  | nil => simp [vecHasNeg]
  | cons a rest ih =>
    simp only [vecHasNeg, List.any_cons, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (ha | hr)
      · exact ⟨0, Nat.zero_lt_succ _, by simpa using ha⟩
      · obtain ⟨j, hj, hlt⟩ := ih.mp hr
        exact ⟨j + 1, Nat.succ_lt_succ hj, by simpa using hlt⟩
    · rintro ⟨j, hj, hlt⟩
      cases j with
      | zero => exact Or.inl (by simpa using hlt)
      | succ j' => exact Or.inr (ih.mpr ⟨j', Nat.lt_of_succ_lt_succ hj, by simpa using hlt⟩)

/-- Exact minimum coordinate of a non-empty integer vector. -/
def vecMin : List Int → Option Int
  | [] => none
  | [a] => some a
  | a :: b :: rest =>
      match vecMin (b :: rest) with
      | none => some a
      | some m => some (min a m)

theorem vecMin_lt_zero_iff :
    ∀ (v : List Int), (∃ m, vecMin v = some m ∧ m < 0) ↔ vecHasNeg v = true := by
  intro v
  induction v with
  | nil => simp [vecMin, vecHasNeg]
  | cons a rest ih =>
    cases rest with
    | nil => simp [vecMin, vecHasNeg]
    | cons b tail =>
      have hne : ∃ m, vecMin (b :: tail) = some m := by
        cases h : vecMin (b :: tail) with
        | none =>
          exfalso
          cases tail <;> simp [vecMin] at h
          case cons c cs =>
            cases h2 : vecMin (c :: cs) <;> simp [h2] at h
        | some m => exact ⟨m, rfl⟩
      obtain ⟨m, hm⟩ := hne
      simp only [vecMin, hm, Option.some.injEq, exists_eq_left', min_lt_iff]
      rw [show vecHasNeg (a :: b :: tail) = (decide (a < 0) || vecHasNeg (b :: tail)) from rfl]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (ha | hmlt)
        · exact Or.inl ha
        · exact Or.inr (ih.mp ⟨m, hm, hmlt⟩)
      · rintro (ha | hr)
        · exact Or.inl ha
        · obtain ⟨m', hm', hm'lt⟩ := ih.mpr hr
          rw [hm] at hm'
          cases hm'
          exact Or.inr hm'lt

/-- Incremental Pareto-frontier insertion maintaining an exact non-dominated antichain
for any `k ≥ 1` (`O(|S|)` when `k = 1`, exact skyline when `k ∈ {2, 3}`). -/
def paretoInsert (x : List Int) (acc : List (List Int)) : List (List Int) :=
  if acc.any (fun y => vecDom y x) then acc
  else x :: acc.filter (fun z => !vecDom x z)

/-- Pure-integer multi-table Pareto dominance pruning (`k ≥ 1`). -/
def paretoPrune (S : List (List Int)) : List (List Int) :=
  S.foldl (fun acc x => paretoInsert x acc) []

theorem paretoInsert_length {k : Nat} {x : List Int} {acc : List (List Int)}
    (hx : x.length = k) (hacc : ∀ y ∈ acc, y.length = k) :
    ∀ y ∈ paretoInsert x acc, y.length = k := by
  intro y hy
  unfold paretoInsert at hy
  by_cases hdom : acc.any (fun z => vecDom z x) = true
  · simp only [hdom, ↓reduceIte] at hy
    exact hacc y hy
  · simp only [hdom, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_filter] at hy
    rcases hy with rfl | ⟨hyMem, _⟩
    · exact hx
    · exact hacc y hyMem

theorem paretoInsert_covers_new {k : Nat} {x : List Int} {acc : List (List Int)}
    (hx : x.length = k) (hacc : ∀ y ∈ acc, y.length = k) :
    ∃ y ∈ paretoInsert x acc, VecLe k x y := by
  unfold paretoInsert
  by_cases hdom : acc.any (fun z => vecDom z x) = true
  · simp only [hdom, ↓reduceIte]
    obtain ⟨y, hyMem, hyDom⟩ := List.any_eq_true.mp hdom
    exact ⟨y, hyMem, vecDom_sound (hacc y hyMem) hyDom⟩
  · simp only [hdom, Bool.false_eq_true, ↓reduceIte]
    exact ⟨x, List.mem_cons_self, vecLe_refl hx⟩

theorem paretoInsert_preserves {k : Nat} {x w : List Int} {acc : List (List Int)}
    (hx : x.length = k) (hacc : ∀ y ∈ acc, y.length = k) (hw : w ∈ acc) :
    ∃ y ∈ paretoInsert x acc, VecLe k w y := by
  unfold paretoInsert
  by_cases hdom : acc.any (fun z => vecDom z x) = true
  · simp only [hdom, ↓reduceIte]
    exact ⟨w, hw, vecLe_refl (hacc w hw)⟩
  · simp only [hdom, Bool.false_eq_true, ↓reduceIte]
    by_cases hxw : vecDom x w = true
    · exact ⟨x, List.mem_cons_self, vecDom_sound hx hxw⟩
    · have hf : vecDom x w = false := Bool.eq_false_iff.mpr hxw
      refine ⟨w, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hw, by simp [hf]⟩),
              vecLe_refl (hacc w hw)⟩

/-- **Multi-Table Pareto Pruning Upward Soundness Theorem**:
every vector `x ∈ S` of length `k` is dominated componentwise by some surviving
vector `y ∈ paretoPrune S` (`∀ j < k, x[j] ≤ y[j]`). -/
theorem pareto_prune_upward_sound (k : Nat) (S : List (List Int))
    (hLen : ∀ v ∈ S, v.length = k) :
    (∀ y ∈ paretoPrune S, y.length = k) ∧
    (∀ x ∈ S, ∃ y ∈ paretoPrune S, VecLe k x y) := by
  suffices hfold : ∀ (L acc : List (List Int)),
      (∀ v ∈ L, v.length = k) →
      (∀ y ∈ acc, y.length = k) →
      (∀ y ∈ L.foldl (fun a x => paretoInsert x a) acc, y.length = k) ∧
      (∀ w ∈ acc, ∃ y ∈ L.foldl (fun a x => paretoInsert x a) acc, VecLe k w y) ∧
      (∀ x ∈ L, ∃ y ∈ L.foldl (fun a x => paretoInsert x a) acc, VecLe k x y) by
    have h := hfold S [] hLen (fun _ h => by cases h)
    exact ⟨h.1, h.2.2⟩
  intro L
  induction L with
  | nil =>
    intro acc _ hacc
    exact ⟨hacc, fun w hw => ⟨w, hw, vecLe_refl (hacc w hw)⟩, fun _ hx => by cases hx⟩
  | cons x rest ih =>
    intro acc hL hacc
    have hx : x.length = k := hL x List.mem_cons_self
    have hrest : ∀ v ∈ rest, v.length = k := fun v hv => hL v (List.mem_cons_of_mem _ hv)
    have hacc' : ∀ y ∈ paretoInsert x acc, y.length = k := paretoInsert_length hx hacc
    obtain ⟨hOutLen, hPres, hRestCov⟩ := ih (paretoInsert x acc) hrest hacc'
    refine ⟨hOutLen, ?_, ?_⟩
    · intro w hw
      obtain ⟨y1, hy1, hwy1⟩ := paretoInsert_preserves hx hacc hw
      obtain ⟨y2, hy2, hy12⟩ := hPres y1 hy1
      exact ⟨y2, hy2, vecLe_trans hwy1 hy12⟩
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hzRest
      · obtain ⟨y1, hy1, hxy1⟩ := paretoInsert_covers_new hx hacc
        obtain ⟨y2, hy2, hy12⟩ := hPres y1 hy1
        exact ⟨y2, hy2, vecLe_trans hxy1 hy12⟩
      · exact hRestCov z hzRest

/-! ### Section 3: `e1` (`2×2` / 6-State `cut_ep` Eq. `(17)`) and `c2` (`2×2` Max-Plus) Automata -/

/-- Exact Eq. `(17)` boundary phase `(used, prox)` (`prox ∈ {0, 1, 2}`). -/
structure PsiPhase where
  used : Bool
  prox : Nat
  deriving DecidableEq, Repr, Inhabited

/-- One boundary-edge move in the `e1` automaton: `(isCut, wi, wj, nextPhase)`. -/
structure PsiMove where
  isCut : Bool
  wi : Int
  wj : Int
  next : PsiPhase
  deriving DecidableEq, Repr, Inhabited

/-- Exact 6-state Eq. `(17)` boundary-edge transition table (`psi_mode = cutEp`). -/
def edgeMoves6 (ps : PsiPhase) : List PsiMove :=
  match ps.used, ps.prox with
  | false, 0 => [⟨false, 0, 0, ⟨false, 0⟩⟩, ⟨false, 0, -1, ⟨false, 1⟩⟩]
  | false, 1 => [⟨true, 1, 1, ⟨true, 2⟩⟩]
  | false, 2 => [⟨false, -1, 0, ⟨false, 0⟩⟩]
  | true, 0  => [⟨false, 0, 0, ⟨true, 0⟩⟩, ⟨false, 0, -1, ⟨true, 1⟩⟩]
  | true, 1  => []
  | true, 2  => [⟨false, -1, 0, ⟨true, 0⟩⟩]
  | _, _     => []

/-- Collapsed 2-state `2×2` max-plus transition table (`e1 = 1, psi_mode = off`). -/
def edgeMoves2 (ps : PsiPhase) : List PsiMove :=
  match ps.used, ps.prox with
  | false, 0 => [⟨false, 0, 0, ⟨false, 0⟩⟩, ⟨true, 0, 0, ⟨true, 0⟩⟩]
  | true, 0  => [⟨false, 0, 0, ⟨true, 0⟩⟩]
  | _, _     => []

/-- Boundary-vertex `psi` incoming-outgoing balance potential encoded by `prox`:
`prox = 0 → 0`, `prox = 1 → -1` (pre-cut edge contributed `-1` to right vertex, awaiting `+1`),
`prox = 2 → +1` (cut edge contributed `+1` to right vertex, awaiting `-1`). -/
def proxCharge : Nat → Int
  | 0 => 0
  | 1 => -1
  | 2 => 1
  | _ => 0

/-- Exact per-edge Eq. `(17)` conservation invariant:
for EVERY move `m ∈ edgeMoves6 ps`:
1. `m.wi + proxCharge ps.prox = 0` (the left vertex's `psi` weights cancel to `0`!),
2. `m.wj = proxCharge m.next.prox` (the right vertex receives the exact charge expected by `m.next`!),
3. `m.isCut = true` iff `ps.used = false ∧ m.next.used = true` (`used` flips `false → true` iff cut!). -/
theorem edgeMoves6_invariant {ps : PsiPhase} {m : PsiMove} (hm : m ∈ edgeMoves6 ps) :
    m.wi + proxCharge ps.prox = 0 ∧
    m.wj = proxCharge m.next.prox ∧
    (m.isCut = true ↔ ps.used = false ∧ m.next.used = true) ∧
    (ps.used = true → m.next.used = true) := by
  rcases ps with ⟨u, p⟩
  cases u
  · match p with
    | 0 => simp [edgeMoves6] at hm; rcases hm with rfl | rfl <;> decide
    | 1 => simp [edgeMoves6] at hm; subst hm; decide
    | 2 => simp [edgeMoves6] at hm; subst hm; decide
    | _ + 3 => simp [edgeMoves6] at hm
  · match p with
    | 0 => simp [edgeMoves6] at hm; rcases hm with rfl | rfl <;> decide
    | 1 => simp [edgeMoves6] at hm
    | 2 => simp [edgeMoves6] at hm; subst hm; decide
    | _ + 3 => simp [edgeMoves6] at hm

/-- Exact Eq. `(17)` cycle conservation theorem:
along ANY sequence of `edgeMoves6` transitions from `(false, p0)` to `(true, p0)`,
the cut chord is taken **exactly once**, and the sum of `psi` weights `(wi + wj)`
around the cycle is identically `0` (in fact every vertex cancels pointwise!). -/
theorem psi_eq17_cycle_balance :
    ∀ (moves : List PsiMove) (psStart psEnd : PsiPhase),
      (∀ (i : Nat) (hi : i < moves.length),
        let cur := if i = 0 then psStart else moves[i - 1]!.next
        moves[i] ∈ edgeMoves6 cur) →
      (match moves.getLast? with | none => psStart | some m => m.next) = psEnd →
      (psStart.used = false → psEnd.used = true →
        (moves.filter fun m => m.isCut).length = 1) ∧
      (moves.map fun m => m.wi + m.wj).sum = proxCharge psEnd.prox - proxCharge psStart.prox := by
  intro moves
  induction moves with
  | nil =>
    intro psStart psEnd _ hend
    simp only [List.getLast?_nil] at hend
    subst hend
    refine ⟨?_, by simp⟩
    intro h1 h2; rw [h1] at h2; cases h2
  | cons m rest ih =>
    intro psStart psEnd hvalid hend
    have hm0 : m ∈ edgeMoves6 psStart := by
      have h := hvalid 0 (Nat.zero_lt_succ _)
      simpa using h
    obtain ⟨hwi, hwj, hcut, hmono⟩ := edgeMoves6_invariant hm0
    have hrestValid : ∀ (i : Nat) (hi : i < rest.length),
        let cur := if i = 0 then m.next else rest[i - 1]!.next
        rest[i] ∈ edgeMoves6 cur := by
      intro i hi
      have h := hvalid (i + 1) (Nat.succ_lt_succ hi)
      cases i with
      | zero => simpa using h
      | succ i' => simpa using h
    have hrestEnd : (match rest.getLast? with | none => m.next | some x => x.next) = psEnd := by
      cases rest with
      | nil => simpa using hend
      | cons r rs =>
        cases hr : (r :: rs).getLast? with
        | none => simp at hr
        | some last =>
          have hcons : (m :: r :: rs).getLast? = some last := by
            simpa [List.getLast?_cons_cons] using hr
          simpa [hcons] using hend
    obtain ⟨hCutRest, hSumRest⟩ := ih m.next psEnd hrestValid hrestEnd
    refine ⟨?_, ?_⟩
    · intro hStartF hEndT
      cases hmUsed : m.next.used with
      | false =>
        have hmCutF : m.isCut = false := by
          by_contra h
          have ht : m.isCut = true := Bool.eq_true_of_not_eq_false h
          have h2 := (hcut.mp ht).2
          rw [hmUsed] at h2; cases h2
        simp only [List.filter_cons, hmCutF, Bool.false_eq_true, ↓reduceIte]
        exact hCutRest hmUsed hEndT
      | true =>
        have hmCutT : m.isCut = true := hcut.mpr ⟨hStartF, hmUsed⟩
        -- After `m.next.used = true`, no remaining move can have `isCut = true`
        have hNoCutAfter : ∀ (L : List PsiMove) (p : PsiPhase),
            p.used = true →
            (∀ (i : Nat) (hi : i < L.length),
              let cur := if i = 0 then p else L[i - 1]!.next
              L[i] ∈ edgeMoves6 cur) →
            (L.filter fun x => x.isCut).length = 0 := by
          intro L
          induction L with
          | nil => intro _ _ _; rfl
          | cons x xs ihx =>
            intro p hp hL
            have hx0 : x ∈ edgeMoves6 p := by simpa using hL 0 (Nat.zero_lt_succ _)
            obtain ⟨_, _, hxcut, hxmono⟩ := edgeMoves6_invariant hx0
            have hxF : x.isCut = false := by
              by_contra hc
              have h1 := (hxcut.mp (Bool.eq_true_of_not_eq_false hc)).1
              rw [hp] at h1; cases h1
            simp only [List.filter_cons, hxF, Bool.false_eq_true, ↓reduceIte]
            exact ihx x.next (hxmono hp) (fun i hi => by
              have h := hL (i + 1) (Nat.succ_lt_succ hi)
              cases i <;> simpa using h)
        simp only [List.filter_cons, hmCutT, ↓reduceIte, List.length_cons]
        rw [hNoCutAfter rest m.next hmUsed hrestValid]
    · simp only [List.map_cons, List.sum_cons]
      omega

/-- Exact `2×2` max-plus conservation for a single-`C6` cap (`c2`) or `e1` flag:
any boolean-flag trace flipping `false → true` only on marked steps starts at `false`
and ends at `true` iff it contains **exactly one** marked step. -/
theorem maxplus_2x2_exact_once :
    ∀ (flags : List Bool) (start : Bool),
      (∀ (i : Nat) (hi : i < flags.length),
        flags[i] = true → (flags.take i).foldl (fun b f => b || f) start = false) →
      start = false →
      flags.foldl (fun b f => b || f) start = true →
      (flags.filter fun f => f).length = 1 := by
  intro flags
  induction flags with
  | nil => intro start _ h0 h1; simp [h0] at h1
  | cons f rest ih =>
    intro start hvalid h0 h1
    subst h0
    cases f with
    | false =>
      simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      simp only [List.foldl_cons, Bool.false_or] at h1
      apply ih false _ rfl h1
      intro i hi hfi
      have hv := hvalid (i + 1) (Nat.succ_lt_succ hi)
      simpa using hv hfi
    | true =>
      have hrestFalse : ∀ x ∈ rest, x = false := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        by_contra hne
        have ht : rest[i] = true := Bool.eq_true_of_not_eq_false hne
        have hv := hvalid (i + 1) (Nat.succ_lt_succ hi)
        have hfoldTrue : ∀ (L : List Bool), L.foldl (fun b y => b || y) true = true := by
          intro L; induction L with
          | nil => rfl
          | cons _ _ ihL => simpa using ihL
        simp only [List.take_succ_cons, List.foldl_cons, Bool.false_or, hfoldTrue,
          List.getElem_cons_succ] at hv
        exact Bool.noConfusion (hv ht)
      have hflt : rest.filter (fun y => y) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp [hrestFalse x hx]
      simp [hflt]

/-! ### Section 4: Unified Fixed-Skeleton Cyclic DP Checker (`schema=301` + `k=3` Engine `0`/`3`) -/

/-- Active role modes for schema `301` (`1 = oPort`, `3 = pos`; inactive `0`/`2` omitted). -/
inductive Schema301Mode where
  | oPort
  | pos
  deriving DecidableEq, Repr

/-- Word-letter regime for `k = 3` Engine `0`/`3`. -/
inductive RegimeKind where
  | all
  | bh
  | z
  deriving DecidableEq, Repr

/-- Unified active DP schema selector covering `schema = 301` AND `k = 3` Engine `0`/`3`
(omitting inactive `m0`/`m2`, `oPort + c2`, Engine `1`, and Engine `2`). -/
inductive DPSchemaMode where
  | schema301 (mode : Schema301Mode) (cSS : Nat) (c2Flag e1Flag : Bool)
      (psiMode : PsiMode) (noOrd00 : Bool) (gBounds : List (Nat × Nat × Nat))
  | k3Engine0 (regime : RegimeKind) (d : Nat)
  | k3Engine3 (regime : RegimeKind) (d : Nat)
  deriving DecidableEq, Repr

/-- Validate `g_bounds` entries `[(idx, lo, hi)...]` against `[0, K)` and domain bounds. -/
def validateGBoundsAux (K gLo gMaxCore gMaxTip : Nat) (earTips : List Nat) (seen : List Nat) :
    List (Nat × Nat × Nat) → Bool
  | [] => true
  | (idx, lo, hi) :: rest =>
      let isTip := earTips.contains idx
      let domLo := if isTip then max 1 gLo else gLo
      let domHi := if isTip then gMaxTip else gMaxCore
      idx < K && !seen.contains idx && domLo ≤ lo && lo ≤ hi && hi ≤ domHi &&
        validateGBoundsAux K gLo gMaxCore gMaxTip earTips (idx :: seen) rest

def validateGBounds (K gLo gMaxCore gMaxTip : Nat) (earTips : List Nat)
    (gBounds : List (Nat × Nat × Nat)) : Bool :=
  validateGBoundsAux K gLo gMaxCore gMaxTip earTips [] gBounds

/-- Pure bitmask matching position `p` and letter `g` across `exclWords`. -/
def matchBitsAt (p g : Nat) : List (List Nat) → Nat
  | [] => 0
  | w :: rest =>
      let tail := matchBitsAt p g rest
      let bit := if p < w.length && w.getD p (g + 1) == g then 1 else 0
      bit + 2 * tail

theorem matchBitsAt_testBit (p g : Nat) :
    ∀ (excl : List (List Nat)) (wi : Nat),
      (matchBitsAt p g excl).testBit wi = true ↔
        ∃ h : wi < excl.length, p < excl[wi].length ∧ excl[wi].getD p (g + 1) = g := by
  intro excl
  induction excl with
  | nil => intro wi; simp [matchBitsAt]
  | cons w rest ih =>
    intro wi
    unfold matchBitsAt
    set bit : Nat := if p < w.length && w.getD p (g + 1) == g then 1 else 0
    have hbitLt : bit < 2 := by dsimp [bit]; split <;> omega
    cases wi with
    | zero =>
      rw [Nat.testBit_zero]
      have hmod : (bit + 2 * matchBitsAt p g rest) % 2 = bit := by omega
      rw [hmod]
      dsimp [bit]
      by_cases hc : (decide (p < w.length) && (w.getD p (g + 1) == g)) = true
      · simp only [hc, ↓reduceIte, decide_eq_true_eq, true_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        exact ⟨Nat.zero_lt_succ _, hc.1, hc.2⟩
      · have hcf : (decide (p < w.length) && (w.getD p (g + 1) == g)) = false :=
          Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        constructor
        · intro h; omega
        · rintro ⟨_, h1, h2⟩
          have ht : (decide (p < w.length) && (w.getD p (g + 1) == g)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            exact ⟨h1, h2⟩
          rw [hcf] at ht; cases ht
    | succ wi' =>
      have hdiv : (bit + 2 * matchBitsAt p g rest) / 2 = matchBitsAt p g rest := by omega
      rw [Nat.testBit_succ, hdiv, ih wi']
      constructor
      · rintro ⟨h, h1, h2⟩; exact ⟨Nat.succ_lt_succ h, h1, h2⟩
      · rintro ⟨h, h1, h2⟩; exact ⟨Nat.lt_of_succ_lt_succ h, h1, h2⟩

/-- Compiled exact cyclic DP filter & transition constraints on one fixed skeleton. -/
structure DPFilterSpec where
  K : Nat
  B0 : Nat
  gLo : Nat
  gHi : Nat
  gMaxTip : Nat
  c2Flag : Bool
  e1Flag : Bool
  psiMode : PsiMode
  posLo : Array Nat
  posHi : Array Nat
  isOrd : Array Bool
  earFu : List Nat
  earFm : List Nat
  reqHasZero : Option Bool
  reqDegS5 : Option Bool
  reqNonportZ : Option Bool
  reqMaxG2 : Option Bool
  reqNoOrd00 : Option Bool
  reqNoOrd000 : Option Bool
  exclWords : List (List Nat)
  deriving DecidableEq, Repr

/-- Exact DP state vector carried around the shell cycle `t = 0 .. K - 1`. -/
structure DPState where
  localState : Nat
  bSum : Nat
  e1Used : Bool
  e1Prox : Nat
  capUsed : Bool
  earCarryG : Nat
  hasZero : Bool
  hasDegS5 : Bool
  hasNonportZ : Bool
  hasGGe3 : Bool
  ordRun : Nat
  leadOrdRun : Nat
  allOrdZero : Bool
  hasOrd00 : Bool
  hasOrd000 : Bool
  exclMask : Nat
  deriving DecidableEq, Repr

/-- Per-table M2 oracle weight description for one step or fixed central block. -/
structure TableTermSpec where
  faceIdxs : Array Nat
  bndIdxs : Array Nat
  piAngleNum : Int
  deriving DecidableEq, Repr

/-- One directed transition edge in the fixed-skeleton cyclic DP at shell step `t`.
Weights across all `kTables` are derived directly from M2-certified `faceBounds`,
`bndBounds`, and `upperPiRat`. -/
structure DPTransEdge where
  srcLocal : Nat
  dstLocal : Nat
  gCur : Nat
  gNext : Nat
  srcE1Used : Bool
  srcE1Prox : Nat
  dstE1Used : Bool
  dstE1Prox : Nat
  isCutStep : Bool
  isCapStep : Bool
  capBAdd : Nat
  earCarryG : Nat
  tableTerms : Array TableTermSpec
  deriving DecidableEq, Repr

/-- Complete fixed-skeleton cyclic DP certificate covering both `schema = 301`
and `k = 3` Engine `0`/`3` multi-table Pareto DP. -/
structure FixedSkeletonDPCert where
  schemaMode : DPSchemaMode
  nTarget : Nat
  BFull : Nat
  K : Nat
  d : Nat
  den : Int
  kTables : Nat
  filter : DPFilterSpec
  /-- Allowed starting local states `(localState, g0)`. -/
  startStates : Array (Nat × Nat)
  /-- Optional shared mother tables + per-table sparse diffs (inherit-not-zero audited). -/
  motherTables : Array MotherPriceTable
  tableDiffs : Array (Nat × PriceTableDiff)
  /-- Pre-certified M2 `FaceAndRadialOracle` face upper bounds (at scale `S`). -/
  faceBounds : Array Int
  /-- Pre-certified M2 `BoundaryOracle` ordinary & cut boundary upper bounds (at scale `S`). -/
  bndBounds : Array Int
  /-- Per-table fixed central terms (`DDD` faces + `-2(L + ∑ p_D) π`), length `kTables`. -/
  fixedTerms : Array TableTermSpec
  /-- Per-step transition edge lists `stepEdges[t]` for `t = 0 .. K - 1`. -/
  stepEdges : Array (Array DPTransEdge)
  deriving DecidableEq, Repr

/-- Evaluate one `TableTermSpec` against certified M2 `faceBounds`/`bndBounds`. -/
def evalTableTerm (den : Int) (faceBounds bndBounds : Array Int)
    (ts : TableTermSpec) : Option Int :=
  match sumBoundIdxs faceBounds ts.faceIdxs.toList,
        sumBoundIdxs bndBounds ts.bndIdxs.toList with
  | some fSum, some bSum =>
      let ang := if ts.piAngleNum == 0 then 0 else upperPiRat ts.piAngleNum den
      some (fSum + bSum + ang)
  | _, _ => none

/-- Evaluate an array of `kTables` `TableTermSpec`s into a length-`kTables` integer vector. -/
def evalTableTermsVec (den : Int) (kTables : Nat) (faceBounds bndBounds : Array Int)
    (terms : List TableTermSpec) : Option (List Int) :=
  if terms.length != kTables then none
  else
    let rec go : List TableTermSpec → Option (List Int)
      | [] => some []
      | ts :: rest =>
          match evalTableTerm den faceBounds bndBounds ts, go rest with
          | some v, some vs => some (v :: vs)
          | _, _ => none
    go terms

theorem evalTableTermsVec_length {den : Int} {kTables : Nat}
    {faceBounds bndBounds : Array Int} {terms : List TableTermSpec} {vec : List Int}
    (h : evalTableTermsVec den kTables faceBounds bndBounds terms = some vec) :
    vec.length = kTables := by
  unfold evalTableTermsVec at h
  by_cases hlen : terms.length != kTables
  · simp [hlen] at h
  · have heq : terms.length = kTables := by simpa using hlen
    simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
    suffices hgo : ∀ (L : List TableTermSpec) (out : List Int),
        evalTableTermsVec.go den faceBounds bndBounds L = some out → out.length = L.length by
      exact (hgo terms vec h).trans heq
    intro L
    induction L with
    | nil => intro out ho; simp [evalTableTermsVec.go] at ho; subst ho; rfl
    | cons ts rest ih =>
      intro out ho
      simp only [evalTableTermsVec.go] at ho
      cases h1 : evalTableTerm den faceBounds bndBounds ts with
      | none => simp [h1] at ho
      | some v =>
        cases h2 : evalTableTermsVec.go den faceBounds bndBounds rest with
        | none => simp [h1, h2] at ho
        | some vs =>
          simp only [h1, h2, Option.some.injEq] at ho
          subst ho
          simp [ih vs h2]

/-- Validate active schema guards (skipping inactive `m0`/`m2`, `oPort + c2`, Engine `1`/`2`). -/
def checkDPSchemaMode (cert : FixedSkeletonDPCert) : Bool :=
  0 < cert.den &&
  1 ≤ cert.kTables && cert.kTables ≤ 3 &&
  3 ≤ cert.K &&
  cert.filter.K == cert.K &&
  cert.filter.posLo.size == cert.K &&
  cert.filter.posHi.size == cert.K &&
  cert.filter.isOrd.size == cert.K &&
  cert.stepEdges.size == cert.K &&
  cert.fixedTerms.size == cert.kTables &&
  (match cert.schemaMode with
   | .schema301 mode cSS c2Flag e1Flag psiMode noOrd00 gBounds =>
       cert.d == 3 &&
       cert.nTarget == cert.BFull + cert.K + cert.d + (if c2Flag then 2 else 0) &&
       cert.kTables == 1 &&
       cSS ≤ 2 &&
       (!c2Flag || (mode == .pos && cSS == 0 && !e1Flag && psiMode == .off &&
         !noOrd00 && gBounds.isEmpty)) &&
       (!e1Flag || (!c2Flag && cSS ≤ 1)) &&
       (e1Flag || psiMode == .off) &&
       (!noOrd00 || (cSS == 0 && !c2Flag)) &&
       cert.filter.c2Flag == c2Flag &&
       cert.filter.e1Flag == e1Flag &&
       cert.filter.psiMode == psiMode &&
       cert.filter.B0 + (if e1Flag then 1 else 0) == cert.BFull &&
       validateGBounds cert.K cert.filter.gLo cert.filter.gHi cert.filter.gMaxTip
         cert.filter.earFm gBounds
   | .k3Engine0 _regime d =>
       2 ≤ d && d ≤ 5 && cert.d == d &&
       cert.nTarget == cert.BFull + cert.K + cert.d &&
       !cert.filter.c2Flag && !cert.filter.e1Flag &&
       cert.filter.psiMode == .off && cert.filter.B0 == cert.BFull
   | .k3Engine3 _regime d =>
       3 ≤ d && d ≤ 4 && cert.d == d &&
       cert.nTarget == cert.BFull + cert.K + cert.d &&
       !cert.filter.c2Flag && !cert.filter.e1Flag &&
       cert.filter.psiMode == .off && cert.filter.B0 == cert.BFull)

/-- Validate optional inherit-not-zero mother tables referenced by `cert.tableDiffs`. -/
def checkMotherTableDiffs (cert : FixedSkeletonDPCert) : Bool :=
  cert.tableDiffs.toList.all fun (mid, diff) =>
    mid < cert.motherTables.size &&
    match resolvePriceTable cert.filter.psiMode
        (cert.motherTables.getD mid ⟨0, #[], #[], #[], #[], #[], #[]⟩) diff with
    | some _ => true
    | none => false

/-- Check valid `e1` phase transition for one DP edge. -/
def validE1Step (e1Flag : Bool) (psiMode : PsiMode) (tr : DPTransEdge) : Bool :=
  if !e1Flag then
    !tr.srcE1Used && !tr.dstE1Used && tr.srcE1Prox == 0 && tr.dstE1Prox == 0 && !tr.isCutStep
  else match psiMode with
  | .off =>
      tr.srcE1Prox == 0 && tr.dstE1Prox == 0 &&
      ((!tr.srcE1Used && !tr.isCutStep && !tr.dstE1Used) ||
       (!tr.srcE1Used && tr.isCutStep && tr.dstE1Used) ||
       (tr.srcE1Used && !tr.isCutStep && tr.dstE1Used))
  | .cutEp =>
      tr.srcE1Prox < 3 && tr.dstE1Prox < 3 &&
      ((!tr.srcE1Used && !tr.isCutStep && !tr.dstE1Used) ||
       (!tr.srcE1Used && tr.isCutStep && tr.dstE1Used) ||
       (tr.srcE1Used && !tr.isCutStep && tr.dstE1Used))

/-- Build the initial DP state at shell position `0` for `(s0Local, g0, e1Prox0)`. -/
def initDPState (spec : DPFilterSpec) (s0Local g0 e1Prox0 : Nat) : Option DPState :=
  let lo0 := spec.posLo.getD 0 spec.gLo
  let hi0 := spec.posHi.getD 0 spec.gHi
  let o0 := spec.isOrd.getD 0 false
  if g0 < lo0 || hi0 < g0 || spec.B0 < g0 then none
  else if g0 == 0 && spec.reqNonportZ == some false && o0 then none
  else
    let trackHz := spec.reqHasZero.isSome
    let trackD5 := spec.reqDegS5.isSome
    let trackNpz := spec.reqNonportZ.isSome
    let trackHg3 := spec.reqMaxG2.isSome
    let trackOrd := spec.reqNoOrd00.isSome || spec.reqNoOrd000.isSome
    let trackEx := !spec.exclWords.isEmpty
    let ord0 : Nat := if trackOrd && g0 == 0 && o0 then 1 else 0
    let fullMask : Nat := (1 <<< spec.exclWords.length) - 1
    let m0 : Nat := if trackEx then fullMask &&& matchBitsAt 0 g0 spec.exclWords else 0
    some {
      localState := s0Local
      bSum := g0
      e1Used := false
      e1Prox := e1Prox0
      capUsed := false
      earCarryG := if spec.earFu.contains 0 then g0 else 0
      hasZero := trackHz && (g0 == 0)
      hasDegS5 := trackD5 && o0 && (g0 == 1)
      hasNonportZ := trackNpz && o0 && (g0 == 0)
      hasGGe3 := trackHg3 && (3 ≤ g0)
      ordRun := ord0
      leadOrdRun := ord0
      allOrdZero := trackOrd && (g0 == 0 && o0)
      hasOrd00 := false
      hasOrd000 := false
      exclMask := m0
    }

/-- Advance a DP state across intermediate shell step `t` (`t + 1 < K`). -/
def advanceDPState (spec : DPFilterSpec) (t : Nat) (st : DPState) (tr : DPTransEdge) :
    Option DPState :=
  if st.localState != tr.srcLocal || st.e1Used != tr.srcE1Used || st.e1Prox != tr.srcE1Prox then
    none
  else if !validE1Step spec.e1Flag spec.psiMode tr then none
  else if tr.isCapStep && (!spec.c2Flag || st.capUsed) then none
  else if !tr.isCapStep && tr.capBAdd != 0 then none
  else if tr.isCapStep && 2 * spec.gMaxTip < tr.capBAdd then none
  else if spec.earFm.contains t && tr.earCarryG != st.earCarryG then none
  else
    let pNxt := t + 1
    let gn := tr.gNext
    let loN := spec.posLo.getD pNxt spec.gLo
    let hiN := spec.posHi.getD pNxt spec.gHi
    let oi := spec.isOrd.getD pNxt false
    if gn < loN || hiN < gn then none
    else if gn == 0 && spec.reqNonportZ == some false && oi then none
    else
      let nCap := st.capUsed || tr.isCapStep
      let nbs := st.bSum + gn + tr.capBAdd
      let rem := spec.K - 2 - t
      let capRem := if spec.c2Flag && !nCap then 2 * spec.gMaxTip else 0
      if spec.B0 < nbs + rem * spec.gLo || nbs + rem * spec.gHi + capRem < spec.B0 then none
      else
        let trackHz := spec.reqHasZero.isSome
        let trackD5 := spec.reqDegS5.isSome
        let trackNpz := spec.reqNonportZ.isSome
        let trackHg3 := spec.reqMaxG2.isSome
        let trackOrd := spec.reqNoOrd00.isSome || spec.reqNoOrd000.isSome
        let trackEx := !spec.exclWords.isEmpty
        let (nor, nlor, noall, nh00, nh000) :=
          if !trackOrd then (0, 0, false, false, false)
          else if gn == 0 && oi then
            let nor' := min (st.ordRun + 1) 3
            (nor',
             if st.allOrdZero then nor' else st.leadOrdRun,
             st.allOrdZero,
             st.hasOrd00 || (2 ≤ nor'),
             st.hasOrd000 || (3 ≤ nor'))
          else
            (0, st.leadOrdRun, false, st.hasOrd00, st.hasOrd000)
        if trackOrd && spec.reqNoOrd00 == some true && 2 ≤ nor then none
        else if trackOrd && spec.reqNoOrd000 == some true && 3 ≤ nor then none
        else
          let nmm := if trackEx then st.exclMask &&& matchBitsAt pNxt gn spec.exclWords else 0
          some {
            localState := tr.dstLocal
            bSum := nbs
            e1Used := tr.dstE1Used
            e1Prox := tr.dstE1Prox
            capUsed := nCap
            earCarryG := if spec.earFu.contains pNxt then gn else if spec.earFu.contains t then st.earCarryG else 0
            hasZero := trackHz && (st.hasZero || gn == 0)
            hasDegS5 := trackD5 && (st.hasDegS5 || (oi && gn == 1))
            hasNonportZ := trackNpz && (st.hasNonportZ || (oi && gn == 0))
            hasGGe3 := trackHg3 && (st.hasGGe3 || 3 ≤ gn)
            ordRun := nor
            leadOrdRun := nlor
            allOrdZero := noall
            hasOrd00 := nh00
            hasOrd000 := nh000
            exclMask := nmm
          }

/-- Check whether a DP state + closing edge at `t = K - 1` forms a valid accepted cycle. -/
def acceptFinalDPState (spec : DPFilterSpec) (s0Local g0 e1Prox0 : Nat)
    (st : DPState) (tr : DPTransEdge) : Bool :=
  let tLast := spec.K - 1
  st.localState == tr.srcLocal &&
  tr.dstLocal == s0Local &&
  tr.gNext == g0 &&
  st.e1Used == tr.srcE1Used &&
  st.e1Prox == tr.srcE1Prox &&
  validE1Step spec.e1Flag spec.psiMode tr &&
  tr.dstE1Used == spec.e1Flag &&
  tr.dstE1Prox == e1Prox0 &&
  (!tr.isCapStep || (spec.c2Flag && !st.capUsed)) &&
  (tr.isCapStep || tr.capBAdd == 0) &&
  (!tr.isCapStep || tr.capBAdd ≤ 2 * spec.gMaxTip) &&
  (st.capUsed || tr.isCapStep) == spec.c2Flag &&
  (!spec.earFm.contains tLast || tr.earCarryG == st.earCarryG) &&
  st.bSum + tr.capBAdd == spec.B0 &&
  (spec.exclWords.isEmpty || st.exclMask == 0) &&
  (match spec.reqHasZero with | none => true | some want => st.hasZero == want) &&
  (match spec.reqDegS5 with | none => true | some want => st.hasDegS5 == want) &&
  (match spec.reqNonportZ with | none => true | some want => st.hasNonportZ == want) &&
  (match spec.reqMaxG2 with | none => true | some want => (!st.hasGGe3) == want) &&
  (let trackOrd := spec.reqNoOrd00.isSome || spec.reqNoOrd000.isSome
   if !trackOrd then true
   else
     let fh00 := if st.allOrdZero then 2 ≤ spec.K else (st.hasOrd00 || 2 ≤ st.ordRun + st.leadOrdRun)
     let fh000 := if st.allOrdZero then 3 ≤ spec.K else (st.hasOrd000 || 3 ≤ st.ordRun + st.leadOrdRun)
     (match spec.reqNoOrd00 with | none => true | some want => (!fh00) == want) &&
     (match spec.reqNoOrd000 with | none => true | some want => (!fh000) == want))

/-- Pure functional DP state-to-Pareto-frontier table (`decide +kernel` friendly). -/
abbrev Frontier := List (List Int)
abbrev DPTable := List (DPState × Frontier)

def insertDP (q : DPState) (v : List Int) : DPTable → DPTable
  | [] => [(q, [v])]
  | (k, vs) :: rest =>
      if k == q then (k, v :: vs) :: rest
      else (k, vs) :: insertDP q v rest

def pruneDP (tbl : DPTable) : DPTable :=
  tbl.map fun (q, vs) => (q, paretoPrune vs)

/-- Membership predicate `InDP tbl q v`: `v` lies in some frontier bucket for `q`. -/
def InDP (tbl : DPTable) (q : DPState) (v : List Int) : Prop :=
  ∃ vs, (q, vs) ∈ tbl ∧ v ∈ vs

theorem inDP_insertDP_self (q : DPState) (v : List Int) :
    ∀ tbl : DPTable, InDP (insertDP q v tbl) q v := by
  intro tbl
  induction tbl with
  | nil => exact ⟨[v], List.mem_cons_self, List.mem_cons_self⟩
  | cons kv rest ih =>
    rcases kv with ⟨k, vs⟩
    unfold insertDP
    by_cases hkq : k = q
    · subst hkq
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨v :: vs, List.mem_cons_self, List.mem_cons_self⟩
    · have hf : (k == q) = false := beq_false_of_ne hkq
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ws, hmem, hv⟩ := ih
      exact ⟨ws, List.mem_cons_of_mem _ hmem, hv⟩

theorem inDP_insertDP_old (q : DPState) (v : List Int) {q' : DPState} {w : List Int} :
    ∀ tbl : DPTable, InDP tbl q' w → InDP (insertDP q v tbl) q' w := by
  intro tbl
  induction tbl with
  | nil => intro h; rcases h with ⟨_, hmem, _⟩; cases hmem
  | cons kv rest ih =>
    intro h
    rcases kv with ⟨k, vs⟩
    rcases h with ⟨ws, hmem, hw⟩
    simp only [List.mem_cons] at hmem
    unfold insertDP
    by_cases hkq : k = q
    · subst hkq
      simp only [beq_self_eq_true, ↓reduceIte]
      rcases hmem with heq | hrest
      · cases heq
        exact ⟨v :: vs, List.mem_cons_self, List.mem_cons_of_mem _ hw⟩
      · exact ⟨ws, List.mem_cons_of_mem _ hrest, hw⟩
    · have hf : (k == q) = false := beq_false_of_ne hkq
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rcases hmem with heq | hrest
      · cases heq
        exact ⟨vs, List.mem_cons_self, hw⟩
      · obtain ⟨ws', hm', hw'⟩ := ih ⟨ws, hrest, hw⟩
        exact ⟨ws', List.mem_cons_of_mem _ hm', hw'⟩

theorem insertDP_length {k : Nat} {q : DPState} {v : List Int} (hv : v.length = k) :
    ∀ {tbl : DPTable},
      (∀ q' w, InDP tbl q' w → w.length = k) →
      (∀ q' w, InDP (insertDP q v tbl) q' w → w.length = k) := by
  intro tbl htbl
  induction tbl with
  | nil =>
    intro q' w hw
    rcases hw with ⟨ws, hmem, hw⟩
    simp only [insertDP, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    simp only [List.mem_singleton] at hw
    subst hw; exact hv
  | cons kv rest ih =>
    intro q' w hw
    rcases kv with ⟨key, vs⟩
    unfold insertDP at hw
    by_cases hkq : key = q
    · subst key
      simp only [beq_self_eq_true, ↓reduceIte] at hw
      rcases hw with ⟨ws, hmem, hw⟩
      simp only [List.mem_cons] at hmem
      rcases hmem with heq | hrest
      · cases heq
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hvs
        · exact hv
        · exact htbl q w ⟨vs, List.mem_cons_self, hvs⟩
      · exact htbl q' w ⟨ws, List.mem_cons_of_mem _ hrest, hw⟩
    · have hf : (key == q) = false := beq_false_of_ne hkq
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hw
      rcases hw with ⟨ws, hmem, hw⟩
      simp only [List.mem_cons] at hmem
      rcases hmem with heq | hrest
      · cases heq
        exact htbl _ w ⟨vs, List.mem_cons_self, hw⟩
      · exact ih (fun a b ⟨c, hc, hb⟩ => htbl a b ⟨c, List.mem_cons_of_mem _ hc, hb⟩) q' w ⟨ws, hrest, hw⟩

theorem pruneDP_upward_sound {k : Nat} {tbl : DPTable}
    (hLen : ∀ q w, InDP tbl q w → w.length = k) :
    (∀ q y, InDP (pruneDP tbl) q y → y.length = k) ∧
    (∀ q x, InDP tbl q x → ∃ y, InDP (pruneDP tbl) q y ∧ VecLe k x y) := by
  refine ⟨?_, ?_⟩
  · intro q y hy
    rcases hy with ⟨ws, hmem, hyw⟩
    obtain ⟨⟨q', vs⟩, hqmem, heq⟩ := List.mem_map.mp hmem
    cases heq
    have hvs : ∀ v ∈ vs, v.length = k := fun v hv => hLen q v ⟨vs, hqmem, hv⟩
    exact (pareto_prune_upward_sound k vs hvs).1 y hyw
  · intro q x hx
    rcases hx with ⟨vs, hmem, hxv⟩
    have hvs : ∀ v ∈ vs, v.length = k := fun v hv => hLen q v ⟨vs, hmem, hv⟩
    obtain ⟨y, hy, hxy⟩ := (pareto_prune_upward_sound k vs hvs).2 x hxv
    exact ⟨y, ⟨paretoPrune vs, List.mem_map.mpr ⟨(q, vs), hmem, rfl⟩, hy⟩, hxy⟩

/-- Expand one pre-weighted step `(edge, wVec)` list across a `DPTable` and Pareto-prune. -/
def stepDPTable (spec : DPFilterSpec) (t : Nat)
    (wEdges : List (DPTransEdge × List Int)) (tbl : DPTable) : DPTable :=
  let raw := tbl.foldl (fun acc (st, vs) =>
    wEdges.foldl (fun acc2 (tr, wv) =>
      match advanceDPState spec t st tr with
      | none => acc2
      | some st' =>
          vs.foldl (fun acc3 v => insertDP st' (vecAdd v wv) acc3) acc2) acc) []
  pruneDP raw

theorem stepDPTable_upward_sound {spec : DPFilterSpec} {t k : Nat}
    {wEdges : List (DPTransEdge × List Int)} {tbl : DPTable}
    (hTblLen : ∀ q w, InDP tbl q w → w.length = k)
    (hEdgeLen : ∀ ew ∈ wEdges, ew.2.length = k) :
    (∀ q y, InDP (stepDPTable spec t wEdges tbl) q y → y.length = k) ∧
    (∀ {st st' : DPState} {tr : DPTransEdge} {wv x : List Int},
      InDP tbl st x →
      (tr, wv) ∈ wEdges →
      advanceDPState spec t st tr = some st' →
      ∃ y, InDP (stepDPTable spec t wEdges tbl) st' y ∧ VecLe k (vecAdd x wv) y) := by
  -- Helper lemmas for nested foldl monotonicity and length preservation
  have hInsList : ∀ (vs : List (List Int)) (st' : DPState) (wv : List Int) (init : DPTable),
      (∀ v ∈ vs, v.length = k) → wv.length = k →
      (∀ q w, InDP init q w → w.length = k) →
      let out := vs.foldl (fun acc v => insertDP st' (vecAdd v wv) acc) init
      (∀ q w, InDP out q w → w.length = k) ∧
      (∀ q w, InDP init q w → InDP out q w) ∧
      (∀ v ∈ vs, InDP out st' (vecAdd v wv)) := by
    intro vs st' wv
    induction vs with
    | nil => intro init _ _ hinit; exact ⟨hinit, fun _ _ h => h, fun _ h => by cases h⟩
    | cons v rest ih =>
      intro init hvs hwv hinit
      have hvLen : (vecAdd v wv).length = k :=
        (vecAdd_length v wv ((hvs v List.mem_cons_self).trans hwv.symm)).trans
          (hvs v List.mem_cons_self)
      have h1Len := insertDP_length (q := st') hvLen hinit
      obtain ⟨hLenOut, hOldOut, hRestOut⟩ :=
        ih (insertDP st' (vecAdd v wv) init)
          (fun u hu => hvs u (List.mem_cons_of_mem _ hu)) hwv h1Len
      refine ⟨hLenOut, fun q w hw => hOldOut q w (inDP_insertDP_old st' _ init hw), ?_⟩
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | huRest
      · exact hOldOut st' _ (inDP_insertDP_self st' _ init)
      · exact hRestOut u huRest
  have hEdgeFold : ∀ (E : List (DPTransEdge × List Int)) (st : DPState)
      (vs : List (List Int)) (init : DPTable),
      (∀ ew ∈ E, ew.2.length = k) → (∀ v ∈ vs, v.length = k) →
      (∀ q w, InDP init q w → w.length = k) →
      let out := E.foldl (fun acc2 (tr, wv) =>
        match advanceDPState spec t st tr with
        | none => acc2
        | some st' => vs.foldl (fun acc3 v => insertDP st' (vecAdd v wv) acc3) acc2) init
      (∀ q w, InDP out q w → w.length = k) ∧
      (∀ q w, InDP init q w → InDP out q w) ∧
      (∀ {tr wv st' v}, (tr, wv) ∈ E → advanceDPState spec t st tr = some st' → v ∈ vs →
        InDP out st' (vecAdd v wv)) := by
    intro E st vs
    induction E with
    | nil =>
      intro init _ _ hinit
      exact ⟨hinit, fun _ _ h => h, fun h => by cases h⟩
    | cons ew rest ih =>
      intro init hE hvs hinit
      rcases ew with ⟨tr0, wv0⟩
      have hwv0 : wv0.length = k := hE (tr0, wv0) List.mem_cons_self
      have hrestE : ∀ e ∈ rest, e.2.length = k := fun e he => hE e (List.mem_cons_of_mem _ he)
      cases hadv : advanceDPState spec t st tr0 with
      | none =>
        simp only [List.foldl_cons, hadv]
        obtain ⟨hL, hO, hC⟩ := ih init hrestE hvs hinit
        refine ⟨hL, hO, ?_⟩
        intro tr wv st' v hmem hadv' hv
        simp only [List.mem_cons] at hmem
        rcases hmem with heq | hrm
        · cases heq; rw [hadv] at hadv'; cases hadv'
        · exact hC hrm hadv' hv
      | some st0 =>
        simp only [List.foldl_cons, hadv]
        obtain ⟨hL1, hO1, hC1⟩ := hInsList vs st0 wv0 init hvs hwv0 hinit
        obtain ⟨hL2, hO2, hC2⟩ := ih _ hrestE hvs hL1
        refine ⟨hL2, fun q w hw => hO2 q w (hO1 q w hw), ?_⟩
        intro tr wv st' v hmem hadv' hv
        simp only [List.mem_cons] at hmem
        rcases hmem with heq | hrm
        · cases heq; rw [hadv] at hadv'; cases hadv'
          exact hO2 st0 _ (hC1 v hv)
        · exact hC2 hrm hadv' hv
  have hTblFold : ∀ (T : DPTable) (init : DPTable),
      (∀ q w, InDP T q w → w.length = k) →
      (∀ q w, InDP init q w → w.length = k) →
      let out := T.foldl (fun acc (st, vs) =>
        wEdges.foldl (fun acc2 (tr, wv) =>
          match advanceDPState spec t st tr with
          | none => acc2
          | some st' =>
              vs.foldl (fun acc3 v => insertDP st' (vecAdd v wv) acc3) acc2) acc) init
      (∀ q w, InDP out q w → w.length = k) ∧
      (∀ q w, InDP init q w → InDP out q w) ∧
      (∀ {st st' tr wv x}, InDP T st x → (tr, wv) ∈ wEdges →
        advanceDPState spec t st tr = some st' → InDP out st' (vecAdd x wv)) := by
    intro T
    induction T with
    | nil =>
      intro init _ hinit
      exact ⟨hinit, fun _ _ h => h, fun h => by rcases h with ⟨_, hm, _⟩; cases hm⟩
    | cons sv rest ih =>
      intro init hT hinit
      rcases sv with ⟨st0, vs0⟩
      have hvs0 : ∀ v ∈ vs0, v.length = k := fun v hv => hT st0 v ⟨vs0, List.mem_cons_self, hv⟩
      have hrestT : ∀ q w, InDP rest q w → w.length = k :=
        fun q w ⟨ws, hm, hw⟩ => hT q w ⟨ws, List.mem_cons_of_mem _ hm, hw⟩
      obtain ⟨hL1, hO1, hC1⟩ := hEdgeFold wEdges st0 vs0 init hEdgeLen hvs0 hinit
      obtain ⟨hL2, hO2, hC2⟩ := ih _ hrestT hL1
      refine ⟨hL2, fun q w hw => hO2 q w (hO1 q w hw), ?_⟩
      intro st st' tr wv x hx htr hadv
      rcases hx with ⟨ws, hm, hxw⟩
      simp only [List.mem_cons] at hm
      rcases hm with heq | hrm
      · cases heq
        exact hO2 st' _ (hC1 htr hadv hxw)
      · exact hC2 ⟨ws, hrm, hxw⟩ htr hadv
  obtain ⟨hRawLen, _, hRawCov⟩ :=
    hTblFold tbl [] hTblLen (fun _ _ ⟨_, hm, _⟩ => by cases hm)
  obtain ⟨hPrunedLen, hPrunedCov⟩ := pruneDP_upward_sound hRawLen
  exact ⟨hPrunedLen, fun hx htr hadv => hPrunedCov _ _ (hRawCov hx htr hadv)⟩

/-- Evaluate all transition edges at step `t` against M2 bounds. -/
def preweightStepEdges (cert : FixedSkeletonDPCert) (t : Nat) :
    Option (List (DPTransEdge × List Int)) :=
  let rec go : List DPTransEdge → Option (List (DPTransEdge × List Int))
    | [] => some []
    | tr :: rest =>
        match evalTableTermsVec cert.den cert.kTables cert.faceBounds cert.bndBounds
                tr.tableTerms.toList,
              go rest with
        | some wv, some pairs => some ((tr, wv) :: pairs)
        | _, _ => none
  go (cert.stepEdges.getD t #[]).toList

theorem preweightStepEdges_sound {cert : FixedSkeletonDPCert} {t : Nat}
    {wEdges : List (DPTransEdge × List Int)}
    (h : preweightStepEdges cert t = some wEdges) :
    (∀ ew ∈ wEdges, ew.2.length = cert.kTables) ∧
    (∀ tr ∈ (cert.stepEdges.getD t #[]).toList,
      ∃ wv, (tr, wv) ∈ wEdges ∧
        evalTableTermsVec cert.den cert.kTables cert.faceBounds cert.bndBounds
          tr.tableTerms.toList = some wv) := by
  unfold preweightStepEdges at h
  suffices hgo : ∀ (L : List DPTransEdge) (out : List (DPTransEdge × List Int)),
      preweightStepEdges.go cert L = some out →
      (∀ ew ∈ out, ew.2.length = cert.kTables) ∧
      (∀ tr ∈ L, ∃ wv, (tr, wv) ∈ out ∧
        evalTableTermsVec cert.den cert.kTables cert.faceBounds cert.bndBounds
          tr.tableTerms.toList = some wv) by
    exact hgo _ _ h
  intro L
  induction L with
  | nil =>
    intro out ho
    simp only [preweightStepEdges.go, Option.some.injEq] at ho
    subst ho
    exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | cons tr rest ih =>
    intro out ho
    simp only [preweightStepEdges.go] at ho
    cases hw : evalTableTermsVec cert.den cert.kTables cert.faceBounds cert.bndBounds
        tr.tableTerms.toList with
    | none => simp [hw] at ho
    | some wv =>
      cases hr : preweightStepEdges.go cert rest with
      | none => simp [hw, hr] at ho
      | some pairs =>
        simp only [hw, hr, Option.some.injEq] at ho
        subst ho
        obtain ⟨hL, hC⟩ := ih pairs hr
        refine ⟨?_, ?_⟩
        · intro ew hew
          simp only [List.mem_cons] at hew
          rcases hew with rfl | hm
          · exact evalTableTermsVec_length hw
          · exact hL ew hm
        · intro tr' hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hm
          · exact ⟨wv, List.mem_cons_self, hw⟩
          · obtain ⟨wv', hm', hev'⟩ := hC tr' hm
            exact ⟨wv', List.mem_cons_of_mem _ hm', hev'⟩

/-- Run steps `0 .. K - 2` of the cyclic DP from initial table `tbl0`, returning `tbl_{K-1}`. -/
def runDPIntermediate (cert : FixedSkeletonDPCert)
    (allWEdges : Array (List (DPTransEdge × List Int))) :
    Nat → DPTable → DPTable
  | 0, tbl => tbl
  | steps + 1, tbl =>
      let prev := runDPIntermediate cert allWEdges steps tbl
      stepDPTable cert.filter steps (allWEdges.getD steps []) prev

/-- Preweight all `K` step edge arrays (`0 .. K - 1`). -/
def preweightAllSteps (cert : FixedSkeletonDPCert) :
    Option (Array (List (DPTransEdge × List Int))) :=
  let rec go (t : Nat) : Option (List (List (DPTransEdge × List Int))) :=
    match t with
    | 0 => some []
    | t' + 1 =>
        match go t', preweightStepEdges cert t' with
        | some acc, some cur => some (acc ++ [cur])
        | _, _ => none
  (go cert.K).map List.toArray

theorem preweightAllSteps_sound {cert : FixedSkeletonDPCert}
    {allWEdges : Array (List (DPTransEdge × List Int))}
    (h : preweightAllSteps cert = some allWEdges) :
    allWEdges.size = cert.K ∧
    ∀ t < cert.K, preweightStepEdges cert t = some (allWEdges.getD t []) := by
  unfold preweightAllSteps at h
  cases hgo : preweightAllSteps.go cert cert.K with
  | none => simp [hgo] at h
  | some lst =>
    simp only [hgo, Option.map_some, Option.some.injEq] at h
    subst h
    suffices hrec : ∀ (n : Nat) (L : List (List (DPTransEdge × List Int))),
        preweightAllSteps.go cert n = some L →
        L.length = n ∧ ∀ t < n, preweightStepEdges cert t = some (L.getD t []) by
      obtain ⟨hlen, hget⟩ := hrec cert.K lst hgo
      refine ⟨by simpa using hlen, fun t ht => ?_⟩
      have hg := hget t ht
      have htl : t < lst.length := by omega
      have heq : lst.toArray.getD t [] = lst.getD t [] := by
        simp [Array.getD, List.getD, htl]
      rwa [heq]
    intro n
    induction n with
    | zero =>
      intro L hL
      simp only [preweightAllSteps.go, Option.some.injEq] at hL
      subst hL; exact ⟨rfl, fun _ ht => nomatch ht⟩
    | succ n' ih =>
      intro L hL
      simp only [preweightAllSteps.go] at hL
      cases h1 : preweightAllSteps.go cert n' with
      | none => simp [h1] at hL
      | some acc =>
        cases h2 : preweightStepEdges cert n' with
        | none => simp [h1, h2] at hL
        | some cur =>
          simp only [h1, h2, Option.some.injEq] at hL
          subst hL
          obtain ⟨haccLen, haccGet⟩ := ih acc h1
          refine ⟨by simp [haccLen], fun t ht => ?_⟩
          by_cases htn : t < n'
          · have hlt : t < acc.length := by omega
            have hlt2 : t < (acc ++ [cur]).length := by simp; omega
            have heq : (acc ++ [cur]).getD t [] = acc.getD t [] := by
              simp only [List.getD, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt2,
                Option.getD_some, List.getElem_append_left hlt]
            rw [heq]; exact haccGet t htn
          · have hteq : t = n' := by omega
            subst hteq
            have heq : (acc ++ [cur]).getD t [] = cur := by
              simp [List.getD, haccLen]
            rw [heq]; exact h2

/-- Check closing step `t = K - 1` for a single start choice `(s0Local, g0, e1Prox0)`:
every vector reaching an accepted final cycle has `vecHasNeg = true` (`min_j < 0`). -/
def checkSingleStartDP (cert : FixedSkeletonDPCert) (fixedVec : List Int)
    (allWEdges : Array (List (DPTransEdge × List Int)))
    (s0Local g0 e1Prox0 : Nat) : Bool :=
  match initDPState cert.filter s0Local g0 e1Prox0 with
  | none => true
  | some st0 =>
      let tblLast := runDPIntermediate cert allWEdges (cert.K - 1) [(st0, [fixedVec])]
      let lastEdges := allWEdges.getD (cert.K - 1) []
      tblLast.all fun (st, vs) =>
        lastEdges.all fun (tr, wv) =>
          if acceptFinalDPState cert.filter s0Local g0 e1Prox0 st tr then
            vs.all fun v => vecHasNeg (vecAdd v wv)
          else true

/-- **Unified Fixed-Skeleton Cyclic DP Verifier** (`schema = 301` AND `k = 3` Engine `0`/`3`). -/
def checkFixedSkeletonDP (cert : FixedSkeletonDPCert) : Bool :=
  checkDPSchemaMode cert &&
  checkMotherTableDiffs cert &&
  match evalTableTermsVec cert.den cert.kTables cert.faceBounds cert.bndBounds
          cert.fixedTerms.toList,
        preweightAllSteps cert with
  | some fixedVec, some allWEdges =>
      let proxOpts : List Nat :=
        if cert.filter.e1Flag && cert.filter.psiMode == .cutEp then [0, 1, 2] else [0]
      cert.startStates.toList.all fun (s0Local, g0) =>
        proxOpts.all fun p0 =>
          checkSingleStartDP cert fixedVec allWEdges s0Local g0 p0
  | _, _ => false

/-! ### Section 4B: Real Semantics, M2 Oracle Bridge & `fixed_skeleton_dp_excluded` -/

noncomputable section

/-- Soundness of M2-certified face and boundary upper-bound arrays. -/
structure K3OracleValid (faceBounds bndBounds : Array Int)
    (faceVal bndVal : Nat → ℝ) : Prop where
  face_le : ∀ idx < faceBounds.size,
    faceVal idx ≤ (faceBounds.getD idx 0 : ℝ) / (S : ℝ)
  bnd_le : ∀ idx < bndBounds.size,
    bndVal idx ≤ (bndBounds.getD idx 0 : ℝ) / (S : ℝ)

/-- Direct constructor of `K3OracleValid` from M2 `FaceSpec`/`faceObj` and
`BoundarySpec`/`boundaryObj` (covering both ordinary `C_ij` and `e1` `D_cut` edges). -/
theorem k3OracleValid_of_m2_oracles {faceBounds bndBounds : Array Int}
    {faceVal bndVal : Nat → ℝ}
    (faceSpec : Nat → FaceSpec) (bndSpec : Nat → BoundarySpec)
    (hFace : ∀ idx < faceBounds.size,
      ∃ ρ t0 t1 t2, FaceDomain (faceSpec idx).ordered ρ t0 t1 t2 ∧
        faceVal idx ≤ faceObj (faceSpec idx) ρ t0 t1 t2 ∧
        faceObj (faceSpec idx) ρ t0 t1 t2 ≤ (faceBounds.getD idx 0 : ℝ) / (S : ℝ))
    (hBnd : ∀ idx < bndBounds.size,
      ∃ si sj d etaI, BoundaryDomain (bndSpec idx) si sj d etaI ∧
        bndVal idx ≤ boundaryObj (bndSpec idx) si sj
          (betaOfS ((bndSpec idx).qNum / (bndSpec idx).qDen) si)
          (betaOfS ((bndSpec idx).qNum / (bndSpec idx).qDen) sj) d etaI ∧
        boundaryObj (bndSpec idx) si sj
          (betaOfS ((bndSpec idx).qNum / (bndSpec idx).qDen) si)
          (betaOfS ((bndSpec idx).qNum / (bndSpec idx).qDen) sj) d etaI ≤
          (bndBounds.getD idx 0 : ℝ) / (S : ℝ)) :
    K3OracleValid faceBounds bndBounds faceVal bndVal where
  face_le idx hlt := by
    obtain ⟨_, _, _, _, _, h1, h2⟩ := hFace idx hlt; exact h1.trans h2
  bnd_le idx hlt := by
    obtain ⟨_, _, _, _, _, h1, h2⟩ := hBnd idx hlt; exact h1.trans h2

/-- Real-valued evaluation of one `TableTermSpec` against M2-bounded `faceVal`/`bndVal`. -/
def evalTableTermReal (den : Int) (faceVal bndVal : Nat → ℝ) (ts : TableTermSpec) : ℝ :=
  (ts.faceIdxs.toList.map faceVal).sum +
  (ts.bndIdxs.toList.map bndVal).sum +
  (if ts.piAngleNum == 0 then 0 else ((ts.piAngleNum : ℝ) / (den : ℝ)) * Real.pi)

theorem evalTableTermReal_le {den : Int} {faceBounds bndBounds : Array Int}
    {faceVal bndVal : Nat → ℝ} {ts : TableTermSpec} {v : Int}
    (hden : den ≠ 0)
    (horacle : K3OracleValid faceBounds bndBounds faceVal bndVal)
    (heval : evalTableTerm den faceBounds bndBounds ts = some v) :
    evalTableTermReal den faceVal bndVal ts ≤ (v : ℝ) / (S : ℝ) := by
  unfold evalTableTerm at heval
  cases hf : sumBoundIdxs faceBounds ts.faceIdxs.toList with
  | none => simp [hf] at heval
  | some fSum =>
    cases hb : sumBoundIdxs bndBounds ts.bndIdxs.toList with
    | none => simp [hf, hb] at heval
    | some bSum =>
      simp only [hf, hb, Option.some.injEq] at heval
      subst heval
      have hfLe := sumBoundIdxs_sound horacle.face_le hf
      have hbLe := sumBoundIdxs_sound horacle.bnd_le hb
      have hangLe :
          (if ts.piAngleNum == 0 then 0 else ((ts.piAngleNum : ℝ) / (den : ℝ)) * Real.pi) ≤
          (if ts.piAngleNum == 0 then (0 : ℝ) else (upperPiRat ts.piAngleNum den : ℝ)) / (S : ℝ) := by
        by_cases hz : ts.piAngleNum == 0
        · simp [hz]
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]
          exact upperPiRat_ge hden
      unfold evalTableTermReal
      push_cast
      repeat rw [add_div]
      linarith

theorem evalTableTermsVec_getD_le {den : Int} {kTables : Nat}
    {faceBounds bndBounds : Array Int} {faceVal bndVal : Nat → ℝ}
    {terms : List TableTermSpec} {vec : List Int}
    (hden : den ≠ 0)
    (horacle : K3OracleValid faceBounds bndBounds faceVal bndVal)
    (heval : evalTableTermsVec den kTables faceBounds bndBounds terms = some vec) :
    ∀ j < kTables,
      evalTableTermReal den faceVal bndVal (terms.getD j ⟨#[], #[], 0⟩) ≤
        (vec.getD j 0 : ℝ) / (S : ℝ) := by
  unfold evalTableTermsVec at heval
  by_cases hlen : terms.length != kTables
  · simp [hlen] at heval
  · have hEqLen : terms.length = kTables := by simpa using hlen
    simp only [hlen, Bool.false_eq_true, ↓reduceIte] at heval
    suffices hgo : ∀ (L : List TableTermSpec) (out : List Int),
        evalTableTermsVec.go den faceBounds bndBounds L = some out →
        ∀ j < L.length,
          evalTableTermReal den faceVal bndVal (L.getD j ⟨#[], #[], 0⟩) ≤
            (out.getD j 0 : ℝ) / (S : ℝ) by
      intro j hj
      exact hgo terms vec heval j (hEqLen.symm ▸ hj)
    intro L
    induction L with
    | nil => intro out _ j hj; cases hj
    | cons ts rest ih =>
      intro out ho j hj
      simp only [evalTableTermsVec.go] at ho
      cases h1 : evalTableTerm den faceBounds bndBounds ts with
      | none => simp [h1] at ho
      | some v =>
        cases h2 : evalTableTermsVec.go den faceBounds bndBounds rest with
        | none => simp [h1, h2] at ho
        | some vs =>
          simp only [h1, h2, Option.some.injEq] at ho
          subst ho
          cases j with
          | zero => simpa using evalTableTermReal_le hden horacle h1
          | succ j' => simpa using ih vs h2 j' (Nat.lt_of_succ_lt_succ hj)

/-- Oracle-backed physical realization of a closed cyclic path against a
`FixedSkeletonDPCert`:
- M2-oracle-valid `faceVal, bndVal`,
- Valid starting state `(s0Local, g0) ∈ cert.startStates` and initial `e1` phase `e1Prox0`,
- Exact length-`K` sequence of transition edges `cycleSteps` (`cycleSteps[t] ∈ cert.stepEdges[t]`)
  tracing DP states `st_0 → st_1 → ... → st_{K-1}` and accepted at the closing edge `t = K - 1`,
- Physical telescoping: for EVERY pricing table `j < cert.kTables`, the real-valued
  cycle sum across `fixedTerms[j]` and all `cycleSteps[t].tableTerms[j]` is `≥ 0`. -/
structure FixedSkeletonDPRealization (cert : FixedSkeletonDPCert) where
  faceVal : Nat → ℝ
  bndVal : Nat → ℝ
  oracle : K3OracleValid cert.faceBounds cert.bndBounds faceVal bndVal
  s0Local : Nat
  g0 : Nat
  e1Prox0 : Nat
  hStartMem : (s0Local, g0) ∈ cert.startStates.toList
  hProxMem : e1Prox0 ∈ (if cert.filter.e1Flag && cert.filter.psiMode == .cutEp then [0, 1, 2] else [0])
  cycleSteps : List DPTransEdge
  hKPos : 0 < cert.K
  hLen : cycleSteps.length = cert.K
  hStepMem : ∀ (t : Nat) (ht : t < cert.K),
    cycleSteps[t]'(by omega) ∈ (cert.stepEdges.getD t #[]).toList
  states : List DPState
  hStatesLen : states.length = cert.K
  hInit : initDPState cert.filter s0Local g0 e1Prox0 = some (states[0]'(by omega))
  hAdvance : ∀ (t : Nat) (ht : t + 1 < cert.K),
    advanceDPState cert.filter t (states[t]'(by omega)) (cycleSteps[t]'(by omega)) =
      some (states[t + 1]'(by omega))
  hAccept : acceptFinalDPState cert.filter s0Local g0 e1Prox0
    (states[cert.K - 1]'(by omega))
    (cycleSteps[cert.K - 1]'(by omega)) = true
  telescoping : ∀ j < cert.kTables,
    0 ≤ evalTableTermReal cert.den faceVal bndVal (cert.fixedTerms.getD j ⟨#[], #[], 0⟩) +
      (cycleSteps.map fun tr =>
        evalTableTermReal cert.den faceVal bndVal (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum

/-- **Master Fixed-Skeleton Cyclic DP Exclusion Theorem** (`schema = 301` + `k = 3` Engine `0`/`3`):
if `checkFixedSkeletonDP cert = true`, then no oracle-backed `FixedSkeletonDPRealization cert`
can exist. Uses multi-table Pareto upward soundness (`pareto_prune_upward_sound`) inductively
across all `K` cyclic steps. -/
theorem fixed_skeleton_dp_excluded {cert : FixedSkeletonDPCert}
    (hchk : checkFixedSkeletonDP cert = true)
    (real : FixedSkeletonDPRealization cert) : False := by
  unfold checkFixedSkeletonDP at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hSchema, _hMothers⟩, hBody⟩ := hchk
  unfold checkDPSchemaMode at hSchema
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSchema
  rcases hSchema with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdenPos, _⟩, _⟩, hK3⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hdenNe : cert.den ≠ 0 := ne_of_gt hdenPos
  have hStepsLen : real.cycleSteps.length = cert.K := real.hLen
  have hStLen : real.states.length = cert.K := real.hStatesLen
  have hArrGetD : ∀ (a : Array TableTermSpec) (j : Nat) (d : TableTermSpec),
      a.getD j d = a.toList.getD j d := fun a j d => by
    by_cases hj : j < a.size <;> simp [Array.getD, List.getD, hj]
  cases hFix : evalTableTermsVec cert.den cert.kTables cert.faceBounds cert.bndBounds
      cert.fixedTerms.toList with
  | none => simp [hFix] at hBody
  | some fixedVec =>
    cases hAllW : preweightAllSteps cert with
    | none => simp [hFix, hAllW] at hBody
    | some allWEdges =>
      simp only [hFix, hAllW] at hBody
      have hStartAll := List.all_eq_true.mp hBody (real.s0Local, real.g0) real.hStartMem
      have hProx : real.e1Prox0 ∈
          (if cert.filter.e1Flag = true ∧ (cert.filter.psiMode == .cutEp) = true then [0, 1, 2] else [0]) := by
        simpa [Bool.and_eq_true] using real.hProxMem
      have hSingleOk := List.all_eq_true.mp hStartAll real.e1Prox0 hProx
      obtain ⟨_, hPreAt⟩ := preweightAllSteps_sound hAllW
      have hFixLen : fixedVec.length = cert.kTables := evalTableTermsVec_length hFix
      -- Unfold `checkSingleStartDP` using `real.hInit`
      unfold checkSingleStartDP at hSingleOk
      have h0Lt : 0 < real.states.length := by omega
      rw [real.hInit] at hSingleOk
      set st0 := real.states[0]'h0Lt
      -- Prefix-sum helper for the integer cycle vector across the first `m` steps
      have hStepW : ∀ (t : Nat) (ht : t < cert.K),
          ∃ wv,
            (real.cycleSteps[t]'(by omega), wv) ∈ allWEdges.getD t [] ∧
            evalTableTermsVec cert.den cert.kTables cert.faceBounds cert.bndBounds
              (real.cycleSteps[t]'(by omega)).tableTerms.toList = some wv ∧
            wv.length = cert.kTables := by
        intro t ht
        obtain ⟨hELen, hECov⟩ := preweightStepEdges_sound (hPreAt t ht)
        obtain ⟨wv, hmem, hev⟩ := hECov _ (real.hStepMem t ht)
        exact ⟨wv, hmem, hev, hELen _ hmem⟩
      -- Prove upward-covering invariant for `m ≤ cert.K - 1`:
      -- there exists `y` in `runDPIntermediate cert allWEdges m [(st0, [fixedVec])]`
      -- at state `real.states[m]` dominating the accumulated real sums on all `kTables`.
      suffices hInv : ∀ (m : Nat) (hm : m ≤ cert.K - 1),
          (∀ q w, InDP (runDPIntermediate cert allWEdges m [(st0, [fixedVec])]) q w →
            w.length = cert.kTables) ∧
          ∃ y,
            InDP (runDPIntermediate cert allWEdges m [(st0, [fixedVec])])
              (real.states[m]'(by omega)) y ∧
            y.length = cert.kTables ∧
            ∀ j < cert.kTables,
              evalTableTermReal cert.den real.faceVal real.bndVal
                  (cert.fixedTerms.getD j ⟨#[], #[], 0⟩) +
                ((real.cycleSteps.take m).map fun tr =>
                  evalTableTermReal cert.den real.faceVal real.bndVal
                    (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum ≤
                (y.getD j 0 : ℝ) / (S : ℝ) by
        obtain ⟨_, yLast, hyIn, hyLen, hyDom⟩ := hInv (cert.K - 1) le_rfl
        have hLastLt : cert.K - 1 < cert.K := by omega
        obtain ⟨wvLast, hwvMem, hwvEval, hwvLen⟩ := hStepW (cert.K - 1) hLastLt
        rcases hyIn with ⟨vsLast, hvsMem, hyMem⟩
        have h1 := List.all_eq_true.mp hSingleOk
          (real.states[cert.K - 1]'(by omega), vsLast) hvsMem
        have h2 := List.all_eq_true.mp h1 (real.cycleSteps[cert.K - 1]'(by omega), wvLast) hwvMem
        simp only [real.hAccept, ↓reduceIte] at h2
        have hNeg := List.all_eq_true.mp h2 yLast hyMem
        obtain ⟨j, hjLt, hjNeg⟩ := (vecHasNeg_iff (vecAdd yLast wvLast)).mp hNeg
        have hjK : j < cert.kTables := by
          have hlen := vecAdd_length yLast wvLast (hyLen.trans hwvLen.symm)
          omega
        have hAddGet : (vecAdd yLast wvLast).getD j 0 = yLast.getD j 0 + wvLast.getD j 0 :=
          vecAdd_getD yLast wvLast j (hyLen.trans hwvLen.symm) (hyLen.symm ▸ hjK)
        rw [hAddGet] at hjNeg
        have hLastRealLe :
            evalTableTermReal cert.den real.faceVal real.bndVal
              ((real.cycleSteps[cert.K - 1]'(by omega)).tableTerms.getD j ⟨#[], #[], 0⟩) ≤
            (wvLast.getD j 0 : ℝ) / (S : ℝ) := by
          rw [hArrGetD]
          exact evalTableTermsVec_getD_le hdenNe real.oracle hwvEval j hjK
        have hSplitSteps :
            real.cycleSteps =
              real.cycleSteps.take (cert.K - 1) ++ [real.cycleSteps[cert.K - 1]'(by omega)] := by
          have hEq : cert.K - 1 + 1 = real.cycleSteps.length := by omega
          have h1 := List.take_succ_eq_append_getElem (l := real.cycleSteps)
            (i := cert.K - 1) (by omega)
          rw [hEq, List.take_length] at h1
          exact h1
        have hTel := real.telescoping j hjK
        rw [hSplitSteps, List.map_append, List.sum_append] at hTel
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hTel
        have hDomJ := hyDom j hjK
        have hSumNeg : ((yLast.getD j 0 + wvLast.getD j 0 : Int) : ℝ) / (S : ℝ) < 0 :=
          div_neg_of_neg_of_pos (by exact_mod_cast hjNeg) S_pos_real
        rw [Int.cast_add, add_div] at hSumNeg
        linarith
      -- Induction on `m ≤ cert.K - 1`
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨?_, fixedVec, ⟨[fixedVec], List.mem_cons_self, List.mem_cons_self⟩, hFixLen, ?_⟩
        · intro q w hw
          rcases hw with ⟨ws, hmem, hw⟩
          simp only [runDPIntermediate, List.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, rfl⟩
          simp only [List.mem_singleton] at hw
          subst hw; exact hFixLen
        · intro j hj
          simp only [List.take_zero, List.map_nil, List.sum_nil, add_zero]
          rw [hArrGetD]
          exact evalTableTermsVec_getD_le hdenNe real.oracle hFix j hj
      | succ m' ih =>
        intro hm
        have hm' : m' ≤ cert.K - 1 := Nat.le_of_succ_le hm
        obtain ⟨hPrevLen, yPrev, hyPrevIn, hyPrevLen, hyPrevDom⟩ := ih hm'
        have hm'Lt : m' < cert.K := by omega
        have hm'Step : m' + 1 < cert.K := by omega
        obtain ⟨hStepELen, _⟩ := preweightStepEdges_sound (hPreAt m' hm'Lt)
        obtain ⟨wv, hwvMem, hwvEval, hwvLen⟩ := hStepW m' hm'Lt
        obtain ⟨hNextLen, hStepCov⟩ := stepDPTable_upward_sound
          (spec := cert.filter) (t := m') hPrevLen hStepELen
        obtain ⟨yNext, hyNextIn, hVecLe⟩ :=
          hStepCov hyPrevIn hwvMem (real.hAdvance m' hm'Step)
        refine ⟨hNextLen, yNext, hyNextIn, hVecLe.2.1, ?_⟩
        intro j hj
        have hTake :
            real.cycleSteps.take (m' + 1) =
              real.cycleSteps.take m' ++ [real.cycleSteps[m']'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        rw [hTake, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hDomPrev := hyPrevDom j hj
        have hStepRealLe :
            evalTableTermReal cert.den real.faceVal real.bndVal
              ((real.cycleSteps[m']'(by omega)).tableTerms.getD j ⟨#[], #[], 0⟩) ≤
            (wv.getD j 0 : ℝ) / (S : ℝ) := by
          rw [hArrGetD]
          exact evalTableTermsVec_getD_le hdenNe real.oracle hwvEval j hj
        have hAddGet : (vecAdd yPrev wv).getD j 0 = yPrev.getD j 0 + wv.getD j 0 :=
          vecAdd_getD yPrev wv j (hyPrevLen.trans hwvLen.symm) (hyPrevLen.symm ▸ hj)
        have hLeInt : yPrev.getD j 0 + wv.getD j 0 ≤ yNext.getD j 0 := by
          rw [← hAddGet]; exact hVecLe.2.2 j hj
        have hLeReal : ((yPrev.getD j 0 : ℝ) + (wv.getD j 0 : ℝ)) / (S : ℝ) ≤
            (yNext.getD j 0 : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hLeInt) S_pos_real.le
        rw [add_div] at hLeReal
        linarith

end

/-! ### Section 5: Binary Partition-Tree Checker (`SPLIT` incl. `PRED_POS_GE = 9`, `LEAF`, `EMPTY`, `CAND`, `K5`) -/

/-- All nine pure combinatorial word/skeleton predicates for binary partition trees,
including `posGe` (`PRED_POS_GE = 9`: `w[pos] ≥ thr`). -/
inductive WordPred where
  | hasZero                                -- PRED_HAS_ZERO = 1
  | degS5                                  -- PRED_DEGS5 = 2
  | hasNonportZ                            -- PRED_HAS_NONPORT_Z = 3
  | br1MaxG2                               -- PRED_BR1_MAXG2 = 4
  | noOrd00                                -- PRED_NO_ORDINARY_00 = 5
  | noOrd000                               -- PRED_NO_ORDINARY_000 = 6
  | skInSet (sids : List Nat)              -- PRED_SK_IN_SET = 7
  | wordInSet (words : List (List Nat))    -- PRED_WORD_IN_SET = 8
  | posGe (pos thr : Nat)                  -- PRED_POS_GE = 9
  deriving DecidableEq, Repr

/-- Exact cyclic predicate evaluation for `WordPred` on `(hShell, sid, word)`. -/
def evalWordPred (pred : WordPred) (hShell : Array Nat) (sid : Nat) (word : List Nat) : Bool :=
  let K := word.length
  match pred with
  | .hasZero => word.contains 0
  | .degS5 =>
      (List.range K).any fun i => hShell.getD i 0 == 3 && word.getD i 0 == 1
  | .hasNonportZ =>
      (List.range K).any fun i => hShell.getD i 0 == 3 && word.getD i 0 == 0
  | .br1MaxG2 =>
      word.all fun g => g ≤ 2
  | .noOrd00 =>
      if K == 0 then true
      else !(List.range K).any fun i =>
        let j := (i + 1) % K
        word.getD i 1 == 0 && word.getD j 1 == 0 &&
          hShell.getD i 0 == 3 && hShell.getD j 0 == 3
  | .noOrd000 =>
      if K == 0 then true
      else !(List.range K).any fun i =>
        let j := (i + 1) % K
        let k := (i + 2) % K
        word.getD i 1 == 0 && word.getD j 1 == 0 && word.getD k 1 == 0 &&
          hShell.getD i 0 == 3 && hShell.getD j 0 == 3 && hShell.getD k 0 == 3
  | .skInSet sids => sids.contains sid
  | .wordInSet words => words.contains word
  | .posGe pos thr => thr ≤ word.getD pos 0

/-- Binary partition tree supporting `SPLIT` (`0`), `LEAF` (`1`), `EMPTY` (`2`),
`CAND` (`3`, dispatching to `Frontend.CandidateExit`), and `K5` (`4`, dispatching to an
explicit K5 leaf predicate without importing sibling `HermitianObstruction`). -/
inductive PartitionTree where
  | split (pred : WordPred) (childTrue : PartitionTree) (childFalse : PartitionTree)
  | leaf (leafId : Nat)
  | empty
  | cand
  | k5
  deriving DecidableEq, Repr

/-- Minimal combinatorial metadata of one fixed skeleton for partition-tree evaluation. -/
structure SkelMeta where
  sid : Nat
  hShell : Array Nat
  earTips : List Nat
  deriving DecidableEq, Repr

/-- Root combinatorial domain of a `k = 3` partition-tree bundle. -/
structure DomainSpec where
  nTarget : Nat
  B : Nat
  K : Nat
  d : Nat
  gMax : Nat
  regime : RegimeKind
  cSS : Nat
  sids : List Nat
  deriving DecidableEq, Repr

/-- Base domain membership for a pair `(sid, word)`. -/
def wordInBaseDomain (dom : DomainSpec) (sk : SkelMeta) (sid : Nat) (word : List Nat) : Bool :=
  dom.sids.contains sid &&
  sk.sid == sid &&
  sk.hShell.size == dom.K &&
  word.length == dom.K &&
  word.sum == dom.B &&
  word.all (fun g => g ≤ dom.gMax) &&
  sk.earTips.all (fun fm => 1 ≤ word.getD fm 0) &&
  (match dom.regime with
   | .all => true
   | .bh => !word.contains 0
   | .z => word.contains 0)

/-- Leaf tag distinguishing active leaves from `EMPTY`, `CAND`, and `K5` exemptions. -/
inductive LeafKind where
  | active (leafId : Nat)
  | empty
  | cand
  | k5
  deriving DecidableEq, Repr

/-- One compiled partition-tree leaf obligation `(kind, sids, pathConstraints, k5ExclWords)`. -/
structure LeafObligation where
  kind : LeafKind
  sids : List Nat
  constraints : List (WordPred × Bool)
  k5ExclWords : List (List Nat)
  deriving DecidableEq, Repr

/-- Membership of `(sid, word)` in a `LeafObligation`. -/
def wordInObligation (dom : DomainSpec) (sk : SkelMeta) (sid : Nat) (word : List Nat)
    (ob : LeafObligation) : Bool :=
  wordInBaseDomain dom sk sid word &&
  ob.sids.contains sid &&
  ob.constraints.all fun (pred, want) => evalWordPred pred sk.hShell sid word == want

/-- Check strict monotonicity of a sorted unique `Nat` list inside `allowed`. -/
def checkStrictSortedIn (allowed : List Nat) : List Nat → Bool
  | [] => false
  | [x] => allowed.contains x
  | x :: y :: rest => allowed.contains x && x < y && checkStrictSortedIn allowed (y :: rest)

/-- Check strict lexicographic ordering on word lists. -/
def lexLt : List Nat → List Nat → Bool
  | [], _ :: _ => true
  | x :: xs, y :: ys => if x < y then true else if x == y then lexLt xs ys else false
  | _, _ => false

def checkValidWordList (K B gMax : Nat) : List (List Nat) → Bool
  | [] => false
  | [w] => w.length == K && w.sum == B && w.all (fun g => g ≤ gMax)
  | w1 :: w2 :: rest =>
      w1.length == K && w1.sum == B && w1.all (fun g => g ≤ gMax) &&
        lexLt w1 w2 && checkValidWordList K B gMax (w2 :: rest)

/-- Validate a `WordPred` parameter against `dom`. -/
def checkPredValid (dom : DomainSpec) : WordPred → Bool
  | .hasZero | .degS5 | .hasNonportZ | .br1MaxG2 | .noOrd00 | .noOrd000 => true
  | .skInSet sids => checkStrictSortedIn dom.sids sids
  | .wordInSet words => checkValidWordList dom.K dom.B dom.gMax words
  | .posGe pos thr => pos < dom.K && 1 ≤ thr && thr ≤ dom.gMax

/-- Exclusion cap constants: `≤ 60` for non-K5 words, `≤ 500` (`< 512`) ONLY for `NODE_K5`. -/
def exclCapNonK5 : Nat := 60
def exclCapK5 : Nat := 500

/-- Enforce the asymmetric exclusion cap (`≤ 60` non-K5, `≤ 500` K5). -/
def checkExclCaps (excl k5Excl : List (List Nat)) : Bool :=
  let nonK5 := (excl.filter fun w => !k5Excl.contains w).length
  let hasK5 := excl.any fun w => k5Excl.contains w
  nonK5 ≤ exclCapNonK5 && excl.length ≤ (if hasK5 then exclCapK5 else exclCapNonK5)

/-- Helper recording K5-excluded words along the false branch of a `wordInSet` split. -/
def nextK5Excl (childT : PartitionTree) (ws k5Excl : List (List Nat)) : List (List Nat) :=
  match childT with
  | .k5 => ws ++ k5Excl
  | _ => k5Excl

/-- Walk a `PartitionTree`, checking binary completeness, parameter validity,
and `PRED_WORD_IN_SET = true` guards on `CAND` and `K5` leaves, returning all
leaf obligations in deterministic pre-order. -/
def collectObligationsAux (dom : DomainSpec) (nLeaves : Nat)
    (sids : List Nat) (constraints : List (WordPred × Bool))
    (k5Excl : List (List Nat)) :
    PartitionTree → Option (List LeafObligation)
  | .empty =>
      some [⟨.empty, sids, constraints, k5Excl⟩]
  | .cand =>
      if constraints.any (fun (p, want) => match p with | .wordInSet _ => want | _ => false) then
        some [⟨.cand, sids, constraints, k5Excl⟩]
      else none
  | .k5 =>
      if constraints.any (fun (p, want) => match p with | .wordInSet _ => want | _ => false) then
        some [⟨.k5, sids, constraints, k5Excl⟩]
      else none
  | .leaf lid =>
      if lid < nLeaves then
        some [⟨.active lid, sids, constraints, k5Excl⟩]
      else none
  | .split pred childT childF =>
      if !checkPredValid dom pred then none
      else
        match pred with
        | .skInSet pset =>
            let sidsT := sids.filter fun s => pset.contains s
            let sidsF := sids.filter fun s => !pset.contains s
            match collectObligationsAux dom nLeaves sidsT constraints k5Excl childT,
                  collectObligationsAux dom nLeaves sidsF constraints k5Excl childF with
            | some oT, some oF => some (oT ++ oF)
            | _, _ => none
        | .wordInSet ws =>
            let k5ExclF := nextK5Excl childT ws k5Excl
            match collectObligationsAux dom nLeaves sids (constraints ++ [(pred, true)]) k5Excl childT,
                  collectObligationsAux dom nLeaves sids (constraints ++ [(pred, false)]) k5ExclF childF with
            | some oT, some oF => some (oT ++ oF)
            | _, _ => none
        | _ =>
            match collectObligationsAux dom nLeaves sids (constraints ++ [(pred, true)]) k5Excl childT,
                  collectObligationsAux dom nLeaves sids (constraints ++ [(pred, false)]) k5Excl childF with
            | some oT, some oF => some (oT ++ oF)
            | _, _ => none

/-- Check that active leaf IDs form an exact bijection with `0 .. nLeaves - 1` (FG1). -/
def checkLeafIdBijection (nLeaves : Nat) (obs : List LeafObligation) : Bool :=
  let activeIds := obs.filterMap fun ob =>
    match ob.kind with | .active lid => some lid | _ => none
  activeIds.length == nLeaves &&
  (List.range nLeaves).all fun lid => activeIds.contains lid

/-- Complete partition-tree validator returning all leaf obligations. -/
def validatePartitionTree (dom : DomainSpec) (nLeaves : Nat) (tree : PartitionTree) :
    Option (List LeafObligation) :=
  if dom.B < 3 || dom.K < 3 || dom.d < 2 || dom.B + dom.K + dom.d != dom.nTarget ||
     dom.gMax == 0 || dom.sids.isEmpty then none
  else
    match collectObligationsAux dom nLeaves dom.sids [] [] tree with
    | none => none
    | some obs =>
        if checkLeafIdBijection nLeaves obs then some obs else none

/-- **Partition-Tree Exact Completeness Theorem** (`D = (D ∩ Q) ⊔ (D ∩ ¬Q)`):
every `(sid, word)` in `dom` belongs to at least one leaf obligation produced by
`validatePartitionTree`. -/
theorem partition_tree_covers {dom : DomainSpec} {nLeaves : Nat} {tree : PartitionTree}
    {obs : List LeafObligation}
    (hval : validatePartitionTree dom nLeaves tree = some obs)
    {sk : SkelMeta} {sid : Nat} {word : List Nat}
    (hbase : wordInBaseDomain dom sk sid word = true) :
    ∃ ob ∈ obs, wordInObligation dom sk sid word ob = true := by
  unfold validatePartitionTree at hval
  split at hval
  · cases hval
  · cases hcol : collectObligationsAux dom nLeaves dom.sids [] [] tree with
    | none => simp [hcol] at hval
    | some rawObs =>
      simp only [hcol] at hval
      split at hval
      · simp only [Option.some.injEq] at hval
        subst hval
        suffices hind : ∀ (t : PartitionTree) (sids : List Nat)
            (cs : List (WordPred × Bool)) (k5e : List (List Nat)) (out : List LeafObligation),
            collectObligationsAux dom nLeaves sids cs k5e t = some out →
            sids.contains sid = true →
            cs.all (fun (p, want) => evalWordPred p sk.hShell sid word == want) = true →
            ∃ ob ∈ out, wordInObligation dom sk sid word ob = true by
          have hsidMem : dom.sids.contains sid = true := by
            unfold wordInBaseDomain at hbase
            simp only [Bool.and_eq_true] at hbase
            exact hbase.1.1.1.1.1.1.1
          exact hind tree dom.sids [] [] rawObs hcol hsidMem rfl
        intro t
        induction t with
        | empty =>
          intro sids cs k5e out ho hs hc
          simp only [collectObligationsAux, Option.some.injEq] at ho
          subst ho
          exact ⟨⟨.empty, sids, cs, k5e⟩, List.mem_cons_self,
            by unfold wordInObligation; simp only [hbase, hs, hc, Bool.and_self]⟩
        | cand =>
          intro sids cs k5e out ho hs hc
          unfold collectObligationsAux at ho
          split at ho
          · simp only [Option.some.injEq] at ho
            subst ho
            exact ⟨⟨.cand, sids, cs, k5e⟩, List.mem_cons_self,
              by unfold wordInObligation; simp only [hbase, hs, hc, Bool.and_self]⟩
          · cases ho
        | k5 =>
          intro sids cs k5e out ho hs hc
          unfold collectObligationsAux at ho
          split at ho
          · simp only [Option.some.injEq] at ho
            subst ho
            exact ⟨⟨.k5, sids, cs, k5e⟩, List.mem_cons_self,
              by unfold wordInObligation; simp only [hbase, hs, hc, Bool.and_self]⟩
          · cases ho
        | leaf lid =>
          intro sids cs k5e out ho hs hc
          unfold collectObligationsAux at ho
          split at ho
          · simp only [Option.some.injEq] at ho
            subst ho
            exact ⟨⟨.active lid, sids, cs, k5e⟩, List.mem_cons_self,
              by unfold wordInObligation; simp only [hbase, hs, hc, Bool.and_self]⟩
          · cases ho
        | split pred cT cF ihT ihF =>
          intro sids cs k5e out ho hs hc
          unfold collectObligationsAux at ho
          split at ho
          · cases ho
          · cases hpred : pred with
            | skInSet pset =>
              simp only [hpred] at ho
              cases hT : collectObligationsAux dom nLeaves (sids.filter fun s => pset.contains s) cs k5e cT with
              | none => simp only [hT] at ho; cases ho
              | some oT =>
                cases hF : collectObligationsAux dom nLeaves (sids.filter fun s => !pset.contains s) cs k5e cF with
                | none => simp only [hT, hF] at ho; cases ho
                | some oF =>
                  simp only [hT, hF, Option.some.injEq] at ho
                  subst ho
                  by_cases hsp : pset.contains sid = true
                  · have hsT : (sids.filter fun s => pset.contains s).contains sid = true := by
                      rw [List.contains_eq_mem, decide_eq_true_eq, List.mem_filter]
                      exact ⟨by simpa [List.contains_eq_mem] using hs, hsp⟩
                    obtain ⟨ob, hob, hwin⟩ := ihT _ cs k5e oT hT hsT hc
                    exact ⟨ob, List.mem_append_left oF hob, hwin⟩
                  · have hspf : pset.contains sid = false := Bool.eq_false_iff.mpr hsp
                    have hsF : (sids.filter fun s => !pset.contains s).contains sid = true := by
                      rw [List.contains_eq_mem, decide_eq_true_eq, List.mem_filter]
                      refine ⟨by simpa [List.contains_eq_mem] using hs, ?_⟩
                      simpa [List.contains_eq_mem] using hspf
                    obtain ⟨ob, hob, hwin⟩ := ihF _ cs k5e oF hF hsF hc
                    exact ⟨ob, List.mem_append_right oT hob, hwin⟩
            | wordInSet ws =>
              simp only [hpred] at ho
              cases hT : collectObligationsAux dom nLeaves sids (cs ++ [(.wordInSet ws, true)]) k5e cT with
              | none => rw [hT] at ho; cases ho
              | some oT =>
                cases hF : collectObligationsAux dom nLeaves sids (cs ++ [(.wordInSet ws, false)])
                    (nextK5Excl cT ws k5e) cF with
                | none => rw [hT, hF] at ho; cases ho
                | some oF =>
                  rw [hT, hF] at ho
                  simp only [Option.some.injEq] at ho
                  subst ho
                  cases hev : evalWordPred (WordPred.wordInSet ws) sk.hShell sid word with
                  | true =>
                    have hcT : (cs ++ [(WordPred.wordInSet ws, true)]).all
                        (fun (p, want) => evalWordPred p sk.hShell sid word == want) = true := by
                      simp [List.all_append, hc, hev]
                    obtain ⟨ob, hob, hwin⟩ := ihT sids _ k5e oT hT hs hcT
                    exact ⟨ob, List.mem_append_left oF hob, hwin⟩
                  | false =>
                    have hcF : (cs ++ [(WordPred.wordInSet ws, false)]).all
                        (fun (p, want) => evalWordPred p sk.hShell sid word == want) = true := by
                      simp [List.all_append, hc, hev]
                    obtain ⟨ob, hob, hwin⟩ := ihF sids _ (nextK5Excl cT ws k5e) oF hF hs hcF
                    exact ⟨ob, List.mem_append_right oT hob, hwin⟩
            | hasZero | degS5 | hasNonportZ | br1MaxG2 | noOrd00 | noOrd000 | posGe _ _ =>
              simp only [hpred] at ho
              cases hT : collectObligationsAux dom nLeaves sids (cs ++ [(pred, true)]) k5e cT with
              | none => simp only [hpred] at hT; simp only [hT] at ho; cases ho
              | some oT =>
                cases hF : collectObligationsAux dom nLeaves sids (cs ++ [(pred, false)]) k5e cF with
                | none => simp only [hpred] at hT hF; simp only [hT, hF] at ho; cases ho
                | some oF =>
                  simp only [hpred] at hT hF
                  simp only [hT, hF, Option.some.injEq] at ho
                  subst ho
                  cases hev : evalWordPred pred sk.hShell sid word with
                  | true =>
                    simp only [hpred] at hev
                    have hcT : (cs ++ [(pred, true)]).all
                        (fun (p, want) => evalWordPred p sk.hShell sid word == want) = true := by
                      simp [List.all_append, hc, hpred, hev]
                    simp only [hpred] at hcT
                    obtain ⟨ob, hob, hwin⟩ := ihT sids _ k5e oT hT hs hcT
                    exact ⟨ob, List.mem_append_left oF hob, hwin⟩
                  | false =>
                    simp only [hpred] at hev
                    have hcF : (cs ++ [(pred, false)]).all
                        (fun (p, want) => evalWordPred p sk.hShell sid word == want) = true := by
                      simp [List.all_append, hc, hpred, hev]
                    simp only [hpred] at hcF
                    obtain ⟨ob, hob, hwin⟩ := ihF sids _ k5e oF hF hs hcF
                    exact ⟨ob, List.mem_append_right oT hob, hwin⟩
      · cases hval

/-! ### Section 5B: Exact Sound Emptiness Verifier for `NODE_EMPTY` (`checkEmptyObligation`) -/

/-- Regime lower bound on every `g_i` (`1` in `.bh`, `0` otherwise). -/
def regimeMinG : RegimeKind → Nat
  | .bh => 1
  | _ => 0

/-- Exact position-box bounds `(posLo, posHi)` derived from base domain, `earTips`,
`PRED_HAS_ZERO`, `PRED_BR1_MAXG2`, `PRED_HAS_NONPORT_Z = false`, and `PRED_POS_GE = 9`. -/
def tightenPosBounds (dom : DomainSpec) (sk : SkelMeta)
    (constraints : List (WordPred × Bool)) : Array Nat × Array Nat :=
  let gLo0 := regimeMinG dom.regime
  let lo0 := (List.range dom.K).toArray.map fun i =>
    if sk.earTips.contains i then max 1 gLo0 else gLo0
  let hi0 := (List.range dom.K).toArray.map fun _ => dom.gMax
  constraints.foldl (fun (lo, hi) (pred, want) =>
    match pred, want with
    | .hasZero, false => (lo.map (fun x => max x 1), hi)
    | .br1MaxG2, true => (lo, hi.map (fun x => min x 2))
    | .hasNonportZ, false =>
        ((List.range dom.K).toArray.map fun i =>
          if sk.hShell.getD i 0 == 3 then max (lo.getD i 0) 1 else lo.getD i 0, hi)
    | .posGe pos thr, true =>
        if pos < dom.K then (lo.set! pos (max (lo.getD pos 0) thr), hi) else (lo, hi)
    | .posGe pos thr, false =>
        if pos < dom.K then (lo, hi.set! pos (min (hi.getD pos dom.gMax) (thr - 1))) else (lo, hi)
    | _, _ => (lo, hi)) (lo0, hi0)

theorem wordInObligation_props {dom : DomainSpec} {sk : SkelMeta} {sid : Nat}
    {word : List Nat} {ob : LeafObligation}
    (hwin : wordInObligation dom sk sid word ob = true) :
    sk.sid = sid ∧
    word.length = dom.K ∧
    word.sum = dom.B ∧
    word.all (fun g => g ≤ dom.gMax) = true ∧
    sk.earTips.all (fun fm => 1 ≤ word.getD fm 0) = true ∧
    (match dom.regime with | .all => true | .bh => !word.contains 0 | .z => word.contains 0) = true ∧
    sid ∈ ob.sids ∧
    ob.constraints.all (fun (pred, want) => evalWordPred pred sk.hShell sid word == want) = true := by
  unfold wordInObligation wordInBaseDomain at hwin
  simp only [Bool.and_eq_true, beq_iff_eq] at hwin
  rcases hwin with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hSid⟩, _⟩, hWLen⟩, hWSum⟩, hWMax⟩, hEar⟩, hReg⟩, hObSid⟩, hCons⟩
  exact ⟨hSid, hWLen, hWSum, hWMax, hEar, hReg, by simpa [List.contains_eq_mem] using hObSid, hCons⟩

theorem tightenPosBounds_sound {dom : DomainSpec} {sk : SkelMeta} {sid : Nat}
    {word : List Nat} {ob : LeafObligation}
    (hwin : wordInObligation dom sk sid word ob = true) :
    (tightenPosBounds dom sk ob.constraints).1.size = dom.K ∧
    (tightenPosBounds dom sk ob.constraints).2.size = dom.K ∧
    ∀ i < dom.K,
      (tightenPosBounds dom sk ob.constraints).1.getD i 0 ≤ word.getD i 0 ∧
      word.getD i 0 ≤ (tightenPosBounds dom sk ob.constraints).2.getD i 0 := by
  obtain ⟨_, hWLen, _, hWMax, hEar, hReg, _, hCons⟩ := wordInObligation_props hwin
  have hBaseLo : ∀ i < dom.K,
      (if sk.earTips.contains i then max 1 (regimeMinG dom.regime)
       else regimeMinG dom.regime) ≤ word.getD i 0 := by
    intro i hi
    have hRegGe : regimeMinG dom.regime ≤ word.getD i 0 := by
      cases hr : dom.regime with
      | all | z => exact Nat.zero_le _
      | bh =>
        simp only [hr, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hReg
        have hmem : word.getD i 0 ∈ word := by
          have hlt : i < word.length := by omega
          simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        have hne : word.getD i 0 ≠ 0 := fun hz => hReg (hz ▸ hmem)
        simp only [regimeMinG]; omega
    by_cases htip : sk.earTips.contains i = true
    · simp only [htip, ↓reduceIte]
      have h1 := List.all_eq_true.mp hEar i (by simpa [List.contains_eq_mem] using htip)
      have h1' : 1 ≤ word.getD i 0 := of_decide_eq_true h1
      exact max_le h1' hRegGe
    · simp only [htip, Bool.false_eq_true, ↓reduceIte]
      exact hRegGe
  have hBaseHi : ∀ i < dom.K, word.getD i 0 ≤ dom.gMax := by
    intro i hi
    have hlt : i < word.length := by omega
    have hmem : word.getD i 0 ∈ word := by
      simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    exact of_decide_eq_true (List.all_eq_true.mp hWMax _ hmem)
  -- Induction on `constraints`
  suffices hfold : ∀ (L : List (WordPred × Bool)) (lo hi : Array Nat),
      L.all (fun (pred, want) => evalWordPred pred sk.hShell sid word == want) = true →
      lo.size = dom.K → hi.size = dom.K →
      (∀ i < dom.K, lo.getD i 0 ≤ word.getD i 0 ∧ word.getD i 0 ≤ hi.getD i 0) →
      let res := L.foldl (fun (lo, hi) (pred, want) =>
        match pred, want with
        | .hasZero, false => (lo.map (fun x => max x 1), hi)
        | .br1MaxG2, true => (lo, hi.map (fun x => min x 2))
        | .hasNonportZ, false =>
            ((List.range dom.K).toArray.map fun i =>
              if sk.hShell.getD i 0 == 3 then max (lo.getD i 0) 1 else lo.getD i 0, hi)
        | .posGe pos thr, true =>
            if pos < dom.K then (lo.set! pos (max (lo.getD pos 0) thr), hi) else (lo, hi)
        | .posGe pos thr, false =>
            if pos < dom.K then (lo, hi.set! pos (min (hi.getD pos dom.gMax) (thr - 1))) else (lo, hi)
        | _, _ => (lo, hi)) (lo, hi)
      res.1.size = dom.K ∧ res.2.size = dom.K ∧
      ∀ i < dom.K, res.1.getD i 0 ≤ word.getD i 0 ∧ word.getD i 0 ≤ res.2.getD i 0 by
    unfold tightenPosBounds
    apply hfold ob.constraints _ _ hCons (by simp) (by simp)
    intro i hi
    have hloEq : ((List.range dom.K).toArray.map fun i =>
        if sk.earTips.contains i then max 1 (regimeMinG dom.regime)
        else regimeMinG dom.regime).getD i 0 =
        (if sk.earTips.contains i then max 1 (regimeMinG dom.regime)
         else regimeMinG dom.regime) := by
      simp [Array.getD, hi]
    have hhiEq : ((List.range dom.K).toArray.map fun _ => dom.gMax).getD i 0 = dom.gMax := by
      simp [Array.getD, hi]
    rw [hloEq, hhiEq]
    exact ⟨hBaseLo i hi, hBaseHi i hi⟩
  intro L
  induction L with
  | nil => intro lo hi _ hls hhs hbox; exact ⟨hls, hhs, hbox⟩
  | cons pw rest ih =>
    intro lo hi hL hls hhs hbox
    rcases pw with ⟨pred, want⟩
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨hpw, hrest⟩ := hL
    simp only [List.foldl_cons]
    cases pred <;> cases want <;> simp only at hpw ⊢
    all_goals try exact ih lo hi hrest hls hhs hbox
    · -- hasZero = false
      apply ih _ hi hrest (by simp [hls]) hhs
      intro i hiK
      have hlt : i < lo.size := by omega
      have hge1 : 1 ≤ word.getD i 0 := by
        simp only [evalWordPred, List.contains_eq_mem, decide_eq_false_iff_not] at hpw
        have hltw : i < word.length := by omega
        have hmem : word.getD i 0 ∈ word := by
          simp only [List.getD, List.getElem?_eq_getElem hltw, Option.getD_some]
          exact List.getElem_mem hltw
        have hne : word.getD i 0 ≠ 0 := fun hz => hpw (hz ▸ hmem)
        omega
      have hget : (lo.map (fun x => max x 1)).getD i 0 = max (lo.getD i 0) 1 := by
        simp [Array.getD, hlt]
      rw [hget]
      exact ⟨max_le (hbox i hiK).1 hge1, (hbox i hiK).2⟩
    · -- hasNonportZ = false
      apply ih _ hi hrest (by simp) hhs
      intro i hiK
      have hget : ((List.range dom.K).toArray.map fun j =>
          if sk.hShell.getD j 0 == 3 then max (lo.getD j 0) 1 else lo.getD j 0).getD i 0 =
          (if sk.hShell.getD i 0 == 3 then max (lo.getD i 0) 1 else lo.getD i 0) := by
        simp [Array.getD, hiK]
      rw [hget]
      by_cases h3 : (sk.hShell.getD i 0 == 3) = true
      · simp only [h3, ↓reduceIte]
        simp only [evalWordPred, List.any_eq_false, Bool.and_eq_true, beq_iff_eq,
          not_and] at hpw
        have hne : word.getD i 0 ≠ 0 :=
          hpw i (List.mem_range.mpr (by omega)) (by simpa using h3)
        exact ⟨max_le (hbox i hiK).1 (by omega), (hbox i hiK).2⟩
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        exact hbox i hiK
    · -- br1MaxG2 = true
      apply ih lo _ hrest hls (by simp [hhs])
      intro i hiK
      have hlt : i < hi.size := by omega
      have hle2 : word.getD i 0 ≤ 2 := by
        simp only [evalWordPred] at hpw
        have hltw : i < word.length := by omega
        have hmem : word.getD i 0 ∈ word := by
          simp only [List.getD, List.getElem?_eq_getElem hltw, Option.getD_some]
          exact List.getElem_mem hltw
        exact of_decide_eq_true (List.all_eq_true.mp hpw _ hmem)
      have hget : (hi.map (fun x => min x 2)).getD i 0 = min (hi.getD i 0) 2 := by
        simp [Array.getD, hlt]
      rw [hget]
      exact ⟨(hbox i hiK).1, le_min (hbox i hiK).2 hle2⟩
    · -- posGe pos thr = false
      rename_i pos thr
      by_cases hp : pos < dom.K
      · simp only [hp, ↓reduceIte]
        apply ih lo _ hrest hls (by simp [hhs])
        intro i hiK
        have hposLt : pos < hi.size := by omega
        rw [array_set!_getD_eq]
        by_cases hpi : pos = i
        · subst hpi
          simp only [hposLt, and_self, ↓reduceIte]
          simp only [evalWordPred, decide_eq_false_iff_not, Nat.not_le] at hpw
          have hhiPos : hi.getD pos dom.gMax = hi.getD pos 0 := by
            simp [Array.getD, hposLt]
          rw [hhiPos]
          exact ⟨(hbox pos hiK).1, le_min (hbox pos hiK).2 (by omega)⟩
        · simp only [hpi, false_and, ↓reduceIte]
          exact hbox i hiK
      · simp only [hp, ↓reduceIte]
        exact ih lo hi hrest hls hhs hbox
    · -- posGe pos thr = true
      rename_i pos thr
      by_cases hp : pos < dom.K
      · simp only [hp, ↓reduceIte]
        apply ih _ hi hrest (by simp [hls]) hhs
        intro i hiK
        have hposLt : pos < lo.size := by omega
        rw [array_set!_getD_eq]
        by_cases hpi : pos = i
        · subst hpi
          simp only [hposLt, and_self, ↓reduceIte]
          simp only [evalWordPred, decide_eq_true_eq] at hpw
          exact ⟨max_le (hbox pos hiK).1 hpw, (hbox pos hiK).2⟩
        · simp only [hpi, false_and, ↓reduceIte]
          exact hbox i hiK
      · simp only [hp, ↓reduceIte]
        exact ih lo hi hrest hls hhs hbox

/-- Computable exact word-existence check for `NODE_EMPTY` on one skeleton:
1. Checks tightened position boxes `[lo[i], hi[i]]`: if any `lo[i] > hi[i]`, or
   `∑ lo > B`, or `∑ hi < B`, immediately certifies empty.
2. If any `wordInSet = true` constraint is present, checks that none of its listed
   words satisfy `wordInObligation`.
3. Otherwise performs exact bounded recursive backtracking over `[lo[i], hi[i]]`
   with sum `B`. -/
def existsWordInBox (dom : DomainSpec) (sk : SkelMeta) (ob : LeafObligation)
    (lo hi : Array Nat) : Nat → Nat → List Nat → Bool
  | 0, remB, acc =>
      remB == 0 && wordInObligation dom sk sk.sid acc.reverse ob
  | k + 1, remB, acc =>
      let pos := dom.K - (k + 1)
      let l := lo.getD pos 0
      let h := min (hi.getD pos 0) remB
      if h < l then false
      else
        (List.range (h - l + 1)).any fun d =>
          let g := l + d
          existsWordInBox dom sk ob lo hi k (remB - g) (g :: acc)

def isWordInSetTrue : WordPred × Bool → Bool
  | (.wordInSet _, true) => true
  | _ => false

def checkEmptySkel (dom : DomainSpec) (sk : SkelMeta) (ob : LeafObligation) : Bool :=
  let (lo, hi) := tightenPosBounds dom sk ob.constraints
  if (List.range dom.K).any (fun i => hi.getD i 0 < lo.getD i 0) then true
  else if dom.B < lo.toList.sum || hi.toList.sum < dom.B then true
  else
    match ob.constraints.find? isWordInSetTrue with
    | some (.wordInSet ws, true) =>
        ws.all fun w => !wordInObligation dom sk sk.sid w ob
    | _ =>
        !existsWordInBox dom sk ob lo hi dom.K dom.B []

/-- Check that every skeleton listed in an `EMPTY` leaf obligation admits `0` valid words. -/
def checkEmptyObligation (dom : DomainSpec) (skels : Array SkelMeta) (ob : LeafObligation) : Bool :=
  ob.sids.all fun sid =>
    match skels.toList.find? (fun sk => sk.sid == sid) with
    | none => false
    | some sk => checkEmptySkel dom sk ob

theorem existsWordInBox_true_of_valid {dom : DomainSpec} {sk : SkelMeta}
    {ob : LeafObligation} {lo hi : Array Nat} {word : List Nat}
    (hwin : wordInObligation dom sk sk.sid word ob = true)
    (hBox : ∀ i < dom.K, lo.getD i 0 ≤ word.getD i 0 ∧ word.getD i 0 ≤ hi.getD i 0) :
    existsWordInBox dom sk ob lo hi dom.K dom.B [] = true := by
  obtain ⟨_, hLen, hSum, _, _, _, _, _⟩ := wordInObligation_props hwin
  -- Prove by induction on remaining suffix length `k ≤ dom.K`
  suffices hrec : ∀ (k : Nat) (hk : k ≤ dom.K),
      let pref := word.take (dom.K - k)
      let suff := word.drop (dom.K - k)
      existsWordInBox dom sk ob lo hi k suff.sum pref.reverse = true by
    have h := hrec dom.K le_rfl
    simpa [hSum] using h
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero, existsWordInBox, Bool.and_eq_true, beq_iff_eq]
    have hdrop : word.drop dom.K = [] := by rw [← hLen, List.drop_length]
    have htake : word.take dom.K = word := by rw [← hLen, List.take_length]
    simp [hdrop, htake, hwin]
  | succ k' ih =>
    intro hk
    set pos := dom.K - (k' + 1)
    have hposLt : pos < dom.K := by omega
    have hposLtW : pos < word.length := by omega
    have hdropEq : word.drop pos = word[pos]'hposLtW :: word.drop (pos + 1) :=
      List.drop_eq_getElem_cons hposLtW
    have htakeEq : word.take (pos + 1) = word.take pos ++ [word[pos]'hposLtW] :=
      List.take_succ_eq_append_getElem hposLtW
    have hpos1 : dom.K - k' = pos + 1 := by omega
    have hgEq : word.getD pos 0 = word[pos]'hposLtW := by
      simp [List.getD, List.getElem?_eq_getElem hposLtW]
    obtain ⟨hgLo, hgHi⟩ := hBox pos hposLt
    rw [hgEq] at hgLo hgHi
    have hgLeRem : word[pos]'hposLtW ≤ (word.drop pos).sum := by
      rw [hdropEq, List.sum_cons]; omega
    have hgLeH : word[pos]'hposLtW ≤ min (hi.getD pos 0) (word.drop pos).sum :=
      le_min hgHi hgLeRem
    have hnotEmpty : ¬ (min (hi.getD pos 0) (word.drop pos).sum < lo.getD pos 0) := by omega
    dsimp only [existsWordInBox]
    change (if min (hi.getD pos 0) (word.drop pos).sum < lo.getD pos 0 then false
      else (List.range (min (hi.getD pos 0) (word.drop pos).sum - lo.getD pos 0 + 1)).any fun d =>
        existsWordInBox dom sk ob lo hi k' ((word.drop pos).sum - (lo.getD pos 0 + d))
          ((lo.getD pos 0 + d) :: (word.take pos).reverse)) = true
    simp only [hnotEmpty, ↓reduceIte]
    rw [List.any_eq_true]
    refine ⟨word[pos]'hposLtW - lo.getD pos 0, List.mem_range.mpr (by omega), ?_⟩
    have hgAdd : lo.getD pos 0 + (word[pos]'hposLtW - lo.getD pos 0) = word[pos]'hposLtW := by omega
    have hremSub : (word.drop pos).sum - word[pos]'hposLtW = (word.drop (pos + 1)).sum := by
      rw [hdropEq, List.sum_cons]; omega
    have hrevEq : word[pos]'hposLtW :: (word.take pos).reverse = (word.take (pos + 1)).reverse := by
      rw [htakeEq, List.reverse_append]; simp
    rw [hgAdd, hremSub, hrevEq, ← hpos1]
    exact ih (Nat.le_of_succ_le hk)

theorem checkEmptySkel_sound {dom : DomainSpec} {sk : SkelMeta} {ob : LeafObligation}
    (hchk : checkEmptySkel dom sk ob = true) {word : List Nat}
    (hwin : wordInObligation dom sk sk.sid word ob = true) : False := by
  have htbSound := tightenPosBounds_sound hwin
  obtain ⟨_, hWLen, hWSum, _, _, _, _, hCons⟩ := wordInObligation_props hwin
  unfold checkEmptySkel at hchk
  rcases htb : tightenPosBounds dom sk ob.constraints with ⟨lo, hi⟩
  rw [htb] at htbSound hchk
  obtain ⟨hLoSz, hHiSz, hBox⟩ := htbSound
  dsimp only at hLoSz hHiSz hBox hchk
  have hNoInv : (List.range dom.K).any (fun i => decide (hi.getD i 0 < lo.getD i 0)) = false := by
    rw [List.any_eq_false]
    intro i hiMem
    have hiLt := List.mem_range.mp hiMem
    have ⟨h1, h2⟩ := hBox i hiLt
    simp only [decide_eq_true_eq, not_lt]
    exact le_trans h1 h2
  have hSumAux : ∀ (n : Nat) (A B : List Nat), A.length = n → B.length = n →
      (∀ i < n, A.getD i 0 ≤ B.getD i 0) → A.sum ≤ B.sum := by
    intro n
    induction n with
    | zero => intro A B hA hB _; cases A <;> cases B <;> simp at hA hB ⊢
    | succ n' ih =>
      intro A B hA hB hle
      cases A with
      | nil => simp at hA
      | cons a as =>
        cases B with
        | nil => simp at hB
        | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at hA hB
          simp only [List.sum_cons]
          have h0 : a ≤ b := by simpa using hle 0 (Nat.zero_lt_succ _)
          have hr : as.sum ≤ bs.sum := ih as bs hA hB (fun j hj => hle (j + 1) (Nat.succ_lt_succ hj))
          omega
  have hLoSumLe : lo.toList.sum ≤ dom.B := by
    rw [← hWSum]
    apply hSumAux dom.K lo.toList word (by simpa using hLoSz) hWLen
    intro i hiLt
    have h1 := (hBox i hiLt).1
    have hltA : i < lo.size := by omega
    have heq : lo.toList.getD i 0 = lo.getD i 0 := by
      simp [List.getD, Array.getD, hltA]
    rwa [heq]
  have hSumLeHi : dom.B ≤ hi.toList.sum := by
    rw [← hWSum]
    apply hSumAux dom.K word hi.toList hWLen (by simpa using hHiSz)
    intro i hiLt
    have h2 := (hBox i hiLt).2
    have hltA : i < hi.size := by omega
    have heq : hi.toList.getD i 0 = hi.getD i 0 := by
      simp [List.getD, Array.getD, hltA]
    rwa [heq]
  have hSumOk : (decide (dom.B < lo.toList.sum) || decide (hi.toList.sum < dom.B)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
    exact ⟨hLoSumLe, hSumLeHi⟩
  simp only [hNoInv, hSumOk, Bool.false_eq_true, ↓reduceIte] at hchk
  cases hfind : ob.constraints.find? isWordInSetTrue with
  | none =>
    rw [hfind] at hchk
    dsimp only at hchk
    have ht := existsWordInBox_true_of_valid hwin hBox
    rw [ht] at hchk; cases hchk
  | some pw =>
    rcases pw with ⟨pred, want⟩
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    cases pred with
    | wordInSet ws =>
      cases want with
      | false => simp [isWordInSetTrue] at hpred
      | true =>
        rw [hfind] at hchk
        dsimp only at hchk
        have hwsMem := List.all_eq_true.mp hCons (.wordInSet ws, true) hmem
        simp only [evalWordPred, beq_true, List.contains_eq_mem, decide_eq_true_eq] at hwsMem
        have hnot := List.all_eq_true.mp hchk word hwsMem
        simp [hwin] at hnot
    | hasZero | degS5 | hasNonportZ | br1MaxG2 | noOrd00 | noOrd000 | skInSet _ | posGe _ _ =>
      simp [isWordInSetTrue] at hpred

/-- Soundness of `checkEmptyObligation`: if `checkEmptyObligation dom skels ob = true`,
no word matching `ob` on any skeleton in `skels` can exist. -/
theorem checkEmptyObligation_sound {dom : DomainSpec} {skels : Array SkelMeta}
    {ob : LeafObligation}
    (hchk : checkEmptyObligation dom skels ob = true)
    (hUniq : ∀ sk1 ∈ skels.toList, ∀ sk2 ∈ skels.toList, sk1.sid = sk2.sid → sk1 = sk2)
    {sk : SkelMeta} (hskMem : sk ∈ skels.toList) {sid : Nat} {word : List Nat}
    (hwin : wordInObligation dom sk sid word ob = true) : False := by
  obtain ⟨hsidEq, _, _, _, _, _, hsidInOb, _⟩ := wordInObligation_props hwin
  subst hsidEq
  have hchkS := List.all_eq_true.mp hchk sk.sid hsidInOb
  cases hfind : skels.toList.find? (fun s => s.sid == sk.sid) with
  | none => simp [hfind] at hchkS
  | some sk' =>
    simp only [hfind] at hchkS
    have hsk'Mem := List.mem_of_find?_eq_some hfind
    have hsk'Sid : sk'.sid = sk.sid := by simpa using List.find?_some hfind
    have hEq : sk' = sk := hUniq sk' hsk'Mem sk hskMem hsk'Sid
    subst hEq
    exact checkEmptySkel_sound hchkS hwin

/-- Check all `EMPTY` leaves in a compiled obligation list. -/
def checkAllEmptyLeaves (dom : DomainSpec) (skels : Array SkelMeta)
    (obs : List LeafObligation) : Bool :=
  obs.all fun ob =>
    match ob.kind with
    | .empty => checkEmptyObligation dom skels ob
    | _ => true

/-- **Master Binary Partition-Tree Exclusion Theorem** (`SPLIT` incl. `PRED_POS_GE = 9`,
`LEAF`, `EMPTY`, `CAND` -> `Frontend.CandidateExit`, `K5` -> explicit K5 leaf predicate):
discharges `EMPTY` leaves automatically via `checkEmptyObligation_sound`, dispatches
`CAND` leaves directly to `Frontend.CandidateExit.candidate_leaf_excluded`, dispatches `K5`
leaves cleanly to the explicit predicate `hK5` (zero dependency on `HermitianObstruction`),
and dispatches active `LEAF` obligations to `hActive`. -/
theorem partition_tree_excluded
    {dom : DomainSpec} {skels : Array SkelMeta} {nLeaves : Nat} {tree : PartitionTree}
    {obs : List LeafObligation}
    (hVal : validatePartitionTree dom nLeaves tree = some obs)
    (hEmptyOk : checkAllEmptyLeaves dom skels obs = true)
    (hSkUniq : ∀ sk1 ∈ skels.toList, ∀ sk2 ∈ skels.toList, sk1.sid = sk2.sid → sk1 = sk2)
    (D : RadialStrictVoronoiCover 30 radius)
    {sk : SkelMeta} (hskMem : sk ∈ skels.toList) {sid : Nat} {word : List Nat}
    (hBase : wordInBaseDomain dom sk sid word = true)
    (hActive : ∀ (lid : Nat) (ob : LeafObligation),
      ob ∈ obs → ob.kind = .active lid →
      wordInObligation dom sk sid word ob = true → False)
    (hCand : ∀ ob ∈ obs, ob.kind = .cand →
      wordInObligation dom sk sid word ob = true →
      ∃ (hB : D.B = 16) (k : Fin 21), MatchesCandidateLeaf D hB k)
    (hK5 : ∀ ob ∈ obs, ob.kind = .k5 →
      wordInObligation dom sk sid word ob = true → False) : False := by
  obtain ⟨ob, hobMem, hwin⟩ := partition_tree_covers hVal hBase
  cases hkind : ob.kind with
  | active lid => exact hActive lid ob hobMem hkind hwin
  | empty =>
    have he := List.all_eq_true.mp hEmptyOk ob hobMem
    simp only [hkind] at he
    exact checkEmptyObligation_sound he hSkUniq hskMem hwin
  | cand =>
    obtain ⟨hB, k, hMatch⟩ := hCand ob hobMem hkind hwin
    exact candidate_leaf_excluded k D hB hMatch
  | k5 => exact hK5 ob hobMem hkind hwin

/-! ### Section 6: Direct Physical-Price Leaf Checker (`LEAF_MODE_PHYS` + Schema `31`) & `phys_leaf_excluded` -/

/-- Active delta encodings for `LEAF_MODE_PHYS` (`0 = sparseDelta`, `1 = colDelta`). -/
inductive PhysEncMode where
  | sparseDelta
  | colDelta
  deriving DecidableEq, Repr

/-- Exact planar triangulation incidence data for one direct physical-price word.
Each face stores three `(cornerVertex, edgeIdx, edgeSign)` triples (`edgeSign ∈ {1, -1}`),
and each boundary edge `b < B` stores `(oi, oj, edgeIdx)` referencing its physical edge. -/
structure PhysWordTri where
  sid : Nat
  word : List Nat
  nVerts : Nat
  B : Nat
  nEdges : Nat
  faces : Array (Array (Nat × Nat × Int))
  bndEdges : Array (Nat × Nat × Nat)
  faceBoundIdxs : Array Nat
  bndBoundIdxs : Array Nat
  deriving DecidableEq, Repr

/-- Complete `PhysLeaf` certificate covering both partition-tree `LEAF_MODE_PHYS` leaves
and standalone schema-`31` explicit small word lists. -/
structure PhysLeafCert where
  nTarget : Nat
  B : Nat
  K : Nat
  d : Nat
  den : Int
  encMode : PhysEncMode
  /-- Per-word base physical vectors of length `7 N - 5` (materialized from either
  `BASE_PHYS_FLAT` or `BASE_PHYS_ROLE`). -/
  basePhysVecs : Array (Array Int)
  /-- Per-word sparse deltas (used when `encMode = .sparseDelta`). -/
  sparseDeltas : Array (List (Nat × Int))
  /-- Transposed column deltas (used when `encMode = .colDelta`). -/
  colDeltas : Array (Array Int)
  /-- Explicit words and triangulations covered by this leaf. -/
  words : Array PhysWordTri
  /-- Pre-certified M2 `FaceAndRadialOracle` face upper bounds (at scale `S`). -/
  faceBounds : Array Int
  /-- Pre-certified M2 `BoundaryOracle` boundary upper bounds (at scale `S`). -/
  bndBounds : Array Int
  deriving DecidableEq, Repr

/-- Physical-edge-first exact cancellation check on one triangulation:
every physical edge `e < nEdges` receives opposite `(+, -)` signs across its incident
faces (or `+` on its incident face and `-` on its boundary edge), so both `lx` and `le`
residuals vanish identically (`(0, 0)`) on every physical edge. -/
def checkPhysEdgeBalance (tri : PhysWordTri) (lx le : Array Int) : Bool :=
  let initX : Array Int := (List.range tri.nEdges).toArray.map fun _ => 0
  let initE : Array Int := (List.range tri.nEdges).toArray.map fun _ => 0
  let (bx1, be1, ok1) := tri.faces.toList.foldl (fun (bx, be, ok) fc =>
    if !ok || fc.size != 3 then (bx, be, false)
    else
      fc.toList.foldl (fun (bx', be', ok') (w, ei, sgn) =>
        if !ok' || tri.nVerts ≤ w || tri.nEdges ≤ ei || (sgn != 1 && sgn != -1) then
          (bx', be', false)
        else
          let vx := sgn * lx.getD ei 0
          let ve := sgn * le.getD ei 0
          (bx'.set! ei (bx'.getD ei 0 + vx), be'.set! ei (be'.getD ei 0 + ve), true))
        (bx, be, ok)) (initX, initE, true)
  if !ok1 then false
  else
    let (bx2, be2, ok2) := tri.bndEdges.toList.foldl (fun (bx, be, ok) (oi, oj, ei) =>
      if !ok || tri.B ≤ oi || tri.B ≤ oj || tri.nEdges ≤ ei then (bx, be, false)
      else
        (bx.set! ei (bx.getD ei 0 - lx.getD ei 0),
         be.set! ei (be.getD ei 0 - le.getD ei 0), true)) (bx1, be1, true)
    ok2 && bx2.toList.all (· == 0) && be2.toList.all (· == 0)

/-- Decode the length-`(7 N - 5)` physical price vectors for every word in `cert`. -/
def decodePhysVecs (cert : PhysLeafCert) : Option (Array (Array Int)) :=
  let nWords := cert.words.size
  let expectedLen := 7 * cert.nTarget - 5
  if nWords == 0 || !checkPhysSlotCap cert.nTarget expectedLen ||
     cert.basePhysVecs.size != nWords ||
     !(cert.basePhysVecs.toList.all fun bv => bv.size == expectedLen) then
    none
  else
    match cert.encMode with
    | .sparseDelta =>
        if cert.sparseDeltas.size != nWords then none
        else
          let rec go (i : Nat) : Option (List (Array Int)) :=
            match i with
            | 0 => some []
            | i' + 1 =>
                match go i',
                      applySparseDelta (cert.basePhysVecs.getD i' #[])
                        (cert.sparseDeltas.getD i' []) with
                | some acc, some pv => some (acc ++ [pv])
                | _, _ => none
          (go nWords).map List.toArray
    | .colDelta =>
        match decodeColDeltas expectedLen nWords cert.colDeltas with
        | none => none
        | some offsets =>
            some ((List.range nWords).toArray.map fun wi =>
              let bv := cert.basePhysVecs.getD wi #[]
              let ov := offsets.getD wi #[]
              (List.range expectedLen).toArray.map fun s => bv.getD s 0 + ov.getD s 0)

/-- Check one direct physical-price word: exact Euler counts, `7 N - 5` slot cap,
exact physical-edge-first cancellation, and strict `< 0` M2-oracle closure. -/
def checkPhysWord (cert : PhysLeafCert) (tri : PhysWordTri) (pvec : Array Int) : Bool :=
  let N := cert.nTarget
  let Bt := cert.B
  let E := 3 * N - Bt - 3
  let expectedLen := 7 * N - 5
  tri.nVerts == N &&
  tri.B == Bt &&
  tri.nEdges == E &&
  tri.word.length == cert.K &&
  tri.word.sum == Bt &&
  tri.faces.size == 2 * N - Bt - 2 &&
  tri.bndEdges.size == Bt &&
  tri.faceBoundIdxs.size == tri.faces.size &&
  tri.bndBoundIdxs.size == Bt &&
  pvec.size == expectedLen &&
  checkPhysSlotCap N pvec.size &&
  (let lInt := pvec.getD 0 0
   let intPSum := ((List.range (N - Bt)).map fun k => pvec.getD (1 + Bt + k) 0).sum
   let lx := (List.range E).toArray.map fun ei => pvec.getD (1 + N + ei) 0
   let le := (List.range E).toArray.map fun ei => pvec.getD (1 + N + E + ei) 0
   checkPhysEdgeBalance tri lx le &&
   match sumBoundIdxs cert.faceBounds tri.faceBoundIdxs.toList,
         sumBoundIdxs cert.bndBounds tri.bndBoundIdxs.toList with
   | some fSum, some bSum =>
       upperPiRat (-2 * (lInt + intPSum)) cert.den + fSum + bSum < 0
   | _, _ => false)

/-- Check that `(sid, word)` pairs in `words` have no duplicates. -/
def noDupWordPairsAux (seen : List (Nat × List Nat)) : List PhysWordTri → Bool
  | [] => true
  | tri :: rest =>
      let key := (tri.sid, tri.word)
      !seen.contains key && noDupWordPairsAux (key :: seen) rest

/-- Complete `PhysLeaf` verifier (handles both `k = 3` `LEAF_MODE_PHYS` and standalone `k = 31`). -/
def checkPhysLeaf (cert : PhysLeafCert) : Bool :=
  0 < cert.den &&
  3 ≤ cert.B && 3 ≤ cert.K && 2 ≤ cert.d &&
  cert.B + cert.K + cert.d == cert.nTarget &&
  noDupWordPairsAux [] cert.words.toList &&
  match decodePhysVecs cert with
  | none => false
  | some pvecs =>
      pvecs.size == cert.words.size &&
      (List.range cert.words.size).all fun wi =>
        checkPhysWord cert
          (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩)
          (pvecs.getD wi #[])

noncomputable section

/-- Real-valued physical realization against one explicit word index `wi < cert.words.size`
in a `PhysLeafCert`. -/
structure PhysLeafRealization (cert : PhysLeafCert) where
  faceVal : Nat → ℝ
  bndVal : Nat → ℝ
  oracle : K3OracleValid cert.faceBounds cert.bndBounds faceVal bndVal
  wordIdx : Nat
  hWordLt : wordIdx < cert.words.size
  telescoping :
    ∀ (pvecs : Array (Array Int)),
      decodePhysVecs cert = some pvecs →
      let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      let pvec := pvecs.getD wordIdx #[]
      let lInt := pvec.getD 0 0
      let intPSum := ((List.range (cert.nTarget - cert.B)).map fun k =>
        pvec.getD (1 + cert.B + k) 0).sum
      0 ≤ (((-2 * (lInt + intPSum) : Int) : ℝ) / (cert.den : ℝ)) * Real.pi +
        (tri.faceBoundIdxs.toList.map faceVal).sum +
        (tri.bndBoundIdxs.toList.map bndVal).sum

/-- **Master `PhysLeaf` Exclusion Theorem** (`k = 3` `LEAF_MODE_PHYS` + standalone schema `31`):
if `checkPhysLeaf cert = true`, no oracle-backed `PhysLeafRealization cert` can exist. -/
theorem phys_leaf_excluded {cert : PhysLeafCert}
    (hchk : checkPhysLeaf cert = true)
    (real : PhysLeafRealization cert) : False := by
  unfold checkPhysLeaf at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hdenPos, _⟩, _⟩, _⟩, _⟩, _⟩, hDec⟩ := hchk
  have hdenNe : cert.den ≠ 0 := ne_of_gt hdenPos
  cases hpv : decodePhysVecs cert with
  | none => simp [hpv] at hDec
  | some pvecs =>
    simp only [hpv, Bool.and_eq_true, beq_iff_eq] at hDec
    have hWordOk := List.all_eq_true.mp hDec.2 real.wordIdx (List.mem_range.mpr real.hWordLt)
    set tri := cert.words.getD real.wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
    set pvec := pvecs.getD real.wordIdx #[]
    set lInt := pvec.getD 0 0
    set intPSum := ((List.range (cert.nTarget - cert.B)).map fun k =>
      pvec.getD (1 + cert.B + k) 0).sum
    unfold checkPhysWord at hWordOk
    simp only [Bool.and_eq_true] at hWordOk
    have hEvalOk : (match sumBoundIdxs cert.faceBounds tri.faceBoundIdxs.toList,
          sumBoundIdxs cert.bndBounds tri.bndBoundIdxs.toList with
        | some fSum, some bSum =>
            decide (upperPiRat (-2 * (lInt + intPSum)) cert.den + fSum + bSum < 0)
        | _, _ => false) = true := hWordOk.2.2
    cases hf : sumBoundIdxs cert.faceBounds tri.faceBoundIdxs.toList with
    | none => rw [hf] at hEvalOk; cases hEvalOk
    | some fSum =>
      cases hb : sumBoundIdxs cert.bndBounds tri.bndBoundIdxs.toList with
      | none => rw [hf, hb] at hEvalOk; cases hEvalOk
      | some bSum =>
        rw [hf, hb] at hEvalOk
        have hltInt : upperPiRat (-2 * (lInt + intPSum)) cert.den + fSum + bSum < 0 :=
          of_decide_eq_true hEvalOk
        have hfLe := sumBoundIdxs_sound real.oracle.face_le hf
        have hbLe := sumBoundIdxs_sound real.oracle.bnd_le hb
        have hpiLe := upperPiRat_ge (num := -2 * (lInt + intPSum)) (den := cert.den) hdenNe
        have hSumNeg : ((upperPiRat (-2 * (lInt + intPSum)) cert.den + fSum + bSum : Int) : ℝ) /
            (S : ℝ) < 0 :=
          div_neg_of_neg_of_pos (by exact_mod_cast hltInt) S_pos_real
        have hTel := real.telescoping pvecs hpv
        dsimp only at hTel
        push_cast at hSumNeg
        repeat rw [add_div] at hSumNeg
        linarith

end

/-! ### Section 7: Pure-Kernel `decide +kernel` Sanity Checks -/

/-- Sanity check 1: multi-table Pareto frontier pruning (`k = 2` and `k = 3`). -/
def checkSamplePareto : Bool :=
  paretoPrune [[10, 1], [5, 5], [8, 2], [4, 4]] == [[8, 2], [5, 5], [10, 1]] &&
  paretoPrune [[1, 2, 3], [2, 2, 4], [1, 3, 2]] == [[1, 3, 2], [2, 2, 4]]

theorem sampleParetoPrune_ok : checkSamplePareto = true := by
  decide +kernel

/-- Sanity check 2: inherit-not-zero mother table + sparse diff resolution (`cut_ep` mode). -/
def sampleMotherCutEp : MotherPriceTable where
  L := 100
  p := #[10, 20, 30]
  lx := #[5, -3]
  le := #[2, 4]
  p1 := #[7, 9]
  p2 := #[1, -1]
  psi := #[11, 13]

def sampleDiffCutEp : PriceTableDiff where
  dL := 5
  dp := [(1, -4)]
  dlx := []
  dle := [(0, 3)]
  dp1 := []
  dp2 := []
  dpsi := [(1, 2)]

def checkSampleMotherInherit : Bool :=
  match resolvePriceTable .cutEp sampleMotherCutEp sampleDiffCutEp with
  | none => false
  | some tb =>
      tb.L == 105 &&
      tb.p == #[10, 16, 30] &&
      tb.lx == #[5, -3] &&
      tb.le == #[5, 4] &&
      tb.psi == #[11, 15]

theorem sampleMotherInherit_ok : checkSampleMotherInherit = true := by
  decide +kernel

/-- Sanity check 3: Schema `301` cyclic DP with `mode = oPort`, `e1 = true`,
6-state `cut_ep` phase automaton, `g_bounds`, and inherit-not-zero mother table. -/
def sampleSchema301CutEpCert : FixedSkeletonDPCert where
  schemaMode := .schema301 .oPort 0 false true .cutEp false [(0, 1, 2)]
  nTarget := 10
  BFull := 4
  K := 3
  d := 3
  den := 100
  kTables := 1
  filter := {
    K := 3, B0 := 3, gLo := 0, gHi := 2, gMaxTip := 2,
    c2Flag := false, e1Flag := true, psiMode := .cutEp,
    posLo := #[1, 0, 0], posHi := #[2, 2, 2],
    isOrd := #[true, true, true],
    earFu := [], earFm := [],
    reqHasZero := none, reqDegS5 := none, reqNonportZ := none,
    reqMaxG2 := none, reqNoOrd00 := none, reqNoOrd000 := none,
    exclWords := []
  }
  startStates := #[(0, 1)]
  motherTables := #[sampleMotherCutEp]
  tableDiffs := #[(0, sampleDiffCutEp)]
  faceBounds := #[-(S / 4)]
  bndBounds := #[-(S / 8)]
  fixedTerms := #[⟨#[0], #[], 0⟩]
  stepEdges := #[
    #[{ srcLocal := 0, dstLocal := 0, gCur := 1, gNext := 1,
        srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 1,
        isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
        tableTerms := #[⟨#[], #[0], 0⟩] }],
    #[{ srcLocal := 0, dstLocal := 0, gCur := 1, gNext := 1,
        srcE1Used := false, srcE1Prox := 1, dstE1Used := true, dstE1Prox := 2,
        isCutStep := true, isCapStep := false, capBAdd := 0, earCarryG := 0,
        tableTerms := #[⟨#[0], #[0], 0⟩] }],
    #[{ srcLocal := 0, dstLocal := 0, gCur := 1, gNext := 1,
        srcE1Used := true, srcE1Prox := 2, dstE1Used := true, dstE1Prox := 0,
        isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
        tableTerms := #[⟨#[], #[0], 0⟩] }]
  ]

theorem sampleSchema301CutEpDP_ok : checkFixedSkeletonDP sampleSchema301CutEpCert = true := by
  decide +kernel

/-- Sanity check 4: Schema `301` `c2 = true` `2×2` max-plus single-`C6` cap (`mode = pos`). -/
def sampleSchema301C2Cert : FixedSkeletonDPCert where
  schemaMode := .schema301 .pos 0 true false .off false []
  nTarget := 13
  BFull := 5
  K := 3
  d := 3
  den := 100
  kTables := 1
  filter := {
    K := 3, B0 := 5, gLo := 1, gHi := 2, gMaxTip := 2,
    c2Flag := true, e1Flag := false, psiMode := .off,
    posLo := #[1, 1, 1], posHi := #[2, 2, 2],
    isOrd := #[true, true, true],
    earFu := [], earFm := [],
    reqHasZero := none, reqDegS5 := none, reqNonportZ := none,
    reqMaxG2 := none, reqNoOrd00 := none, reqNoOrd000 := none,
    exclWords := []
  }
  startStates := #[(0, 1)]
  motherTables := #[]
  tableDiffs := #[]
  faceBounds := #[-(S / 4)]
  bndBounds := #[-(S / 8)]
  fixedTerms := #[⟨#[0], #[], 0⟩]
  stepEdges := #[
    #[{ srcLocal := 0, dstLocal := 0, gCur := 1, gNext := 1,
        srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
        isCutStep := false, isCapStep := true, capBAdd := 2, earCarryG := 0,
        tableTerms := #[⟨#[0], #[0], 0⟩] }],
    #[{ srcLocal := 0, dstLocal := 0, gCur := 1, gNext := 1,
        srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
        isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
        tableTerms := #[⟨#[], #[0], 0⟩] }],
    #[{ srcLocal := 0, dstLocal := 0, gCur := 1, gNext := 1,
        srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
        isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
        tableTerms := #[⟨#[], #[0], 0⟩] }]
  ]

theorem sampleSchema301C2DP_ok : checkFixedSkeletonDP sampleSchema301C2Cert = true := by
  decide +kernel

/-- Sanity check 5: `k = 3` Engine `0` multi-table (`k = 2`) Pareto DP certificate
plus complete binary partition tree exercising `SPLIT` (`PRED_POS_GE = 9`, `WORD_IN_SET`),
`LEAF`, `EMPTY` (proved empty via `checkEmptyObligation`), `CAND`, and `K5`. -/
def sampleK3Eng0ParetoCert : FixedSkeletonDPCert where
  schemaMode := .k3Engine0 .bh 4
  nTarget := 11
  BFull := 4
  K := 3
  d := 4
  den := 100
  kTables := 2
  filter := {
    K := 3, B0 := 4, gLo := 1, gHi := 2, gMaxTip := 2,
    c2Flag := false, e1Flag := false, psiMode := .off,
    posLo := #[1, 1, 1], posHi := #[2, 2, 2],
    isOrd := #[true, true, true],
    earFu := [], earFm := [],
    reqHasZero := some false, reqDegS5 := none, reqNonportZ := none,
    reqMaxG2 := some true, reqNoOrd00 := none, reqNoOrd000 := none,
    exclWords := [[2, 1, 1]]
  }
  startStates := #[(0, 1), (1, 2)]
  motherTables := #[]
  tableDiffs := #[]
  faceBounds := #[-(S / 4), S / 16]
  bndBounds := #[-(S / 8), S / 32]
  fixedTerms := #[⟨#[], #[], 0⟩, ⟨#[], #[], 0⟩]
  stepEdges := #[
    #[{ srcLocal := 0, dstLocal := 0, gCur := 1, gNext := 1,
        srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
        isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
        tableTerms := #[⟨#[0], #[], 0⟩, ⟨#[1], #[], 0⟩] },
      { srcLocal := 0, dstLocal := 1, gCur := 1, gNext := 2,
        srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
        isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
        tableTerms := #[⟨#[1], #[], 0⟩, ⟨#[0], #[], 0⟩] }],
    #[{ srcLocal := 0, dstLocal := 1, gCur := 1, gNext := 2,
        srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
        isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
        tableTerms := #[⟨#[], #[0], 0⟩, ⟨#[], #[1], 0⟩] },
      { srcLocal := 1, dstLocal := 0, gCur := 2, gNext := 1,
        srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
        isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
        tableTerms := #[⟨#[], #[1], 0⟩, ⟨#[], #[0], 0⟩] }],
    #[{ srcLocal := 1, dstLocal := 0, gCur := 2, gNext := 1,
        srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
        isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
        tableTerms := #[⟨#[], #[0], 0⟩, ⟨#[], #[1], 0⟩] },
      { srcLocal := 0, dstLocal := 0, gCur := 1, gNext := 1,
        srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
        isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
        tableTerms := #[⟨#[], #[1], 0⟩, ⟨#[], #[0], 0⟩] }]
  ]

theorem sampleK3Eng0ParetoDP_ok : checkFixedSkeletonDP sampleK3Eng0ParetoCert = true := by
  decide +kernel

def sampleDomain : DomainSpec where
  nTarget := 11
  B := 4
  K := 3
  d := 4
  gMax := 3
  regime := .bh
  cSS := 0
  sids := [0]

def sampleSkels : Array SkelMeta :=
  #[⟨0, #[3, 3, 3], []⟩]

def samplePartitionTree : PartitionTree :=
  .split (.posGe 0 3)
    .empty
    (.split (.wordInSet [[2, 1, 1]])
      .k5
      (.split (.wordInSet [[1, 2, 1]])
        .cand
        (.leaf 0)))

def checkSamplePartitionTree : Bool :=
  match validatePartitionTree sampleDomain 1 samplePartitionTree with
  | none => false
  | some obs =>
      checkAllEmptyLeaves sampleDomain sampleSkels obs &&
      obs.all fun ob =>
        match ob.kind with
        | .active 0 => checkExclCaps [[2, 1, 1], [1, 2, 1]] ob.k5ExclWords
        | _ => true

theorem samplePartitionTree_ok : checkSamplePartitionTree = true := by
  decide +kernel

/-- Sanity check 6: Direct `PhysLeaf` (`k = 31` / `LEAF_MODE_PHYS`, both sparse-delta
and transposed column-delta modes) on a minimal exact planar disk (`N = 8, B = 3`,
`K = 3, d = 2, E = 18, F = 11`, `7 N - 5 = 51` physical slots) with exact `(0, 0)` edge balance. -/
def samplePhysWord8 : PhysWordTri where
  sid := 0
  word := [1, 1, 1]
  nVerts := 8
  B := 3
  nEdges := 18
  -- 11 faces on 8 vertices (B=3: 0,1,2; interior: 3..7), 18 edges:
  -- bnd edges: 0=(0,1), 1=(1,2), 2=(2,0)
  -- int edges: 3..17 (each appears once with +1 and once with -1 across the 11 faces!)
  faces := #[
    #[(3, 0, 1), (0, 3, 1), (1, 4, -1)],
    #[(3, 1, 1), (1, 5, 1), (2, 3, -1)],
    #[(3, 2, 1), (2, 4, 1), (0, 5, -1)],
    #[(4, 6, 1), (5, 7, 1), (6, 8, 1)],
    #[(4, 6, -1), (5, 9, 1), (7, 10, 1)],
    #[(5, 7, -1), (6, 11, 1), (7, 12, 1)],
    #[(6, 8, -1), (7, 13, 1), (4, 14, 1)],
    #[(4, 9, -1), (6, 15, 1), (7, 16, 1)],
    #[(5, 10, -1), (6, 17, 1), (4, 11, -1)],
    #[(5, 12, -1), (7, 14, -1), (4, 13, -1)],
    #[(6, 15, -1), (7, 16, -1), (5, 17, -1)]
  ]
  bndEdges := #[(0, 1, 0), (1, 2, 1), (2, 0, 2)]
  faceBoundIdxs := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  bndBoundIdxs := #[0, 0, 0]

def samplePhysBaseVec8 : Array Int :=
  (List.range 51).toArray.map fun (i : Nat) => if i == 0 then (10 : Int) else ((i : Int) % 5) - 2

def samplePhysLeaf8Sparse : PhysLeafCert where
  nTarget := 8
  B := 3
  K := 3
  d := 2
  den := 100
  encMode := .sparseDelta
  basePhysVecs := #[samplePhysBaseVec8]
  sparseDeltas := #[[(9, 3), (27, -2)]]
  colDeltas := #[]
  words := #[samplePhysWord8]
  faceBounds := #[-(S / 4)]
  bndBounds := #[-(S / 8)]

def samplePhysLeaf8Col : PhysLeafCert where
  nTarget := 8
  B := 3
  K := 3
  d := 2
  den := 100
  encMode := .colDelta
  basePhysVecs := #[samplePhysBaseVec8]
  sparseDeltas := #[]
  colDeltas := (List.range 51).toArray.map fun i => if i == 9 then #[3] else #[0]
  words := #[samplePhysWord8]
  faceBounds := #[-(S / 4)]
  bndBounds := #[-(S / 8)]

theorem samplePhysLeaf_ok :
    checkPhysLeaf samplePhysLeaf8Sparse = true ∧
    checkPhysLeaf samplePhysLeaf8Col = true := by
  decide +kernel

end DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
