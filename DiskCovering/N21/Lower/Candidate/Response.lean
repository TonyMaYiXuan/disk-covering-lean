module

public import DiskCovering.N21.Lower.Candidate.Stress
meta import DiskCovering.N21.Lower.Candidate.Stress
public import DiskCovering.Energy.Graph.GraphSchurElimination
meta import DiskCovering.Energy.Graph.GraphSchurElimination
public import DiskCovering.Energy.Graph.IntervalMatrixPositive
meta import DiskCovering.Energy.Graph.IntervalMatrixPositive

@[expose] public section

/-! Positive-star elimination of the actual root's 34 free nodes.  Rational
rounding is outward at every step, and the exact real network is linked to
that same interval replay by induction.  The order is all 20 supported centres
followed by all 14 interior witnesses; the 13 cyclic anchors remain. -/

namespace DiskCovering.N21.Lower.Candidate.Response
open Energy.Graph (edgeNetwork weightedEnergy)

open scoped BigOperators
open Exact.Interval Energy.Graph.IntervalMatrixPositive DiskCovering.Energy Energy.Graph

abbrev IMat (n : ℕ) := Fin n → Fin n → Bounds
abbrev RMat (n : ℕ) := Fin n → Fin n → ℝ

private theorem zero_contains : Contains (pointBounds 0) (0 : ℝ) := by
  simpa only [Rat.cast_zero] using pointBounds_contains 0

def grid : ℚ := 10 ^ 60

def outward (b : Bounds) : Bounds :=
  ⟨(⌊b.lo * grid⌋ : ℚ) / grid, (⌈b.hi * grid⌉ : ℚ) / grid⟩

theorem outward_check (b : Bounds) : CheckSubset b (outward b) := by
  have hg : (0 : ℚ) < grid := by norm_num [grid]
  constructor
  · exact (div_le_iff₀ hg).mpr (Int.floor_le (b.lo * grid))
  · exact (le_div_iff₀ hg).mpr (Int.le_ceil (b.hi * grid))

theorem outward_contains {b : Bounds} {x : ℝ} (h : Contains b x) :
    Contains (outward b) x := Exact.Interval.subset (outward_check b) h

def inverseBounds (b : Bounds) : Bounds := ⟨b.hi⁻¹, b.lo⁻¹⟩

theorem inverseBounds_contains {b : Bounds} {x : ℝ}
    (hp : 0 < b.lo) (hx : Contains b x) : Contains (inverseBounds b) x⁻¹ :=
  Exact.Interval.inv ⟨Or.inl hp, le_rfl, le_rfl⟩ hx

def totalBounds {n : ℕ} (W : IMat n) (p : Fin n) : Bounds :=
  sumBounds (fun j => W p j)

def rawStep {n : ℕ} (W : IMat n) (p : Fin n) : IMat n :=
  let d := inverseBounds (totalBounds W p)
  fun i j => if i = p ∨ j = p ∨ i = j then pointBounds 0 else
    outward (addBounds (W i j) (mulBounds (mulBounds (W i p) (W p j)) d))

def step {n : ℕ} (W : IMat n) (p : Fin n) : IMat n :=
  rawStep W p

def replay {n : ℕ} : List (Fin n) → IMat n → IMat n
  | [], W => W
  | p :: ps, W => replay ps (step W p)

def pivotsCheck {n : ℕ} : List (Fin n) → IMat n → Bool
  | [], _ => true
  | p :: ps, W => decide (0 < (totalBounds W p).lo) &&
      pivotsCheck ps (step W p)

/-- The executable replay keeps each intermediate matrix as a concrete
array.  The function-valued replay above is only the mathematical semantics. -/
def replayArray {n : ℕ} : List (Fin n) → Array (Array Bounds) → Array (Array Bounds)
  | [], a => a
  | p :: ps, a => replayArray ps
      (matrixData (step (matrixRead ⟨0, 0⟩ a) p))

def pivotsCheckArray {n : ℕ} : List (Fin n) → Array (Array Bounds) → Bool
  | [], _ => true
  | p :: ps, a =>
      let W : IMat n := matrixRead ⟨0, 0⟩ a
      decide (0 < (totalBounds W p).lo) &&
        pivotsCheckArray ps (matrixData (step W p))

theorem read_matrixData {n : ℕ} (W : IMat n) :
    (matrixRead ⟨0, 0⟩ (matrixData W) : IMat n) = W := by
  funext i j
  exact matrixRead_matrixData ⟨0, 0⟩ W i j

/-- Reading the cached computation recovers exactly the original interval
Schur replay, uniformly in the matrix and in the elimination order. -/
theorem replayArray_read {n : ℕ} (ps : List (Fin n))
    (a : Array (Array Bounds)) :
    (matrixRead ⟨0, 0⟩ (replayArray ps a) : IMat n) =
      replay ps (matrixRead ⟨0, 0⟩ a) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
      rw [replayArray, ih, read_matrixData]
      rfl

theorem pivotsCheckArray_eq {n : ℕ} (ps : List (Fin n))
    (a : Array (Array Bounds)) :
    pivotsCheckArray ps a = pivotsCheck ps (matrixRead ⟨0, 0⟩ a) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
      simp only [pivotsCheckArray, pivotsCheck, ih, read_matrixData]

noncomputable def realReplay {n : ℕ} : List (Fin n) → RMat n → RMat n
  | [], W => W
  | p :: ps, W => realReplay ps (schurEliminate W p)

theorem total_contains {n : ℕ} {B : IMat n} {W : RMat n}
    (h : ∀ i j, Contains (B i j) (W i j)) (p : Fin n) :
    Contains (totalBounds B p) (networkTotal W p) :=
  sumBounds_contains (fun j => h p j)

theorem step_contains {n : ℕ} {B : IMat n} {W : RMat n}
    (h : ∀ i j, Contains (B i j) (W i j)) (p : Fin n)
    (hp : 0 < (totalBounds B p).lo) :
    ∀ i j, Contains (step B p i j) (schurEliminate W p i j) := by
  intro i j
  change Contains (rawStep B p i j) (schurEliminate W p i j)
  by_cases hij : i = p ∨ j = p ∨ i = j
  · simpa only [rawStep, schurEliminate, ite_eq_left hij] using zero_contains
  · have hd := inverseBounds_contains hp (total_contains h p)
    have hn := mulBounds_contains (mulBounds_contains (h i p) (h p j)) hd
    have ht := outward_contains (addBounds_contains (h i j) hn)
    simpa only [rawStep, schurEliminate, ite_eq_right hij, div_eq_mul_inv] using ht

theorem replay_contains {n : ℕ} (ps : List (Fin n))
    {B : IMat n} {W : RMat n} (h : ∀ i j, Contains (B i j) (W i j))
    (hc : pivotsCheck ps B = true) :
    ∀ i j, Contains (replay ps B i j) (realReplay ps W i j) := by
  induction ps generalizing B W with
  | nil => exact h
  | cons p ps ih =>
    have hh : (0 < (totalBounds B p).lo) ∧
        pivotsCheck ps (step B p) = true := by
      simpa only [pivotsCheck, Bool.and_eq_true, decide_eq_true_eq] using hc
    exact ih (step_contains h p hh.1) hh.2

def Good {n : ℕ} (W : RMat n) : Prop :=
  (∀ i j, W i j = W j i) ∧ (∀ i, W i i = 0) ∧ (∀ i j, 0 ≤ W i j)

theorem schur_good {n : ℕ} {W : RMat n} (hW : Good W)
    (p : Fin n) (hp : 0 < networkTotal W p) : Good (schurEliminate W p) := by
  rcases hW with ⟨hs, hd, hn⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = p ∨ j = p ∨ i = j
    · have h' : j = p ∨ i = p ∨ j = i := by aesop
      simp [schurEliminate, h, h']
    · have h' : ¬ (j = p ∨ i = p ∨ j = i) := by aesop
      simp only [schurEliminate, ite_eq_right h, ite_eq_right h']
      rw [hs j i, hs j p, hs p i]
      ring
  · intro i
    simp [schurEliminate]
  · intro i j
    unfold schurEliminate
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hn i j) (div_nonneg (mul_nonneg (hn i p) (hn p j)) hp.le)

theorem replay_energy_le {n : ℕ} (ps : List (Fin n))
    {B : IMat n} {W : RMat n} (hW : Good W)
    (h : ∀ i j, Contains (B i j) (W i j)) (hc : pivotsCheck ps B = true)
    (z : Fin n → Point) : networkEnergy (realReplay ps W) z ≤ networkEnergy W z := by
  induction ps generalizing B W with
  | nil => exact le_rfl
  | cons p ps ih =>
    have hh : (0 < (totalBounds B p).lo) ∧
        pivotsCheck ps (step B p) = true := by
      simpa only [pivotsCheck, Bool.and_eq_true, decide_eq_true_eq] using hc
    have hp : 0 < networkTotal W p :=
      (by exact_mod_cast hh.1 : (0 : ℝ) < ((totalBounds B p).lo : ℝ)).trans_le
        (total_contains h p).1
    exact (ih (schur_good hW p hp) (step_contains h p hh.1) hh.2).trans
      (schurEliminate_energy_le W p z hW.1 hW.2.1 hW.2.2 hp)

def weightData : Array Bounds :=
  Array.ofFn (fun k : Fin 68 => outward (DiskCovering.N21.Lower.Candidate.Stress.weightExpr k).enclose)

def weightBounds (k : Fin 68) : Bounds := weightData.getD k.val ⟨0, 0⟩

theorem weightBounds_eq (k : Fin 68) :
    weightBounds k = outward (DiskCovering.N21.Lower.Candidate.Stress.weightExpr k).enclose := by
  simp [weightBounds, weightData]

theorem weightBounds_contains (k : Fin 68) : Contains (weightBounds k) (DiskCovering.N21.Lower.Candidate.Stress.weight k) := by
  rw [weightBounds_eq]
  exact outward_contains (Root.Expr.enclose_sound (DiskCovering.N21.Lower.Candidate.Stress.weightExpr k))

def initialEntry (i j : Fin 47) : Bounds :=
  sumBounds (fun k : Fin 68 =>
    if (DiskCovering.N21.Lower.Candidate.Data.rod k).1 ≠ (DiskCovering.N21.Lower.Candidate.Data.rod k).2 then
      addBounds
        (if (DiskCovering.N21.Lower.Candidate.Data.rod k).1 = i ∧ (DiskCovering.N21.Lower.Candidate.Data.rod k).2 = j then weightBounds k else pointBounds 0)
        (if (DiskCovering.N21.Lower.Candidate.Data.rod k).1 = j ∧ (DiskCovering.N21.Lower.Candidate.Data.rod k).2 = i then weightBounds k else pointBounds 0)
    else pointBounds 0)

def initialData : Array (Array Bounds) := matrixData initialEntry

def initial : IMat 47 := matrixRead ⟨0, 0⟩ initialData

theorem initial_eq : initial = initialEntry := read_matrixData initialEntry

noncomputable def realInitial : RMat 47 := edgeNetwork DiskCovering.N21.Lower.Candidate.Data.rod DiskCovering.N21.Lower.Candidate.Stress.weight

theorem initial_contains (i j : Fin 47) : Contains (initial i j) (realInitial i j) := by
  rw [initial_eq]
  unfold initialEntry realInitial edgeNetwork
  apply sumBounds_contains
  intro k
  split_ifs <;>
    first | exact zero_contains |
      exact addBounds_contains (weightBounds_contains k) (weightBounds_contains k) |
      exact addBounds_contains (weightBounds_contains k) zero_contains |
      exact addBounds_contains zero_contains (weightBounds_contains k) |
      exact addBounds_contains zero_contains zero_contains

theorem realInitial_good : Good realInitial := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold realInitial edgeNetwork
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  · intro i
    unfold realInitial edgeNetwork
    apply Finset.sum_eq_zero
    intro k _
    by_cases he : (DiskCovering.N21.Lower.Candidate.Data.rod k).1 = (DiskCovering.N21.Lower.Candidate.Data.rod k).2
    · simp [he]
    · have hnot : ¬ ((DiskCovering.N21.Lower.Candidate.Data.rod k).1 = i ∧ (DiskCovering.N21.Lower.Candidate.Data.rod k).2 = i) := by aesop
      simp [he, hnot]
  · intro i j
    unfold realInitial edgeNetwork
    apply Finset.sum_nonneg
    intro k _
    split_ifs <;> (try simp only [add_zero, zero_add]) <;>
      first | exact le_rfl | exact (DiskCovering.N21.Lower.Candidate.Stress.weight_positive k).le |
        exact add_nonneg (DiskCovering.N21.Lower.Candidate.Stress.weight_positive k).le (DiskCovering.N21.Lower.Candidate.Stress.weight_positive k).le

def order : List (Fin 47) := (List.finRange 34).map (fun i => ⟨13 + i.val, by omega⟩)

def resultData : Array (Array Bounds) := replayArray order initialData

def result : IMat 47 := matrixRead ⟨0, 0⟩ resultData

theorem result_eq : result = replay order initial :=
  replayArray_read order initialData
noncomputable def realResult : RMat 47 := realReplay order realInitial

/-- Both 34 positive pivots and all 78 surviving positive conductances are
computed from the original same-root polynomial weights. -/
def check : Bool := pivotsCheckArray order initialData && decide (
  ∀ i j : Fin 13, i ≠ j → 0 < (result (DiskCovering.N21.Lower.Candidate.Data.anchorNode i) (DiskCovering.N21.Lower.Candidate.Data.anchorNode j)).lo)

theorem actual_check : check = true := by native_decide

theorem actual_pivotsCheck : pivotsCheck order initial = true :=
  by simpa only [pivotsCheckArray_eq, initial] using
    (Bool.and_eq_true_iff.mp actual_check).1

theorem result_contains (i j : Fin 47) : Contains (result i j) (realResult i j) := by
  rw [result_eq]
  exact replay_contains order initial_contains actual_pivotsCheck i j

noncomputable def conductance (i j : Fin 13) : ℝ :=
  realResult (DiskCovering.N21.Lower.Candidate.Data.anchorNode i) (DiskCovering.N21.Lower.Candidate.Data.anchorNode j)

theorem conductance_positive {i j : Fin 13} (hij : i ≠ j) :
    0 < conductance i j := by
  have h : ∀ i j : Fin 13, i ≠ j →
      0 < (result (DiskCovering.N21.Lower.Candidate.Data.anchorNode i) (DiskCovering.N21.Lower.Candidate.Data.anchorNode j)).lo :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp actual_check).2
  exact (by exact_mod_cast h i j hij :
    (0 : ℝ) < ((result (DiskCovering.N21.Lower.Candidate.Data.anchorNode i) (DiskCovering.N21.Lower.Candidate.Data.anchorNode j)).lo : ℝ)).trans_le
      (result_contains (DiskCovering.N21.Lower.Candidate.Data.anchorNode i) (DiskCovering.N21.Lower.Candidate.Data.anchorNode j)).1

theorem eliminated_energy_le (z : Fin 47 → Point) :
    networkEnergy realResult z ≤ weightedEnergy DiskCovering.N21.Lower.Candidate.Data.rod DiskCovering.N21.Lower.Candidate.Stress.weight z := by
  have h := replay_energy_le order realInitial_good initial_contains actual_pivotsCheck z
  simpa only [realResult, realInitial, networkEnergy_edgeNetwork] using h

theorem competitor_response_le (z : Fin 47 → Point) (ρ : ℝ)
    (hrod : ∀ k : Fin 68, sqDist (z (DiskCovering.N21.Lower.Candidate.Data.rod k).1) (z (DiskCovering.N21.Lower.Candidate.Data.rod k).2) ≤ ρ ^ 2) :
    networkEnergy realResult z ≤ ρ ^ 2 :=
  (eliminated_energy_le z).trans (DiskCovering.N21.Lower.Candidate.Stress.competitor_energy_le z ρ hrod)

end DiskCovering.N21.Lower.Candidate.Response
