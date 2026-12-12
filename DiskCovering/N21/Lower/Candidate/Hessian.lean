module

public import DiskCovering.N21.Lower.Candidate.AngleDomain
meta import DiskCovering.N21.Lower.Candidate.AngleDomain
public import DiskCovering.N21.Lower.Candidate.Response
meta import DiskCovering.N21.Lower.Candidate.Response
public import DiskCovering.N21.Lower.Candidate.CosineEnvelope
meta import DiskCovering.N21.Lower.Candidate.CosineEnvelope
public import DiskCovering.N21.Lower.Candidate.HessianData
meta import DiskCovering.N21.Lower.Candidate.HessianData
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-! The actual 156 matrix certificates.  Entries are computed from the same
78 response conductances and the complete gap table, using certified rational
sine/cosine enclosures.  The rational upper-triangular matrices are witnesses;
the Lean checker verifies all their interval congruences and strict dominance.
-/

namespace DiskCovering.N21.Lower.Candidate.Hessian

open scoped BigOperators
open Exact.Interval Energy.Graph.IntervalMatrixPositive Energy.Graph.GramDomination

abbrev pairs := DiskCovering.N21.Lower.Candidate.HessianData.pairs

def gapSet (e : Fin 78) : Finset (Fin 13) :=
  let p := pairs e
  if p.2.val - p.1.val ≤ 6 then
    Finset.univ.filter (fun i => p.1.val ≤ i.val ∧ i.val < p.2.val)
  else Finset.univ.filter (fun i => ¬ (p.1.val ≤ i.val ∧ i.val < p.2.val))

def separation (e : Fin 78) : ℕ := (gapSet e).card

def spanQ (v : Fin 156) (e : Fin 78) : ℚ :=
  ∑ i ∈ gapSet e, DiskCovering.N21.Lower.Candidate.AngleDomain.pointQ v i

noncomputable def span (x : Fin 13 → ℝ) (e : Fin 78) : ℝ := ∑ i ∈ gapSet e, x i

def vector (e : Fin 78) (i : Fin 12) : ℚ :=
  (if (pairs e).1.val = i.val + 1 then 1 else 0) -
  (if (pairs e).2.val = i.val + 1 then 1 else 0)

noncomputable def lower (k : ℕ) (x : ℝ) : ℝ :=
  if k ≤ 2 then Real.cos x else if k = 3 then DiskCovering.N21.Lower.Candidate.CosineEnvelope.clippedCos x
  else DiskCovering.N21.Lower.Candidate.CosineEnvelope.tangent (2 * Real.pi * k / 13) x

noncomputable def matrix (x : Fin 13 → ℝ) (i j : Fin 12) : ℝ :=
  ∑ e : Fin 78,
    (2 * DiskCovering.N21.Lower.Candidate.Response.conductance (pairs e).1 (pairs e).2 *
      lower (separation e) (2 * Real.pi * span x e)) *
      (vector e i : ℝ) * (vector e j : ℝ)

def piBox : Bounds :=
  ⟨314159265358979323846 / 10^20, 314159265358979323847 / 10^20⟩

theorem piBox_contains : Contains piBox Real.pi := by
  constructor
  · have h := Real.pi_gt_d20
    norm_num [piBox] at *
    linarith
  · have h := Real.pi_lt_d20
    norm_num [piBox] at *
    linarith

def cosBox (u : ℚ) : Bounds :=
  ⟨(Exact.Interval.RationalTrig.cosTurnBounds u).1, (Exact.Interval.RationalTrig.cosTurnBounds u).2⟩
def sinBox (u : ℚ) : Bounds :=
  ⟨(Exact.Interval.RationalTrig.sinTurnBounds u).1, (Exact.Interval.RationalTrig.sinTurnBounds u).2⟩

theorem cosBox_contains (u : ℚ) (hu : 0 ≤ u ∧ u ≤ 1) :
    Contains (cosBox u) (Real.cos (2 * Real.pi * (u : ℝ))) :=
  Exact.Interval.RationalTrig.cosTurn_enclosed u hu

theorem sinBox_contains (u : ℚ) (hu : 0 ≤ u ∧ u ≤ 1) :
    Contains (sinBox u) (Real.sin (2 * Real.pi * (u : ℝ))) :=
  Exact.Interval.RationalTrig.sinTurn_enclosed u hu

def lowerBox (k : ℕ) (u : ℚ) : Bounds :=
  if k ≤ 2 then cosBox u else if k = 3 then
    if u ≤ 1 / 4 then cosBox u else scaleBounds piBox (1 / 2 - 2 * u)
  else
    let t : ℚ := k / 13
    subBounds (cosBox t)
      (mulBounds (sinBox t) (mulBounds (scaleBounds piBox 2) (pointBounds (u-t))))

theorem lowerBox_contains (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 6)
    (u : ℚ) (hu : 0 ≤ u ∧ u ≤ 1) :
    Contains (lowerBox k u) (lower k (2 * Real.pi * (u : ℝ))) := by
  by_cases hk2 : k ≤ 2
  · simpa [lowerBox, lower, hk2] using cosBox_contains u hu
  · by_cases hk3 : k = 3
    · by_cases hu4 : u ≤ 1 / 4
      · have huR : (u : ℝ) ≤ ((1/4 : ℚ) : ℝ) := by exact_mod_cast hu4
        norm_num at huR
        have hx : 2 * Real.pi * (u : ℝ) ≤ Real.pi / 2 := by
          nlinarith [mul_le_mul_of_nonneg_left huR (by positivity : 0 ≤ 2*Real.pi)]
        simp only [lowerBox, lower, ite_eq_right hk2, ite_eq_left hk3, ite_eq_left hu4,
          DiskCovering.N21.Lower.Candidate.CosineEnvelope.clippedCos, ite_eq_left hx]
        exact cosBox_contains u hu
      · have huQ : (1/4 : ℚ) < u := lt_of_not_ge hu4
        have huR : ((1/4 : ℚ) : ℝ) < (u : ℝ) := by exact_mod_cast huQ
        norm_num at huR
        have hx : ¬ 2 * Real.pi * (u : ℝ) ≤ Real.pi / 2 := by
          have h := mul_lt_mul_of_pos_left huR (by positivity : 0 < 2*Real.pi)
          nlinarith
        simp only [lowerBox, lower, ite_eq_right hk2, ite_eq_left hk3, ite_eq_right hu4,
          DiskCovering.N21.Lower.Candidate.CosineEnvelope.clippedCos, ite_eq_right hx]
        have he : Real.pi * ((1/2 - 2*u : ℚ) : ℝ) =
            Real.pi / 2 - 2 * Real.pi * (u : ℝ) := by push_cast; ring
        rw [← he]
        exact scaleBounds_contains piBox_contains (1/2 - 2*u)
    · let t : ℚ := k / 13
      have ht : 0 ≤ t ∧ t ≤ 1 := by
        dsimp [t]
        constructor
        · positivity
        · have h : (k : ℚ) ≤ 6 := by exact_mod_cast hk.2
          linarith
      have h := subBounds_contains (cosBox_contains t ht)
        (mulBounds_contains (sinBox_contains t ht)
          (mulBounds_contains (scaleBounds_contains piBox_contains 2) (pointBounds_contains (u-t))))
      convert h using 1
      · simp [lowerBox, hk2, hk3, t]
      · have htR : (t : ℝ) = (k : ℝ) / 13 := by simp [t]
        have hangle : 2 * Real.pi * (k : ℝ) / 13 = 2 * Real.pi * (t : ℝ) := by
          rw [htR]
          ring
        have hdiff : Real.pi * ((2 : ℚ) : ℝ) * ((u - t : ℚ) : ℝ) =
            2 * Real.pi * (u : ℝ) - 2 * Real.pi * (t : ℝ) := by
          push_cast
          ring
        simp only [lower, ite_eq_right hk2, ite_eq_right hk3, hangle,
          DiskCovering.N21.Lower.Candidate.CosineEnvelope.tangent, hdiff]

def coefficientBox (v : Fin 156) (e : Fin 78) : Bounds :=
  DiskCovering.N21.Lower.Candidate.Response.outward (mulBounds
    (scaleBounds (DiskCovering.N21.Lower.Candidate.Response.result (DiskCovering.N21.Lower.Candidate.Data.anchorNode (pairs e).1) (DiskCovering.N21.Lower.Candidate.Data.anchorNode (pairs e).2)) 2)
    (lowerBox (separation e) (spanQ v e)))

def coefficientData (v : Fin 156) : Array Bounds := Array.ofFn (coefficientBox v)

def coefficients (v : Fin 156) (e : Fin 78) : Bounds :=
  (coefficientData v).getD e.val ⟨0, 0⟩

theorem coefficients_eq (v : Fin 156) (e : Fin 78) :
    coefficients v e = coefficientBox v e := by
  simp [coefficients, coefficientData]

/-- Hold the 78 coefficient intervals while building this vertex's matrix.
The array itself, rather than a function rebuilding it, is passed onwards. -/
def matrixBoxData (v : Fin 156) : Array (Array Bounds) :=
  let c := coefficientData v
  matrixData (fun i j : Fin 12 => sumBounds (fun e : Fin 78 =>
    scaleBounds (scaleBounds (c.getD e.val ⟨0, 0⟩) (vector e i)) (vector e j)))

def matrixBox (v : Fin 156) : Fin 12 → Fin 12 → Bounds :=
  matrixRead ⟨0, 0⟩ (matrixBoxData v)

theorem matrixBox_eq (v : Fin 156) (i j : Fin 12) :
    matrixBox v i j = sumBounds (fun e : Fin 78 =>
      scaleBounds (scaleBounds (coefficientBox v e) (vector e i)) (vector e j)) := by
  simp [matrixBox, matrixBoxData, matrixRead_matrixData, coefficientData]

def dataCheck : Bool := decide (
  (∀ e : Fin 78, (pairs e).1 < (pairs e).2 ∧ 1 ≤ separation e ∧ separation e ≤ 6) ∧
  (∀ v : Fin 156, ∀ e : Fin 78, 0 ≤ spanQ v e ∧ spanQ v e ≤ 1))

def vertexCheck (v : Fin 156) : Bool :=
  let a := matrixBoxData v
  triangularCheck (DiskCovering.N21.Lower.Candidate.HessianData.transform v) &&
    dominanceCheckArray (DiskCovering.N21.Lower.Candidate.HessianData.transform v)
      (matrixRead ⟨0, 0⟩ a : Fin 12 → Fin 12 → Bounds)

private def allVerticesCheck {n : ℕ} (check : Fin n → Bool) : Bool :=
  decide (∀ v : Fin n, check v = true)

-- Prove soundness before specializing to the closed certificate, so that
-- elaboration and kernel checking do not evaluate the 156 matrices.
private theorem allVerticesCheck_sound {n : ℕ} (check : Fin n → Bool)
    (accepted : allVerticesCheck check = true) (v : Fin n) : check v = true :=
  (@of_decide_eq_true (∀ w : Fin n, check w = true) _ accepted) v

@[no_expose] def positiveCheck : Bool := allVerticesCheck vertexCheck

theorem vertexCheck_eq (v : Fin 156) :
    vertexCheck v =
      (triangularCheck (DiskCovering.N21.Lower.Candidate.HessianData.transform v) &&
        dominanceCheck (congruenceBounds (DiskCovering.N21.Lower.Candidate.HessianData.transform v) (matrixBox v))) := by
  simp only [vertexCheck, dominanceCheckArray_eq, matrixBox]

theorem actual_dataCheck : dataCheck = true := by native_decide
theorem actual_positiveCheck : positiveCheck = true := by native_decide

/-- The response-energy conversion needs all unordered pairs, exactly once.
This small gate concerns only the original finite table, not real energies. -/
def pairEnumerationCheck : Bool := decide (
  Function.Injective pairs ∧
  ∀ p : Fin 13 × Fin 13, p.1 < p.2 → ∃ e : Fin 78, pairs e = p)

theorem actual_pairEnumerationCheck : pairEnumerationCheck = true := by native_decide

theorem pairs_injective : Function.Injective pairs :=
  (of_decide_eq_true actual_pairEnumerationCheck).1

theorem pairs_surjective (p : Fin 13 × Fin 13) (hp : p.1 < p.2) :
    ∃ e : Fin 78, pairs e = p :=
  (of_decide_eq_true actual_pairEnumerationCheck).2 p hp

theorem separation_bounds (e : Fin 78) : 1 ≤ separation e ∧ separation e ≤ 6 := by
  have h := of_decide_eq_true actual_dataCheck
  exact (h.1 e).2

theorem pair_lt (e : Fin 78) : (pairs e).1 < (pairs e).2 := by
  have h := of_decide_eq_true actual_dataCheck
  exact (h.1 e).1

theorem pair_distinct (e : Fin 78) : (pairs e).1 ≠ (pairs e).2 :=
  ne_of_lt (pair_lt e)

theorem spanQ_cast (v : Fin 156) (e : Fin 78) :
    (spanQ v e : ℝ) = span (DiskCovering.N21.Lower.Candidate.AngleDomain.point v) e := by
  simp [spanQ, span, Rat.cast_sum, DiskCovering.N21.Lower.Candidate.AngleDomain.cast_pointQ]

theorem matrixBox_contains (v : Fin 156) (i j : Fin 12) :
    Contains (matrixBox v i j) (matrix (DiskCovering.N21.Lower.Candidate.AngleDomain.point v) i j) := by
  rw [matrixBox_eq]
  unfold matrix
  apply sumBounds_contains
  intro e
  have hc := DiskCovering.N21.Lower.Candidate.Response.result_contains (DiskCovering.N21.Lower.Candidate.Data.anchorNode (pairs e).1) (DiskCovering.N21.Lower.Candidate.Data.anchorNode (pairs e).2)
  have hd := of_decide_eq_true actual_dataCheck
  have ht := lowerBox_contains (separation e) (separation_bounds e) (spanQ v e) (hd.2 v e)
  rw [spanQ_cast] at ht
  have hw := DiskCovering.N21.Lower.Candidate.Response.outward_contains (mulBounds_contains (scaleBounds_contains hc 2) ht)
  have hb := scaleBounds_contains (scaleBounds_contains hw (vector e i)) (vector e j)
  simpa [coefficientBox, DiskCovering.N21.Lower.Candidate.Response.conductance,
    mul_comm (2 : ℝ)] using hb

/-- Every one of the 156 actual matrices is strictly positive on all nonzero
12-dimensional angle variations. -/
theorem vertex_positive (v : Fin 156) (u : Fin 12 → ℝ) (hu : u ≠ 0) :
    0 < quad (matrix (DiskCovering.N21.Lower.Candidate.AngleDomain.point v)) u := by
  have hv := allVerticesCheck_sound vertexCheck actual_positiveCheck v
  rw [vertexCheck_eq, Bool.and_eq_true] at hv
  exact congruence_positive (DiskCovering.N21.Lower.Candidate.HessianData.transform v) (matrixBox v) hv.1 hv.2
    (matrix (DiskCovering.N21.Lower.Candidate.AngleDomain.point v)) (matrixBox_contains v) u hu

end DiskCovering.N21.Lower.Candidate.Hessian
