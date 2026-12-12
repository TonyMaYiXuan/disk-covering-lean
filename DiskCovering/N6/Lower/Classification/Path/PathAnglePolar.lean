module

public import DiskCovering.N6.Lower.Classification.Path.PathAngleData
public import DiskCovering.N6.Lower.Classification.Fan.FiniteIntervals
public import DiskCovering.N6.Lower.Classification.Fan.FinitePolarTuples
public import DiskCovering.Energy.Analytic.QuarticCosineInterval
public import DiskCovering.N6.Lower.Energy.QuarticSimplexPermutation
public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import DiskCovering.N6.Lower.Exact.SixthTurnTrig

@[expose] public section

/-! A quartic lower envelope on the original five-variable deficit slab,
written in six barycentric coordinates including the slack variable. -/

namespace DiskCovering.N6.Lower.Classification.Path.PathAngle

open scoped BigOperators
open DiskCovering.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.Energy.Analytic.Exact.CosineBoxCertificate
open DiskCovering.Exact.Interval DiskCovering.N6.Lower.Exact.SixthTurnTrig
open Fan.FiniteIntervals
open Fan.FiniteCertificate (Tuple sortTuple)
open DiskCovering.N6.Lower.Classification.Path.PathStress

def coefficientScale : ℚ := 10^14

private def step (k : Fin 15) : ℤ :=
  ((pairLeft k).val : ℤ) - ((pairRight k).val : ℤ)

private def vertexBox (k : Fin 15) (q : Fin 6) : Bounds :=
  subBounds
    (scaleBounds (subBounds (pointBounds (59/50))
      (scaleBounds DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds (1/3))) (step k : ℚ))
    (pointBounds (if (terms k).first ≤ q.val ∧ q.val < (terms k).last then 4/5 else 0))

private def roundedRadius (k : Fin 15) : ℚ :=
  let r := (Finset.univ : Finset (Fin 6)).sup' Finset.univ_nonempty
    (fun q => absUpper (vertexBox k q))
  (Int.ceil (r * coefficientScale) : ℚ)/coefficientScale

private def polarInterval (k : Fin 15) (t : Tuple) : Bounds :=
  polarBox (vertexBox k)
    (DiskCovering.Energy.Analytic.QuarticCosineInterval.polynomialBox (cosBox (step k)) (sinBox (step k))
      (roundedRadius k)) t

private def errorInterval (k : Fin 15) : ℚ :=
  DiskCovering.Energy.Analytic.QuarticCosineInterval.errorUpper (cosBox (step k)) (sinBox (step k)) (roundedRadius k)

private def lowerCoefficient (t : Tuple) : ℚ :=
  ∑ k : Fin 15, (terms k).weight * (1 - (polarInterval k t).hi - errorInterval k)

@[no_expose] def rootCoefficient (t : Tuple) : ℤ :=
  ⌊coefficientScale * lowerCoefficient t⌋

noncomputable section

def coordinates (x : Fin 5 → ℝ) : Fin 6 → ℝ :=
  Fin.lastCases (1 - ∑ q, (5/4 : ℝ) * x q) (fun q => (5/4 : ℝ) * x q)

theorem coordinates_nonneg (x : Fin 5 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ (4/5 : ℝ)) :
    ∀ q, 0 ≤ coordinates x q := by
  intro q
  refine Fin.lastCases ?_ (fun i => ?_) q
  · simp only [coordinates, Fin.lastCases_last, ← Finset.mul_sum]
    linarith
  · simpa only [coordinates, Fin.lastCases_castSucc] using
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 5/4) (hx i)

theorem coordinates_sum (x : Fin 5 → ℝ) : ∑ q, coordinates x q = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [coordinates, Fin.lastCases_castSucc, Fin.lastCases_last]
  ring

private def phaseCenter (k : Fin 15) : ℝ := (step k : ℝ) * Real.pi/3

private def vertex (k : Fin 15) (q : Fin 6) : ℝ :=
  (step k : ℝ) * (59/50 - Real.pi/3) -
    (if (terms k).first ≤ q.val ∧ q.val < (terms k).last then 4/5 else 0)

private theorem phase_eq (k : Fin 15) (x : Fin 5 → ℝ) :
    (terms k).phase x = phaseCenter k + ∑ q, coordinates x q * vertex k q := by
  simp only [vertex, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    coordinates_sum, one_mul]
  have hsum : (∑ q : Fin 6, coordinates x q *
      (if (terms k).first ≤ q.val ∧ q.val < (terms k).last then 4/5 else 0)) =
      DiskCovering.Exact.Interval.GapAngleBox.segmentSumR x (terms k).first (terms k).last := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ ((terms k).first ≤ (Fin.last 5).val ∧ (Fin.last 5).val < (terms k).last) := by
      have hb := (pairLeft k).isLt
      change ¬ ((pairRight k).val ≤ 5 ∧ 5 < (pairLeft k).val)
      omega
    simp only [hlast, ite_false, mul_zero, add_zero]
    change _ = ∑ q : Fin 5, if (terms k).first ≤ q.val ∧ q.val < (terms k).last then x q else 0
    apply Finset.sum_congr rfl
    intro q _
    simp only [Fin.val_castSucc, coordinates, Fin.lastCases_castSucc]
    split_ifs <;> ring
  rw [hsum]
  simp only [DiskCovering.Energy.Analytic.Exact.CosineBoxCertificate.Term.phase, phaseCenter, terms, step]
  push_cast
  ring

private theorem vertexBox_contains (k : Fin 15) (q : Fin 6) :
    Contains (vertexBox k q) (vertex k q) := by
  let d : ℚ := if (terms k).first ≤ q.val ∧ q.val < (terms k).last then 4/5 else 0
  have hc := subBounds_contains (pointBounds_contains (59/50))
    (scaleBounds_contains DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains (1/3))
  have h := subBounds_contains (scaleBounds_contains hc (step k : ℚ)) (pointBounds_contains d)
  have heq : (((59 / 50 : ℚ) : ℝ) - Real.pi * ((1 / 3 : ℚ) : ℝ)) *
      (((step k : ℤ) : ℚ) : ℝ) - (d : ℝ) = vertex k q := by
    dsimp only [d, vertex]
    split_ifs <;> push_cast <;> ring
  rw [heq] at h
  exact h

private theorem absUpper_le_radius (k : Fin 15) (q : Fin 6) :
    absUpper (vertexBox k q) ≤ roundedRadius k := by
  unfold roundedRadius
  let r := (Finset.univ : Finset (Fin 6)).sup' Finset.univ_nonempty
    (fun q => absUpper (vertexBox k q))
  change absUpper (vertexBox k q) ≤ (Int.ceil (r * coefficientScale) : ℚ)/coefficientScale
  refine (Finset.le_sup' (fun q => absUpper (vertexBox k q)) (Finset.mem_univ q)).trans ?_
  apply (le_div_iff₀ (by norm_num [coefficientScale])).mpr
  exact Int.le_ceil _

private theorem vertex_abs (k : Fin 15) (q : Fin 6) : |vertex k q| ≤ (roundedRadius k : ℝ) :=
  (absUpper_sound (vertexBox_contains k q)).trans (by exact_mod_cast absUpper_le_radius k q)

private theorem polarInterval_contains (k : Fin 15) (t : Tuple) :
    Contains (polarInterval k (sortTuple t))
      (DiskCovering.Energy.Simplex.QuarticSimplex.cosinePolar (vertex k) (phaseCenter k) (roundedRadius k : ℝ) t) := by
  have h := polarBox_contains _ _ _ _ (vertexBox_contains k)
    (DiskCovering.Energy.Analytic.QuarticCosineInterval.polynomialBox_contains
      (cos_contains (step k)) (sin_contains (step k)) (roundedRadius k)) (sortTuple t)
  simpa only [polarInterval, phaseCenter, DiskCovering.Energy.Simplex.QuarticSimplex.cosinePolar, sortTuple,
    DiskCovering.N6.Lower.Energy.QuarticSimplex.polar_comp_perm] using h

private theorem errorInterval_sound (k : Fin 15) :
    DiskCovering.Energy.Analytic.TrigonometricQuartic.error (phaseCenter k) (roundedRadius k : ℝ) ≤ (errorInterval k : ℝ) := by
  have hR := (absUpper_nonneg (vertexBox k 0)).trans (absUpper_le_radius k 0)
  exact DiskCovering.Energy.Analytic.QuarticCosineInterval.errorUpper_sound (cos_contains (step k)) (sin_contains (step k)) hR

private theorem weight_nonneg (k : Fin 15) : 0 ≤ ((terms k).weight : ℝ) := by
  fin_cases k <;> norm_num [terms, pairWeight]

private theorem rootCoefficient_sound (t : Tuple) :
    (rootCoefficient (sortTuple t) : ℝ) / (coefficientScale : ℝ) ≤
      ∑ k : Fin 15, ((terms k).weight : ℝ) *
        (1 - DiskCovering.Energy.Simplex.QuarticSimplex.cosinePolar (vertex k) (phaseCenter k) (roundedRadius k : ℝ) t -
          DiskCovering.Energy.Analytic.TrigonometricQuartic.error (phaseCenter k) (roundedRadius k : ℝ)) := by
  have hf : (rootCoefficient (sortTuple t) : ℚ) ≤ coefficientScale * lowerCoefficient (sortTuple t) :=
    Int.floor_le _
  have hf' : (rootCoefficient (sortTuple t) : ℝ) ≤
      (coefficientScale : ℝ) * (lowerCoefficient (sortTuple t) : ℝ) := by exact_mod_cast hf
  have hfloor : (rootCoefficient (sortTuple t) : ℝ) / (coefficientScale : ℝ) ≤
      (lowerCoefficient (sortTuple t) : ℝ) :=
    (div_le_iff₀ (by norm_num [coefficientScale])).mpr (by simpa only [mul_comm] using hf')
  refine hfloor.trans ?_
  unfold lowerCoefficient
  push_cast
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left
    (by linarith [(polarInterval_contains k t).2, errorInterval_sound k]) (weight_nonneg k)

theorem average_root_lower (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i ≤ (4/5 : ℝ)) :
    DiskCovering.Energy.Simplex.QuarticSimplex.average (coordinates x)
      (fun t => (rootCoefficient (sortTuple t) : ℝ) / (coefficientScale : ℝ)) ≤
      DiskCovering.Energy.Analytic.Exact.CosineBoxCertificate.energy terms x := by
  have hm := DiskCovering.Energy.Simplex.QuarticSimplex.average_mono (coordinates x) (coordinates_nonneg x hx hs) _ _
    rootCoefficient_sound
  rw [DiskCovering.Energy.Simplex.QuarticSimplex.average_sum] at hm
  simp_rw [DiskCovering.Energy.Simplex.QuarticSimplex.average_smul] at hm
  refine hm.trans (Finset.sum_le_sum fun k _ => ?_)
  have h := DiskCovering.Energy.Simplex.QuarticSimplex.energy_lower (coordinates x) (vertex k)
    (coordinates_nonneg x hx hs) (coordinates_sum x) (phaseCenter k) (roundedRadius k : ℝ)
    (fun t => 1 - DiskCovering.Energy.Simplex.QuarticSimplex.cosinePolar (vertex k) (phaseCenter k) (roundedRadius k : ℝ) t -
      DiskCovering.Energy.Analytic.TrigonometricQuartic.error (phaseCenter k) (roundedRadius k : ℝ))
    (vertex_abs k) (fun _ => le_rfl)
  rw [← phase_eq k x] at h
  exact mul_le_mul_of_nonneg_left h (weight_nonneg k)

end
end DiskCovering.N6.Lower.Classification.Path.PathAngle
