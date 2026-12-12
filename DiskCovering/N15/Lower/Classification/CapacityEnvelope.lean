module

public import DiskCovering.N15.Lower.Classification.CapacityMonotonicity

@[expose] public section

/-!
Finite affine majorants on the complete physical responsibility interval.
Every cell checks a strict value bound at its left endpoint.  Monotonicity
extends that bound through the cell, while the affine function is bounded
below by its value at the right endpoint.  Exact endpoint matching proves
that the cells cover the full domain, including the square-root endpoint.

This is the N15 replacement for formalizing the full second-derivative
concavity proof.  The certificate is purely rational; `affineCheck_sound`
is the continuous soundness theorem.
-/

namespace DiskCovering.N15.Lower.Classification

open scoped BigOperators

structure CapacityCell where
  right : ℚ
  point : CapacityPointCertificate
  deriving DecidableEq, Repr

structure AffineCapacityCertificate where
  base : ℚ
  bound : ℚ
  slope : ℚ
  cells : List CapacityCell
  deriving DecidableEq, Repr

def cellArithmetic (base bound slope lo : ℚ) (c : CapacityCell) : Prop :=
  0 ≤ lo ∧ c.point.a = lo ∧ lo < c.right ∧
    c.right ≤ responsibilityCapRat ∧
    c.point.bound ≤ bound + slope * (base - c.right)

instance (base bound slope lo : ℚ) (c : CapacityCell) :
    Decidable (cellArithmetic base bound slope lo c) := by
  unfold cellArithmetic
  infer_instance

def cellsCheck (base bound slope : ℚ) : ℚ → List CapacityCell → Bool
  | lo, [] => decide (lo = responsibilityCapRat)
  | lo, c :: cs =>
      pointCheck c.point && decide (cellArithmetic base bound slope lo c) &&
        cellsCheck base bound slope c.right cs

def affineCheck (c : AffineCapacityCertificate) : Bool :=
  decide (0 ≤ c.slope) && cellsCheck c.base c.bound c.slope 0 c.cells

theorem cellsCheck_sound (base bound slope lo : ℚ) (cs : List CapacityCell)
    (hslope : 0 ≤ slope) (h : cellsCheck base bound slope lo cs = true)
    {a : ℝ} (ha : PhysicalResponsibility a) (hlo : (lo : ℝ) ≤ a) :
    singleCapacity a < (bound : ℝ) + (slope : ℝ) * ((base : ℝ) - a) := by
  have haCap : a < responsibilityCap :=
    ha.2.trans_lt physicalResponsibilityLimit_lt_cap
  induction cs generalizing lo with
  | nil =>
    have he : lo = responsibilityCapRat := by
      simpa only [cellsCheck, decide_eq_true_eq] using h
    have heR : (lo : ℝ) = responsibilityCap := by rw [he]; rfl
    rw [heR] at hlo
    exact False.elim ((not_lt_of_ge hlo) haCap)
  | cons c cs ih =>
    have hc : pointCheck c.point = true ∧
        cellArithmetic base bound slope lo c ∧
        cellsCheck base bound slope c.right cs = true := by
      simpa only [cellsCheck, Bool.and_eq_true_iff, decide_eq_true_eq, and_assoc] using h
    obtain ⟨hzero, he, hlt, hright, hline⟩ := hc.2.1
    by_cases haright : a ≤ (c.right : ℝ)
    · have hlo0 : (0 : ℝ) ≤ lo := by exact_mod_cast hzero
      have heR : (c.point.a : ℝ) = (lo : ℝ) := by rw [he]
      have hpDom : PhysicalResponsibility c.point.a := by
        rw [PhysicalResponsibility, Set.mem_Icc, heR]
        exact ⟨hlo0, hlo.trans ha.2⟩
      have hmono := singleCapacity_antitone hpDom ha (by simpa [heR] using hlo)
      have hpoint := (pointCheck_sound c.point hc.1).2
      have hlineR : (c.point.bound : ℝ) ≤ (bound : ℝ) +
          (slope : ℝ) * ((base : ℝ) - (c.right : ℝ)) := by exact_mod_cast hline
      have hslopeR : (0 : ℝ) ≤ slope := by exact_mod_cast hslope
      have hlinear : (bound : ℝ) + (slope : ℝ) * ((base : ℝ) - (c.right : ℝ)) ≤
          (bound : ℝ) + (slope : ℝ) * ((base : ℝ) - a) := by
        have hp := mul_le_mul_of_nonneg_left
          (sub_le_sub_left haright (base : ℝ)) hslopeR
        linarith
      exact ((hmono.trans_lt hpoint).trans_le hlineR).trans_le hlinear
    · exact ih c.right hc.2.2 (le_of_lt (lt_of_not_ge haright))

theorem affineCheck_sound (c : AffineCapacityCertificate)
    (h : affineCheck c = true) {a : ℝ} (ha : PhysicalResponsibility a) :
    singleCapacity a < (c.bound : ℝ) + (c.slope : ℝ) * ((c.base : ℝ) - a) := by
  have hc : 0 ≤ c.slope ∧ cellsCheck c.base c.bound c.slope 0 c.cells = true := by
    simpa only [affineCheck, Bool.and_eq_true_iff, decide_eq_true_eq] using h
  exact cellsCheck_sound c.base c.bound c.slope 0 c.cells hc.1 hc.2 ha
    (by simpa using ha.1)

/-- The exact same affine majorant applies to unequal real responsibilities.
Only their total resource is used; neither equality nor symmetry is assumed. -/
theorem sum_singleCapacity_lt (c : AffineCapacityCertificate)
    (hc : affineCheck c = true) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hne : s.Nonempty) (a : ι → ℝ)
    (ha : ∀ i ∈ s, PhysicalResponsibility (a i))
    (hresource : (s.card : ℝ) * (c.base : ℝ) ≤ ∑ i ∈ s, a i) :
    (∑ i ∈ s, singleCapacity (a i)) < (s.card : ℝ) * (c.bound : ℝ) := by
  have hterm (i : ι) (hi : i ∈ s) := affineCheck_sound c hc (ha i hi)
  obtain ⟨j, hj⟩ := hne
  have hsum : (∑ i ∈ s, singleCapacity (a i)) <
      ∑ i ∈ s, ((c.bound : ℝ) + (c.slope : ℝ) * ((c.base : ℝ) - a i)) :=
    Finset.sum_lt_sum (fun i hi => (hterm i hi).le) ⟨j, hj, hterm j hj⟩
  have he : (∑ i ∈ s, ((c.bound : ℝ) + (c.slope : ℝ) * ((c.base : ℝ) - a i))) =
      (s.card : ℝ) * (c.bound : ℝ) +
        (c.slope : ℝ) * ((s.card : ℝ) * (c.base : ℝ) - ∑ i ∈ s, a i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  have hslope : (0 : ℝ) ≤ (c.slope : ℝ) := by
    have hq : 0 ≤ c.slope := by
      have hh : decide (0 ≤ c.slope) = true := (Bool.and_eq_true_iff.mp hc).1
      exact of_decide_eq_true hh
    exact_mod_cast hq
  have hcorrection := mul_nonpos_of_nonneg_of_nonpos hslope
    (sub_nonpos.mpr hresource)
  rw [he] at hsum
  linarith

end DiskCovering.N15.Lower.Classification
