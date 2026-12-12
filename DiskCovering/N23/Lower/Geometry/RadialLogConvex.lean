module

public import DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! The logarithm of the original owner radial lower bound is convex
on the complete physical arc domain. Thus two unequal original arcs
pay at least the radial product of their midpoint. This is the midpoint
step in the internal two-owner lens, with no equality of arcs assumed. -/
namespace DiskCovering.N23.Lower.Geometry.RadialLogConvex
open Root (U)

open Energy.SupportCapacity
noncomputable section

def value (a : ℝ) : ℝ := Real.log (radialT U a)
def first (a : ℝ) : ℝ := radialFirst U a/radialT U a
def second (a : ℝ) : ℝ := radialSecond U a/radialT U a-(first a)^2

theorem radius_pos {a : ℝ} (ha : a ∈ physicalDomain U) : 0 < radialT U a := by
  have h := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  linarith only [h]

theorem hasDerivAt_value {a : ℝ} (ha : a ∈ Set.Ico 0 (maxArc U)) :
    HasDerivAt value (first a) a :=
  (Energy.SupportCapacity.hasDerivAt_radialT DiskCovering.N23.Lower.Geometry.EarCurvature.upper_pos.ne'
    (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)).log (radius_pos ⟨ha.1,ha.2.le⟩).ne'

theorem hasDerivAt_first {a : ℝ} (ha : a ∈ Set.Ico 0 (maxArc U)) :
    HasDerivAt first (second a) a := by
  have hT := radius_pos ⟨ha.1,ha.2.le⟩
  have hd := (Energy.SupportCapacity.hasDerivAt_radialFirst DiskCovering.N23.Lower.Geometry.EarCurvature.upper_pos.ne'
    (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)).div
    (Energy.SupportCapacity.hasDerivAt_radialT DiskCovering.N23.Lower.Geometry.EarCurvature.upper_pos.ne'
      (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)) hT.ne'
  convert hd using 1 <;> try rfl
  unfold second first
  field_simp [hT.ne']

theorem second_nonneg {a : ℝ} (ha : a ∈ Set.Ioo 0 (maxArc U)) :
    0 ≤ second a := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩).2.2.1
  have hk := DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior ha
  have hR := DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.radialRatio_gt_two
    (by linarith only [hT] : 0 < radialT U a) hk.1 hk.2.1
  have hid : second a = (first a)^2*
      (radialT U a*radialRatio (radialT U a) (radialK U a)-1) := by
    unfold second first
    rw [DiskCovering.N23.Lower.Geometry.EarCurvature.radialSecond_eq_ratio ha]
    field_simp [show radialT U a ≠ 0 by linarith only [hT]]
  rw [hid]
  exact mul_nonneg (sq_nonneg _) (by nlinarith only [hT,hR])

theorem continuousOn_value : ContinuousOn value (physicalDomain U) := by
  intro a ha
  exact ((continuous_radialT U).continuousAt.log (radius_pos ha).ne').continuousWithinAt

theorem radial_monotone : MonotoneOn (radialT U) (physicalDomain U) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (continuous_radialT U).continuousOn
  · intro a ha
    have hi : a ∈ Set.Ioo 0 (maxArc U) := by
      simpa only [physicalDomain,interior_Icc] using ha
    exact (Energy.SupportCapacity.hasDerivAt_radialT DiskCovering.N23.Lower.Geometry.EarCurvature.upper_pos.ne'
      (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ⟨hi.1.le,hi.2⟩)).hasDerivWithinAt
  · intro a ha
    have hi : a ∈ Set.Ioo 0 (maxArc U) := by
      simpa only [physicalDomain,interior_Icc] using ha
    exact (DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior hi).2.2.le

theorem convexOn_value : ConvexOn ℝ (physicalDomain U) value := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f':=first) (f'':=second)
    (convex_Icc _ _) continuousOn_value
  · intro a ha
    have hi : a ∈ Set.Ioo 0 (maxArc U) := by
      simpa only [physicalDomain, interior_Icc] using ha
    exact (hasDerivAt_value ⟨hi.1.le,hi.2⟩).hasDerivWithinAt
  · intro a ha
    have hi : a ∈ Set.Ioo 0 (maxArc U) := by
      simpa only [physicalDomain, interior_Icc] using ha
    exact (hasDerivAt_first ⟨hi.1.le,hi.2⟩).hasDerivWithinAt
  · intro a ha
    apply second_nonneg
    simpa only [physicalDomain, interior_Icc] using ha

theorem midpoint_squared {a b : ℝ} (ha : a ∈ physicalDomain U)
    (hb : b ∈ physicalDomain U) :
    (radialT U ((a+b)/2))^2 ≤ radialT U a*radialT U b := by
  have hm : (a+b)/2 ∈ physicalDomain U := by
    change 0 ≤ (a+b)/2 ∧ (a+b)/2 ≤ maxArc U
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  have h := convexOn_value.2 ha hb (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ)+1/2 = 1)
  simp only [smul_eq_mul] at h
  rw [show (1/2 : ℝ)*a+(1/2)*b = (a+b)/2 by ring] at h
  have hlog : Real.log ((radialT U ((a+b)/2))^2) ≤
      Real.log (radialT U a*radialT U b) := by
    rw [Real.log_pow, Real.log_mul (radius_pos ha).ne' (radius_pos hb).ne']
    dsimp only [value] at h
    norm_num only [Nat.cast_ofNat]
    linarith only [h]
  have he := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log (sq_pos_of_pos (radius_pos hm)),
    Real.exp_log (mul_pos (radius_pos ha) (radius_pos hb))] at he

end
end DiskCovering.N23.Lower.Geometry.RadialLogConvex
