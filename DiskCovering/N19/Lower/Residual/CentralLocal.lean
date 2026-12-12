module

public import DiskCovering.N19.Lower.Residual.CentralPairGeometry

@[expose] public section

/-!
The local central-H finite theorem is stated on its complete physical
scalar domain, then transported back to FOUR actual planar points.  All
domain inequalities used by the finite theorem follow from the same rods
and witness capacity lower bounds.  Ordering the endpoint radii swaps the
two actual witnesses as well.
-/

namespace DiskCovering.N19.Lower.Residual.Hexagon.CentralLocal
open DiskCovering.Geometry.Basic (dot length length_sq length_vsub_swap sqNorm sqNorm_nonneg vsmul vsub)
open DiskCovering.Geometry.Radial (length_vsmul_nonneg sqDist_swap)

open DiskCovering.N19.Lower.Residual.Hexagon.CapacityProfile DiskCovering.N19.Lower.Residual.Hexagon.CentralPairGeometry
noncomputable section

def hh (r s d : ℝ) : ℝ := (r^2+s^2-2*r*s*Real.cos (Real.pi*d))/4
def mm (r s d : ℝ) : ℝ := (r^2+s^2+2*r*s*Real.cos (Real.pi*d))/4

/-- The exact scalar outlet consumed by the actual central geometry.
This is a local inequality, not an optimality assumption. -/
def LocalBound : Prop := ∀ r s d : ℝ,
    121/200 ≤ r → r ≤ s → s ≤ 9/5 → 0 ≤ d → d ≤ 6/7 →
    0 ≤ hh r s d → hh r s d ≤ 1 → 0 ≤ mm r s d →
    lowerZ ≤ sourceQ (Real.sqrt (mm r s d)) (Real.sqrt (hh r s d)) →
    lowerZ ≤ (r+1)^2 →
    DiskCovering.N19.Lower.Residual.Hexagon.CappedConcavity.H capacity
      (sourceQ (Real.sqrt (mm r s d)) (Real.sqrt (hh r s d)))
      ((r+1)^2) ((s+1)^2) ≤
      7/30 - 3*Real.pi*d/32 + Real.arcsin (Real.sqrt (hh r s d))/12

theorem hh_actual (u v : Point) :
    hh (length u) (length v) (DiskCovering.Geometry.Basic.VectorAngle.angle u v/Real.pi) =
      sqNorm (halfDiff u v) := by
  have hcos : Real.pi*(DiskCovering.Geometry.Basic.VectorAngle.angle u v/Real.pi) = DiskCovering.Geometry.Basic.VectorAngle.angle u v := by
    field_simp [Real.pi_ne_zero]
  have hdot : 2*length u*length v*Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle u v) = 2*dot u v := by
    rw [DiskCovering.Geometry.Basic.VectorAngle.gram]
    ring
  unfold hh
  rw [hcos, hdot, length_sq, length_sq]
  unfold halfDiff sqNorm dot
  ring

theorem mm_actual (u v : Point) :
    mm (length u) (length v) (DiskCovering.Geometry.Basic.VectorAngle.angle u v/Real.pi) =
      sqNorm (mid u v) := by
  have hcos : Real.pi*(DiskCovering.Geometry.Basic.VectorAngle.angle u v/Real.pi) = DiskCovering.Geometry.Basic.VectorAngle.angle u v := by
    field_simp [Real.pi_ne_zero]
  have hdot : 2*length u*length v*Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle u v) = 2*dot u v := by
    rw [DiskCovering.Geometry.Basic.VectorAngle.gram]
    ring
  unfold mm
  rw [hcos, hdot, length_sq, length_sq]
  unfold mid sqNorm dot
  ring

theorem halfDiff_length (u v : Point) : length (halfDiff u v) = length (vsub u v)/2 := by
  have he : halfDiff u v = vsmul (1/2) (vsub u v) := by
    ext <;> dsimp [halfDiff,vsmul,vsub] <;> ring
  rw [he,length_vsmul_nonneg _ _ (by norm_num)]
  ring

theorem ordered_point_bound (hlocal : LocalBound) (u v w₁ w₂ : Point)
    (hlo : 121/200 ≤ length u) (horder : length u ≤ length v)
    (hhi : length v ≤ 9/5)
    (hangle : DiskCovering.Geometry.Basic.VectorAngle.angle u v ≤ 6*Real.pi/7)
    (h₁ : sqDist w₁ u ≤ 1) (h₂ : sqDist w₂ v ≤ 1)
    (hpair : sqDist w₁ w₂ ≤ 4) (hchord : sqDist u v ≤ 4)
    (hl₁ : lowerZ ≤ sqNorm w₁) (hl₂ : lowerZ ≤ sqNorm w₂) :
    capacity (sqNorm w₁)+capacity (sqNorm w₂) ≤
      7/30 - (3/32)*DiskCovering.Geometry.Basic.VectorAngle.angle u v + Real.arcsin (length (vsub u v)/2)/12 := by
  have hp := actual_pair_capacity_bound u v w₁ w₂ horder h₁ h₂ hpair hchord hl₁ hl₂
  have hsum := actual_pair_sqNorm_bound u v w₁ w₂ h₁ h₂ hpair hchord
  have hQ : lowerZ ≤ sourceQ (length (mid u v)) (length (halfDiff u v)) := by linarith
  have hcap : lowerZ ≤ (length u+1)^2 := hl₁.trans (actual_cap w₁ u h₁)
  have hh0 : 0 ≤ hh (length u) (length v) (DiskCovering.Geometry.Basic.VectorAngle.angle u v/Real.pi) := by
    rw [hh_actual]
    exact sqNorm_nonneg _
  have hh1 : hh (length u) (length v) (DiskCovering.Geometry.Basic.VectorAngle.angle u v/Real.pi) ≤ 1 := by
    rw [hh_actual,halfDiff_norm_identity]
    linarith
  have hm0 : 0 ≤ mm (length u) (length v) (DiskCovering.Geometry.Basic.VectorAngle.angle u v/Real.pi) := by
    rw [mm_actual]
    exact sqNorm_nonneg _
  have hQ' : lowerZ ≤ sourceQ
      (Real.sqrt (mm (length u) (length v) (DiskCovering.Geometry.Basic.VectorAngle.angle u v/Real.pi)))
      (Real.sqrt (hh (length u) (length v) (DiskCovering.Geometry.Basic.VectorAngle.angle u v/Real.pi))) := by
    rw [mm_actual,hh_actual]
    exact hQ
  have h := hlocal (length u) (length v) (DiskCovering.Geometry.Basic.VectorAngle.angle u v/Real.pi)
    hlo horder hhi (div_nonneg (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc u v).1 Real.pi_pos.le)
    ((div_le_iff₀ Real.pi_pos).mpr (by nlinarith)) hh0 hh1 hm0 hQ' hcap
  rw [mm_actual,hh_actual] at h
  change DiskCovering.N19.Lower.Residual.Hexagon.CappedConcavity.H capacity
    (sourceQ (length (mid u v)) (length (halfDiff u v)))
    ((length u+1)^2) ((length v+1)^2) ≤ _ at h
  rw [show 3*Real.pi*(DiskCovering.Geometry.Basic.VectorAngle.angle u v/Real.pi)/32 =
    (3/32)*DiskCovering.Geometry.Basic.VectorAngle.angle u v by field_simp [Real.pi_ne_zero]] at h
  change _ ≤ 7/30-(3/32)*DiskCovering.Geometry.Basic.VectorAngle.angle u v+Real.arcsin (length (halfDiff u v))/12 at h
  rw [halfDiff_length] at h
  rw [halfDiff_length] at hp
  exact hp.trans h

theorem point_bound (hlocal : LocalBound) (u v w₁ w₂ : Point)
    (hu : length u ∈ Set.Icc (121/200 : ℝ) (9/5))
    (hv : length v ∈ Set.Icc (121/200 : ℝ) (9/5))
    (hangle : DiskCovering.Geometry.Basic.VectorAngle.angle u v ≤ 6*Real.pi/7)
    (h₁ : sqDist w₁ u ≤ 1) (h₂ : sqDist w₂ v ≤ 1)
    (hpair : sqDist w₁ w₂ ≤ 4) (hchord : sqDist u v ≤ 4)
    (hl₁ : lowerZ ≤ sqNorm w₁) (hl₂ : lowerZ ≤ sqNorm w₂) :
    capacity (sqNorm w₁)+capacity (sqNorm w₂) ≤
      7/30 - (3/32)*DiskCovering.Geometry.Basic.VectorAngle.angle u v + Real.arcsin (length (vsub u v)/2)/12 := by
  by_cases horder : length u ≤ length v
  · exact ordered_point_bound hlocal u v w₁ w₂ hu.1 horder hv.2
      hangle h₁ h₂ hpair hchord hl₁ hl₂
  · have h := ordered_point_bound hlocal v u w₂ w₁ hv.1
      (le_of_not_ge horder) hu.2 (by simpa only [DiskCovering.Geometry.Basic.VectorAngle.angle_symm] using hangle)
      h₂ h₁ (by simpa only [sqDist_swap] using hpair)
      (by simpa only [sqDist_swap] using hchord) hl₂ hl₁
    rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm, length_vsub_swap, add_comm (capacity (sqNorm w₂))] at h
    exact h

end
end DiskCovering.N19.Lower.Residual.Hexagon.CentralLocal
