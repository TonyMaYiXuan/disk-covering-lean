module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
public import DiskCovering.Geometry.Rod.AngularWitness
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive

@[expose] public section

/-!
Wider-domain local capacities from the SAME boundary owner, two actual arc
endpoints and one actual common face witness.  These statements need T>2
(or T≥5/2 for the origin endpoint), rather than the stronger 17*r²≤1 used
by the midpoint/chord-length route.  No other radius or witness is chosen.
-/

namespace DiskCovering.N24.Lower.Geometry.SupportCapacityWitness
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_sq length_vsub_triangle sqNorm vsub)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Wheel.WheelTriangleGeometry
noncomputable section

theorem witness_lower {e c w : Point} {r a : ℝ}
    (he : sqNorm e = 1) (hr : 0 < r)
    (hplus : sqDist (arcPlus e (Real.pi * a)) c ≤ r ^ 2)
    (hminus : sqDist (arcMinus e (Real.pi * a)) c ≤ r ^ 2)
    (hw : sqDist w c ≤ r ^ 2) : r * (radialT r a - 1) ≤ length w := by
  have h := arc_witness_norm he hr.le hplus hminus hw
  have ht : outerRadius r a = r * radialT r a := by
    unfold radialT
    field_simp [hr.ne']
  rw [ht] at h
  nlinarith

theorem ratio_le {r t d : ℝ} (hr : 0 < r) (ht : 1 < t)
    (hd : r * (t - 1) ≤ d) : r / d ≤ 1 / (t - 1) := by
  have hd0 : 0 < d := (mul_pos hr (sub_pos.mpr ht)).trans_le hd
  exact (div_le_div_iff₀ hd0 (sub_pos.mpr ht)).mpr (by simpa using hd)

/-- Single-edge capacity for any radius satisfying the actual radial
separation.  In particular this applies at r=1/√13. -/
theorem single {e c w p q : Point} {r a : ℝ}
    (he : sqNorm e = 1) (hr : 0 < r) (hT : 2 < radialT r a)
    (hplus : sqDist (arcPlus e (Real.pi * a)) c ≤ r ^ 2)
    (hminus : sqDist (arcMinus e (Real.pi * a)) c ≤ r ^ 2)
    (hw : sqDist w c ≤ r ^ 2)
    (hp : sqDist w p ≤ r ^ 2) (hq : sqDist w q ≤ r ^ 2) :
    viewShare p q ≤ F r a := by
  have hfar := witness_lower he hr hplus hminus hw
  have hwr : r < length w := by
    have hh := mul_pos hr (show 0 < radialT r a - 2 by linarith)
    nlinarith
  have hang := DiskCovering.Geometry.Rod.AngularWitness.common_witness_angle hr.le hwr
    (by simpa only [sqDist_swap] using hp)
    (by simpa only [sqDist_swap] using hq)
  have hmono := Real.arcsin_le_arcsin (ratio_le hr (by linarith) hfar)
  have hcap : DiskCovering.Geometry.Basic.VectorAngle.angle p q ≤ 2 * Real.arcsin (1 / (radialT r a - 1)) := by
    linarith
  calc
    viewShare p q ≤ (2 * Real.arcsin (1 / (radialT r a - 1))) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right hcap (by positivity)
    _ = F r a := by
      simp only [F, basicCapacity, profile, Energy.SupportCapacity.BasicKind.shift, Energy.SupportCapacity.BasicKind.span, Nat.cast_one]
      field_simp [Real.pi_ne_zero]

/-- If p is the actual origin-covering endpoint, the same witness gives
the sharper lens capacity.  The conclusion also proves the physical T≤3
condition needed by the concavity theorem. -/
theorem origin_endpoint {e c w p q : Point} {r a : ℝ}
    (he : sqNorm e = 1) (hr : 0 < r) (hT : 5 / 2 ≤ radialT r a)
    (hplus : sqDist (arcPlus e (Real.pi * a)) c ≤ r ^ 2)
    (hminus : sqDist (arcMinus e (Real.pi * a)) c ≤ r ^ 2)
    (hw : sqDist w c ≤ r ^ 2)
    (hp : sqDist w p ≤ r ^ 2) (hq : sqDist w q ≤ r ^ 2)
    (hpo : length p ≤ r) :
    radialT r a ≤ 3 ∧
      viewShare p q ≤ (F r a + Real.arccos ((radialT r a - 1) / 2) / Real.pi) / 2 := by
  have hfar := witness_lower he hr hplus hminus hw
  have hnear : length (vsub w p) ≤ r := length_le_of_sq_le hr.le hp
  have htriangle : length w ≤ length (vsub w p) + length p := by
    simpa only [vsub, sub_zero] using length_vsub_triangle w p (0, 0)
  have hwupper : length w ≤ 2 * r := by linarith
  have hlower : (3 / 2) * r ≤ length w := by
    have hh := mul_le_mul_of_nonneg_left hT hr.le
    nlinarith
  have hwr : r < length w := by linarith
  have hdeep : 2 * r ^ 2 ≤ sqNorm w := by
    rw [← length_sq]
    have hh := mul_nonneg (show 0 ≤ length w - (3 / 2) * r by linarith)
      (show 0 ≤ length w + (3 / 2) * r by linarith)
    nlinarith
  have hT3 : radialT r a ≤ 3 := by
    have hh : r * (radialT r a - 1) ≤ r * 2 := by linarith
    have hh' := (mul_le_mul_iff_right₀ hr).mp hh
    linarith
  have hang := DiskCovering.Geometry.Rod.AngularWitness.origin_witness_angle hr hwr hwupper hdeep hpo
    (by simpa only [sqDist_swap] using hp)
    (by simpa only [sqDist_swap] using hq)
  have hratio := Real.arcsin_le_arcsin (ratio_le hr (by linarith) hfar)
  have hproj : (radialT r a - 1) / 2 ≤ length w / (2 * r) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * r)).mpr
    nlinarith
  have hcos := Real.arccos_le_arccos hproj
  refine ⟨hT3, ?_⟩
  have hcap : DiskCovering.Geometry.Basic.VectorAngle.angle p q ≤
      Real.arccos ((radialT r a - 1) / 2) + Real.arcsin (1 / (radialT r a - 1)) := by
    linarith
  calc
    viewShare p q ≤
        (Real.arccos ((radialT r a - 1) / 2) +
          Real.arcsin (1 / (radialT r a - 1))) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right hcap (by positivity)
    _ = _ := by
      simp only [F, basicCapacity, profile, Energy.SupportCapacity.BasicKind.shift, Energy.SupportCapacity.BasicKind.span, Nat.cast_one]
      field_simp [Real.pi_ne_zero]
      ring


end
end DiskCovering.N24.Lower.Geometry.SupportCapacityWitness
