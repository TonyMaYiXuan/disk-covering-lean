module

public import DiskCovering.N23.Lower.Geometry.EarJointEnvelope
public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry

@[expose] public section

namespace DiskCovering.N23.Lower.Geometry.EarJointGeometry
open Root (U)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqDist_eq)
open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.N23.Lower.Geometry.EarJointEnvelope
noncomputable section

/-- The common-chord bound needs a product of endpoint radial lower
bounds; it never replaces them by their smaller endpoint. -/
theorem angle_le_of_product_lower {p q : Point} {b : ℝ}
    (hb : 0<b) (hpq : b^2≤length p*length q) :
    DiskCovering.Geometry.Basic.VectorAngle.angle p q≤2*Real.arcsin ((edgeLength p q/2)/b) := by
  let θ := DiskCovering.Geometry.Basic.VectorAngle.angle p q
  let s := Real.sin (θ/2)
  have hθ := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q
  have hs : 0≤s := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [hθ.1]) (by linarith [hθ.2,Real.pi_pos])
  have hcos : Real.cos θ=1-2*s^2 := by
    rw [show θ=2*(θ/2) by ring,Real.cos_two_mul_eq_one_sub]
  have hid : (edgeLength p q)^2=(length p-length q)^2+
      4*(length p*length q)*s^2 := by
    have hh := sqDist_eq p q
    rw [←length_sq p,←length_sq q,DiskCovering.Geometry.Basic.VectorAngle.gram p q,hcos] at hh
    have hlen : (edgeLength p q)^2=sqDist p q := length_sq _
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hpq (sq_nonneg s)
  have hsq : (2*b*s)^2≤(edgeLength p q)^2 := by
    nlinarith [sq_nonneg (length p-length q)]
  have hslen : 2*b*s≤edgeLength p q :=
    nonneg_le_of_sq_le (by positivity) (length_nonneg _) hsq
  have hsratio : s≤(edgeLength p q/2)/b := (le_div_iff₀ hb).mpr (by nlinarith)
  have hh := Real.arcsin_le_arcsin hsratio
  rw [show s=Real.sin (θ/2) from rfl,
    Real.arcsin_sin (by linarith [hθ.1,Real.pi_pos]) (by linarith [hθ.2])] at hh
  linarith

theorem viewShare_le_commonChord {p q : Point} {a b u : ℝ}
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hp : U*X a≤length p) (hq : U*X b≤length q)
    (hu : Real.sin (Real.pi*u)=edgeLength p q/(2*U)) :
    viewShare p q≤commonChord a b u := by
  obtain ⟨hR,_,hR2⟩ := mean_bounds ha hb
  have hx := (X_bounds ha).1
  have hy := (X_bounds hb).1
  have hproduct := mul_le_mul hp hq (mul_nonneg DiskCovering.N23.Lower.Geometry.EarCurvature.upper_pos.le (by linarith))
    (length_nonneg _)
  have hprod : (U*meanRadius a b)^2≤length p*length q := by
    rw [mul_pow,hR2]
    nlinarith only [hproduct]
  have hang := angle_le_of_product_lower
    (mul_pos DiskCovering.N23.Lower.Geometry.EarCurvature.upper_pos (by linarith : 0<meanRadius a b)) hprod
  have he : (edgeLength p q/2)/(U*meanRadius a b)=Real.sin (Real.pi*u)/meanRadius a b := by
    rw [hu]
    field_simp [DiskCovering.N23.Lower.Geometry.EarCurvature.upper_pos.ne',show meanRadius a b≠0 by linarith]
  rw [he] at hang
  unfold viewShare commonChord
  apply (div_le_iff₀ (show 0<2*Real.pi by positivity)).mpr
  have hid : (Real.arcsin (Real.sin (Real.pi*u)/meanRadius a b)/Real.pi)*(2*Real.pi)=
      2*Real.arcsin (Real.sin (Real.pi*u)/meanRadius a b) := by
    field_simp [Real.pi_ne_zero]
  rw [hid]
  exact hang

end
end DiskCovering.N23.Lower.Geometry.EarJointGeometry
