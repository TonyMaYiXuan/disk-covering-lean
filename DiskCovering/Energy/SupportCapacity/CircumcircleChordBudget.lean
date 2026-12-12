module

public import DiskCovering.Energy.SupportCapacity.ComplexVectorAngle
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive

@[expose] public section

/-!
Three half-chord arcsines on a genuine circle of radius at most R have
sum at most pi.  The proof uses the actual circumcenter and works for
obtuse and degenerate triangles too; there is no acute-triangle premise.
-/

namespace DiskCovering.Energy.SupportCapacity.CircumcircleChordBudget
open Geometry.Radial (length_vsmul_nonneg)
open Geometry.Basic (dot length length_nonneg length_sq sqNorm vsmul vsub)

open DiskCovering.Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement Geometry.Basic.VectorAngle
noncomputable section

theorem angle_eq_inner (u v : Point) : Geometry.Basic.VectorAngle.angle u v =
    InnerProductGeometry.angle (pointComplex u) (pointComplex v) := by
  unfold Geometry.Basic.VectorAngle.angle InnerProductGeometry.angle
  rw [pointComplex_norm, pointComplex_norm, Complex.inner]
  congr 2
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, pointComplex, dot]
  ring

theorem three_angles_le (u v w : Point) :
    angle u v + angle v w + angle w u ≤ 2*Real.pi := by
  rw [angle_eq_inner, angle_eq_inner, angle_eq_inner]
  have h := InnerProductGeometry.angle_le_angle_add_angle
    (pointComplex u) (-pointComplex w) (pointComplex v)
  rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_left,
    InnerProductGeometry.angle_comm (pointComplex u) (pointComplex w),
    InnerProductGeometry.angle_comm (pointComplex w) (pointComplex v)] at h
  linarith

theorem unit_chord_le_half_angle {p u v : Point}
    (he : sqDist p u = sqDist p v) (hr : sqDist p u ≤ 1) :
    Real.arcsin (length (vsub u v)/2) ≤ angle (vsub u p) (vsub v p)/2 := by
  let a := angle (vsub u p) (vsub v p)
  have ha : a ∈ Set.Icc (0 : ℝ) Real.pi := angle_mem_Icc _ _
  have hlen : length (vsub u p) = length (vsub v p) := by
    unfold length
    congr 1
    dsimp [sqNorm, vsub, sqDist] at he ⊢
    nlinarith
  have hnorm : length (vsub u p)^2 = sqDist p u := by
    rw [length_sq]
    dsimp [sqNorm,vsub,sqDist]
    ring
  have hd : sqDist u v = 2*sqDist p u*(1-Real.cos a) := by
    have hg := gram (vsub u p) (vsub v p)
    rw [← hlen, ← pow_two, hnorm] at hg
    dsimp [sqDist] at he
    dsimp [a, sqDist, vsub, dot] at hg ⊢
    nlinarith
  have htrig : 1-Real.cos a = 2*(Real.sin (a/2))^2 := by
    have h := Real.cos_two_mul_eq_one_sub (a/2)
    rw [show (2 : ℝ)*(a/2)=a by ring] at h
    linarith
  rw [htrig] at hd
  have hdist : length (vsub u v)^2 = sqDist u v := by
    rw [length_sq]
    rfl
  have hs : 0 ≤ Real.sin (a/2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [ha.1]) (by linarith [ha.2, Real.pi_pos])
  have hh : length (vsub u v)/2 ≤ Real.sin (a/2) := by
    have hm := mul_le_mul_of_nonneg_right hr (sq_nonneg (Real.sin (a/2)))
    nlinarith [length_nonneg (vsub u v)]
  have h := Real.arcsin_le_arcsin hh
  rw [Real.arcsin_sin (by linarith [ha.1,Real.pi_pos] : -(Real.pi/2) ≤ a/2)
    (by linarith [ha.2] : a/2 ≤ Real.pi/2)] at h
  exact h

theorem three_unit_chords {p u v w : Point}
    (huv : sqDist p u = sqDist p v) (huw : sqDist p u = sqDist p w)
    (hr : sqDist p u ≤ 1) :
    Real.arcsin (length (vsub u v)/2) +
      Real.arcsin (length (vsub v w)/2) +
      Real.arcsin (length (vsub w u)/2) ≤ Real.pi := by
  have h₁ := unit_chord_le_half_angle huv hr
  have h₂ := unit_chord_le_half_angle (huv.symm.trans huw) (huv ▸ hr)
  have h₃ := unit_chord_le_half_angle huw.symm (huw ▸ hr)
  have hsum := three_angles_le (vsub u p) (vsub v p) (vsub w p)
  linarith

theorem three_chords {p u v w : Point} {R : ℝ} (hR : 0 < R)
    (huv : sqDist p u = sqDist p v) (huw : sqDist p u = sqDist p w)
    (hr : sqDist p u ≤ R^2) :
    Real.arcsin (length (vsub u v)/(2*R)) +
      Real.arcsin (length (vsub v w)/(2*R)) +
      Real.arcsin (length (vsub w u)/(2*R)) ≤ Real.pi := by
  let scale : Point → Point := vsmul (1/R)
  have hsq (a b : Point) : sqDist (scale a) (scale b) = sqDist a b / R^2 := by
    dsimp [scale,vsmul,sqDist]
    field_simp [hR.ne']
  have hnorm (a b : Point) : length (vsub (scale a) (scale b))/2 =
      length (vsub a b)/(2*R) := by
    have he : vsub (scale a) (scale b) = vsmul (1/R) (vsub a b) := by
      ext <;> dsimp [scale,vsmul,vsub] <;> ring
    rw [he,length_vsmul_nonneg _ _ (by positivity)]
    ring
  have h₁ : sqDist (scale p) (scale u) = sqDist (scale p) (scale v) := by
    rw [hsq,hsq,huv]
  have h₂ : sqDist (scale p) (scale u) = sqDist (scale p) (scale w) := by
    rw [hsq,hsq,huw]
  have h₃ : sqDist (scale p) (scale u) ≤ 1 := by
    rw [hsq]
    exact (div_le_one (sq_pos_of_pos hR)).mpr hr
  simpa only [hnorm] using three_unit_chords h₁ h₂ h₃


end
end DiskCovering.Energy.SupportCapacity.CircumcircleChordBudget
