module

public import DiskCovering.N22.Lower.Residual.Compact.RectanglePrimitives
public import DiskCovering.N22.Lower.Residual.NetAngleTransport

@[expose] public section

/-!
The same inner-ear witness in a complete closed radial band.

The lower bound for its cosine is checked as a two-variable quadratic:
q(s,d)=s²+d²-1-2*C*s*d.  Its positive-semidefinite remainder leaves an
affine support function; both band endpoints are checked and the d-tail
has nonnegative derivative.  This covers every real witness and every
endpoint radius, including the s=0 boundary of the first closed band.
-/

namespace DiskCovering.N22.Lower.Residual.InnerEarEndpoint
open Geometry.Basic (dot dot_le_length_mul length length_nonneg length_sq sqNorm)

open Exact.Interval Compact.RectanglePrimitives DiskCovering.N22.Lower.Residual.BallEndpoint
open Geometry.Wheel.RelativeBoundaryAngle Geometry.Wheel.PolarChordDistance

def qform (C s d : ℚ) : ℚ := s^2+d^2-1-2*C*s*d

structure Certificate where
  reference : ℚ
  upper : ℚ

def check (sLo sHi dLo : ℚ) (c : Certificate) : Bool := decide
  (0≤sLo ∧ sLo≤sHi ∧ 1≤dLo ∧ 0≤c.upper ∧ c.upper≤1/2 ∧
    (c.upper=1/2 ∨
      let C := (cosine c.upper).hi
      0≤C ∧ C≤1 ∧ dLo-C*c.reference≥0 ∧
      0≤qform C c.reference dLo+2*(c.reference-C*dLo)*(sLo-c.reference) ∧
      0≤qform C c.reference dLo+2*(c.reference-C*dLo)*(sHi-c.reference)))

theorem quadratic_nonneg {C r l u d₀ s d : ℝ}
    (hC : 0≤C ∧ C≤1) (hs : l≤s ∧ s≤u) (hd : d₀≤d)
    (hderiv : 0≤d₀-C*r)
    (hl : 0≤r^2+d₀^2-1-2*C*r*d₀+2*(r-C*d₀)*(l-r))
    (hu : 0≤r^2+d₀^2-1-2*C*r*d₀+2*(r-C*d₀)*(u-r)) :
    0≤s^2+d^2-1-2*C*s*d := by
  have hlin : 0≤r^2+d₀^2-1-2*C*r*d₀+2*(r-C*d₀)*(s-r) := by
    by_cases ha : 0≤2*(r-C*d₀)
    · have h := mul_le_mul_of_nonneg_left (sub_le_sub_right hs.1 r) ha
      linarith
    · have ha' : 2*(r-C*d₀)≤0 := (lt_of_not_ge ha).le
      have h := mul_le_mul_of_nonpos_left (sub_le_sub_right hs.2 r) ha'
      linarith
  have htail : 0≤2*(d₀-C*r)*(d-d₀) := by
    exact mul_nonneg (by linarith) (sub_nonneg.mpr hd)
  have hCC : 0≤1-C^2 := by
    nlinarith [hC.2,mul_nonneg hC.1 (sub_nonneg.mpr hC.2)]
  have hpos := mul_nonneg hCC (sq_nonneg (d-d₀))
  have hsq := sq_nonneg ((s-r)-C*(d-d₀))
  nlinarith

/-- A point outside the radius-R origin disk, but in the actual radius-R
disk about z, has positive projection onto the z-axis.  This remains true
when the disk about z itself contains the origin. -/
theorem projection_positive {z y : Point} {R : ℝ}
    (hR : 0≤R) (hy : R<length y) (hc : sqDist y z≤R^2) :
    0<length z ∧ 0<dot (unitPoint (Geometry.CentralPatch.DiskRayCone.phase z)) y := by
  have he : sqDist y z=length y^2+length z^2-2*dot z y := by
    rw [length_sq,length_sq]
    dsimp [sqDist,sqNorm,dot]
    ring
  have hdot : 0<dot z y := by
    rw [he] at hc
    have hp := mul_pos (sub_pos.mpr hy)
      (show 0<length y+R by linarith)
    nlinarith [sq_nonneg (length z)]
  have hz : 0<length z := by
    have hh := dot_le_length_mul z y
    have hz0 := length_nonneg z
    by_contra hn
    have hz' : length z=0 := le_antisymm (le_of_not_gt hn) hz0
    rw [hz'] at hh
    linarith
  refine ⟨hz,?_⟩
  rw [Geometry.Wheel.RelativeLiftAngle.dot_phase z y hz] at hdot
  exact (mul_pos_iff_of_pos_left hz).mp hdot

theorem check_sound (sLo sHi dLo : ℚ) (c : Certificate) (hc : check sLo sHi dLo c=true)
    {z y : Point} (hy : 1<length y) (hcontact : sqDist y z≤1)
    (hs : (sLo : ℝ)≤length z ∧ length z≤(sHi : ℝ)) (hd : (dLo : ℝ)≤length y) :
    Geometry.Basic.VectorAngle.angle z y/Real.pi≤(c.upper : ℝ) := by
  unfold check at hc
  have hh := of_decide_eq_true hc
  rcases hh with ⟨hs0,hband,hd0,hu0,hu1,hhalf | hq⟩
  · have hp := projection_positive (z := z) (y := y) (by norm_num : (0 : ℝ)≤1) hy
      (by simpa using hcontact)
    have ha := endpoint_angle_lt_pi_div_two (w := y) (y := z)
      (b := (1 : ℝ)) (by norm_num) hy hp.1 (by simpa using hcontact)
    rw [Geometry.Basic.VectorAngle.angle_symm] at ha
    rw [hhalf]
    norm_num
    apply (div_le_iff₀ Real.pi_pos).2
    linarith
  · let C := (cosine c.upper).hi
    change 0≤C ∧ C≤1 ∧ dLo-C*c.reference≥0 ∧
      0≤qform C c.reference dLo+2*(c.reference-C*dLo)*(sLo-c.reference) ∧
      0≤qform C c.reference dLo+2*(c.reference-C*dLo)*(sHi-c.reference) at hq
    obtain ⟨hC0,hC1,hderiv,hleft,hright⟩ := hq
    have hqreal := quadratic_nonneg (C := (C : ℝ)) (r := (c.reference : ℝ))
      (d₀ := (dLo : ℝ)) ⟨by exact_mod_cast hC0,by exact_mod_cast hC1⟩ hs hd
      (by exact_mod_cast hderiv)
      (by dsimp [qform] at hleft; exact_mod_cast hleft)
      (by dsimp [qform] at hright; exact_mod_cast hright)
    have hp := projection_positive (z := z) (y := y) (by norm_num : (0 : ℝ)≤1) hy
      (by simpa using hcontact)
    have hy0 : 0<length y := by linarith
    have hlaw := cosine_law z y
    have hcontact' : sqDist z y≤1 := by
      have he : sqDist z y=sqDist y z := by dsimp [sqDist]; ring
      rw [he]
      exact hcontact
    have hcos : (C : ℝ)≤Real.cos (Geometry.Basic.VectorAngle.angle z y) := by
      have hprod : 0<2*length z*length y := mul_pos (mul_pos (by norm_num) hp.1) hy0
      apply (mul_le_mul_iff_right₀ hprod).mp
      nlinarith
    have hθ := (cosine_sound c.upper ⟨hu0,by linarith [hu1]⟩).2.trans hcos
    have ha := Real.arccos_le_arccos hθ
    have hangle := Geometry.Basic.VectorAngle.angle_mem_Icc z y
    have hu0R : (0 : ℝ)≤c.upper := by exact_mod_cast hu0
    have hu1R : (c.upper : ℝ)≤1/2 := by
      have hh := Rat.cast_le (K := ℝ).mpr (hu1)
      norm_num at hh ⊢
      exact hh
    rw [Real.arccos_cos hangle.1 hangle.2,
      Real.arccos_cos (by positivity : 0≤Real.pi*(c.upper : ℝ))
        (by nlinarith [Real.pi_pos] : Real.pi*(c.upper : ℝ)≤Real.pi)] at ha
    apply (div_le_iff₀ Real.pi_pos).2
    nlinarith

theorem ear_net_le {z p q s : Point} {R : ℝ}
    (hR : 0≤R) (hp : R<length p) (hq : R<length q) (hs : R<length s)
    (hcp : sqDist p z≤R^2) (hcq : sqDist q z≤R^2) (hcs : sqDist s z≤R^2) :
    (Geometry.Rod.AngularHolonomy.signedAngle p q+Geometry.Rod.AngularHolonomy.signedAngle q s)/(2*Real.pi)≤
      (Geometry.Basic.VectorAngle.angle z p/Real.pi+Geometry.Basic.VectorAngle.angle z s/Real.pi)/2 := by
  have hpp := projection_positive hR hp hcp
  have hqq := projection_positive hR hq hcq
  have hss := projection_positive hR hs hcs
  have h := DiskCovering.N22.Lower.Residual.NetAngleTransport.two_step_le_endpoints hpp.1 hpp.2 hqq.2 hss.2
  have hd := div_le_div_of_nonneg_right h (show 0≤2*Real.pi by positivity)
  convert hd using 1
  field_simp

end DiskCovering.N22.Lower.Residual.InnerEarEndpoint
