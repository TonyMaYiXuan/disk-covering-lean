module

public import DiskCovering.N14.Lower.Classification.EarInput
public import DiskCovering.N14.Lower.Classification.Fan5Scalar
public import DiskCovering.Geometry.Basic.EndpointMidpoint
public import DiskCovering.Geometry.Radial.BoundaryPhase

@[expose] public section

/-! Whole-domain geometry for the two nontrivial ear exclusions.  The
near and far rods constrain one actual guard in one coordinate frame.
The common-center footprint retains that center's radial lower bound. -/
namespace DiskCovering.N14.Lower.Classification.EarScalar
open Geometry.Basic (blend dot dot_le_length_mul length length_nonneg length_sq sqDist_eq sqNorm)
open Geometry.UnitDiskVoronoi Geometry.Basic.EndpointMidpoint DiskCovering.N14.Lower.Classification.Fan5Scalar
noncomputable section

theorem coordinate_range {x r : ℝ} (hr : 0 ≤ r) (hs : x^2 ≤ r^2) :
    -r ≤ x ∧ x ≤ r := by
  constructor
  · by_contra hn
    have hx : x < -r := lt_of_not_ge hn
    have hp := mul_pos (show 0 < -x-r by linarith) (show 0 < -x+r by linarith)
    nlinarith only [hs,hp]
  · by_contra hn
    have hx : r < x := lt_of_not_ge hn
    have hp := mul_pos (show 0 < x-r by linarith) (show 0 < x+r by linarith)
    nlinarith only [hs,hp]

/-- The original one-rod / three-rod lens bound, without replacing the
two endpoints by independently optimized coordinates. -/
theorem near_far_norm {g : Point} {s c : ℝ}
    (hs : (DiskCovering.N14.Lower.Classification.EarInput.sinLo : ℝ) ≤ s ∧ s ≤ 2*radiusMajorant)
    (hc : 0 ≤ c) (hunit : c^2+s^2=1)
    (hnear : sqDist g (c,s) ≤ radiusMajorant^2)
    (hfar : sqDist g (c,-s) ≤ 9*radiusMajorant^2) : 3/4 < length g := by
  rcases of_decide_eq_true DiskCovering.N14.Lower.Classification.EarInput.check_true with
    ⟨hSin,hCos,hs0,hc0,hcSq,hd0,hy0,hdSq,hX,hY,hXY,hbeta,hbetarad⟩
  have hs0R : (0 : ℝ) < (DiskCovering.N14.Lower.Classification.EarInput.sinLo : ℝ) := by exact_mod_cast hs0
  have hcl0 : (0 : ℝ) < (DiskCovering.N14.Lower.Classification.EarInput.cosLower : ℝ) := by exact_mod_cast hc0
  have hclSq : (DiskCovering.N14.Lower.Classification.EarInput.cosLower : ℝ)^2 ≤ 1-4*radiusMajorant^2 := by
    convert! (Rat.cast_le (K:=ℝ)).mpr hcSq using 1 <;>
      norm_num only [radiusMajorant,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one]
  have hd0R : (0 : ℝ) < (DiskCovering.N14.Lower.Classification.EarInput.deltaUpper : ℝ) := by exact_mod_cast hd0
  have hdSqR : radiusMajorant^2-(2*(DiskCovering.N14.Lower.Classification.EarInput.sinLo : ℝ)-3*radiusMajorant)^2 ≤
      (DiskCovering.N14.Lower.Classification.EarInput.deltaUpper : ℝ)^2 := by
    convert! (Rat.cast_le (K:=ℝ)).mpr hdSq using 1 <;>
      norm_num only [radiusMajorant,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  have hy0R : 0 < 2*(DiskCovering.N14.Lower.Classification.EarInput.sinLo : ℝ)-3*radiusMajorant := by
    convert! (Rat.cast_lt (K:=ℝ)).mpr hy0 using 1 <;>
      norm_num only [radiusMajorant,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_zero]
  have hX0 : (0 : ℝ) < (DiskCovering.N14.Lower.Classification.EarInput.X : ℝ) := by exact_mod_cast hX
  have hY0 : (0 : ℝ) < (DiskCovering.N14.Lower.Classification.EarInput.Y : ℝ) := by exact_mod_cast hY
  have hXYR : (9/16 : ℝ) < (DiskCovering.N14.Lower.Classification.EarInput.X : ℝ)^2+(DiskCovering.N14.Lower.Classification.EarInput.Y : ℝ)^2 := by
    convert! (Rat.cast_lt (K:=ℝ)).mpr hXY using 1 <;>
      norm_num only [Rat.cast_add,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat]
  have hsquare := pow_le_pow_left₀ (hs0R.le.trans hs.1) hs.2 2
  have hcl : (DiskCovering.N14.Lower.Classification.EarInput.cosLower : ℝ) ≤ c := nonneg_square_le hcl0.le hc
    (by nlinarith only [hclSq,hsquare,hunit])
  have hnearY : (g.2-s)^2 ≤ radiusMajorant^2 := by
    change (g.1-c)^2+(g.2-s)^2 ≤ _ at hnear
    nlinarith only [hnear,sq_nonneg (g.1-c)]
  have hfarY : (g.2+s)^2 ≤ (3*radiusMajorant)^2 := by
    change (g.1-c)^2+(g.2- -s)^2 ≤ _ at hfar
    nlinarith only [hfar,sq_nonneg (g.1-c)]
  have hynear := (coordinate_range radiusMajorant_pos.le hnearY).1
  have hyfar := (coordinate_range
    (mul_nonneg (by norm_num) radiusMajorant_pos.le) hfarY).2
  have hvertical : 2*(DiskCovering.N14.Lower.Classification.EarInput.sinLo : ℝ)-3*radiusMajorant ≤ s-g.2 := by linarith [hs.1]
  have hv2 := pow_le_pow_left₀ hy0R.le hvertical 2
  have hxSq : (g.1-c)^2 ≤ (DiskCovering.N14.Lower.Classification.EarInput.deltaUpper : ℝ)^2 := by
    change (g.1-c)^2+(g.2-s)^2 ≤ _ at hnear
    nlinarith only [hnear,hv2,hdSqR]
  have hx := (coordinate_range hd0R.le hxSq).1
  have hgx : (DiskCovering.N14.Lower.Classification.EarInput.X : ℝ) ≤ g.1 := by
    simp only [DiskCovering.N14.Lower.Classification.EarInput.X,Rat.cast_sub]
    linarith
  have hgy : (DiskCovering.N14.Lower.Classification.EarInput.Y : ℝ) ≤ g.2 := by
    simp only [DiskCovering.N14.Lower.Classification.EarInput.Y,Rat.cast_sub]
    change (DiskCovering.N14.Lower.Classification.EarInput.sinLo : ℝ)-radiusMajorant ≤ _
    linarith [hs.1]
  have hx2 := pow_le_pow_left₀ hX0.le hgx 2
  have hy2 := pow_le_pow_left₀ hY0.le hgy 2
  have hnorm : (9/16 : ℝ) < (length g)^2 := by
    rw [length_sq]
    dsimp [sqNorm]
    linarith
  by_contra hn
  have hs' := pow_le_pow_left₀ (length_nonneg _) (le_of_not_gt hn) 2
  norm_num at hs'
  linarith

theorem rotate_plus (β H : ℝ) :
    rotatePoint (-β) (boundaryPoint (β+H/2))=(C H,S H) := by
  rw [rotatePoint_boundaryPoint,show β+H/2+(-β)=H/2 by ring]
  apply Prod.ext <;> dsimp [boundaryPoint,C,S]
  all_goals congr 1; ring

theorem rotate_minus (β H : ℝ) :
    rotatePoint (-β) (boundaryPoint (β-H/2))=(C H,-S H) := by
  rw [rotatePoint_boundaryPoint,show β-H/2+(-β)= -(H/2) by ring]
  have he : 2*Real.pi* -(H/2)= -(Real.pi*H) := by ring
  simp [boundaryPoint,C,S,he]

theorem near_far_phase {g : Point} {β H : ℝ}
    (hH : (DiskCovering.N14.Lower.Classification.EarInput.hmin : ℝ) ≤ H ∧ H ≤ 1/2)
    (hs : S H ≤ 2*radiusMajorant)
    (hnear : sqDist g (boundaryPoint (β+H/2)) ≤ radiusMajorant^2)
    (hfar : sqDist g (boundaryPoint (β-H/2)) ≤ 9*radiusMajorant^2) :
    3/4 < length g := by
  have hmin0 : 0 ≤ (DiskCovering.N14.Lower.Classification.EarInput.hmin : ℝ) := by
    norm_num [DiskCovering.N14.Lower.Classification.EarInput.hmin,responsibilityCapRat,fourRodCapRat]
  have hH0 := hmin0.trans hH.1
  have hslo : (DiskCovering.N14.Lower.Classification.EarInput.sinLo : ℝ) ≤ S H :=
    DiskCovering.N14.Lower.Classification.EarInput.trig.1.trans (sin_mono hmin0 hH.1 hH.2)
  have hc : 0 ≤ C H := Real.cos_nonneg_of_mem_Icc ⟨by
      have h := mul_nonneg Real.pi_pos.le hH0
      linarith [Real.pi_pos],by
      have h := mul_le_mul_of_nonneg_left hH.2 Real.pi_pos.le
      nlinarith only [h]⟩
  have hp : sqDist (rotatePoint (-β) g) (C H,S H) ≤ radiusMajorant^2 := by
    rw [← rotate_plus β H,Geometry.Radial.BoundaryPhase.sqDist_rotatePoint]
    exact hnear
  have hq : sqDist (rotatePoint (-β) g) (C H,-S H) ≤ 9*radiusMajorant^2 := by
    rw [← rotate_minus β H,Geometry.Radial.BoundaryPhase.sqDist_rotatePoint]
    exact hfar
  have h := near_far_norm ⟨hslo,hs⟩ hc (unit H) hp hq
  simpa [length,sqNorm_rotatePoint] using h

def flip (p : Point) : Point := (p.1,-p.2)

theorem flip_sqDist (p q : Point) : sqDist (flip p) (flip q)=sqDist p q := by
  dsimp [flip,sqDist]
  ring

theorem flip_boundary (x : ℝ) : flip (boundaryPoint x)=boundaryPoint (-x) := by
  simp [flip,boundaryPoint,mul_neg,Real.cos_neg,Real.sin_neg]

theorem near_far_phase_reversed {g : Point} {β H : ℝ}
    (hH : (DiskCovering.N14.Lower.Classification.EarInput.hmin : ℝ) ≤ H ∧ H ≤ 1/2)
    (hs : S H ≤ 2*radiusMajorant)
    (hnear : sqDist g (boundaryPoint (β-H/2)) ≤ radiusMajorant^2)
    (hfar : sqDist g (boundaryPoint (β+H/2)) ≤ 9*radiusMajorant^2) :
    3/4 < length g := by
  have hn : sqDist (flip g) (boundaryPoint (-β+H/2)) ≤ radiusMajorant^2 := by
    rw [show -β+H/2= -(β-H/2) by ring,← flip_boundary,flip_sqDist]
    exact hnear
  have hf : sqDist (flip g) (boundaryPoint (-β-H/2)) ≤ 9*radiusMajorant^2 := by
    rw [show -β-H/2= -(β+H/2) by ring,← flip_boundary,flip_sqDist]
    exact hfar
  have h := near_far_phase hH hs hn hf
  simpa [length,sqNorm,flip] using h

/-- The same boundary center, whose norm is at least 1-U, sees a five
owner span shorter than 39/100.  A free three-rod ball would not suffice. -/
theorem boundary_center_span {g : Point} {H : ℝ}
    (hH : 0 ≤ H ∧ H ≤ 1/2) (hguard : 1-radiusMajorant ≤ length g)
    (hleft : sqDist g (boundaryPoint 0) ≤ 9*radiusMajorant^2)
    (hright : sqDist g (boundaryPoint H) ≤ 9*radiusMajorant^2) :
    H < (DiskCovering.N14.Lower.Classification.EarInput.commonCap : ℝ) := by
  let m := Geometry.Basic.EndpointMidpoint.midpoint 0 H
  let d := length g
  let b : ℝ := DiskCovering.N14.Lower.Classification.EarInput.betaCos
  have hU := radiusMajorant_lt_one_third
  have hd : 0 < d := by linarith
  have hc : 0 ≤ C H := Real.cos_nonneg_of_mem_Icc ⟨by
      have h := mul_nonneg Real.pi_pos.le hH.1
      linarith [Real.pi_pos],by
      have h := mul_le_mul_of_nonneg_left hH.2 Real.pi_pos.le
      nlinarith only [h]⟩
  have hm : length m=C H := by
    apply nonneg_square_eq (length_nonneg _) hc
    rw [length_sq]
    dsimp [m]
    rw [midpoint_polar,Geometry.Wheel.PolarChordDistance.sqNorm_polarPoint]
    simp only [sub_zero]
    rfl
  have hdot : dot g m=(dot g (boundaryPoint 0)+dot g (boundaryPoint H))/2 := by
    dsimp [m,Geometry.Basic.EndpointMidpoint.midpoint,blend,dot]
    ring
  have hsum : 1+d^2-2*dot g m ≤ 9*radiusMajorant^2 := by
    rw [sqDist_eq,boundaryPoint_sqNorm,← length_sq] at hleft hright
    nlinarith only [hleft,hright,hdot]
  have hCauchy := dot_le_length_mul g m
  rw [hm] at hCauchy
  rcases of_decide_eq_true DiskCovering.N14.Lower.Classification.EarInput.check_true with
    ⟨hSin,hCos,hs0,hc0,hcSq,hδ0,hy0,hδSq,hX,hY,hXY,hbeta,hbetarad⟩
  have hb : b < 1-radiusMajorant := by
    convert! (Rat.cast_lt (K:=ℝ)).mpr hbetarad using 1;
      norm_num only [b,radiusMajorant,Rat.cast_sub,Rat.cast_one]
  have hfactor := mul_nonneg (sub_nonneg.mpr hguard)
    (show 0 ≤ d+(1-radiusMajorant)-2*b by linarith)
  have hid : 1+d^2-9*radiusMajorant^2-2*d*b =
      (d-(1-radiusMajorant))*(d+(1-radiusMajorant)-2*b) := by
    have hbval : b=1-4*radiusMajorant^2/(1-radiusMajorant) := by
      norm_num only [b,DiskCovering.N14.Lower.Classification.EarInput.betaCos,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,
        Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
      rfl
    rw [hbval]
    field_simp [show 1-radiusMajorant ≠ 0 by linarith]
    ring
  have hmul : 2*d*b ≤ 2*d*C H := by nlinarith only [hfactor,hid,hsum,hCauchy]
  have hbc : b ≤ C H := (mul_le_mul_iff_right₀ (show 0 < 2*d by positivity)).mp hmul
  by_contra hn
  have hle : (DiskCovering.N14.Lower.Classification.EarInput.commonCap : ℝ) ≤ H := le_of_not_gt hn
  have hanti := cos_antitone (show 0 ≤ (DiskCovering.N14.Lower.Classification.EarInput.commonCap : ℝ) by norm_num [DiskCovering.N14.Lower.Classification.EarInput.commonCap])
    hle hH.2
  have hbound := DiskCovering.N14.Lower.Classification.EarInput.trig.2
  change C (DiskCovering.N14.Lower.Classification.EarInput.commonCap : ℝ) ≤ (DiskCovering.N14.Lower.Classification.EarInput.cosHi : ℝ) at hbound
  have hstrict : (DiskCovering.N14.Lower.Classification.EarInput.cosHi : ℝ) < b := by
    convert! (Rat.cast_lt (K:=ℝ)).mpr hbeta using 1
  linarith

end
end DiskCovering.N14.Lower.Classification.EarScalar
