module

public import DiskCovering.N23.Lower.Geometry.TwoAnchorRadial
public import DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput

@[expose] public section

/-! Two fixed cosine gates retain the common shallow point of an original
five-owner cap interval.  The lower span comes from the other ten original
owner arc caps.  The larger-span gate forces radius above 2 U; the smaller
gate forces radius above 1/3, enough for an already certified adjacent-face
supporting plane.  No new E/J anchor, phase, or optimization is introduced. -/
namespace DiskCovering.N23.Lower.Geometry.CapShallowRadiusCertificate
open Root (U U_pos gapCap upperRadiusQ)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Exact.Interval
open Energy.SupportCapacity.TangentCertificate

def minimumSpan : ℚ := 1-10*gapCap
def splitSpan : ℚ := 13/50

structure Certificate where
  minimumCos : Bounds
  splitCos : Bounds
  deriving DecidableEq, Repr

def Facts (d : Certificate) : Prop :=
  1/3≤d.minimumCos.hi ∧
  2*upperRadiusQ≤d.splitCos.hi ∧
  9*upperRadiusQ^2<1+(1/3 : ℚ)^2-2*(1/3)*d.minimumCos.hi ∧
  9*upperRadiusQ^2<1+(2*upperRadiusQ)^2-2*(2*upperRadiusQ)*d.splitCos.hi ∧
  upperRadiusQ*((DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput.side).hi-2)<1/3

instance (d : Certificate) : Decidable (Facts d) := by
  unfold Facts
  infer_instance

def check (d : Certificate) : Bool :=
  checkCosPi minimumSpan d.minimumCos &&
    checkCosPi splitSpan d.splitCos && decide (Facts d)

theorem check_facts {d : Certificate} (h : check d=true) : Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.2

noncomputable section

theorem trig_sound {d : Certificate} (h : check d=true) :
    Contains d.minimumCos (Real.cos (Real.pi*(minimumSpan : ℝ))) ∧
      Contains d.splitCos (Real.cos (Real.pi*(splitSpan : ℝ))) := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨checkCosPi_sound h.1.1,checkCosPi_sound h.1.2⟩

private theorem cosine_above_span {a δ : ℝ}
    (ha : 0≤a) (hδ : a≤δ) (hδhalf : δ≤1/2) :
    Real.cos (Real.pi*δ)≤Real.cos (Real.pi*a) := by
  exact Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le ha)
    (by nlinarith [Real.pi_pos,hδhalf])
    (mul_le_mul_of_nonneg_left hδ Real.pi_pos.le)

/-- A radius constraint at the same physical point as the two anchor rods. -/
theorem radius_gt_third {d : Certificate} (h : check d=true)
    {p : Point} {δ : ℝ}
    (hquad : 1+(length p)^2-2*length p*Real.cos (Real.pi*δ)≤(3*U)^2)
    (hδmin : 1-10*(gapCap : ℝ)≤δ) (hδhalf : δ≤1/2) :
    (1/3 : ℝ)<length p := by
  obtain ⟨hC,_,hgate,_,_⟩:=check_facts h
  have hδ : (minimumSpan : ℝ)≤δ := by
    simpa only [minimumSpan,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat] using hδmin
  have hcos : Real.cos (Real.pi*δ)≤(d.minimumCos.hi : ℝ) :=
    (cosine_above_span (by norm_num [minimumSpan,gapCap]) hδ hδhalf).trans
      (trig_sound h).1.2
  have hC' : (1/3 : ℝ)≤(d.minimumCos.hi : ℝ) := by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hC
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hg : (3*U)^2<1+(1/3 : ℝ)^2-2*(1/3)*(d.minimumCos.hi : ℝ) := by
    have hh : 9*U^2<1+(1/3 : ℝ)^2-2*(1/3)*(d.minimumCos.hi : ℝ) := by
      have castBound := (Rat.cast_lt (K:=ℝ)).mpr hgate
      norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
        Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
      exact castBound
    nlinarith only [hh]
  exact DiskCovering.N23.Lower.Geometry.TwoAnchorRadial.radius_gt_of_quadratic hquad (by norm_num) hC' hcos hg

theorem radius_gt_twice {d : Certificate} (h : check d=true)
    {p : Point} {δ : ℝ}
    (hquad : 1+(length p)^2-2*length p*Real.cos (Real.pi*δ)≤(3*U)^2)
    (hδcut : 13/50≤δ) (hδhalf : δ≤1/2) :
    2*U<length p := by
  obtain ⟨_,hC,_,hgate,_⟩:=check_facts h
  have hδ : (splitSpan : ℝ)≤δ := by simpa only [splitSpan,Rat.cast_div,
    Rat.cast_ofNat] using hδcut
  have hcos : Real.cos (Real.pi*δ)≤(d.splitCos.hi : ℝ) :=
    (cosine_above_span (by norm_num [splitSpan]) hδ hδhalf).trans (trig_sound h).2.2
  have hC' : 2*U≤(d.splitCos.hi : ℝ) := by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hC
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hg : (3*U)^2<1+(2*U)^2-2*(2*U)*(d.splitCos.hi : ℝ) := by
    have hh : 9*U^2<1+(2*U)^2-2*(2*U)*(d.splitCos.hi : ℝ) := by
      have castBound := (Rat.cast_lt (K:=ℝ)).mpr hgate
      norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
        Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
      exact castBound
    nlinarith only [hh]
  exact DiskCovering.N23.Lower.Geometry.TwoAnchorRadial.radius_gt_of_quadratic hquad (mul_nonneg (by norm_num) U_pos.le) hC' hcos hg

theorem old_side_radius_lt_third {d : Certificate} (h : check d=true) :
    U*(radialT U (DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput.side.anchor : ℝ)-2)<1/3 := by
  have hr:=(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial_sound DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput.side_checked).1.2
  have hg:=(check_facts h).2.2.2.2
  have hg' : U*((DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput.side).hi-2 : ℝ)<1/3 := by
    have castBound := (Rat.cast_lt (K:=ℝ)).mpr hg
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hm:=mul_le_mul_of_nonneg_left (sub_le_sub_right hr 2) U_pos.le
  exact hm.trans_lt hg'

end
end DiskCovering.N23.Lower.Geometry.CapShallowRadiusCertificate
