module

public import DiskCovering.N23.Lower.Geometry.LongEarTriangleEnvelope
public import DiskCovering.N23.Lower.Geometry.SixChargeShortEarPrice
public import DiskCovering.Geometry.Wheel.FiniteWheelArea

@[expose] public section

/-! A long-patch middle owner which equals the far selected owner is
one physical owner. Its two endpoints can be merged in that owner's
radius-2U disk. The resulting zero-price NN maximum is below 6/25 by
an elementary sine-concavity proof, without a new trigonometric record.

The strict numerical outlet consumes four OTHER selected-owner arcs
and the original five-owner cap window. Its actual consumer must prove
that the two window ends are precisely the two selected long-patch
owners. No seventh distinct owner is introduced.
-/
namespace DiskCovering.N23.Lower.Geometry.LongPatchRepeatedOwnerPrice
open Root (U gapCap)
open DiskCovering.Geometry.Basic (length)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.N23.Lower.Geometry.SixChargeShortEarPrice
noncomputable section

/-- The E-only zero-price maximum is valid for every R>1. This uses
the genuine NN optimizer, without applying the stronger-domain shared
E/J optimizer to the scaled radius R=T/2.
-/
theorem zero_envelope_eq {R : ℝ} (hR : 1<R) :
    DiskCovering.N23.Lower.Geometry.NNEnvelope.envelope 0 R=Real.arcsin (1/R)/Real.pi := by
  have hR0 : 0<R := by linarith
  have hroot : 0<profileRoot 0 1 R :=
    profileRoot_pos (by norm_num) (by simpa only [sub_zero] using hR)
  have hroot2 : (profileRoot 0 1 R)^2=R^2-1 := by
    simpa only [profileRoot,sub_zero,one_pow] using
      Real.sq_sqrt (show 0≤R^2-1 by nlinarith)
  have hc : Real.cos (DiskCovering.N23.Lower.Geometry.NNEnvelope.optimizerAngle 0 R)=1/R := by
    have h := DiskCovering.N23.Lower.Geometry.NNEnvelope.optimizer_cos hR (by norm_num : (0 : ℝ)≤0) (by simp)
    simpa only [DiskCovering.N23.Lower.Geometry.NNEnvelope.phaseCos,zero_mul,mul_zero,zero_add,add_zero,
      mul_one,one_mul] using h
  have hs : Real.sin (DiskCovering.N23.Lower.Geometry.NNEnvelope.optimizerAngle 0 R)=profileRoot 0 1 R/R := by
    simp only [DiskCovering.N23.Lower.Geometry.NNEnvelope.optimizerAngle,DiskCovering.N23.Lower.Geometry.NNEnvelope.phaseCos,zero_mul,mul_zero,
      zero_add,add_zero,mul_one,Real.sin_arccos]
    simpa only [sub_zero] using arcsin_root_normalize
      (j:=0) (c:=1) (T:=R) (by norm_num) (by simpa only [sub_zero] using hR)
  have hden : R-1/R=(profileRoot 0 1 R)^2/R := by
    apply (eq_div_iff hR0.ne').mpr
    field_simp [hR0.ne']
    nlinarith only [hroot2]
  have hquot : Real.sin (DiskCovering.N23.Lower.Geometry.NNEnvelope.optimizerAngle 0 R)/
      (R-Real.cos (DiskCovering.N23.Lower.Geometry.NNEnvelope.optimizerAngle 0 R))=1/profileRoot 0 1 R := by
    rw [hs,hc,hden]
    field_simp [hR0.ne',hroot.ne']
  have hx0 : 0<1/R := one_div_pos.mpr hR0
  have hx1 : 1/R<1 := (div_lt_one hR0).mpr hR
  have hb0 : 0≤Real.arcsin (1/R) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hx0.le
  have hb1 : Real.arcsin (1/R)<Real.pi/2 := Real.arcsin_lt_pi_div_two.mpr hx1
  have hbc : Real.cos (Real.arcsin (1/R))=profileRoot 0 1 R/R := by
    rw [Real.cos_arcsin]
    simpa only [sub_zero] using arcsin_root_normalize
      (j:=0) (c:=1) (T:=R) (by norm_num) (by simpa only [sub_zero] using hR)
  have hbs : Real.sin (Real.arcsin (1/R))=1/R :=
    Real.sin_arcsin (by linarith) hx1.le
  have htan : Real.tan (Real.arcsin (1/R))=1/profileRoot 0 1 R := by
    rw [Real.tan_eq_sin_div_cos,hbs,hbc]
    field_simp [hR0.ne',hroot.ne']
  rw [DiskCovering.N23.Lower.Geometry.NNEnvelope.envelope_eq]
  simp only [zero_mul,zero_div,sub_zero]
  unfold Ecore
  rw [hquot,←htan,Real.arctan_tan (by linarith [Real.pi_pos]) hb1]

/-- A fixed rational angle, proved by the chord of sine from 0 to
pi/4. The only algebraic comparison is 625<648 after squaring a
nonnegative square root; no Taylor grid or new sine certificate appears.
-/
theorem arcsin_two_thirds_le : Real.arcsin (2/3 : ℝ)/Real.pi≤6/25 := by
  have hs := DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_concaveOn.2
    (show (0 : ℝ)∈Set.Icc (0 : ℝ) Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
    (show Real.pi/4∈Set.Icc (0 : ℝ) Real.pi from
      ⟨by positivity,by linarith [Real.pi_pos]⟩)
    (by norm_num : (0 : ℝ)≤1/25) (by norm_num : (0 : ℝ)≤24/25)
    (by norm_num : (1/25 : ℝ)+(24/25)=1)
  change (1/25 : ℝ)*Real.sin 0+(24/25)*Real.sin (Real.pi/4)≤
    Real.sin ((1/25)*0+(24/25)*(Real.pi/4)) at hs
  rw [Real.sin_zero,Real.sin_pi_div_four,
    show (1/25 : ℝ)*0+(24/25)*(Real.pi/4)=6*Real.pi/25 by ring] at hs
  simp only [mul_zero,zero_add] at hs
  have hroot : (25/18 : ℝ)<Real.sqrt 2 := by
    apply (sq_lt_sq₀ (by norm_num : (0 : ℝ)≤25/18) (Real.sqrt_nonneg 2)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)]
    norm_num
  have hsin : (2/3 : ℝ)≤Real.sin (6*Real.pi/25) := by
    linarith only [hs,hroot.le]
  have h := Real.arcsin_le_arcsin hsin
  rw [Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi/2)≤6*Real.pi/25)
    (by linarith [Real.pi_pos] : 6*Real.pi/25≤Real.pi/2)] at h
  exact (div_le_iff₀ Real.pi_pos).mpr (by linarith only [h])

theorem zero_repeated_bound {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value 0 a≤6/25 := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hT0 : 0<radialT U a/2 := by linarith
  have harg : 1/(radialT U a/2)≤(2/3 : ℝ) := by
    apply (div_le_iff₀ hT0).mpr
    linarith only [hT]
  have hasin := div_le_div_of_nonneg_right (Real.arcsin_le_arcsin harg) Real.pi_pos.le
  unfold DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value DiskCovering.N23.Lower.Geometry.NNEnvelope.H
  simp only [mul_zero]
  rw [zero_envelope_eq (by linarith : 1<radialT U a/2)]
  exact hasin.trans arcsin_two_thirds_le

/-- A point-level long-patch outlet. The first raw rim keeps its own
physical arc and phase; the common owner supplies two actual 2U rods.
-/
theorem common_outer_view_bound {a b u : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) {o p s q : Point}
    (howner : U*radialT U b≤length o)
    (hs : sqDist o s≤(2*U)^2) (hq : sqDist o q≤(2*U)^2)
    (hrim : viewShare p s≤E U a u) :
    viewShare p q≤1/6+6/25 := by
  have h := DiskCovering.N23.Lower.Geometry.LongEarTriangleEnvelope.common_outer_raw_E hb howner hs hq hrim
  have hE := DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice.normal_le_sixth ha hu
  have hH := zero_repeated_bound hb
  linarith only [h,hE,hH]

/-- The OTHER four original charges are two N faces and both ports
of the other P face. Their owners are outside the original five-owner
window. The repeated middle owner is one of its two selected ends.
-/
theorem four_outside_bound {s delta : ℝ}
    (hresource : 1-6*(gapCap : ℝ)-delta≤s) (hdelta : delta≤27/100) :
    1/6+6/25+2*normalCost+2*patchCost+
      price*(4*(gapCap : ℝ)-s)≤499/500 := by
  have hs : 4*(gapCap : ℝ)-s≤10*(gapCap : ℝ)-1+27/100 := by
    linarith only [hresource,hdelta]
  have hm := mul_le_mul_of_nonneg_left hs price_nonneg
  have hbudget : 1/6+6/25+2*normalCost+2*patchCost+
      price*(10*(gapCap : ℝ)-1+27/100)≤(499/500 : ℝ) := by
    norm_num [normalCost,patchCost,price,gapCap,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3,
      DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3]
  linarith only [hm,hbudget]

theorem four_outside_strict {s delta : ℝ}
    (hresource : 1-6*(gapCap : ℝ)-delta≤s) (hdelta : delta≤27/100) :
    1/6+6/25+2*normalCost+2*patchCost+
      price*(4*(gapCap : ℝ)-s)<1 :=
  (four_outside_bound hresource hdelta).trans_lt (by norm_num)

end
end DiskCovering.N23.Lower.Geometry.LongPatchRepeatedOwnerPrice
