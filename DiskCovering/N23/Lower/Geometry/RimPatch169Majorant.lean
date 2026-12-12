module

public import DiskCovering.N23.Lower.Geometry.RimPatchTurnMajorant
public import DiskCovering.N23.Lower.Geometry.RimPatchRadial169Tenths
public import DiskCovering.N23.Lower.Geometry.ArccosFifthLoss

@[expose] public section

/-! A separate shared-endpoint majorant using coefficient 169/10.
The original physical radial square is produced internally from
EarCurvature.closed_radial. The same original arcs enter the exact
polynomial, the continuous sinc bound, the fifth-order arcsine loss and
its full-domain supporting plane. No new numerical gate or geometric
assumption is introduced; the earlier majorants keep their definitions. -/
namespace DiskCovering.N23.Lower.Geometry.RimPatch169Majorant
open Root (U)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.N23.Lower.Geometry.EarChordDistance
open DiskCovering.N23.Lower.Geometry.RimPatchTurnMajorant (arcNorm arcNorm_nonneg arcNorm_sq arcNorm_support)
noncomputable section

def phaseScale : ℝ:=DiskCovering.N23.Lower.Geometry.RadialHalfArc.scale*Real.pi*Real.sqrt (169/10 : ℝ)
def loss (a b : ℝ) : ℝ:=DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly (phaseScale*arcNorm a b)/Real.pi
def lossPrice (a b : ℝ) : ℝ:=
  phaseScale*DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.slope (phaseScale*arcNorm a b)/(Real.pi*arcNorm a b)
def majorant (a b : ℝ) : ℝ:=
  Real.arcsin (1/(radialT U a-1))/(2*Real.pi)+1/2-loss a b

theorem phaseScale_pos : 0<phaseScale := by
  unfold phaseScale DiskCovering.N23.Lower.Geometry.RadialHalfArc.scale
  positivity

theorem phaseScale_sq : phaseScale^2=(169/10)*(DiskCovering.N23.Lower.Geometry.RadialHalfArc.scale*Real.pi)^2 := by
  unfold phaseScale
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ)≤169/10)]
  ring

private theorem cosine_data {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    |(radialT U a-1)^2-(radialT U b-2)^2|≤(3 : ℝ)^2 ∧
      chordCosine (radialT U a-1) (radialT U b-2) 3∈Set.Icc (-1 : ℝ) 1 := by
  have ht:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha
  have hs:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hb
  have hL : 0<radialT U a-1:=by linarith only [ht.2.2.1]
  have hB : 0<radialT U b-2:=by linarith only [hs.2.2.1]
  have hL3 : radialT U a-1≤3:=by linarith only [ht.2.1]
  have hB2 : radialT U b-2≤2:=by linarith only [hs.2.1]
  have hLsq : (radialT U a-1)^2≤9:=by nlinarith only [hL,hL3]
  have hBsq : (radialT U b-2)^2≤4:=by nlinarith only [hB,hB2]
  have hgate : |(radialT U a-1)^2-(radialT U b-2)^2|≤(3 : ℝ)^2 := by
    rw [abs_le]
    constructor <;> nlinarith only [hLsq,hBsq,
      sq_nonneg (radialT U a-1),sq_nonneg (radialT U b-2)]
  refine ⟨hgate,?_,(long_chord_gates hL hB hgate).1⟩
  change (-1 : ℝ)≤((radialT U a-1)^2+(radialT U b-2)^2-3^2)/
    (2*(radialT U a-1)*(radialT U b-2))
  apply (le_div_iff₀ (by positivity : 0<2*(radialT U a-1)*(radialT U b-2))).mpr
  have hsum : 3≤(radialT U a-1)+(radialT U b-2) := by
    linarith only [ht.2.2.1,hs.2.2.1]
  have hsumSq := (sq_le_sq₀ (by norm_num : (0 : ℝ)≤3)
    (show 0≤(radialT U a-1)+(radialT U b-2) by linarith only [hsum])).mpr hsum
  nlinarith only [hsumSq]

theorem half_square_bound {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    (phaseScale*arcNorm a b)^2≤
      (1+chordCosine (radialT U a-1) (radialT U b-2) 3)/2 := by
  have ht0:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha
  have hs0:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hb
  have ht : radialT U a∈Set.Icc (3 : ℝ) (31/8):=⟨ht0.2.2.1.le,ht0.2.1.le⟩
  have hs : radialT U b∈Set.Icc (3 : ℝ) (31/8):=⟨hs0.2.2.1.le,hs0.2.1.le⟩
  have hpoly:=DiskCovering.N23.Lower.Geometry.RimPatchRadial169Tenths.normalized_half_sine_lower_of_bounds ht hs
    (DiskCovering.N23.Lower.Geometry.RadialHalfArc.half_sine_square_upper ha) (DiskCovering.N23.Lower.Geometry.RadialHalfArc.half_sine_square_upper hb)
  have hscale : 0≤DiskCovering.N23.Lower.Geometry.RadialHalfArc.scale:=by norm_num [DiskCovering.N23.Lower.Geometry.RadialHalfArc.scale]
  have ha0 : 0≤DiskCovering.N23.Lower.Geometry.RadialHalfArc.scale*Real.pi*a:=
    mul_nonneg (mul_nonneg hscale Real.pi_pos.le) ha.1
  have hb0 : 0≤DiskCovering.N23.Lower.Geometry.RadialHalfArc.scale*Real.pi*b:=
    mul_nonneg (mul_nonneg hscale Real.pi_pos.le) hb.1
  have hsa:=DiskCovering.N23.Lower.Geometry.RadialHalfArc.half_sine_lower ha
  have hsb:=DiskCovering.N23.Lower.Geometry.RadialHalfArc.half_sine_lower hb
  have hsa2 : (DiskCovering.N23.Lower.Geometry.RadialHalfArc.scale*Real.pi*a)^2≤(Real.sin (Real.pi*a/2))^2 :=
    (sq_le_sq₀ ha0 (ha0.trans hsa)).mpr hsa
  have hsb2 : (DiskCovering.N23.Lower.Geometry.RadialHalfArc.scale*Real.pi*b)^2≤(Real.sin (Real.pi*b/2))^2 :=
    (sq_le_sq₀ hb0 (hb0.trans hsb)).mpr hsb
  have hsum : (DiskCovering.N23.Lower.Geometry.RadialHalfArc.scale*Real.pi)^2*(a^2+b^2)≤
      (Real.sin (Real.pi*a/2))^2+(Real.sin (Real.pi*b/2))^2 := by
    nlinarith only [hsa2,hsb2]
  have hpay:=mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ)≤169/10)
  have hcomp : DiskCovering.N23.Lower.Geometry.RimPatchRadialPolynomial.complementaryHalfSine (radialT U a) (radialT U b)=
      (1+chordCosine (radialT U a-1) (radialT U b-2) 3)/2 := by
    dsimp only [DiskCovering.N23.Lower.Geometry.RimPatchRadialPolynomial.complementaryHalfSine,chordCosine]
    norm_num
  rw [hcomp] at hpoly
  rw [mul_pow,phaseScale_sq,arcNorm_sq]
  nlinarith only [hpay,hpoly]

theorem radial_angle_bound {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    radialChordAngle (radialT U a-1) (radialT U b-2) 3/(2*Real.pi)≤1/2-loss a b := by
  obtain ⟨hgate,hc⟩:=cosine_data ha hb
  rw [radialChordAngle,ite_eq_left hgate]
  exact DiskCovering.N23.Lower.Geometry.ArccosFifthLoss.angle_bound hc
    (mul_nonneg phaseScale_pos.le (arcNorm_nonneg a b)) (half_square_bound ha hb)

theorem capacity_le_majorant {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity a b≤majorant a b := by
  have h:=radial_angle_bound ha hb
  unfold DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity majorant
  linarith only [h]

theorem loss_tangent (a₀ b₀ a b : ℝ) (h₀ : 0<arcNorm a₀ b₀) :
    loss a₀ b₀+lossPrice a₀ b₀*(a₀*(a-a₀)+b₀*(b-b₀))≤loss a b := by
  let R₀:=arcNorm a₀ b₀
  let R:=arcNorm a b
  let d:=a₀*(a-a₀)+b₀*(b-b₀)
  have hnorm : d≤(R-R₀)*R₀ := by
    have h:=arcNorm_support a₀ b₀ a b
    have hs:=arcNorm_sq a₀ b₀
    dsimp only [d,R,R₀]
    nlinarith only [h,hs]
  have hnorm' : d/R₀≤R-R₀:=(div_le_iff₀ h₀).mpr hnorm
  have hscaled:=mul_le_mul_of_nonneg_left hnorm' phaseScale_pos.le
  have hpay:=mul_le_mul_of_nonneg_left hscaled
    (DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.slope_pos (phaseScale*R₀)).le
  have hpoly:=DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly_tangent
    (mul_nonneg phaseScale_pos.le (arcNorm_nonneg a b))
    (mul_nonneg phaseScale_pos.le (arcNorm_nonneg a₀ b₀))
  have hbound : DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly (phaseScale*R₀)+
      DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.slope (phaseScale*R₀)*phaseScale*d/R₀≤
        DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly (phaseScale*R) := by
    dsimp only [R,R₀] at hpay ⊢
    simp only [div_eq_mul_inv] at hpay ⊢
    nlinarith only [hpay,hpoly]
  have h:=div_le_div_of_nonneg_right hbound Real.pi_pos.le
  convert h using 1 <;> dsimp only [loss,lossPrice,R,R₀,d];
    field_simp [Real.pi_ne_zero,h₀.ne']

end
end DiskCovering.N23.Lower.Geometry.RimPatch169Majorant
