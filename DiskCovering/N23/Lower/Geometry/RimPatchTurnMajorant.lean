module

public import DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry
public import DiskCovering.N23.Lower.Geometry.RimPatchRadialPolynomial
public import DiskCovering.N23.Lower.Geometry.RadialHalfArc
public import DiskCovering.N23.Lower.Geometry.ArcsinFifthLower

@[expose] public section

/-! A global concave majorant for the original common-endpoint
rim/patch capacity. The coefficient 3253/200 comes from the exact
radial polynomial with its positive remainder. The fifth-order
arcsine loss is a positive polynomial of one Euclidean arc norm.
Its global supporting line follows from Cauchy--Schwarz and an exact
polynomial remainder, without assuming concavity of the original
two-radius arccosine expression or searching a Hessian certificate.
-/
namespace DiskCovering.N23.Lower.Geometry.RimPatchTurnMajorant
open Root (U)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.N23.Lower.Geometry.EarChordDistance
noncomputable section

def arcNorm (a b : ℝ) : ℝ := Real.sqrt (a^2+b^2)
def phaseScale : ℝ := DiskCovering.N23.Lower.Geometry.RadialHalfArc.scale*Real.pi*Real.sqrt (3253/200 : ℝ)
def loss (a b : ℝ) : ℝ := DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly (phaseScale*arcNorm a b)/Real.pi
def lossPrice (a b : ℝ) : ℝ :=
  phaseScale*DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.slope (phaseScale*arcNorm a b)/(Real.pi*arcNorm a b)
def majorant (a b : ℝ) : ℝ :=
  Real.arcsin (1/(radialT U a-1))/(2*Real.pi)+1/2-loss a b

theorem arcNorm_nonneg (a b : ℝ) : 0≤arcNorm a b:=Real.sqrt_nonneg _
theorem arcNorm_sq (a b : ℝ) : (arcNorm a b)^2=a^2+b^2:=
  Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))

theorem phaseScale_pos : 0<phaseScale := by
  unfold phaseScale DiskCovering.N23.Lower.Geometry.RadialHalfArc.scale
  positivity

theorem phaseScale_sq : phaseScale^2=
    (3253/200)*(DiskCovering.N23.Lower.Geometry.RadialHalfArc.scale*Real.pi)^2 := by
  unfold phaseScale
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ)≤3253/200)]
  ring

private theorem physical_cosine_branch {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    |(radialT U a-1)^2-(radialT U b-2)^2|≤(3 : ℝ)^2 := by
  have ht:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha
  have hs:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hb
  have hA0 : 0≤radialT U a-1:=by linarith only [ht.2.2.1]
  have hA3 : radialT U a-1≤3:=by linarith only [ht.2.1]
  have hB0 : 0≤radialT U b-2:=by linarith only [hs.2.2.1]
  have hB2 : radialT U b-2≤2:=by linarith only [hs.2.1]
  have hA : (radialT U a-1)^2≤9:=by nlinarith only [hA0,hA3]
  have hB : (radialT U b-2)^2≤4:=by nlinarith only [hB0,hB2]
  rw [abs_le]
  constructor <;> nlinarith only [hA,hB,
    sq_nonneg (radialT U a-1),sq_nonneg (radialT U b-2)]

/-- The raw radial chord remains on its valid cosine branch. The
positive polynomial controls the complementary half-angle of that
same expression, not an unrelated trigonometric approximation.
-/
theorem radial_angle_bound {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    radialChordAngle (radialT U a-1) (radialT U b-2) 3/(2*Real.pi)≤
      1/2-loss a b := by
  let t:=radialT U a
  let s:=radialT U b
  let c:=chordCosine (t-1) (s-2) 3
  let δ:=(Real.pi-Real.arccos c)/2
  let x:=phaseScale*arcNorm a b
  have ht:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha
  have hs:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hb
  have ht3 : 3≤t:=ht.2.2.1.le
  have hs3 : 3≤s:=hs.2.2.1.le
  have htHi : t≤31/8:=ht.2.1.le
  have hsHi : s≤31/8:=hs.2.1.le
  have hA : 0<t-1:=by linarith only [ht3]
  have hB : 0<s-2:=by linarith only [hs3]
  have hgate:=physical_cosine_branch ha hb
  have hcHi : c≤1:=(long_chord_gates hA hB hgate).1
  have hcLo : -1≤c := by
    change (-1 : ℝ)≤((t-1)^2+(s-2)^2-3^2)/(2*(t-1)*(s-2))
    apply (le_div_iff₀ (by positivity : 0<2*(t-1)*(s-2))).mpr
    have hsum : 3≤(t-1)+(s-2):=by linarith only [ht3,hs3]
    nlinarith only [hsum]
  have hδ0 : 0≤δ:=by
    dsimp only [δ]
    linarith only [Real.arccos_le_pi c]
  have hδHi : δ≤Real.pi/2:=by
    dsimp only [δ]
    linarith only [Real.arccos_nonneg c]
  have hδsin : 0≤Real.sin δ:=Real.sin_nonneg_of_nonneg_of_le_pi hδ0
    (by linarith only [hδHi,Real.pi_pos])
  have hcos : Real.cos (2*δ)=-c := by
    rw [show 2*δ=Real.pi-Real.arccos c by dsimp only [δ];ring,
      Real.cos_sub,Real.cos_pi,Real.sin_pi,Real.cos_arccos hcLo hcHi]
    ring
  have hhalf : (Real.sin δ)^2=(1+c)/2 := by
    rw [Real.cos_two_mul_eq_one_sub] at hcos
    linarith only [hcos]
  have hpoly:=DiskCovering.N23.Lower.Geometry.RimPatchRadialPolynomial.normalized_half_sine_enhanced_of_bounds
    ht3 hs3 htHi hsHi (DiskCovering.N23.Lower.Geometry.RadialHalfArc.half_sine_square_upper ha)
      (DiskCovering.N23.Lower.Geometry.RadialHalfArc.half_sine_square_upper hb)
  have hcomp : DiskCovering.N23.Lower.Geometry.RimPatchRadialPolynomial.complementaryHalfSine t s=(1+c)/2 := by
    dsimp only [DiskCovering.N23.Lower.Geometry.RimPatchRadialPolynomial.complementaryHalfSine,c,chordCosine]
    norm_num
  rw [hcomp,←hhalf] at hpoly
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
  have hpay:=mul_le_mul_of_nonneg_left hsum
    (by norm_num : (0 : ℝ)≤3253/200)
  have hxsq : x^2=(3253/200)*((DiskCovering.N23.Lower.Geometry.RadialHalfArc.scale*Real.pi)^2*(a^2+b^2)) := by
    dsimp only [x]
    rw [mul_pow,phaseScale_sq,arcNorm_sq]
    ring
  have hx0 : 0≤x:=mul_nonneg phaseScale_pos.le (arcNorm_nonneg a b)
  have hxs : x≤Real.sin δ :=
    (sq_le_sq₀ hx0 hδsin).mp (by nlinarith only [hpay,hpoly,hxsq])
  have hx1 : x≤1:=hxs.trans (Real.sin_le_one _)
  have hsin:=Real.arcsin_le_arcsin hxs
  rw [Real.arcsin_sin (by linarith only [hδ0,Real.pi_pos]) hδHi] at hsin
  have hsmall : DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly x≤δ:=
    (DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly_le_arcsin ⟨hx0,hx1⟩).trans hsin
  have hdiv:=div_le_div_of_nonneg_right hsmall Real.pi_pos.le
  rw [radialChordAngle,ite_eq_left hgate]
  change Real.arccos c/(2*Real.pi)≤1/2-loss a b
  have hid : Real.arccos c/(2*Real.pi)=1/2-δ/Real.pi := by
    dsimp only [δ]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hid]
  change 1/2-δ/Real.pi≤1/2-DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly x/Real.pi
  linarith only [hdiv]

theorem capacity_le_majorant {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity a b≤majorant a b := by
  have h:=radial_angle_bound ha hb
  unfold DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity majorant
  linarith only [h]

theorem arcNorm_support (a₀ b₀ a b : ℝ) :
    a₀*a+b₀*b≤arcNorm a₀ b₀*arcNorm a b := by
  have h0:=arcNorm_sq a₀ b₀
  have h1:=arcNorm_sq a b
  have hid : (a₀*a+b₀*b)^2+(a₀*b-b₀*a)^2=
      (arcNorm a₀ b₀*arcNorm a b)^2 := by
    rw [mul_pow,h0,h1]
    ring
  have hprod:=mul_nonneg (arcNorm_nonneg a₀ b₀) (arcNorm_nonneg a b)
  nlinarith only [hid,hprod,sq_nonneg (a₀*b-b₀*a)]

/-- A complete global lower support for the norm-polynomial loss.
Consequently its negative is concave and can be priced at one fixed
original arc pair. No sign assumption on the arc displacement.
-/
theorem loss_tangent (a₀ b₀ a b : ℝ) (h₀ : 0<arcNorm a₀ b₀) :
    loss a₀ b₀+lossPrice a₀ b₀*(a₀*(a-a₀)+b₀*(b-b₀))≤loss a b := by
  let R₀:=arcNorm a₀ b₀
  let R:=arcNorm a b
  let d:=a₀*(a-a₀)+b₀*(b-b₀)
  let m:=phaseScale*DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.slope (phaseScale*R₀)
  have hm : 0≤m:=mul_nonneg phaseScale_pos.le (DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.slope_pos _).le
  have hnorm : d≤(R-R₀)*R₀ := by
    have h:=arcNorm_support a₀ b₀ a b
    have hs:=arcNorm_sq a₀ b₀
    dsimp only [d,R,R₀]
    nlinarith only [h,hs]
  have hnorm' : d/R₀≤R-R₀:=(div_le_iff₀ h₀).mpr hnorm
  have hpay:=mul_le_mul_of_nonneg_left hnorm' hm
  have hpoly:=DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly_tangent
    (mul_nonneg phaseScale_pos.le (arcNorm_nonneg a b))
    (mul_nonneg phaseScale_pos.le (arcNorm_nonneg a₀ b₀))
  have hbound : DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly (phaseScale*R₀)+m*d/R₀≤
      DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly (phaseScale*R) := by
    rw [mul_div_assoc]
    dsimp only [m,R,R₀] at hpay ⊢
    nlinarith only [hpay,hpoly]
  have h:=div_le_div_of_nonneg_right hbound Real.pi_pos.le
  convert h using 1 <;> dsimp only [loss,lossPrice,m,R,R₀,d];
    field_simp [Real.pi_ne_zero,h₀.ne']

end
end DiskCovering.N23.Lower.Geometry.RimPatchTurnMajorant
