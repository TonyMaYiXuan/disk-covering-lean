module

public import DiskCovering.N23.Lower.Geometry.SeamGapVariation

@[expose] public section

/-! Endpoints of fixed-norm gap expansion. The two seam points are used
only to evaluate an edge objective. No replacement closed owner polygon is
asserted or needed. Every bound is returned to the original two centers. -/
namespace DiskCovering.N23.SeamTransport

open Set VectorAngle WheelTriangleGeometry PolarChordDistance
open SeamGeometry SeamGapVariation B13FanPrice
noncomputable section

private theorem sqDist_comm (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

def lowerPoint (x : ℝ) : Point := (1-U*Real.cos x,-U*Real.sin x)

theorem lowerPoint_length (x : ℝ) : length (lowerPoint x)=radius x := by
  unfold length lowerPoint sqNorm radius
  rw [SeamSupport.denominator_identity]
  congr 1
  ring

theorem point_polar (x : ℝ) :
    point x=polarPoint (radius x) (SeamSupport.angle x) := by
  apply Prod.ext
  · exact (phase_coordinates x).1.symm
  · exact (phase_coordinates x).2.symm

theorem lowerPoint_polar (x : ℝ) :
    lowerPoint x=polarPoint (radius x) (-SeamSupport.angle x) := by
  apply Prod.ext
  · simpa only [lowerPoint,polarPoint,Real.cos_neg] using (phase_coordinates x).1.symm
  · simpa only [lowerPoint,polarPoint,Real.sin_neg,neg_mul,mul_neg] using
      congrArg Neg.neg (phase_coordinates x).2.symm

theorem seam_angle {x y : ℝ} (hx : x∈SeamSupport.domain) (hy : y∈SeamSupport.domain) :
    VectorAngle.angle (point x) (lowerPoint y)=SeamSupport.angle x+SeamSupport.angle y := by
  have hxp : 0<length (point x) := by rw [point_length]; exact radius_pos x
  have hyp : 0<length (lowerPoint y) := by rw [lowerPoint_length]; exact radius_pos y
  have hxrep : point x=polarPoint (length (point x)) (SeamSupport.angle x) := by
    rw [point_length]; exact point_polar x
  have hyrep : lowerPoint y=polarPoint (length (lowerPoint y)) (-SeamSupport.angle y) := by
    rw [lowerPoint_length]; exact lowerPoint_polar y
  have hdelta : -SeamSupport.angle y-SeamSupport.angle x∈Ioo (-Real.pi) Real.pi := by
    constructor <;> linarith [phase_nonneg hx,phase_nonneg hy,phase_lt_quarter x,phase_lt_quarter y,Real.pi_pos]
  have he := SignedAngle.value_of_polar_lifts hxp hyp hxrep hyrep hdelta
  have ha := SignedAngle.abs_value (point x) (lowerPoint y)
  rw [he,abs_of_nonpos (by linarith [phase_nonneg hx,phase_nonneg hy])] at ha
  linarith

theorem point_unit_witness (x : ℝ) :
    sqDist (point x) (1,0)=U^2 ∧ sqDist (lowerPoint x) (1,0)=U^2 := by
  have hh := congrArg (fun z : ℝ=>U^2*z) (Real.sin_sq_add_cos_sq x)
  constructor <;> (try unfold point) <;> (try unfold lowerPoint) <;> unfold sqDist <;> nlinarith

theorem seam_domain {x y : ℝ}
    (hx : x∈SeamSupport.domain) (hy : y∈SeamSupport.domain)
    (hgap : minGap≤SeamSupport.angle x+SeamSupport.angle y) :
    Domain (radius x) (radius y) (SeamSupport.angle x+SeamSupport.angle y) := by
  have hp : sqNorm (point x)≤1 := by
    have hl := radius_mem hx
    rw [←length_sq,point_length]
    nlinarith [hl.2, radius_pos x]
  have hq : sqNorm (lowerPoint y)≤1 := by
    have hl := radius_mem hy
    rw [←length_sq,lowerPoint_length]
    nlinarith [hl.2, radius_pos y]
  have hh := actual_domain hp hq (by norm_num [sqNorm] : sqNorm (1,0)=1)
    (by rw [sqDist_comm];exact (point_unit_witness x).1.le)
    (by rw [sqDist_comm];exact (point_unit_witness y).2.le)
    (by simpa only [seam_angle hx hy] using hgap)
  simpa only [point_length,lowerPoint_length,seam_angle hx hy] using hh

theorem half_sum_positive {x y : ℝ}
    (hx : x∈SeamSupport.domain) (hy : y∈SeamSupport.domain)
    (hgap : minGap≤SeamSupport.angle x+SeamSupport.angle y) : 0<(x+y)/2 := by
  by_contra hh
  have he : x=0 ∧ y=0 := by constructor <;> linarith [hx.1,hy.1]
  rw [he.1,he.2] at hgap
  norm_num [SeamSupport.angle] at hgap
  linarith [minGap_pos]

theorem chord_polar (x y : ℝ) :
    vsub (lowerPoint y) (point x)=
      polarPoint (2*U*Real.sin ((x+y)/2)) (-Real.pi/2-(x-y)/2) := by
  let h := (x+y)/2
  let z := (x-y)/2
  have hx : x=h+z := by dsimp [h,z];ring
  have hy : y=h-z := by dsimp [h,z];ring
  have ht : -Real.pi/2-z=-(Real.pi/2+z) := by ring
  change vsub (lowerPoint y) (point x)=polarPoint (2*U*Real.sin h) (-Real.pi/2-z)
  rw [ht]
  apply Prod.ext
  · simp only [vsub,lowerPoint,point,polarPoint,Real.cos_neg,Real.cos_add,
      Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,one_mul,zero_sub]
    rw [hx,hy,Real.cos_add,Real.cos_sub]
    ring
  · simp only [vsub,lowerPoint,point,polarPoint,Real.sin_neg,Real.sin_add,
      Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,one_mul,add_zero]
    rw [hx,hy,Real.sin_add,Real.sin_sub]
    ring

theorem chord_length {x y : ℝ}
    (hx : x∈SeamSupport.domain) (hy : y∈SeamSupport.domain) :
    length (vsub (lowerPoint y) (point x))=2*U*Real.sin ((x+y)/2) := by
  have hh : (x+y)/2∈Icc (0 : ℝ) (Real.pi/2) := by
    constructor <;> linarith [(SeamSupport.domain_half hx).1,(SeamSupport.domain_half hx).2,
      (SeamSupport.domain_half hy).1,(SeamSupport.domain_half hy).2]
  rw [chord_polar,length,sqNorm_polarPoint]
  exact Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) U_pos.le)
    (Real.sin_nonneg_of_nonneg_of_le_pi hh.1 (by linarith [hh.2,Real.pi_pos])))

theorem actual_chord (p q : Point) :
    chord (length p) (length q) (VectorAngle.angle p q)=length (vsub q p) := by
  rw [chord,actual_chordSq,sqDist_comm]
  rfl

theorem beta_seam {x y : ℝ}
    (hx : x∈SeamSupport.domain) (hy : y∈SeamSupport.domain) :
    beta (radius x) (radius y) (SeamSupport.angle x+SeamSupport.angle y)=(x+y)/2 := by
  have hc := actual_chord (point x) (lowerPoint y)
  rw [point_length,lowerPoint_length,seam_angle hx hy,chord_length hx hy] at hc
  unfold beta
  rw [hc]
  have he : 2*U*Real.sin ((x+y)/2)/(2*U)=Real.sin ((x+y)/2) := by field_simp [U_pos.ne']
  rw [he]
  apply Real.arcsin_sin
  · linarith [hx.1,hy.1,Real.pi_pos]
  · linarith [(SeamSupport.domain_half hx).2,(SeamSupport.domain_half hy).2]

theorem gamma_cos {d e t : ℝ} (h : Domain d e t) :
    Real.cos (gamma d e t)=(d-e*Real.cos t)/chord d e t := by
  let n := d-e*Real.cos t
  let m := e*Real.sin t
  have hm : 0<m := mul_pos h.right_pos h.sin_pos
  have hid : n^2+m^2=(chord d e t)^2 := by
    rw [h.chord_sq,chordSq_identity]
  have hroot : Real.sqrt (1+(n/m)^2)=chord d e t/m := by
    have hsq := Real.sq_sqrt (show 0≤1+(n/m)^2 by positivity)
    have he : (chord d e t/m)^2=1+(n/m)^2 := by
      field_simp [hm.ne']
      nlinarith
    have hnn := Real.sqrt_nonneg (1+(n/m)^2)
    have hp := div_pos h.chord_pos hm
    nlinarith
  unfold gamma
  rw [Real.cos_pi_div_two_sub,Real.sin_arctan]
  change (n/m)/Real.sqrt (1+(n/m)^2)=n/chord d e t
  rw [hroot]
  field_simp [hm.ne',h.chord_pos.ne']

theorem actual_gamma {p q : Point}
    (h : Domain (length p) (length q) (VectorAngle.angle p q)) :
    gamma (length p) (length q) (VectorAngle.angle p q)=
      VectorAngle.angle (vsub (0,0) p) (vsub q p) := by
  have hn : length (vsub (0,0) p)=length p := by
    unfold length sqNorm vsub
    congr 1
    ring
  have hd : dot (vsub (0,0) p) (vsub q p)=sqNorm p-dot p q := by
    unfold dot vsub sqNorm
    ring
  have hc := gamma_cos h
  have he : dot (vsub (0,0) p) (vsub q p)/
      (length (vsub (0,0) p)*length (vsub q p))=
      Real.cos (gamma (length p) (length q) (VectorAngle.angle p q)) := by
    rw [hd,hn,←actual_chord,←length_sq p,VectorAngle.gram p q,hc]
    field_simp [h.left_pos.ne',h.chord_pos.ne']
  unfold VectorAngle.angle
  rw [he]
  symm
  apply Real.arccos_cos
  · unfold gamma
    linarith [Real.arctan_lt_pi_div_two
      ((length p-length q*Real.cos (VectorAngle.angle p q))/(length q*Real.sin (VectorAngle.angle p q)))]
  · unfold gamma
    linarith [Real.neg_pi_div_two_lt_arctan
      ((length p-length q*Real.cos (VectorAngle.angle p q))/(length q*Real.sin (VectorAngle.angle p q)))]

theorem seam_corner_angle {x y : ℝ}
    (hx : x∈SeamSupport.domain) (hy : y∈SeamSupport.domain)
    (hgap : minGap≤SeamSupport.angle x+SeamSupport.angle y) :
    VectorAngle.angle (vsub (0,0) (point x)) (vsub (lowerPoint y) (point x))=
      Real.pi/2-SeamSupport.angle x+(y-x)/2 := by
  let h := (x+y)/2
  let z := (x-y)/2
  have hs : 0<Real.sin h := Real.sin_pos_of_pos_of_lt_pi
    (half_sum_positive hx hy hgap) (by dsimp [h];linarith [(SeamSupport.domain_half hx).2,
      (SeamSupport.domain_half hy).2,Real.pi_pos])
  have hn : length (vsub (0,0) (point x))=radius x := by
    have he : sqNorm (vsub (0,0) (point x))=sqNorm (point x) := by
      unfold sqNorm vsub
      ring
    change Real.sqrt _=radius x
    rw [he]
    exact point_length x
  have hv : length (vsub (lowerPoint y) (point x))=2*U*Real.sin h := chord_length hx hy
  have hnrep : vsub (0,0) (point x)=
      polarPoint (length (vsub (0,0) (point x))) (SeamSupport.angle x-Real.pi) := by
    rw [hn,point_polar]
    apply Prod.ext <;> simp only [vsub,polarPoint,Real.cos_sub_pi,Real.sin_sub_pi] <;> ring
  have hvrep : vsub (lowerPoint y) (point x)=
      polarPoint (length (vsub (lowerPoint y) (point x))) (-Real.pi/2-z) := by
    rw [hv]
    exact chord_polar x y
  have ht : (-Real.pi/2-z)-(SeamSupport.angle x-Real.pi)∈Ioo (0 : ℝ) Real.pi := by
    dsimp [z]
    constructor <;> linarith [phase_nonneg hx,phase_lt_quarter x,
      (SeamSupport.domain_half hx).1,(SeamSupport.domain_half hx).2,
      (SeamSupport.domain_half hy).1,(SeamSupport.domain_half hy).2,Real.pi_pos]
  have he := SignedAngle.value_of_polar_lifts
    (by rw [hn];exact radius_pos x) (by rw [hv];exact mul_pos (mul_pos (by norm_num) U_pos) hs)
    hnrep hvrep ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩
  have habs := SignedAngle.abs_value (vsub (0,0) (point x)) (vsub (lowerPoint y) (point x))
  rw [he,abs_of_pos ht.1] at habs
  dsimp [z] at habs
  linarith

theorem gamma_seam {x y : ℝ}
    (hx : x∈SeamSupport.domain) (hy : y∈SeamSupport.domain)
    (hgap : minGap≤SeamSupport.angle x+SeamSupport.angle y) :
    gamma (radius x) (radius y) (SeamSupport.angle x+SeamSupport.angle y)=
      Real.pi/2-SeamSupport.angle x+(y-x)/2 := by
  have hd := seam_domain hx hy hgap
  have ha : Domain (length (point x)) (length (lowerPoint y))
      (VectorAngle.angle (point x) (lowerPoint y)) := by
    simpa only [point_length,lowerPoint_length,seam_angle hx hy] using hd
  have hh := actual_gamma ha
  rw [point_length,lowerPoint_length,seam_angle hx hy,seam_corner_angle hx hy hgap] at hh
  exact hh

theorem seam_area (x y : ℝ) :
    radius x*radius y*Real.sin (SeamSupport.angle x+SeamSupport.angle y)/2=
      U*(Real.sin x+Real.sin y)/2-U^2*Real.sin (x+y)/2 := by
  rw [Real.sin_add]
  calc
    _=((radius x*Real.sin (SeamSupport.angle x))*(radius y*Real.cos (SeamSupport.angle y))+
       (radius x*Real.cos (SeamSupport.angle x))*(radius y*Real.sin (SeamSupport.angle y)))/2 := by ring
    _=_ := by
      rw [(phase_coordinates x).1,(phase_coordinates x).2,
        (phase_coordinates y).1,(phase_coordinates y).2,Real.sin_add]
      ring

theorem ll_seam (x y : ℝ) :
    SeamGapVariation.ll (radius x) (radius y) (SeamSupport.angle x+SeamSupport.angle y)=
      SeamSupport.ll x y := by
  unfold SeamGapVariation.ll SeamSupport.ll SeamSupport.h
  rw [seam_area]
  ring

theorem ml_seam {x y : ℝ}
    (hx : x∈SeamSupport.domain) (hy : y∈SeamSupport.domain)
    (hgap : minGap≤SeamSupport.angle x+SeamSupport.angle y) :
    SeamGapVariation.ml (radius x) (radius y) (SeamSupport.angle x+SeamSupport.angle y)=
      SeamSupport.ml x y := by
  unfold SeamGapVariation.ml SeamSupport.ml SeamSupport.h
  rw [seam_area,beta_seam hx hy,gamma_seam hx hy hgap]
  ring

theorem special_seam {x y : ℝ}
    (hx : x∈SeamSupport.domain) (hy : y∈SeamSupport.domain) :
    SeamGapVariation.special (radius x) (radius y) (SeamSupport.angle x+SeamSupport.angle y)=
      SeamSupport.special x y := by
  unfold SeamGapVariation.special SeamSupport.special SeamSupport.ll SeamSupport.h
  rw [seam_area,beta_seam hx hy]
  ring

def actualBeta (p q : Point) : ℝ := Real.arcsin (length (vsub q p)/(2*U))
def actualGamma (p q : Point) : ℝ := VectorAngle.angle (vsub (0,0) p) (vsub q p)

def actualValue : SeamSupport.Kind→Point→Point→ℝ
  | .mlLeft,p,q => triangleArea (0,0) p q+B13FanPrice.p*U^2*actualBeta p q+
      B13FanPrice.q*U^2*actualGamma p q-SeamSupport.lambda*VectorAngle.angle p q
  | .mlRight,p,q => triangleArea (0,0) p q+B13FanPrice.p*U^2*actualBeta p q+
      B13FanPrice.q*U^2*actualGamma q p-SeamSupport.lambda*VectorAngle.angle p q
  | .ll,p,q => triangleArea (0,0) p q-SeamSupport.lambda*VectorAngle.angle p q
  | .special,p,q => triangleArea (0,0) p q-U^2*SeamSupport.H1 (actualBeta p q)-
      SeamSupport.lambda*VectorAngle.angle p q

theorem actual_area (p q : Point) :
    triangleArea (0,0) p q=length p*length q*Real.sin (VectorAngle.angle p q)/2 := by
  have h₀ : vsub p (0,0)=p := by ext <;> simp [vsub]
  have h₁ : vsub q (0,0)=q := by ext <;> simp [vsub]
  have hh := triangleArea_eq_of_gram (center:=(0,0)) (p:=p) (q:=q) (VectorAngle.angle_mem_Icc p q).1
    (VectorAngle.angle_mem_Icc p q).2
    (by simpa only [h₀,h₁] using VectorAngle.gram p q)
  simpa only [h₀,h₁] using hh

theorem actual_beta_symm (p q : Point) : actualBeta p q=actualBeta q p := by
  unfold actualBeta
  congr 2
  unfold length sqNorm vsub
  congr 1
  ring

/-- The physical edge is transported to the seam with the same two
original norms. This theorem discharges the entire continuous edge step. -/
theorem actual_lower (k : SeamSupport.Kind) {p q w : Point}
    (hp : sqNorm p≤1) (hq : sqNorm q≤1) (hw : sqNorm w=1)
    (hpw : sqDist w p≤U^2) (hqw : sqDist w q≤U^2)
    (hgap : minGap≤VectorAngle.angle p q) :
    SeamSupport.value k (parameter (length p)) (parameter (length q))≤actualValue k p q := by
  have hd := actual_domain hp hq hw hpw hqw hgap
  have hx := parameter_mem hd.left
  have hy := parameter_mem hd.right
  have horder := physical_angle_le hp hq hw hpw hqw
  have hseam := seam_domain hx hy (hgap.trans horder)
  rw [radius_parameter hd.left,radius_parameter hd.right] at hseam
  have hb : beta (length p) (length q) (VectorAngle.angle p q)=actualBeta p q := by
    unfold beta actualBeta
    rw [actual_chord]
  have hg : gamma (length p) (length q) (VectorAngle.angle p q)=actualGamma p q := actual_gamma hd
  have hgs : gamma (length q) (length p) (VectorAngle.angle p q)=actualGamma q p := by
    have hswap : Domain (length q) (length p) (VectorAngle.angle q p) := by
      simpa only [VectorAngle.angle_symm] using hd.swap
    have htmp := actual_gamma (p:=q) (q:=p) hswap
    rw [VectorAngle.angle_symm q p] at htmp
    exact htmp
  have hbs : beta (length q) (length p) (VectorAngle.angle p q)=actualBeta p q := by
    rw [beta,chord,chordSq_symm]
    exact hb
  cases k with
  | mlLeft =>
    have hh := ml_decreases hseam hgap horder
    have he := ml_seam hx hy (hgap.trans horder)
    rw [radius_parameter hd.left,radius_parameter hd.right] at he
    rw [he] at hh
    simpa only [SeamSupport.value,actualValue,SeamGapVariation.ml,hb,hg,actual_area] using hh
  | mlRight =>
    have hh := ml_decreases hseam.swap hgap horder
    have he := ml_seam hy hx (by simpa only [add_comm] using hgap.trans horder)
    rw [radius_parameter hd.left,radius_parameter hd.right] at he
    rw [add_comm (SeamSupport.angle (parameter (length q))) (SeamSupport.angle (parameter (length p)))] at he
    rw [he] at hh
    simpa only [SeamSupport.value,actualValue,SeamGapVariation.ml,hbs,hgs,actual_area,mul_comm (length q) (length p)] using hh
  | ll =>
    have hh := ll_decreases hseam hgap horder
    have he := ll_seam (parameter (length p)) (parameter (length q))
    rw [radius_parameter hd.left,radius_parameter hd.right] at he
    rw [he] at hh
    simpa only [SeamSupport.value,actualValue,SeamGapVariation.ll,actual_area] using hh
  | special =>
    have hh := special_decreases hseam hgap horder
    have he := special_seam hx hy
    rw [radius_parameter hd.left,radius_parameter hd.right] at he
    rw [he] at hh
    simpa only [SeamSupport.value,actualValue,SeamGapVariation.special,hb,actual_area] using hh

end
end DiskCovering.N23.SeamTransport
