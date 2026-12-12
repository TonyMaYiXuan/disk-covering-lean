module

public import DiskCovering.N14.Lower.Classification.CapacityScalar
public import DiskCovering.N14.Lower.Classification.Fan4Fixed
public import DiskCovering.Geometry.Basic.EndpointMidpoint

@[expose] public section

/-! The complete asymmetric Fan4 EndpointMidpoint.midpoint obstruction. All variable
parameters remain real and range over their full physical closed intervals.
The EndpointMidpoint.midpoint penalty is proved by squared inequalities, including zero
radical endpoints; neither derivatives nor an assumed symmetry are used. -/
namespace DiskCovering.N14.Lower.Classification.Fan4Scalar
open Geometry.Basic (length length_nonneg length_sq vsub)
open DiskCovering.N14.Lower.Classification.CapacityScalar Geometry.Basic.EndpointMidpoint DiskCovering.N14.Lower.Classification.Fan4Fixed
noncomputable section

def h0 : ℝ := 1-5*responsibilityCap
def p0 : ℝ := (1-8*responsibilityCap)/2
def s (a : ℝ) : ℝ := slack radiusMajorant a
def Q (h p : ℝ) : ℝ := Real.cos (Real.pi*p)*Real.sin (Real.pi*(h-p))-s p

private theorem square_le {x y : ℝ} (_hx : 0≤x) (hy : 0≤y)
    (h : x^2≤y^2) : x≤y := by
  by_contra hn
  have hxy : y<x := lt_of_not_ge hn
  have hm := mul_pos (sub_pos.mpr hxy) (show 0<x+y by linarith)
  nlinarith only [h,hm]

private theorem square_lt {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    (h : x^2<y^2) : x<y := by
  by_contra hn
  have hxy : y≤x := le_of_not_gt hn
  have hm := mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx hy)
  nlinarith only [h,hm]

theorem sin_pi_mono {x y : ℝ} (hx : 0≤x) (hxy : x≤y) (hy : y≤1/2) :
    Real.sin (Real.pi*x)≤Real.sin (Real.pi*y) := by
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · have := mul_nonneg Real.pi_pos.le hx
    linarith [Real.pi_pos]
  · have := mul_le_mul_of_nonneg_left hy Real.pi_pos.le
    nlinarith only [this]
  · exact mul_le_mul_of_nonneg_left hxy Real.pi_pos.le

theorem cos_pi_anti {x y : ℝ} (hx : 0≤x) (hxy : x≤y) (hy : y≤1) :
    Real.cos (Real.pi*y)≤Real.cos (Real.pi*x) := by
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · exact mul_nonneg Real.pi_pos.le hx
  · have := mul_le_mul_of_nonneg_left hy Real.pi_pos.le
    simpa using this
  · exact mul_le_mul_of_nonneg_left hxy Real.pi_pos.le

theorem s_nonneg (a : ℝ) : 0≤s a := Real.sqrt_nonneg _

theorem s_square {a : ℝ} (ha : Physical radiusMajorant a) :
    (s a)^2=radiusMajorant^2-Real.sin (Real.pi*a)^2 := by
  obtain ⟨_,_,hs0,hsU,_⟩ := physical_data radiusMajorant_pos
    (by linarith [radiusMajorant_lt_one_third]) ha
  exact Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hs0 hsU 2))

theorem s_le_radius {a : ℝ} (ha : Physical radiusMajorant a) :
    s a≤radiusMajorant := by
  apply square_le (s_nonneg a) radiusMajorant_pos.le
  nlinarith only [s_square ha,sq_nonneg (Real.sin (Real.pi*a))]

theorem physical_average {a b : ℝ} (ha : Physical radiusMajorant a)
    (hb : Physical radiusMajorant b) : Physical radiusMajorant ((a+b)/2) := by
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem s_antitone {a b : ℝ} (ha : Physical radiusMajorant a)
    (hb : Physical radiusMajorant b) (hab : a≤b) : s b≤s a := by
  have hba := physical_lt_cap hb
  have hcap := responsibilityCap_lt_one_ninth
  have hs := sin_pi_mono ha.1 hab (by linarith)
  have hs0 := (physical_data radiusMajorant_pos
    (by linarith [radiusMajorant_lt_one_third]) ha).2.2.1
  have hsq := pow_le_pow_left₀ hs0 hs 2
  apply square_le (s_nonneg b) (s_nonneg a)
  nlinarith only [s_square ha,s_square hb,hsq]

theorem square_sine_average (X T : ℝ) :
    Real.sin (X+T)^2+Real.sin (X-T)^2 =
      2*Real.sin X^2+2*(1-2*Real.sin X^2)*Real.sin T^2 := by
  rw [Real.sin_add,Real.sin_sub]
  linear_combination 2*Real.sin X^2*(Real.sin_sq_add_cos_sq T)+
    2*Real.sin T^2*(Real.sin_sq_add_cos_sq X)

/-- The stronger EndpointMidpoint.midpoint penalty is obtained without dividing by s(p).
Consequently the physical endpoint with s(p)=0 is included directly. -/
theorem slack_midpoint {a b : ℝ} (ha : Physical radiusMajorant a)
    (hb : Physical radiusMajorant b) :
    s a+s b≤2*s ((a+b)/2)-
      Real.sin (Real.pi*((a-b)/2))^2/radiusMajorant := by
  let p := (a+b)/2
  let d := (a-b)/2
  let y := Real.sin (Real.pi*p)^2
  let w := Real.sin (Real.pi*d)^2
  let c := 1-2*y
  have hU := radiusMajorant_pos
  have hUh := radiusMajorant_lt_one_third
  have hp : Physical radiusMajorant p := physical_average ha hb
  have hy0 : 0≤y := sq_nonneg _
  have hw0 : 0≤w := sq_nonneg _
  have hsp := s_square hp
  change (s p)^2=radiusMajorant^2-y at hsp
  have hyU : y≤radiusMajorant^2 := by nlinarith only [hsp,sq_nonneg (s p)]
  have hU2 : radiusMajorant^2<1/4 := by
    norm_num [radiusMajorant,radiusMajorantRat]
  have hc0 : 0<c := by dsimp [c]; linarith
  have hcoef : s p≤radiusMajorant*c := by
    apply square_le (s_nonneg p) (mul_nonneg hU.le hc0.le)
    have hpos : 0≤1-4*radiusMajorant^2+4*radiusMajorant^2*y := by
      have := mul_nonneg (sq_nonneg radiusMajorant) hy0
      nlinarith
    have hid : (radiusMajorant*c)^2-(s p)^2 =
        y*(1-4*radiusMajorant^2+4*radiusMajorant^2*y) := by
      rw [hsp]
      dsimp [c]
      ring
    nlinarith only [hid,mul_nonneg hy0 hpos]
  have htrig := square_sine_average (Real.pi*p) (Real.pi*d)
  have hpa : Real.pi*p+Real.pi*d=Real.pi*a := by dsimp [p,d]; ring
  have hpb : Real.pi*p-Real.pi*d=Real.pi*b := by dsimp [p,d]; ring
  rw [hpa,hpb] at htrig
  have havg : (s a)^2+(s b)^2=2*((s p)^2-c*w) := by
    rw [s_square ha,s_square hb,hsp]
    dsimp [c,y,w] at *
    nlinarith only [htrig]
  have hcw : c*w≤(s p)^2 := by
    nlinarith only [havg,sq_nonneg (s a),sq_nonneg (s b)]
  have hw : w≤radiusMajorant*s p := by
    have hmul := mul_le_mul_of_nonneg_right hcoef (s_nonneg p)
    apply (mul_le_mul_iff_right₀ hc0).mp
    nlinarith only [hcw,hmul]
  have hright : 0≤2*radiusMajorant*s p-w := by
    have := mul_nonneg hU.le (s_nonneg p)
    linarith
  have hsum0 : 0≤radiusMajorant*(s a+s b) :=
    mul_nonneg hU.le (add_nonneg (s_nonneg a) (s_nonneg b))
  have hsum2 : (s a+s b)^2≤4*((s p)^2-c*w) := by
    nlinarith only [havg,sq_nonneg (s a-s b)]
  have hsumU := mul_le_mul_of_nonneg_left hsum2 (sq_nonneg radiusMajorant)
  have hrest := mul_nonneg (mul_nonneg hU.le hw0)
    (show 0≤radiusMajorant*c-s p by linarith)
  have hscaled : radiusMajorant*(s a+s b)≤2*radiusMajorant*s p-w := by
    apply square_le hsum0 hright
    nlinarith only [hsumU,hrest,sq_nonneg w]
  apply (mul_le_mul_iff_left₀ hU).mp
  have he : (2*s p-w/radiusMajorant)*radiusMajorant =
      2*radiusMajorant*s p-w := by field_simp [hU.ne']
  rw [he]
  simpa only [mul_comm] using hscaled

theorem rectangle {h p : ℝ} (hh : h0≤h ∧ h≤47/100)
    (hp : p0≤p) (hphys : Physical radiusMajorant p) :
    0<p ∧ p<responsibilityCap ∧ 1/3<h-p ∧ h-p<1/2 := by
  have hc := physical_lt_cap hphys
  have hp0 : 0<p0 := by norm_num [p0,responsibilityCap,responsibilityCapRat]
  have hlo : 1/3<h0-responsibilityCap := by
    norm_num [h0,responsibilityCap,responsibilityCapRat]
  refine ⟨hp0.trans_le hp,hc,?_,?_⟩ <;> linarith [hh.1,hh.2,hphys.1]

theorem cosine_product_lower {h p : ℝ} (hh : h0≤h ∧ h≤47/100)
    (hp : p0≤p) (hphys : Physical radiusMajorant p) :
    3/2<2*Real.cos (Real.pi*p)*Real.sin (Real.pi*(h-p)) := by
  obtain ⟨hp0,hpA,hlo,hhi⟩ := rectangle hh hp hphys
  have hcA := cos_pi_anti hp0.le hpA.le
    (by norm_num [responsibilityCap,responsibilityCapRat])
  have hcs : (9/10 : ℝ)<Real.cos (Real.pi*p) := by
    have hc : (943366342759/10^12 : ℝ)≤Real.cos (Real.pi*responsibilityCap) := by
      convert! cos_cap_bounds.1 using 1;
        norm_num [responsibilityCap,responsibilityCapRat]
    linarith
  have hl := sin_pi_mono
    (show 0≤h0-responsibilityCap by norm_num [h0,responsibilityCap,responsibilityCapRat])
    (show h0-responsibilityCap≤h-p by linarith [hh.1]) hhi.le
  have hss : (7/8 : ℝ)<Real.sin (Real.pi*(h-p)) := by
    have hs := sin_low_bounds.1
    have he : h0-responsibilityCap=(4427/12500 : ℝ) := by
      norm_num [h0,responsibilityCap,responsibilityCapRat]
    rw [he] at hl
    linarith
  have hprod := mul_lt_mul hcs hss.le (by norm_num : (0:ℝ)<7/8)
    (by linarith : 0≤Real.cos (Real.pi*p))
  nlinarith only [hprod]

theorem z_bounds {h p : ℝ} (hh : h0≤h ∧ h≤47/100)
    (hp : p0≤p) (hphys : Physical radiusMajorant p) :
    0≤Real.sin (Real.pi*(h-p))^2-Real.sin (Real.pi*p)^2 ∧
      Real.sin (Real.pi*(h-p))^2-Real.sin (Real.pi*p)^2≤1 := by
  obtain ⟨hp0,hpA,hlo,hhi⟩ := rectangle hh hp hphys
  have hpdelta : p≤h-p := by linarith [responsibilityCap_lt_one_ninth]
  have hs := sin_pi_mono hp0.le hpdelta hhi.le
  have hsp0 := (physical_data radiusMajorant_pos
    (by linarith [radiusMajorant_lt_one_third]) hphys).2.2.1
  have hsq := pow_le_pow_left₀ hsp0 hs 2
  have hunit := Real.sin_sq_add_cos_sq (Real.pi*(h-p))
  constructor
  · exact sub_nonneg.mpr hsq
  · nlinarith only [hunit,sq_nonneg (Real.cos (Real.pi*(h-p))),
      sq_nonneg (Real.sin (Real.pi*p))]

/-- Loss from unequal endpoint arcs is bounded by the same sine square
which occurs in the stronger radical EndpointMidpoint.midpoint penalty. -/
theorem distance_penalty {h p d D : ℝ} (hh : h0≤h ∧ h≤47/100)
    (hp : p0≤p) (hphys : Physical radiusMajorant p) (hD : 0≤D)
    (hsq : D^2=4*Real.cos (Real.pi*p)^2*Real.sin (Real.pi*(h-p))^2-
      4*Real.sin (Real.pi*d)^2*
      (Real.sin (Real.pi*(h-p))^2-Real.sin (Real.pi*p)^2)) :
    2*Real.cos (Real.pi*p)*Real.sin (Real.pi*(h-p))-D≤
      (8/3)*Real.sin (Real.pi*d)^2 := by
  let D0 := 2*Real.cos (Real.pi*p)*Real.sin (Real.pi*(h-p))
  let w := Real.sin (Real.pi*d)^2
  let z := Real.sin (Real.pi*(h-p))^2-Real.sin (Real.pi*p)^2
  have hw : 0≤w := sq_nonneg _
  have hz := z_bounds hh hp hphys
  have hD0 : 3/2<D0 := cosine_product_lower hh hp hphys
  have hprod : (D0-D)*(D0+D)=4*w*z := by
    dsimp [D0,w,z]
    nlinarith only [hsq]
  by_cases hdiff : D0≤D
  · change D0-D≤(8/3)*w
    linarith
  · have hdiff0 : 0≤D0-D := by linarith
    have hl := mul_le_mul_of_nonneg_left
      (show 3/2≤D0+D by linarith) hdiff0
    have hu := mul_le_mul_of_nonneg_left hz.2 (show 0≤4*w by positivity)
    change D0-D≤(8/3)*w
    nlinarith only [hl,hu,hprod]

theorem sine_square_difference (x y : ℝ) :
    Real.sin y^2-Real.sin x^2=Real.sin (x+y)*Real.sin (y-x) := by
  rw [Real.sin_add,Real.sin_sub]
  linear_combination Real.sin x^2*(Real.sin_sq_add_cos_sq y)-
    Real.sin y^2*(Real.sin_sq_add_cos_sq x)

theorem product_difference (H x y : ℝ) :
    Real.cos y*Real.sin (H-y)-Real.cos x*Real.sin (H-x) =
      -Real.sin (y-x)*Real.cos (H-x-y) := by
  rw [Real.sin_sub,Real.sin_sub,Real.sin_sub,Real.cos_sub,Real.cos_sub,
    Real.sin_sub]
  linear_combination
    (Real.cos H*Real.sin y*Real.cos y-Real.sin H*Real.cos y^2)*
      (Real.sin_sq_add_cos_sq x)+
    (Real.sin H*Real.cos x^2-Real.cos H*Real.sin x*Real.cos x)*
      (Real.sin_sq_add_cos_sq y)

theorem Q_difference {h x y : ℝ} (hx : Physical radiusMajorant x)
    (hy : Physical radiusMajorant y) :
    (Q h y-Q h x)*(s x+s y)=
      Real.sin (Real.pi*(y-x))*(Real.sin (Real.pi*(x+y))-
        Real.cos (Real.pi*(h-x-y))*(s x+s y)) := by
  have hprod := product_difference (Real.pi*h) (Real.pi*x) (Real.pi*y)
  have hsine := sine_square_difference (Real.pi*x) (Real.pi*y)
  have hx2 := s_square hx
  have hy2 := s_square hy
  have hyx : Real.pi*y-Real.pi*x=Real.pi*(y-x) := by ring
  have hsum : Real.pi*x+Real.pi*y=Real.pi*(x+y) := by ring
  have hhx : Real.pi*h-Real.pi*x=Real.pi*(h-x) := by ring
  have hhy : Real.pi*h-Real.pi*y=Real.pi*(h-y) := by ring
  have hhxy : Real.pi*h-Real.pi*x-Real.pi*y=Real.pi*(h-x-y) := by ring
  rw [hyx,hsum] at hsine
  -- Normalize the full cosine phase before its proper subexpression.
  rw [hyx,hhxy,hhx,hhy] at hprod
  dsimp [Q]
  linear_combination (s x+s y)*hprod+hx2-hy2+hsine

theorem p0_slack_upper (hp0 : Physical radiusMajorant p0) :
    s p0≤(251407909126/10^12 : ℝ) := by
  have hs := sin_p0_bounds.1
  have hp : p0=(217/3125 : ℝ) := by
    norm_num [p0,responsibilityCap,responsibilityCapRat]
  rw [← hp] at hs
  have hs2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤216425982253/10^12) hs 2
  apply square_le (s_nonneg _) (by norm_num)
  have he := s_square hp0
  norm_num [radiusMajorant,radiusMajorantRat] at he
  nlinarith only [hs2,he]

theorem fixed_monotonicity (hp0 : Physical radiusMajorant p0) :
    (3/2)*s p0<Real.sin (Real.pi*(2*p0)) ∧
      Real.cos (Real.pi*(h0-2*responsibilityCap))<3/4 := by
  have hsu := p0_slack_upper hp0
  have hsin := sin_twice_p0_bounds.1
  have hcos := cos_phase_bounds.2
  have he1 : 2*p0=(434/3125 : ℝ) := by
    norm_num [p0,responsibilityCap,responsibilityCapRat]
  have he2 : h0-2*responsibilityCap=(6163/25000 : ℝ) := by
    norm_num [h0,responsibilityCap,responsibilityCapRat]
  rw [he1,he2]
  constructor <;> linarith

theorem Q_mono_h {h₁ h₂ p : ℝ} (hh₁ : h0≤h₁)
    (hh : h₁≤h₂) (hh₂ : h₂≤47/100) (hp : p0≤p)
    (hphys : Physical radiusMajorant p) : Q h₁ p≤Q h₂ p := by
  have hr := rectangle ⟨hh₁,hh.trans hh₂⟩ hp hphys
  have hs := sin_pi_mono (by linarith [hr.2.2.1])
    (show h₁-p≤h₂-p by linarith)
    (by linarith [hphys.1])
  have hc := (physical_data radiusMajorant_pos
    (by linarith [radiusMajorant_lt_one_third]) hphys).2.2.2.2
  have hm := mul_le_mul_of_nonneg_left hs hc.le
  dsimp [Q]
  linarith

theorem Q_mono_p {h x y : ℝ} (hh : h0≤h ∧ h≤47/100)
    (hx0 : p0≤x) (hxy : x≤y) (hy : Physical radiusMajorant y) :
    Q h x≤Q h y := by
  have hp00 : 0≤p0 := by norm_num [p0,responsibilityCap,responsibilityCapRat]
  have hx : Physical radiusMajorant x := ⟨hp00.trans hx0,hxy.trans hy.2⟩
  have hp0 : Physical radiusMajorant p0 := ⟨hp00,hx0.trans hx.2⟩
  by_cases he : x=y
  · rw [he]
  have hxy' : x<y := by
    rcases lt_or_eq_of_le hxy with hlt | heq
    · exact hlt
    · exact (he heq).elim
  have hxA := physical_lt_cap hx
  have hyA := physical_lt_cap hy
  have hsa := s_antitone hp0 hx hx0
  have hsb := s_antitone hp0 hy (hx0.trans hxy)
  have hsum0 : 0≤s x+s y := add_nonneg (s_nonneg _) (s_nonneg _)
  have hsum : s x+s y≤2*s p0 := by linarith
  have hfixed := fixed_monotonicity hp0
  have hsin := sin_pi_mono (by linarith : 0≤2*p0)
    (show 2*p0≤x+y by linarith)
    (by linarith [responsibilityCap_lt_one_ninth] : x+y≤1/2)
  have hcos := cos_pi_anti
    (by norm_num [h0,responsibilityCap,responsibilityCapRat] :
      0≤h0-2*responsibilityCap)
    (show h0-2*responsibilityCap≤h-x-y by linarith [hh.1])
    (by linarith [hh.2,hx.1,hy.1] : h-x-y≤1)
  have hc34 : Real.cos (Real.pi*(h-x-y))<3/4 := hcos.trans_lt hfixed.2
  have hm := mul_le_mul_of_nonneg_right hc34.le hsum0
  have hbracket : 0<Real.sin (Real.pi*(x+y))-
      Real.cos (Real.pi*(h-x-y))*(s x+s y) := by
    nlinarith only [hfixed.1,hsin,hm,hsum]
  have hsinpos : 0<Real.sin (Real.pi*(y-x)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos Real.pi_pos (sub_pos.mpr hxy')
    · have hh : y-x<1 := by linarith [hx.1,responsibilityCap_lt_one_ninth]
      have ht := mul_lt_mul_of_pos_left hh Real.pi_pos
      simpa using ht
  have hprod := mul_pos hsinpos hbracket
  rw [← Q_difference hx hy] at hprod
  by_contra hn
  have hneg : Q h y-Q h x<0 := by linarith
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg hneg.le hsum0
  linarith

theorem base_gap (hp0 : Physical radiusMajorant p0) :
    2*radiusMajorant+3/500<Q h0 p0 := by
  have hc := cos_p0_bounds.1
  have hs : (943366342759/10^12 : ℝ)≤Real.cos (Real.pi*responsibilityCap) := by
    convert! cos_cap_bounds.1 using 1;
      norm_num [responsibilityCap,responsibilityCapRat]
  have hp : p0=(217/3125 : ℝ) := by
    norm_num [p0,responsibilityCap,responsibilityCapRat]
  have hd : h0-p0=1/2-responsibilityCap := by dsimp [h0,p0]; ring
  have harg : Real.pi*(1/2-responsibilityCap)=Real.pi/2-Real.pi*responsibilityCap := by ring
  rw [← hp] at hc
  have hmul := mul_le_mul hc hs (by norm_num : (0:ℝ)≤943366342759/10^12)
    (by linarith : 0≤Real.cos (Real.pi*p0))
  have hsu := p0_slack_upper hp0
  dsimp [Q]
  rw [hd,harg,Real.sin_pi_div_two_sub]
  norm_num [radiusMajorant,radiusMajorantRat] at *
  nlinarith only [hmul,hsu]

theorem Q_gap {h p : ℝ} (hh : h0≤h ∧ h≤47/100)
    (hp : p0≤p) (hphys : Physical radiusMajorant p) :
    2*radiusMajorant+3/500<Q h p := by
  have hp0 : Physical radiusMajorant p0 :=
    ⟨by norm_num [p0,responsibilityCap,responsibilityCapRat],hp.trans hphys.2⟩
  have h0up : h0≤47/100 := by norm_num [h0,responsibilityCap,responsibilityCapRat]
  have h1 := Q_mono_p ⟨le_rfl,h0up⟩ (le_rfl : p0≤p0) hp hphys
  have h2 := Q_mono_h (le_rfl : h0≤h0) hh.1 hh.2 hp hphys
  exact (base_gap hp0).trans_le (h1.trans h2)

/-- Scalar consumer of the actual four-endpoint distance identity. No
equality of a and b is assumed, including at either zero-slack endpoint. -/
theorem impossible {a b h D : ℝ}
    (ha : Physical radiusMajorant a) (hb : Physical radiusMajorant b)
    (hh : h0≤h ∧ h≤47/100) (hp : p0≤(a+b)/2) (hD : 0≤D)
    (hsq : D^2=4*Real.cos (Real.pi*((a+b)/2))^2*
      Real.sin (Real.pi*(h-(a+b)/2))^2-
      4*Real.sin (Real.pi*((a-b)/2))^2*
        (Real.sin (Real.pi*(h-(a+b)/2))^2-Real.sin (Real.pi*((a+b)/2))^2))
    (hlens : D≤4*radiusMajorant+s a+s b) : False := by
  have hpPhys := physical_average ha hb
  have hs := slack_midpoint ha hb
  have hd := distance_penalty hh hp hpPhys hD hsq
  have hq := Q_gap hh hp hpPhys
  have hw : 0≤Real.sin (Real.pi*((a-b)/2))^2 := sq_nonneg _
  have hcoef : (8/3 : ℝ)≤1/radiusMajorant := by
    norm_num [radiusMajorant,radiusMajorantRat]
  have hm := mul_le_mul_of_nonneg_right hcoef hw
  dsimp [Q] at hq
  have hquot : Real.sin (Real.pi*((a-b)/2))^2/radiusMajorant =
      (1/radiusMajorant)*Real.sin (Real.pi*((a-b)/2))^2 := by ring
  rw [hquot] at hs
  nlinarith only [hs,hd,hq,hlens,hm]

theorem midpoint_lens_impossible (θ a b h : ℝ)
    (ha : Physical radiusMajorant a) (hb : Physical radiusMajorant b)
    (hh : h0≤h ∧ h≤47/100) (hp : p0≤(a+b)/2)
    (hlens : length (vsub (Geometry.Basic.EndpointMidpoint.midpoint θ (θ+a)) (Geometry.Basic.EndpointMidpoint.midpoint (θ+h-b) (θ+h)))≤
      4*radiusMajorant+slack radiusMajorant a+slack radiusMajorant b) : False := by
  apply impossible ha hb hh hp (length_nonneg
    (vsub (Geometry.Basic.EndpointMidpoint.midpoint θ (θ+a)) (Geometry.Basic.EndpointMidpoint.midpoint (θ+h-b) (θ+h))))
  · rw [length_sq]
    exact midpoint_distance_sq θ a b h
  · exact hlens

end
end DiskCovering.N14.Lower.Classification.Fan4Scalar
