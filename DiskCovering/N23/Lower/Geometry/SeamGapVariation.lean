module

public import DiskCovering.N23.Lower.Geometry.SeamGeometry
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! Fixed-radius variation of a genuine polar gap. All derivatives below
are derivatives of the displayed elementary functions. The domain consists
only of physical norm, gap and common-lens inequalities. -/
namespace DiskCovering.N23.Lower.Geometry.SeamGapVariation
open Root (U U_lt_half U_pos upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_sq sqDist_eq sqNorm)

open Set DiskCovering.N23.Lower.Geometry.SeamGeometry DiskCovering.N23.Lower.Geometry.B13FanPrice
noncomputable section

def chordSq (d e t : ℝ) : ℝ := d^2+e^2-2*d*e*Real.cos t
def chord (d e t : ℝ) : ℝ := Real.sqrt (chordSq d e t)
def beta (d e t : ℝ) : ℝ := Real.arcsin (chord d e t/(2*U))
def betaFirst (d e t : ℝ) : ℝ :=
  d*e*Real.sin t/(2*U*chord d e t*Real.cos (beta d e t))
def gamma (d e t : ℝ) : ℝ :=
  Real.pi/2-Real.arctan ((d-e*Real.cos t)/(e*Real.sin t))
def gammaFirst (d e t : ℝ) : ℝ := (d*e*Real.cos t-e^2)/chordSq d e t

structure Domain (d e t : ℝ) : Prop where
  left : d∈Icc (1-U) 1
  right : e∈Icc (1-U) 1
  gap_lo : minGap≤t
  gap_hi : t<Real.pi/2
  lens : chordSq d e t≤4*U^2-U^4

theorem chordSq_symm (d e t : ℝ) : chordSq d e t=chordSq e d t := by
  unfold chordSq
  ring

theorem Domain.swap {d e t : ℝ} (h : Domain d e t) : Domain e d t :=
  ⟨h.right,h.left,h.gap_lo,h.gap_hi,by simpa only [chordSq_symm] using h.lens⟩

theorem Domain.left_pos {d e t : ℝ} (h : Domain d e t) : 0<d := by
  linarith [h.left.1,U_lt_half]

theorem Domain.right_pos {d e t : ℝ} (h : Domain d e t) : 0<e := by
  linarith [h.right.1,U_lt_half]

theorem Domain.gap_pos {d e t : ℝ} (h : Domain d e t) : 0<t := minGap_pos.trans_le h.gap_lo

theorem Domain.sin_pos {d e t : ℝ} (h : Domain d e t) : 0<Real.sin t :=
  Real.sin_pos_of_pos_of_lt_pi h.gap_pos (by linarith [h.gap_hi,Real.pi_pos])

theorem chordSq_identity (d e t : ℝ) :
    chordSq d e t=(d-e*Real.cos t)^2+(e*Real.sin t)^2 := by
  have hs := congrArg (fun z : ℝ=>e^2*z) (Real.sin_sq_add_cos_sq t)
  unfold chordSq
  nlinarith

theorem Domain.chordSq_pos {d e t : ℝ} (h : Domain d e t) : 0<chordSq d e t := by
  rw [chordSq_identity]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos h.right_pos h.sin_pos))

theorem Domain.chord_pos {d e t : ℝ} (h : Domain d e t) : 0<chord d e t :=
  Real.sqrt_pos.mpr h.chordSq_pos

theorem Domain.chord_sq {d e t : ℝ} (h : Domain d e t) : (chord d e t)^2=chordSq d e t :=
  Real.sq_sqrt h.chordSq_pos.le

theorem Domain.argument {d e t : ℝ} (h : Domain d e t) :
    0<chord d e t/(2*U) ∧ chord d e t/(2*U)<1 := by
  have hu4 : 0<U^4 := pow_pos U_pos 4
  have hlt : chord d e t<2*U := by nlinarith [h.lens,h.chord_sq,h.chord_pos,U_pos]
  exact ⟨div_pos h.chord_pos (mul_pos (by norm_num) U_pos),
    (div_lt_one (mul_pos (by norm_num) U_pos)).mpr hlt⟩

theorem Domain.beta_mem {d e t : ℝ} (h : Domain d e t) : beta d e t∈Icc (0 : ℝ) (Real.pi/2) :=
  ⟨Real.arcsin_nonneg.mpr h.argument.1.le,Real.arcsin_le_pi_div_two _⟩

theorem Domain.sin_beta {d e t : ℝ} (h : Domain d e t) :
    Real.sin (beta d e t)=chord d e t/(2*U) :=
  Real.sin_arcsin (by linarith [h.argument.1]) h.argument.2.le

theorem Domain.cos_beta_lower {d e t : ℝ} (h : Domain d e t) : U/2≤Real.cos (beta d e t) := by
  have hc0 := Real.cos_nonneg_of_mem_Icc
    (show beta d e t∈Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [h.beta_mem.1,Real.pi_pos],h.beta_mem.2⟩)
  have hs := congrArg (fun z : ℝ=>4*U^2*z) (Real.sin_sq_add_cos_sq (beta d e t))
  rw [h.sin_beta] at hs
  have hs' : 4*U^2*(Real.cos (beta d e t))^2=4*U^2-(chord d e t)^2 := by
    field_simp [U_pos.ne'] at hs
    nlinarith
  have hU2 : 0<U^2 := sq_pos_of_pos U_pos
  have hc2 : U^2/4≤(Real.cos (beta d e t))^2 := by
    apply (mul_le_mul_iff_of_pos_left (show 0<4*U^2 by nlinarith [U_pos])).mp
    nlinarith [h.lens,h.chord_sq]
  nlinarith [U_pos]

theorem Domain.segment {d e a b x : ℝ} (h : Domain d e b)
    (ha : minGap≤a) (_hab : a≤b) (hx : x∈Icc a b) : Domain d e x := by
  refine ⟨h.left,h.right,ha.trans hx.1,hx.2.trans_lt h.gap_hi,?_⟩
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (minGap_pos.le.trans (ha.trans hx.1)) (by linarith [h.gap_hi,Real.pi_pos]) hx.2
  have hm := mul_le_mul_of_nonneg_left hcos
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h.left_pos.le) h.right_pos.le)
  have hblens : d^2+e^2-2*d*e*Real.cos b ≤ 4*U^2-U^4 := h.lens
  unfold chordSq at *
  linarith

theorem hasDerivAt_chordSq (d e t : ℝ) :
    HasDerivAt (chordSq d e) (2*d*e*Real.sin t) t := by
  have hh : HasDerivAt (fun x : ℝ => d^2+e^2-2*d*e*Real.cos x) (2*d*e*Real.sin t) t :=
    (((Real.hasDerivAt_cos t).const_mul (2*d*e)).const_sub (d^2+e^2)).congr_deriv (by ring)
  exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

theorem hasDerivAt_chord {d e t : ℝ} (h : Domain d e t) :
    HasDerivAt (chord d e) (d*e*Real.sin t/chord d e t) t := by
  convert (hasDerivAt_chordSq d e t).sqrt h.chordSq_pos.ne' using 1 <;> try rfl
  unfold chord
  ring

theorem hasDerivAt_beta {d e t : ℝ} (h : Domain d e t) :
    HasDerivAt (beta d e) (betaFirst d e t) t := by
  have harg := h.argument
  have ha := Real.hasDerivAt_arcsin (show chord d e t/(2*U)≠-1 by linarith)
    (ne_of_lt harg.2)
  have hc := ha.comp t ((hasDerivAt_chord h).div_const (2*U))
  convert hc using 1 <;> try rfl
  unfold betaFirst beta
  rw [Real.cos_arcsin]
  ring

theorem hasDerivAt_gamma {d e t : ℝ} (h : Domain d e t) :
    HasDerivAt (gamma d e) (gammaFirst d e t) t := by
  have hf : HasDerivAt (fun x : ℝ => d-e*Real.cos x) (e*Real.sin t) t :=
    (((Real.hasDerivAt_cos t).const_mul e).const_sub d).congr_deriv (by ring)
  have hg := (Real.hasDerivAt_sin t).const_mul e
  have hh := Energy.SupportCapacity.arctan_quotient_deriv hf hg (mul_pos h.right_pos h.sin_pos).ne'
  have hden : (e*Real.sin t)^2+(d-e*Real.cos t)^2=chordSq d e t := by
    rw [chordSq_identity]
    ring
  rw [hden] at hh
  convert (hasDerivAt_const t (Real.pi/2)).sub hh using 1 <;> try rfl
  unfold gammaFirst
  have hs := congrArg (fun z : ℝ=>e^2*z) (Real.sin_sq_add_cos_sq t)
  field_simp [h.chordSq_pos.ne']
  nlinarith

theorem betaFirst_nonneg {d e t : ℝ} (h : Domain d e t) : 0≤betaFirst d e t := by
  unfold betaFirst
  have hc : 0<Real.cos (beta d e t) := (div_pos U_pos (by norm_num)).trans_le h.cos_beta_lower
  exact div_nonneg
    (mul_nonneg (mul_nonneg h.left_pos.le h.right_pos.le) h.sin_pos.le)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) U_pos.le) h.chord_pos.le) hc.le)

theorem betaFirst_upper {d e t : ℝ} (h : Domain d e t) : U^2*betaFirst d e t≤1 := by
  have hchord : e*Real.sin t≤chord d e t := by
    have hid := chordSq_identity d e t
    nlinarith [h.chord_sq,sq_nonneg (d-e*Real.cos t),h.chord_pos,h.right_pos,h.sin_pos]
  have hnum : d*e*Real.sin t≤chord d e t := by
    have hh := mul_le_mul_of_nonneg_right h.left.2 (mul_nonneg h.right_pos.le h.sin_pos.le)
    nlinarith
  have hcos : 0<Real.cos (beta d e t) := (div_pos U_pos (by norm_num)).trans_le h.cos_beta_lower
  have hden : 0<2*U*chord d e t*Real.cos (beta d e t) :=
    mul_pos (mul_pos (mul_pos (by norm_num) U_pos) h.chord_pos) hcos
  have hdenlower := mul_le_mul_of_nonneg_left h.cos_beta_lower
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) U_pos.le) h.chord_pos.le)
  have hpay := mul_le_mul_of_nonneg_left hnum (sq_nonneg U)
  unfold betaFirst
  rw [← mul_div_assoc (U^2)]
  apply (div_le_one hden).mpr
  nlinarith

theorem gammaFirst_upper {d e t : ℝ} (h : Domain d e t) :
    gammaFirst d e t≤(1/sinGapLower-1)/2 := by
  have hsin := Real.sin_sq_add_cos_sq t
  have hsq := sq_nonneg (d*Real.cos t-e*(1+Real.sin t))
  have hid : (1+Real.sin t)*
      ((1-Real.sin t)*chordSq d e t-2*Real.sin t*(d*e*Real.cos t-e^2))=
      (d*Real.cos t-e*(1+Real.sin t))^2 := by
    unfold chordSq
    have hh := congrArg (fun z : ℝ=>d^2*z) hsin
    nlinarith
  have hfirst : gammaFirst d e t≤(1/Real.sin t-1)/2 := by
    have hnonneg : 0≤(1-Real.sin t)*chordSq d e t-
        2*Real.sin t*(d*e*Real.cos t-e^2) := by
      by_contra hh
      have hp := mul_neg_of_pos_of_neg (show 0<1+Real.sin t by linarith [h.sin_pos]) (lt_of_not_ge hh)
      nlinarith
    unfold gammaFirst
    apply (div_le_iff₀ h.chordSq_pos).mpr
    have hclear : (d*e*Real.cos t-e^2)*Real.sin t≤
        ((1/Real.sin t-1)/2*chordSq d e t)*Real.sin t := by
      have hr : ((1/Real.sin t-1)/2*chordSq d e t)*Real.sin t =
          (1-Real.sin t)*chordSq d e t/2 := by
        field_simp [h.sin_pos.ne']
      rw [hr]
      linarith [show 2*((d*e*Real.cos t-e^2)*Real.sin t) =
        2*Real.sin t*(d*e*Real.cos t-e^2) by ring]
    exact (mul_le_mul_iff_of_pos_right h.sin_pos).mp hclear
  have hsinlower := gap_sin_lower h.gap_lo h.gap_hi.le
  have hinv : 1/Real.sin t≤1/sinGapLower :=
    one_div_le_one_div_of_le sinGapLower_pos hsinlower
  linarith

def ml (d e t : ℝ) : ℝ :=
  d*e*Real.sin t/2+p*U^2*beta d e t+q*U^2*gamma d e t-DiskCovering.N23.Lower.Geometry.SeamSupport.lambda*t
def ll (d e t : ℝ) : ℝ := d*e*Real.sin t/2-DiskCovering.N23.Lower.Geometry.SeamSupport.lambda*t
def special (d e t : ℝ) : ℝ :=
  d*e*Real.sin t/2-U^2*DiskCovering.N23.Lower.Geometry.SeamSupport.H1 (beta d e t)-DiskCovering.N23.Lower.Geometry.SeamSupport.lambda*t

theorem ml_price_margin :
    1/2+p+q*U^2/2*(1/sinGapLower-1)<DiskCovering.N23.Lower.Geometry.SeamSupport.lambda := by
  norm_num [p,q,U,upperRadiusQ,sinGapLower,DiskCovering.N23.Lower.Geometry.SeamSupport.lambda]

theorem area_first_upper {d e t : ℝ} (h : Domain d e t) : d*e*Real.cos t/2≤1/2 := by
  have hprod : d*e≤1 := by nlinarith [h.left.2,h.right.2,h.left_pos,h.right_pos]
  have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one t) (mul_nonneg h.left_pos.le h.right_pos.le)
  nlinarith

theorem hasDerivAt_ml {d e t : ℝ} (h : Domain d e t) :
    HasDerivAt (ml d e)
      (d*e*Real.cos t/2+p*U^2*betaFirst d e t+q*U^2*gammaFirst d e t-DiskCovering.N23.Lower.Geometry.SeamSupport.lambda) t := by
  have harea := ((Real.hasDerivAt_sin t).const_mul (d*e)).div_const 2
  have hb := (hasDerivAt_beta h).const_mul (p*U^2)
  have hg := (hasDerivAt_gamma h).const_mul (q*U^2)
  have hsum := ((harea.add hb).add hg).sub ((hasDerivAt_id t).const_mul DiskCovering.N23.Lower.Geometry.SeamSupport.lambda)
  refine (hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by
      unfold ml; simp only [Pi.sub_apply, Pi.add_apply, id_eq])).congr_deriv ?_
  ring

theorem ml_first_neg {d e t : ℝ} (h : Domain d e t) :
    d*e*Real.cos t/2+p*U^2*betaFirst d e t+q*U^2*gammaFirst d e t-DiskCovering.N23.Lower.Geometry.SeamSupport.lambda<0 := by
  have hp : 0≤p := by norm_num [p]
  have hq : 0≤q*U^2 := by norm_num [q,U,upperRadiusQ]
  have hb := mul_le_mul_of_nonneg_left (betaFirst_upper h) hp
  have hg := mul_le_mul_of_nonneg_left (gammaFirst_upper h) hq
  nlinarith [area_first_upper h,ml_price_margin]

theorem hasDerivAt_ll (d e t : ℝ) :
    HasDerivAt (ll d e) (d*e*Real.cos t/2-DiskCovering.N23.Lower.Geometry.SeamSupport.lambda) t := by
  have hh := (((Real.hasDerivAt_sin t).const_mul (d*e)).div_const 2).sub
    ((hasDerivAt_id t).const_mul DiskCovering.N23.Lower.Geometry.SeamSupport.lambda)
  refine (hh.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by
      unfold ll; simp only [Pi.sub_apply, id_eq])).congr_deriv ?_
  ring

theorem hasDerivAt_H1 (x : ℝ) :
    HasDerivAt DiskCovering.N23.Lower.Geometry.SeamSupport.H1 (DiskCovering.N23.Lower.Geometry.SeamSupport.H1First x) x := by
  have hh := ((Real.hasDerivAt_sin x).add
    ((((hasDerivAt_id x).const_mul 2).sin).div_const 2)).add ((hasDerivAt_id x).div_const 2)
  refine (hh.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by
      unfold DiskCovering.N23.Lower.Geometry.SeamSupport.H1
      rw [DiskCovering.N23.Lower.Geometry.StarPrice.F_sine]
      simp only [Pi.add_apply, id_eq])).congr_deriv ?_
  unfold DiskCovering.N23.Lower.Geometry.SeamSupport.H1First
  simp only [id_eq]
  ring

theorem H1First_lower {x : ℝ} (hx : x∈Icc (0 : ℝ) (Real.pi/2)) :
    -(1/2 : ℝ)≤DiskCovering.N23.Lower.Geometry.SeamSupport.H1First x := by
  have hc := Real.cos_nonneg_of_mem_Icc
    (show x∈Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩)
  unfold DiskCovering.N23.Lower.Geometry.SeamSupport.H1First
  linarith [Real.neg_one_le_cos (2*x)]

theorem hasDerivAt_special {d e t : ℝ} (h : Domain d e t) :
    HasDerivAt (special d e)
      (d*e*Real.cos t/2-U^2*DiskCovering.N23.Lower.Geometry.SeamSupport.H1First (beta d e t)*betaFirst d e t-DiskCovering.N23.Lower.Geometry.SeamSupport.lambda) t := by
  have hh := ((Real.hasDerivAt_sin t).const_mul (d*e)).div_const 2
  have hb := ((hasDerivAt_H1 (beta d e t)).comp t (hasDerivAt_beta h)).const_mul (U^2)
  have hsub := (hh.sub hb).sub ((hasDerivAt_id t).const_mul DiskCovering.N23.Lower.Geometry.SeamSupport.lambda)
  refine (hsub.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by
      unfold special Function.comp; simp only [Pi.sub_apply, id_eq])).congr_deriv ?_
  ring

theorem special_first_neg {d e t : ℝ} (h : Domain d e t) :
    d*e*Real.cos t/2-U^2*DiskCovering.N23.Lower.Geometry.SeamSupport.H1First (beta d e t)*betaFirst d e t-DiskCovering.N23.Lower.Geometry.SeamSupport.lambda<0 := by
  have hh := mul_le_mul_of_nonneg_right (H1First_lower h.beta_mem)
    (mul_nonneg (sq_nonneg U) (betaFirst_nonneg h))
  have hb := betaFirst_upper h
  have ha := area_first_upper h
  have hl : (1 : ℝ)<DiskCovering.N23.Lower.Geometry.SeamSupport.lambda := by norm_num [DiskCovering.N23.Lower.Geometry.SeamSupport.lambda]
  nlinarith

theorem ml_decreases {d e a b : ℝ} (hb : Domain d e b) (ha : minGap≤a) (hab : a≤b) :
    ml d e b≤ml d e a := by
  have hd (x : ℝ) (hx : x∈Icc a b) := hasDerivAt_ml (hb.segment ha hab hx)
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun x hx=>(hd x hx).continuousAt.continuousWithinAt)
    (by
      intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      exact ml_first_neg (hb.segment ha hab (interior_subset hx)))
  exact hanti.antitoneOn ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

theorem ll_decreases {d e a b : ℝ} (hb : Domain d e b) (ha : minGap≤a) (hab : a≤b) :
    ll d e b≤ll d e a := by
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun x _=>(hasDerivAt_ll d e x).continuousAt.continuousWithinAt)
    (by
      intro x hx
      rw [(hasDerivAt_ll d e x).deriv]
      have hh := area_first_upper (hb.segment ha hab (interior_subset hx))
      norm_num [DiskCovering.N23.Lower.Geometry.SeamSupport.lambda]
      linarith)
  exact hanti.antitoneOn ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

theorem special_decreases {d e a b : ℝ} (hb : Domain d e b) (ha : minGap≤a) (hab : a≤b) :
    special d e b≤special d e a := by
  have hd (x : ℝ) (hx : x∈Icc a b) := hasDerivAt_special (hb.segment ha hab hx)
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun x hx=>(hd x hx).continuousAt.continuousWithinAt)
    (by
      intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      exact special_first_neg (hb.segment ha hab (interior_subset hx)))
  exact hanti.antitoneOn ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

theorem actual_chordSq (p q : Point) :
    chordSq (length p) (length q) (DiskCovering.Geometry.Basic.VectorAngle.angle p q)=sqDist p q := by
  rw [sqDist_eq,←length_sq p,←length_sq q,DiskCovering.Geometry.Basic.VectorAngle.gram p q]
  unfold chordSq
  ring

/-- The domain for an actual pair is proved from their common boundary
switch. Only the lower gap inherited from the thirteen-owner winding is
an input. -/
theorem actual_domain {p q w : Point}
    (hp : sqNorm p≤1) (hq : sqNorm q≤1) (hw : sqNorm w=1)
    (hpw : sqDist w p≤U^2) (hqw : sqDist w q≤U^2)
    (hgap : minGap≤DiskCovering.Geometry.Basic.VectorAngle.angle p q) :
    Domain (length p) (length q) (DiskCovering.Geometry.Basic.VectorAngle.angle p q) := by
  have hpd := radial_mem_of_unit_witness hp hw hpw
  have hqd := radial_mem_of_unit_witness hq hw hqw
  have hbound := physical_angle_le hp hq hw hpw hqw
  have hhalf : DiskCovering.Geometry.Basic.VectorAngle.angle p q<Real.pi/2 := by
    linarith [phase_lt_quarter (parameter (length p)),phase_lt_quarter (parameter (length q))]
  refine ⟨hpd,hqd,hgap,hhalf,?_⟩
  rw [actual_chordSq]
  exact lens_pair hp hq hw (by unfold sqDist at hpw ⊢; linarith)
    (by unfold sqDist at hqw ⊢; linarith)

end
end DiskCovering.N23.Lower.Geometry.SeamGapVariation
