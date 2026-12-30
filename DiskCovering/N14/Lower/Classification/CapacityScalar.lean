module

public import DiskCovering.N14.Lower.Classification.CapacityPolynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
meta import DiskCovering.N14.Lower.Classification.CapacityPolynomial

@[expose] public section
/-! Continuous capacity bounds on the complete physical closed interval.

The only finite data are the original 30 Bernstein coefficients and five
fixed rational Taylor enclosures.  Variable angles are never sampled.  In
particular the endpoint sin(πa)=U, where the square root vanishes, is
included throughout.  The actual geometric consumers use these physical
ratios directly, so no replacement of a witness or owner is implicit. -/
namespace DiskCovering.N14.Lower.Classification.CapacityScalar
open DiskCovering.N14.Lower.Classification.CapacityPolynomial
noncomputable section

def Physical (U a : ℝ) : Prop := 0 ≤ a ∧ a ≤ Real.arcsin U / Real.pi
def t (U a : ℝ) : ℝ :=
  Real.cos (Real.pi*a)-Real.sqrt (U^2-Real.sin (Real.pi*a)^2)
def F (U a : ℝ) : ℝ := Real.arcsin (U/(t U a-U))/Real.pi
def G (U a : ℝ) : ℝ := Real.arcsin (2*U/t U a)/Real.pi

private theorem square_le {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a^2 ≤ b^2) : a ≤ b := by
  by_contra h
  have hab : b < a := lt_of_not_ge h
  have hp := mul_pos (sub_pos.mpr hab) (show 0 < a+b by linarith)
  nlinarith only [hs,hp]

private theorem square_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a^2 < b^2) : a < b := by
  by_contra h
  have hab : b ≤ a := le_of_not_gt h
  have hp := mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha hb)
  nlinarith only [hs,hp]

/-- The radial root bound is algebraic and remains valid at zero slack. -/
theorem root_bounds {r s c : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hs : 0 ≤ s ∧ s ≤ r) (hc : 0 ≤ c) (hunit : c^2+s^2=1) :
    1-r ≤ c-Real.sqrt (r^2-s^2) ∧
      (c-Real.sqrt (r^2-s^2))^2 ≤ 1-r^2 := by
  let b := Real.sqrt (r^2-s^2)
  have hs2 : s^2 ≤ r^2 := pow_le_pow_left₀ hs.1 hs.2 2
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b^2 = r^2-s^2 := Real.sq_sqrt (sub_nonneg.mpr hs2)
  have hbr : b ≤ r := square_le hb0 hr0.le (by nlinarith [sq_nonneg s])
  have hp := mul_nonneg (show 0 ≤ 1-r by linarith) (sub_nonneg.mpr hbr)
  have hlo : 1-r+b ≤ c := square_le (by linarith) hc (by nlinarith)
  have hcb : 0 ≤ c-b := by linarith
  have hprod := mul_nonneg hb0 hcb
  constructor <;> dsimp [b] at * <;> nlinarith

theorem physical_data {U a : ℝ} (hU0 : 0 < U) (hU1 : U < 1)
    (ha : Physical U a) :
    0 ≤ Real.pi*a ∧ Real.pi*a < Real.pi/2 ∧
    0 ≤ Real.sin (Real.pi*a) ∧ Real.sin (Real.pi*a) ≤ U ∧
    0 < Real.cos (Real.pi*a) := by
  have hx0 : 0 ≤ Real.pi*a := mul_nonneg Real.pi_pos.le ha.1
  have hx : Real.pi*a ≤ Real.arcsin U := by
    have h := (le_div_iff₀ Real.pi_pos).mp ha.2
    nlinarith only [h]
  have harc : Real.arcsin U < Real.pi/2 := Real.arcsin_lt_pi_div_two.mpr hU1
  have hs0 : 0 ≤ Real.sin (Real.pi*a) := by
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2) ≤ (0 : ℝ) by linarith [Real.pi_pos])
      (hx.trans harc.le) hx0
    simpa only [Real.sin_zero] using h
  have hsU : Real.sin (Real.pi*a) ≤ U := by
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2) ≤ Real.pi*a by linarith [Real.pi_pos])
      harc.le hx
    rw [Real.sin_arcsin (by linarith) hU1.le] at h
    exact h
  exact ⟨hx0,hx.trans_lt harc,hs0,hsU,
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hx.trans_lt harc⟩⟩

theorem t_bounds {U a : ℝ} (hU0 : 0 < U) (hU1 : U < 1)
    (ha : Physical U a) : 1-U ≤ t U a ∧ (t U a)^2 ≤ 1-U^2 := by
  obtain ⟨hx0,hx1,hs0,hs1,hc⟩ := physical_data hU0 hU1 ha
  apply root_bounds hU0 hU1 ⟨hs0,hs1⟩ hc.le
  nlinarith only [Real.sin_sq_add_cos_sq (Real.pi*a)]

theorem t_gt_two {U a : ℝ} (hU0 : 0 < U) (hU : U < 1/3)
    (ha : Physical U a) : 2*U < t U a := by
  have h := (t_bounds hU0 (by linarith) ha).1
  linarith

/-- Monotonicity of the lower radial root by its positive conjugate.
This proof never divides by either square root. -/
theorem t_mono {U a b : ℝ} (hU0 : 0 < U) (hU1 : U < 1)
    (ha : Physical U a) (hb : Physical U b) (hab : a ≤ b) : t U a ≤ t U b := by
  obtain ⟨hxa0,hxa1,hsa0,hsa1,hca⟩ := physical_data hU0 hU1 ha
  obtain ⟨hxb0,hxb1,hsb0,hsb1,hcb⟩ := physical_data hU0 hU1 hb
  have hxab := mul_le_mul_of_nonneg_left hab Real.pi_pos.le
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ Real.pi*a by linarith [Real.pi_pos]) hxb1.le hxab
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hxa0
    (show Real.pi*b ≤ Real.pi by linarith [Real.pi_pos]) hxab
  have hs2 := pow_le_pow_left₀ hsa0 hs 2
  have hr := Real.sqrt_le_sqrt (show U^2-Real.sin (Real.pi*b)^2 ≤
      U^2-Real.sin (Real.pi*a)^2 by linarith only [hs2])
  have hden : Real.cos (Real.pi*b)+Real.sqrt (U^2-Real.sin (Real.pi*b)^2) ≤
      Real.cos (Real.pi*a)+Real.sqrt (U^2-Real.sin (Real.pi*a)^2) := add_le_add hc hr
  have hconj (z : ℝ) (hz : Physical U z) :
      t U z*(Real.cos (Real.pi*z)+Real.sqrt (U^2-Real.sin (Real.pi*z)^2))=1-U^2 := by
    obtain ⟨_,_,hs0,hs1,_⟩ := physical_data hU0 hU1 hz
    have hsquare := pow_le_pow_left₀ hs0 hs1 2
    have hroot := Real.sq_sqrt (sub_nonneg.mpr hsquare)
    have hunit := Real.sin_sq_add_cos_sq (Real.pi*z)
    dsimp [t]
    nlinarith only [hroot,hunit]
  have htb : 0 ≤ t U b := by
    have h := (t_bounds hU0 hU1 hb).1
    linarith
  have hdpos : 0 < Real.cos (Real.pi*a)+Real.sqrt (U^2-Real.sin (Real.pi*a)^2) :=
    add_pos_of_pos_of_nonneg hca (Real.sqrt_nonneg _)
  apply (mul_le_mul_iff_left₀ hdpos).mp
  calc
    _ = 1-U^2 := hconj a ha
    _ = t U b*(Real.cos (Real.pi*b)+Real.sqrt (U^2-Real.sin (Real.pi*b)^2)) := (hconj b hb).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hden htb

theorem ratio_domain {U a : ℝ} (hU0 : 0 < U) (hU : U < 1/3)
    (ha : Physical U a) :
    0 < U/(t U a-U) ∧ U/(t U a-U) < 1 ∧
      0 < 2*U/t U a ∧ 2*U/t U a < 1 := by
  have ht := t_gt_two hU0 hU ha
  have hd : 0 < t U a-U := by linarith
  have ht0 : 0 < t U a := by linarith
  exact ⟨div_pos hU0 hd,(div_lt_one hd).2 (by linarith),
    div_pos (by linarith) ht0,(div_lt_one ht0).2 ht⟩

theorem FG_range {U a : ℝ} (hU0 : 0 < U) (hU : U < 1/3)
    (ha : Physical U a) : 0 ≤ F U a ∧ F U a < 1/2 ∧
      0 ≤ G U a ∧ G U a < 1/2 := by
  obtain ⟨hf0,hf1,hg0,hg1⟩ := ratio_domain hU0 hU ha
  refine ⟨div_nonneg (Real.arcsin_nonneg.mpr hf0.le) Real.pi_pos.le,?_,
    div_nonneg (Real.arcsin_nonneg.mpr hg0.le) Real.pi_pos.le,?_⟩
  · apply (div_lt_iff₀ Real.pi_pos).2
    have h := Real.arcsin_lt_pi_div_two.mpr hf1
    linarith
  · apply (div_lt_iff₀ Real.pi_pos).2
    have h := Real.arcsin_lt_pi_div_two.mpr hg1
    linarith

theorem physical_lt_cap {a : ℝ} (ha : Physical radiusMajorant a) :
    a < responsibilityCap := by
  have hx := (physical_data radiusMajorant_pos
    (by linarith [radiusMajorant_lt_one_third]) ha)
  have hA0 : 0 < Real.pi*responsibilityCap := mul_pos Real.pi_pos responsibilityCap_pos
  have hA1 : Real.pi*responsibilityCap < Real.pi/2 := by
    have h := mul_lt_mul_of_pos_left responsibilityCap_lt_one_ninth Real.pi_pos
    nlinarith only [h,Real.pi_pos]
  have haU : Real.arcsin radiusMajorant < Real.pi*responsibilityCap := by
    apply (Real.arcsin_lt_iff_lt_sin
      (show radiusMajorant ∈ Set.Icc (-1) 1 by
        constructor <;> linarith [radiusMajorant_pos,radiusMajorant_lt_one_third])
      (show Real.pi*responsibilityCap ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
        constructor <;> linarith [Real.pi_pos])).2
    exact radiusMajorant_lt_sin_responsibilityCap
  have hamul := (le_div_iff₀ Real.pi_pos).mp ha.2
  exact (mul_lt_mul_iff_right₀ Real.pi_pos).mp (by nlinarith only [hamul,haU])

/-- The checked polynomial bound is applied to its actual unsquared
physical support, with both square-root branches explicitly nonnegative. -/
theorem enlarged_ratio_lt_support {s c : ℝ}
    (hs : 0 ≤ s ∧ s ≤ R) (hc : 0 ≤ c) (hunit : c^2+s^2=1) :
    R/(c-Real.sqrt (R^2-s^2)-R) < p s*c+q s := by
  have hs2 : s^2 ≤ R^2 := pow_le_pow_left₀ hs.1 hs.2 2
  have hs20 := sq_nonneg s
  have hc94 : 47/50 < c := square_lt (by norm_num) hc (by
    norm_num [R] at hs2
    nlinarith)
  have hcu : c ≤ 1-s^2/2 := square_le hc (by
    norm_num [R] at hs2
    nlinarith) (by nlinarith [sq_nonneg (s^2)])
  have hsl : 0 ≤ 1/5-9*s^2/25 := by
    norm_num [R] at hs2
    nlinarith
  have hcl : 1-3*s^2/5 ≤ c := square_le (by
    norm_num [R] at hs2
    nlinarith) hc (by nlinarith [mul_nonneg hs20 hsl])
  have hp : 0 < p s := by
    norm_num [R] at hs2
    dsimp [p]
    nlinarith
  have hminor := supportMinorant_pos hs
  have hsupport : 3/5 < p s*c+q s := by
    have hmul := mul_le_mul_of_nonneg_left hcl hp.le
    dsimp [supportMinorant] at hminor
    linarith
  have hsupport0 : 0 < p s*c+q s := by linarith
  have hH : 0 < (c-R)*(p s*c+q s)-R := by
    have h1 := mul_lt_mul_of_pos_right hc94 hsupport0
    have h2 := mul_lt_mul_of_pos_left hsupport
      (show 0 < 47/50-R by norm_num [R])
    norm_num [R] at h1 h2 ⊢
    nlinarith
  have hO := oddPart_neg hs
  have hJ := minorant_pos hs
  have hJO : minorant s ≤ evenPart s+c*oddPart s := by
    have h := mul_le_mul_of_nonpos_right hcu hO.le
    dsimp [minorant]
    linarith
  have hK := square_identity s c hunit
  have hb0 := Real.sqrt_nonneg (R^2-s^2)
  have hb2 := Real.sq_sqrt (sub_nonneg.mpr hs2)
  have hbS : (Real.sqrt (R^2-s^2)*(p s*c+q s))^2 =
      (R^2-s^2)*(p s*c+q s)^2 := by rw [mul_pow,hb2]
  have hsq : (Real.sqrt (R^2-s^2)*(p s*c+q s))^2 <
      ((c-R)*(p s*c+q s)-R)^2 := by
    nlinarith only [hJ,hJO,hK,hbS]
  have hroot := square_lt (mul_nonneg hb0 hsupport0.le) hH.le hsq
  have ht := (root_bounds (show 0<R by norm_num [R])
    (show R<1 by norm_num [R]) hs hc hunit).1
  have hd : 0 < c-Real.sqrt (R^2-s^2)-R := by
    norm_num [R] at ht ⊢
    linarith
  apply (div_lt_iff₀ hd).2
  nlinarith only [hroot]

/-- Enlarging the radius is compared by a squared identity, without a
derivative or division by the physical zero-slack square root. -/
theorem ratio_le_enlarged {U s c : ℝ} (hU : 0 < U ∧ U ≤ R)
    (hs : 0 ≤ s ∧ s ≤ U) (hc : 0 ≤ c) (hunit : c^2+s^2=1) :
    U/(c-Real.sqrt (U^2-s^2)-U) ≤
      R/(c-Real.sqrt (R^2-s^2)-R) := by
  have hR : 0 < R := by norm_num [R]
  have hsU : s^2 ≤ U^2 := pow_le_pow_left₀ hs.1 hs.2 2
  have hsR : s^2 ≤ R^2 := pow_le_pow_left₀ hs.1 (hs.2.trans hU.2) 2
  have hUR : U^2 ≤ R^2 := pow_le_pow_left₀ hU.1.le hU.2 2
  have hbU := Real.sq_sqrt (sub_nonneg.mpr hsU)
  have hbR := Real.sq_sqrt (sub_nonneg.mpr hsR)
  have hscaled : Real.sqrt (U^2-s^2)*R ≤ Real.sqrt (R^2-s^2)*U := by
    apply square_le (mul_nonneg (Real.sqrt_nonneg _) hR.le)
      (mul_nonneg (Real.sqrt_nonneg _) hU.1.le)
    have hp := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hUR)
    have he : (Real.sqrt (U^2-s^2)*R)^2-(Real.sqrt (R^2-s^2)*U)^2 =
        -s^2*(R^2-U^2) := by
      rw [mul_pow,mul_pow,hbU,hbR]
      ring
    nlinarith only [he,hp]
  have hcUR := mul_nonneg hc (sub_nonneg.mpr hU.2)
  have htU := (root_bounds hU.1 (by norm_num [R] at hU; linarith)
    hs hc hunit).1
  have htR := (root_bounds hR (by norm_num [R])
    ⟨hs.1,hs.2.trans hU.2⟩ hc hunit).1
  have hdU : 0 < c-Real.sqrt (U^2-s^2)-U := by
    norm_num [R] at hU
    linarith
  have hdR : 0 < c-Real.sqrt (R^2-s^2)-R := by
    norm_num [R] at htR ⊢
    linarith
  apply (div_le_div_iff₀ hdU hdR).2
  nlinarith only [hscaled,hcUR]

def fixedTrigCheck : Bool :=
  ((((Exact.Interval.RationalTrig.checkSinTurn (27/100) (991/1000) 1 &&
  Exact.Interval.RationalTrig.checkCosTurn (27/100) (-126/1000) (-1251/10000)) &&
  Exact.Interval.RationalTrig.checkSinTurn (1/24) (258/1000) (259/1000)) &&
  Exact.Interval.RationalTrig.checkSinTurn (9/40) (987/1000) (989/1000)) &&
  Exact.Interval.RationalTrig.checkSinTurn (3/20) (809/1000) (810/1000))

theorem fixedTrigCheck_true : fixedTrigCheck = true := by native_decide

theorem fixed_trig :
    99/100 < Real.sin (27*Real.pi/50) ∧
    1/8 < -Real.cos (27*Real.pi/50) ∧
    1/4 < Real.sin (Real.pi/12) ∧
    (987/1000 : ℝ) ≤ Real.sin (9*Real.pi/20) ∧
    (809/1000 : ℝ) ≤ Real.sin (3*Real.pi/10) := by
  have h := fixedTrigCheck_true
  simp only [fixedTrigCheck,Bool.and_eq_true] at h
  have h1 := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ h.1.1.1.1).1
  have h2 := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ h.1.1.1.2).2
  have h3 := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ h.1.1.2).1
  have h4 := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ h.1.2).1
  have h5 := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ h.2).1
  have hs1 : (991/1000 : ℝ) ≤ Real.sin (27*Real.pi/50) := by
    convert h1 using 1 <;> norm_num; ring_nf
  have hs2 : Real.cos (27*Real.pi/50) ≤ (-1251/10000 : ℝ) := by
    convert h2 using 1 <;> norm_num; ring_nf
  have hs3 : (258/1000 : ℝ) ≤ Real.sin (Real.pi/12) := by
    convert h3 using 1 <;> norm_num; ring_nf
  have hs4 : (987/1000 : ℝ) ≤ Real.sin (9*Real.pi/20) := by
    convert h4 using 1 <;> norm_num; ring_nf
  have hs5 : (809/1000 : ℝ) ≤ Real.sin (3*Real.pi/10) := by
    convert h5 using 1 <;> norm_num; ring_nf
  exact ⟨by linarith,by linarith,by linarith,hs4,hs5⟩

theorem support_three_angle (x : ℝ) :
    p (Real.sin x)*Real.cos x+q (Real.sin x) =
      (99/100)*Real.cos (3*x)+(1/8)*Real.sin (3*x) := by
  have hunit := Real.sin_sq_add_cos_sq x
  have h3 : 3*x = x+x+x := by ring
  have hc3 : Real.cos (3*x) = (1-4*Real.sin x^2)*Real.cos x := by
    rw [h3,Real.cos_add,Real.cos_add,Real.sin_add]
    linear_combination Real.cos x*hunit
  have hs3 : Real.sin (3*x) = Real.sin x*(3-4*Real.sin x^2) := by
    rw [h3,Real.sin_add,Real.sin_add,Real.cos_add]
    linear_combination 3*Real.sin x*hunit
  rw [hc3,hs3]
  dsimp [p,q]
  ring

theorem F_lt_line {a : ℝ} (ha : Physical radiusMajorant a) :
    F radiusMajorant a < 27/50-3*a := by
  let U := radiusMajorant
  let x := Real.pi*a
  obtain ⟨hx0,hx1,hs0,hsU,hc0⟩ := physical_data radiusMajorant_pos
    (by linarith [radiusMajorant_lt_one_third]) ha
  have hUR : 0 < U ∧ U ≤ R := by
    norm_num [U,radiusMajorant,radiusMajorantRat,R]
  have haA := physical_lt_cap ha
  have hx3 : 3*x < Real.pi/2 := by
    have h := mul_lt_mul_of_pos_left haA Real.pi_pos
    norm_num [responsibilityCap,responsibilityCapRat] at h
    dsimp [x]
    nlinarith only [h,Real.pi_pos]
  have hc3 : 0 < Real.cos (3*x) :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [x]; nlinarith [Real.pi_pos],hx3⟩
  have hs3 : 0 ≤ Real.sin (3*x) := by
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2) ≤ (0 : ℝ) by linarith [Real.pi_pos])
      hx3.le (show 0 ≤ 3*x by dsimp [x]; positivity)
    simpa only [Real.sin_zero] using h
  have hunit : Real.cos x^2+Real.sin x^2=1 := by
    nlinarith only [Real.sin_sq_add_cos_sq x]
  have hr := ratio_le_enlarged hUR ⟨hs0,hsU⟩ hc0.le hunit
  have hsupport := enlarged_ratio_lt_support
    ⟨hs0,hsU.trans hUR.2⟩ hc0.le hunit
  have htrig : p (Real.sin x)*Real.cos x+q (Real.sin x) <
      Real.sin (27*Real.pi/50-3*x) := by
    rw [support_three_angle,Real.sin_sub]
    have h1 := mul_lt_mul_of_pos_right fixed_trig.1 hc3
    have h2 := mul_le_mul_of_nonneg_right fixed_trig.2.1.le hs3
    nlinarith only [h1,h2]
  have hratio : U/(t U a-U) < Real.sin (Real.pi*(27/50-3*a)) := by
    have he : Real.pi*(27/50-3*a)=27*Real.pi/50-3*x := by dsimp [x]; ring
    rw [he]
    exact hr.trans_lt (hsupport.trans htrig)
  have hy0 : 0 < 27/50-3*a := by
    norm_num [responsibilityCap,responsibilityCapRat] at haA
    linarith
  by_cases hy : 1/2 ≤ 27/50-3*a
  · exact (FG_range radiusMajorant_pos radiusMajorant_lt_one_third ha).2.1.trans_le hy
  · have hy1 : 27/50-3*a < 1/2 := lt_of_not_ge hy
    obtain ⟨hf0,hf1,hg0,hg1⟩ := ratio_domain radiusMajorant_pos
      radiusMajorant_lt_one_third ha
    have harc : Real.arcsin (U/(t U a-U)) < Real.pi*(27/50-3*a) := by
      apply (Real.arcsin_lt_iff_lt_sin
        (show U/(t U a-U) ∈ Set.Icc (-1) 1 by constructor <;> linarith)
        (show Real.pi*(27/50-3*a) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
          have hp0 := mul_pos Real.pi_pos hy0
          have hp1 := mul_lt_mul_of_pos_left hy1 Real.pi_pos
          constructor <;> nlinarith [Real.pi_pos])).2 hratio
    apply (div_lt_iff₀ Real.pi_pos).2
    change Real.arcsin (U/(t U a-U)) < _
    nlinarith only [harc]

theorem F_lt_half {U a : ℝ} (hU0 : 0 < U) (hU : U < 1/3)
    (ha : Physical U a) : F U a < 1/2 := (FG_range hU0 hU ha).2.1

theorem G_lt_half {U a : ℝ} (hU0 : 0 < U) (hU : U < 1/3)
    (ha : Physical U a) : G U a < 1/2 := (FG_range hU0 hU ha).2.2.2

theorem F_affine {a : ℝ} (ha : Physical radiusMajorant a) :
    F radiusMajorant a < 27/50-3*a := F_lt_line ha

private theorem square_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a^2=b^2) : a=b :=
  le_antisymm (square_le ha hb hs.le) (square_le hb ha hs.symm.le)

/-- A single cubic sum of squares replaces every derivative estimate for
the difference of the two physical inverse-sine capacities. -/
theorem arcsin_difference {T : ℝ} (hT2 : 2 < T) (hT20 : T < 20/7) :
    0 ≤ Real.arcsin (2/T)-Real.arcsin (1/(T-1)) ∧
      Real.arcsin (2/T)-Real.arcsin (1/(T-1)) < Real.pi/12 := by
  have hT0 : 0 < T := by linarith
  have hden : 0 < T-1 := by linarith
  have hf0 : 0 < 1/(T-1) := one_div_pos.mpr hden
  have hf1 : 1/(T-1) < 1 := (div_lt_one hden).2 (by linarith)
  have hg0 : 0 < 2/T := div_pos (by norm_num) hT0
  have hg1 : 2/T < 1 := (div_lt_one hT0).2 hT2
  have hfg : 1/(T-1) ≤ 2/T := by
    apply (div_le_div_iff₀ hden hT0).2
    nlinarith only [hT2]
  have haf0 : 0 ≤ Real.arcsin (1/(T-1)) := Real.arcsin_nonneg.mpr hf0.le
  have hag1 := Real.arcsin_le_pi_div_two (2/T)
  have hdelta0 : 0 ≤ Real.arcsin (2/T)-Real.arcsin (1/(T-1)) :=
    sub_nonneg.mpr (Real.arcsin_le_arcsin hfg)
  have hdelta1 : Real.arcsin (2/T)-Real.arcsin (1/(T-1)) ≤ Real.pi/2 := by
    linarith
  let u := Real.sqrt (1-2/T)
  let v := Real.sqrt (2-u^2)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u^2=1-2/T := Real.sq_sqrt (by linarith)
  have hu20 : 0 < u^2 := by nlinarith only [hu2,hg1]
  have hratio : 7/10 < 2/T := by
    apply (lt_div_iff₀ hT0).2
    linarith
  have hu23 : u^2 < 3/10 := by linarith only [hu2,hratio]
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v^2=2-u^2 := Real.sq_sqrt (by linarith)
  have hv13 : 13/10 < v := square_lt (by norm_num) hv0 (by linarith)
  have hv2lt : v < 2 := square_lt hv0 (by norm_num) (by linarith)
  have hgu : 2/T=1-u^2 := by linarith only [hu2]
  have hrel : 2=(1-u^2)*T := (div_eq_iff hT0.ne').mp hgu
  have huplus : 0 < 1+u^2 := by positivity
  have hfu : 1/(T-1)=(1-u^2)/(1+u^2) := by
    apply (div_eq_div_iff hden.ne' huplus.ne').2
    nlinarith only [hrel]
  have hcG : Real.cos (Real.arcsin (2/T))=u*v := by
    have he := Real.sin_sq_add_cos_sq (Real.arcsin (2/T))
    have hsG : Real.sin (Real.arcsin (2/T))=1-u^2 :=
      (Real.sin_arcsin (by linarith) hg1.le).trans hgu
    rw [hsG] at he
    have huv : (u*v)^2=1-(1-u^2)^2 := by
      calc
        (u*v)^2=u^2*v^2 := by ring
        _=u^2*(2-u^2) := by rw [hv2]
        _=1-(1-u^2)^2 := by ring
    exact square_eq (Real.cos_arcsin_nonneg _) (mul_nonneg hu0 hv0) (by linarith)
  have hcF : Real.cos (Real.arcsin (1/(T-1)))=2*u/(1+u^2) := by
    have he := Real.sin_sq_add_cos_sq (Real.arcsin (1/(T-1)))
    have hsF : Real.sin (Real.arcsin (1/(T-1)))=(1-u^2)/(1+u^2) :=
      (Real.sin_arcsin (by linarith) hf1.le).trans hfu
    rw [hsF] at he
    have hr : (2*u/(1+u^2))^2=1-((1-u^2)/(1+u^2))^2 := by
      field_simp [huplus.ne']
      ring
    exact square_eq (Real.cos_arcsin_nonneg _)
      (div_nonneg (by positivity) huplus.le) (by linarith)
  have hsin : Real.sin (Real.arcsin (2/T)-Real.arcsin (1/(T-1))) =
      (u*(1-u^2)/(1+u^2))*(2-v) := by
    rw [Real.sin_sub,Real.sin_arcsin (by linarith) hg1.le,
      Real.sin_arcsin (by linarith) hf1.le,hcF,hcG,hgu,hfu]
    field_simp [huplus.ne']
  have hsos : 0 ≤ 1-3*u+u^2+3*u^3 := by
    have he : 1-3*u+u^2+3*u^3=(u-1/2)^2*(3*u+4)+u/4 := by ring
    rw [he]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
      (div_nonneg hu0 (by norm_num))
  have hfac0 : 0 ≤ u*(1-u^2)/(1+u^2) :=
    div_nonneg (mul_nonneg hu0 (by linarith)) huplus.le
  have hfac1 : u*(1-u^2)/(1+u^2) ≤ 1/3 := by
    apply (div_le_iff₀ huplus).2
    nlinarith only [hsos]
  have hsinlt : Real.sin (Real.arcsin (2/T)-Real.arcsin (1/(T-1))) <
      Real.sin (Real.pi/12) := by
    rw [hsin]
    have h1 := mul_le_mul_of_nonneg_right hfac1 (show 0 ≤ 2-v by linarith)
    have h2 : (1/3)*(2-v) < (7/30 : ℝ) := by linarith
    have h3 := fixed_trig.2.2.1
    linarith
  refine ⟨hdelta0,?_⟩
  by_contra h
  have hle := le_of_not_gt h
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ Real.pi/12 by linarith [Real.pi_pos]) hdelta1 hle
  linarith

theorem majorant_T_bounds {a : ℝ} (ha : Physical radiusMajorant a) :
    2 < t radiusMajorant a/radiusMajorant ∧
      t radiusMajorant a/radiusMajorant < 20/7 := by
  have hU := radiusMajorant_pos
  have ht := t_gt_two hU radiusMajorant_lt_one_third ha
  have ht0 : 0 < t radiusMajorant a := by linarith
  have ht2 := (t_bounds hU (by linarith [radiusMajorant_lt_one_third]) ha).2
  have hU2 : (49/449 : ℝ) < radiusMajorant^2 := by
    norm_num [radiusMajorant,radiusMajorantRat]
  have hmul : 7*t radiusMajorant a < 20*radiusMajorant :=
    square_lt (by positivity) (by positivity) (by nlinarith only [ht2,hU2])
  constructor
  · exact (lt_div_iff₀ hU).2 ht
  · apply (div_lt_iff₀ hU).2
    linarith

theorem G_sub_F_bounds {a : ℝ} (ha : Physical radiusMajorant a) :
    0 ≤ G radiusMajorant a-F radiusMajorant a ∧
      G radiusMajorant a-F radiusMajorant a < 1/12 := by
  let U := radiusMajorant
  let T := t U a/U
  have hU : 0 < U := radiusMajorant_pos
  have ht := t_gt_two hU radiusMajorant_lt_one_third ha
  have ht0 : 0 < t U a := by linarith
  have hd : 0 < t U a-U := by linarith
  have hT := majorant_T_bounds ha
  have hF : 1/(T-1)=U/(t U a-U) := by
    dsimp [T]
    field_simp [hU.ne',hd.ne']
  have hG : 2/T=2*U/t U a := by
    dsimp [T]
    field_simp [hU.ne',ht0.ne']
  have hr : G U a-F U a =
      (Real.arcsin (2/T)-Real.arcsin (1/(T-1)))/Real.pi := by
    rw [hF,hG]
    dsimp [F,G]
    ring
  have hab := arcsin_difference hT.1 hT.2
  change 0 ≤ Real.arcsin (2/T)-Real.arcsin (1/(T-1)) ∧
    Real.arcsin (2/T)-Real.arcsin (1/(T-1)) < Real.pi/12 at hab
  rw [show G radiusMajorant a-F radiusMajorant a=G U a-F U a by rfl,hr]
  constructor
  · exact div_nonneg hab.1 Real.pi_pos.le
  · apply (div_lt_iff₀ Real.pi_pos).2
    nlinarith only [hab.2]

theorem G_sub_F_lt {a : ℝ} (ha : Physical radiusMajorant a) :
    G radiusMajorant a-F radiusMajorant a < 1/12 := (G_sub_F_bounds ha).2

/-- A single edge with a guard farther than 3/4 has the original strict
3/10 capacity bound.  This is a scalar statement about its actual norm. -/
theorem far_guard_capacity {r : ℝ} (hr : 3/4 < r) :
    Real.arcsin (radiusMajorant/(r-radiusMajorant))/Real.pi < 3/10 := by
  have hU := radiusMajorant_pos
  have hden0 : 0 < 3/4-radiusMajorant := by linarith [radiusMajorant_lt_one_third]
  have hden : 0 < r-radiusMajorant := by linarith
  have hratio0 : 0 ≤ radiusMajorant/(r-radiusMajorant) := div_nonneg hU.le hden.le
  have hratio : radiusMajorant/(r-radiusMajorant) < (809/1000 : ℝ) := by
    have h : radiusMajorant/(r-radiusMajorant) ≤
        radiusMajorant/(3/4-radiusMajorant) := by
      apply (div_le_div_iff₀ hden hden0).2
      have hm := mul_nonneg hU.le (show 0 ≤ r-3/4 by linarith)
      nlinarith only [hm]
    have hn : radiusMajorant/(3/4-radiusMajorant) < (809/1000 : ℝ) := by
      norm_num [radiusMajorant,radiusMajorantRat]
    exact h.trans_lt hn
  have hsin := hratio.trans_le fixed_trig.2.2.2.2
  have harc : Real.arcsin (radiusMajorant/(r-radiusMajorant)) < 3*Real.pi/10 := by
    apply (Real.arcsin_lt_iff_lt_sin
      (show radiusMajorant/(r-radiusMajorant) ∈ Set.Icc (-1) 1 by
        constructor <;> linarith)
      (show 3*Real.pi/10 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
        constructor <;> linarith [Real.pi_pos])).2 hsin
  apply (div_lt_iff₀ Real.pi_pos).2
  nlinarith only [harc]

theorem F_lt_nine_twentieths {a : ℝ} (ha : Physical radiusMajorant a) :
    F radiusMajorant a < 9/20 := by
  have hU := radiusMajorant_pos
  have ht := (t_bounds hU (by linarith [radiusMajorant_lt_one_third]) ha).1
  have ht2 := t_gt_two hU radiusMajorant_lt_one_third ha
  have hd : 0 < t radiusMajorant a-radiusMajorant := by linarith
  have hd0 : 0 < 1-2*radiusMajorant := by linarith [radiusMajorant_lt_one_third]
  obtain ⟨hf0,hf1,hg0,hg1⟩ := ratio_domain hU radiusMajorant_lt_one_third ha
  have hratio : radiusMajorant/(t radiusMajorant a-radiusMajorant) < (987/1000 : ℝ) := by
    have h : radiusMajorant/(t radiusMajorant a-radiusMajorant) ≤
        radiusMajorant/(1-2*radiusMajorant) := by
      apply (div_le_div_iff₀ hd hd0).2
      have hm := mul_nonneg hU.le (sub_nonneg.mpr ht)
      nlinarith only [hm]
    have hn : radiusMajorant/(1-2*radiusMajorant) < (987/1000 : ℝ) := by
      norm_num [radiusMajorant,radiusMajorantRat]
    exact h.trans_lt hn
  have hsin := hratio.trans_le fixed_trig.2.2.2.1
  have harc : Real.arcsin (radiusMajorant/(t radiusMajorant a-radiusMajorant)) <
      9*Real.pi/20 := by
    apply (Real.arcsin_lt_iff_lt_sin
      (show radiusMajorant/(t radiusMajorant a-radiusMajorant) ∈ Set.Icc (-1) 1 by
        constructor <;> linarith)
      (show 9*Real.pi/20 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
        constructor <;> linarith [Real.pi_pos])).2 hsin
  apply (div_lt_iff₀ Real.pi_pos).2
  change Real.arcsin (radiusMajorant/(t radiusMajorant a-radiusMajorant)) < _
  nlinarith only [harc]

end
end DiskCovering.N14.Lower.Classification.CapacityScalar
