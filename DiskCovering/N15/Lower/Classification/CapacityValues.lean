module

public import DiskCovering.N15.Lower.Classification.Constants
meta import DiskCovering.N15.Lower.Classification.Constants

@[expose] public section

/-!
The four strict F-capacity values and the G(0) value used by N15.  In
contrast to a table of accepted answers, every row contains only rational
data, is evaluated by a pure checker, and is connected to the actual
square-root/arcsine functions by `pointCheck_sound`.
-/

namespace DiskCovering.N15.Lower.Classification

noncomputable def supportingRadius (a : ℝ) : ℝ :=
  Real.cos (Real.pi * a) -
    Real.sqrt (radiusMajorant ^ 2 - Real.sin (Real.pi * a) ^ 2)

noncomputable def singleCapacity (a : ℝ) : ℝ :=
  Real.arcsin (radiusMajorant / (supportingRadius a - radiusMajorant)) / Real.pi

noncomputable def mergedCapacity (a : ℝ) : ℝ :=
  Real.arcsin (2 * radiusMajorant / supportingRadius a) / Real.pi

noncomputable def physicalResponsibilityLimit : ℝ :=
  Real.arcsin radiusMajorant / Real.pi

/-- The inner quadratic branch is selected using an actual sine/cosine
identity and positive radicals; interval containment of zero is not used. -/
theorem inner_radial_lower_bound {u c s v : ℝ}
    (hcircle : s ^ 2 + c ^ 2 = 1) (hc : 0 ≤ c)
    (hrad : s ^ 2 ≤ u ^ 2) (_hv : 0 < v)
    (hvwall : v ^ 2 < 1 - u ^ 2)
    (hcos : 2 * v * c < v ^ 2 + 1 - u ^ 2) :
    v < c - Real.sqrt (u ^ 2 - s ^ 2) := by
  let d := Real.sqrt (u ^ 2 - s ^ 2)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = u ^ 2 - s ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hrad)
  have hcv : v < c := by nlinarith
  by_contra! hnot
  have he : c - v ≤ d := by linarith
  have hp : 0 ≤ (d - (c - v)) * (d + (c - v)) :=
    mul_nonneg (sub_nonneg.mpr he) (by linarith)
  nlinarith

/-- A positive radial lower bound and a strict sine comparison give the
corresponding exact arcsine bound, on the correct inverse branch. -/
theorem singleCapacity_lt_of_radial {a v f : ℝ}
    (hv : radiusMajorant < v) (ht : v < supportingRadius a)
    (hf0 : 0 ≤ f) (hfhalf : f ≤ 1 / 2)
    (hsin : radiusMajorant / (v - radiusMajorant) <
      Real.sin (Real.pi * f)) :
    singleCapacity a < f := by
  have hdv : 0 < v - radiusMajorant := sub_pos.mpr hv
  have hdt : 0 < supportingRadius a - radiusMajorant := by linarith
  have hquot : radiusMajorant / (supportingRadius a - radiusMajorant) <
      radiusMajorant / (v - radiusMajorant) := by
    apply (div_lt_div_iff₀ hdt hdv).mpr
    have hp := mul_pos radiusMajorant_pos (sub_pos.mpr ht)
    nlinarith
  have harg0 : 0 ≤ radiusMajorant / (supportingRadius a - radiusMajorant) :=
    (div_pos radiusMajorant_pos hdt).le
  have harg1 : radiusMajorant / (supportingRadius a - radiusMajorant) ≤ 1 :=
    (hquot.trans hsin).le.trans (Real.sin_le_one _)
  have hangle : Real.pi * f ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · have hprod := mul_nonneg Real.pi_pos.le hf0
      linarith [Real.pi_pos]
    · have hprod := mul_le_mul_of_nonneg_left hfhalf Real.pi_pos.le
      nlinarith
  have ha := (Real.arcsin_lt_iff_lt_sin
    (show radiusMajorant / (supportingRadius a - radiusMajorant) ∈
      Set.Icc (-1 : ℝ) 1 from ⟨by linarith, harg1⟩) hangle).mpr
    (hquot.trans hsin)
  unfold singleCapacity
  apply (div_lt_iff₀ Real.pi_pos).mpr
  nlinarith

structure CapacityPointCertificate where
  a : ℚ
  radial : ℚ
  bound : ℚ
  sineLo : ℚ
  sineHi : ℚ
  cosineLo : ℚ
  cosineHi : ℚ
  boundSineLo : ℚ
  boundSineHi : ℚ
  deriving DecidableEq, Repr

def pointArithmetic (p : CapacityPointCertificate) : Prop :=
  0 ≤ p.a ∧ p.a ≤ 1 / 2 ∧
  radiusMajorantRat < p.radial ∧
  p.radial ^ 2 < 1 - radiusMajorantRat ^ 2 ∧
  p.sineHi ≤ radiusMajorantRat ∧
  0 ≤ p.cosineLo ∧
  2 * p.radial * p.cosineHi < p.radial ^ 2 + 1 - radiusMajorantRat ^ 2 ∧
  0 ≤ p.bound ∧ p.bound ≤ 1 / 2 ∧
  radiusMajorantRat / (p.radial - radiusMajorantRat) < p.boundSineLo

instance (p : CapacityPointCertificate) : Decidable (pointArithmetic p) := by
  unfold pointArithmetic
  infer_instance

def pointCheck (p : CapacityPointCertificate) : Bool :=
  decide (pointArithmetic p) &&
  Exact.Interval.RationalTrig.checkSinTurn (p.a / 2) p.sineLo p.sineHi &&
  Exact.Interval.RationalTrig.checkCosTurn (p.a / 2) p.cosineLo p.cosineHi &&
  Exact.Interval.RationalTrig.checkSinTurn (p.bound / 2) p.boundSineLo p.boundSineHi

theorem pointCheck_sound (p : CapacityPointCertificate)
    (h : pointCheck p = true) :
    (p.radial : ℝ) < supportingRadius p.a ∧ singleCapacity p.a < p.bound := by
  have hp : pointArithmetic p ∧
      Exact.Interval.RationalTrig.checkSinTurn (p.a / 2) p.sineLo p.sineHi = true ∧
      Exact.Interval.RationalTrig.checkCosTurn (p.a / 2) p.cosineLo p.cosineHi = true ∧
      Exact.Interval.RationalTrig.checkSinTurn (p.bound / 2) p.boundSineLo p.boundSineHi = true := by
    simpa only [pointCheck, Bool.and_eq_true_iff, decide_eq_true_eq, and_assoc] using h
  obtain ⟨ha0, ha1, hv, hvwall, hsU, hc0, hc, hf0, hfhalf, hbound⟩ := hp.1
  have hs := Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hp.2.1
  have hcos := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hp.2.2.1
  have hsin := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hp.2.2.2).1
  have hea : 2 * Real.pi * ((p.a / 2 : ℚ) : ℝ) = Real.pi * (p.a : ℝ) := by
    push_cast
    ring
  have hef : 2 * Real.pi * ((p.bound / 2 : ℚ) : ℝ) =
      Real.pi * (p.bound : ℝ) := by
    push_cast
    ring
  rw [hea] at hs hcos
  rw [hef] at hsin
  have hvR : radiusMajorant < (p.radial : ℝ) := by
    change (radiusMajorantRat : ℝ) < (p.radial : ℝ)
    exact_mod_cast hv
  have hvwallR : (p.radial : ℝ) ^ 2 < 1 - radiusMajorant ^ 2 := by
    change (p.radial : ℝ) ^ 2 < 1 - (radiusMajorantRat : ℝ) ^ 2
    exact_mod_cast hvwall
  have ha0R : (0 : ℝ) ≤ p.a := by exact_mod_cast ha0
  have ha1R : (p.a : ℝ) ≤ 1 / 2 := by
    have hh : (p.a : ℝ) ≤ ((1/2 : ℚ) : ℝ) := Rat.cast_le.mpr ha1
    simpa using hh
  have hsin0 : 0 ≤ Real.sin (Real.pi * (p.a : ℝ)) := by
    have hlo := mul_nonneg Real.pi_pos.le ha0R
    have hhi := mul_le_mul_of_nonneg_left ha1R Real.pi_pos.le
    exact Real.sin_nonneg_of_nonneg_of_le_pi hlo (by nlinarith [Real.pi_pos])
  have hsUR : (p.sineHi : ℝ) ≤ radiusMajorant := by
    change (p.sineHi : ℝ) ≤ (radiusMajorantRat : ℝ)
    exact_mod_cast hsU
  have hc0R : (0 : ℝ) ≤ p.cosineLo := by exact_mod_cast hc0
  have hcR : 2 * (p.radial : ℝ) * (p.cosineHi : ℝ) <
      (p.radial : ℝ) ^ 2 + 1 - radiusMajorant ^ 2 := by
    change 2 * (p.radial : ℝ) * (p.cosineHi : ℝ) <
      (p.radial : ℝ) ^ 2 + 1 - (radiusMajorantRat : ℝ) ^ 2
    exact_mod_cast hc
  have hradial : (p.radial : ℝ) < supportingRadius p.a := by
    apply inner_radial_lower_bound
      (Real.sin_sq_add_cos_sq (Real.pi * (p.a : ℝ)))
      (hc0R.trans hcos.1)
    · have hsu : Real.sin (Real.pi * (p.a : ℝ)) ≤ radiusMajorant :=
        hs.2.trans hsUR
      have hp := mul_nonneg (sub_nonneg.mpr hsu)
        (add_nonneg radiusMajorant_pos.le hsin0)
      nlinarith
    · exact radiusMajorant_pos.trans hvR
    · exact hvwallR
    · have hh := mul_le_mul_of_nonneg_left hcos.2
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          (radiusMajorant_pos.trans hvR).le)
      exact hh.trans_lt hcR
  refine ⟨hradial, singleCapacity_lt_of_radial hvR hradial ?_ ?_ ?_⟩
  · exact_mod_cast hf0
  · have hh : (p.bound : ℝ) ≤ ((1/2 : ℚ) : ℝ) := Rat.cast_le.mpr hfhalf
    simpa using hh
  · have hbR : radiusMajorant / ((p.radial : ℝ) - radiusMajorant) <
        (p.boundSineLo : ℝ) := by
      change (radiusMajorantRat : ℝ) / ((p.radial : ℝ) - (radiusMajorantRat : ℝ)) < _
      exact_mod_cast hbound
    exact hbR.trans_le hsin

def triangleCapacityPoint : CapacityPointCertificate :=
  ⟨2415 / 100000, 6881 / 10000, 33 / 100,
    75796697208 / 10^12, 75796697209 / 10^12,
    997123292623 / 10^12, 997123292624 / 10^12,
    860742027003 / 10^12, 860742027004 / 10^12⟩

def threeGuardElevenPoint : CapacityPointCertificate :=
  ⟨585 / 10000, 7227 / 10000, 289 / 1000,
    182750331553 / 10^12, 182750331554 / 10^12,
    983159354487 / 10^12, 983159354488 / 10^12,
    788225611990 / 10^12, 788225611991 / 10^12⟩

def threeGuardTenPoint : CapacityPointCertificate :=
  ⟨9286 / 100000, 8217 / 10000, 219 / 1000,
    287607924171 / 10^12, 287607924172 / 10^12,
    957748235160 / 10^12, 957748235161 / 10^12,
    635000209428 / 10^12, 635000209429 / 10^12⟩

def fourGuardTenPoint : CapacityPointCertificate :=
  ⟨954 / 10000, 8368 / 10000, 211 / 1000,
    295241177676 / 10^12, 295241177677 / 10^12,
    955422758261 / 10^12, 955422758262 / 10^12,
    615386370179 / 10^12, 615386370180 / 10^12⟩

theorem triangleCapacityPoint_check : pointCheck triangleCapacityPoint = true := by
  native_decide

theorem threeGuardElevenPoint_check : pointCheck threeGuardElevenPoint = true := by
  native_decide

theorem threeGuardTenPoint_check : pointCheck threeGuardTenPoint = true := by
  native_decide

theorem fourGuardTenPoint_check : pointCheck fourGuardTenPoint = true := by
  native_decide

theorem singleCapacity_triangle :
    singleCapacity (2415 / 100000) < 33 / 100 := by
  simpa only [triangleCapacityPoint, Rat.cast_div, Rat.cast_ofNat] using
    (pointCheck_sound triangleCapacityPoint triangleCapacityPoint_check).2

theorem singleCapacity_threeGuardEleven :
    singleCapacity (585 / 10000) < 289 / 1000 := by
  simpa only [threeGuardElevenPoint, Rat.cast_div, Rat.cast_ofNat] using
    (pointCheck_sound threeGuardElevenPoint threeGuardElevenPoint_check).2

theorem singleCapacity_threeGuardTen :
    singleCapacity (9286 / 100000) < 219 / 1000 := by
  simpa only [threeGuardTenPoint, Rat.cast_div, Rat.cast_ofNat] using
    (pointCheck_sound threeGuardTenPoint threeGuardTenPoint_check).2

theorem singleCapacity_fourGuardTen :
    singleCapacity (954 / 10000) < 211 / 1000 := by
  simpa only [fourGuardTenPoint, Rat.cast_div, Rat.cast_ofNat] using
    (pointCheck_sound fourGuardTenPoint fourGuardTenPoint_check).2

theorem supportingRadius_zero : supportingRadius 0 = 1 - radiusMajorant := by
  simp only [supportingRadius, mul_zero, Real.cos_zero, Real.sin_zero,
    zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_sq_eq_abs,
    abs_of_pos radiusMajorant_pos]

theorem mergedCapacity_zero_lt : mergedCapacity 0 < 48 / 125 := by
  have hd : 0 < 1 - radiusMajorant := by
    have h := radiusMajorant_lt_one_third
    linarith
  have hx0 : 0 ≤ 2 * radiusMajorant / (1 - radiusMajorant) :=
    div_nonneg (mul_nonneg (by norm_num) radiusMajorant_pos.le) hd.le
  have hx1 : 2 * radiusMajorant / (1 - radiusMajorant) ≤ 1 :=
    two_radiusMajorant_quotient_lt_sin.le.trans (Real.sin_le_one _)
  have hangle : Real.pi * (48 / 125 : ℝ) ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> nlinarith [Real.pi_pos]
  have ha := (Real.arcsin_lt_iff_lt_sin
    (show 2 * radiusMajorant / (1 - radiusMajorant) ∈ Set.Icc (-1 : ℝ) 1 from
      ⟨by linarith, hx1⟩) hangle).mpr
    two_radiusMajorant_quotient_lt_sin
  rw [mergedCapacity, supportingRadius_zero]
  apply (div_lt_iff₀ Real.pi_pos).mpr
  nlinarith

end DiskCovering.N15.Lower.Classification
