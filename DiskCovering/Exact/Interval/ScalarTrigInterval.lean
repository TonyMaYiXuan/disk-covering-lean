module

public import DiskCovering.Exact.Interval.Interval
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
It adds only semantic bridges on the existing Interval.Bounds representation.
Rational sine/cosine checks reuse the maintained RationalTrigBounds checker;
arcsine bounds use inverse monotonicity, never an unproved atan or pi oracle.
-/

namespace DiskCovering.Exact.Interval.ScalarTrigInterval



def piBounds : Bounds :=
  ⟨314159265358979323846 / 10^20, 314159265358979323847 / 10^20⟩

theorem pi_contains : Contains piBounds Real.pi := by
  constructor
  · have h := Real.pi_gt_d20
    norm_num [piBounds] at h ⊢
    exact h.le
  · have h := Real.pi_lt_d20
    norm_num [piBounds] at h ⊢
    exact h.le

/-- Fixed rational interval certificates imply a strict real sign. -/
theorem positive {a : Bounds} {x : ℝ} (ha : 0 < a.lo)
    (hx : Contains a x) : 0 < x := by
  have h : (0 : ℝ) < a.lo := by exact_mod_cast ha
  exact h.trans_le hx.1

/-- Certified rational midpoint evaluation plus the global sine Lipschitz
bound. The input interval is checked against [q-e,q+e] using rational order. -/
theorem sin_contains {a b : Bounds} {x : ℝ} (q e lo hi : ℚ)
    (hc : DiskCovering.Exact.Interval.RationalTrig.checkSinRadian q lo hi = true)
    (ha : q-e ≤ a.lo ∧ a.hi ≤ q+e)
    (hb : b.lo ≤ lo-e ∧ hi+e ≤ b.hi)
    (hx : Contains a x) : Contains b (Real.sin x) := by
  have hs := DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound q lo hi hc
  have haR : (q : ℝ)-e ≤ (a.lo : ℝ) ∧
      (a.hi : ℝ) ≤ (q : ℝ)+e := by exact_mod_cast ha
  have hbR : (b.lo : ℝ) ≤ (lo : ℝ)-e ∧
      (hi : ℝ)+e ≤ (b.hi : ℝ) := by exact_mod_cast hb
  have hd : |x-(q : ℝ)| ≤ (e : ℝ) :=
    _root_.abs_le.mpr ⟨by linarith [hx.1, haR.1], by linarith [hx.2, haR.2]⟩
  have hlip := (Real.abs_sin_sub_sin_le x (q : ℝ)).trans hd
  have hlo := (_root_.abs_le.mp hlip).1
  have hhi := (_root_.abs_le.mp hlip).2
  constructor <;> linarith [hs.1, hs.2, hbR.1, hbR.2]

/-- The corresponding cosine bridge uses exactly the same interval contract. -/
theorem cos_contains {a b : Bounds} {x : ℝ} (q e lo hi : ℚ)
    (hc : DiskCovering.Exact.Interval.RationalTrig.checkCosRadian q lo hi = true)
    (ha : q-e ≤ a.lo ∧ a.hi ≤ q+e)
    (hb : b.lo ≤ lo-e ∧ hi+e ≤ b.hi)
    (hx : Contains a x) : Contains b (Real.cos x) := by
  have hs := DiskCovering.Exact.Interval.RationalTrig.cosRadianBounds_sound q lo hi hc
  have haR : (q : ℝ)-e ≤ (a.lo : ℝ) ∧
      (a.hi : ℝ) ≤ (q : ℝ)+e := by exact_mod_cast ha
  have hbR : (b.lo : ℝ) ≤ (lo : ℝ)-e ∧
      (hi : ℝ)+e ≤ (b.hi : ℝ) := by exact_mod_cast hb
  have hd : |x-(q : ℝ)| ≤ (e : ℝ) :=
    _root_.abs_le.mpr ⟨by linarith [hx.1, haR.1], by linarith [hx.2, haR.2]⟩
  have hlip := (Real.abs_cos_sub_cos_le x (q : ℝ)).trans hd
  have hlo := (_root_.abs_le.mp hlip).1
  have hhi := (_root_.abs_le.mp hlip).2
  constructor <;> linarith [hs.1, hs.2, hbR.1, hbR.2]

/-- For positive angles below 3/2, two exact rational sine checks enclose
arcsin(x). All four rational sine endpoints are checked; only the upper value
at the lower angle and lower value at the upper angle are used for inversion. -/
theorem arcsin_contains {a b : Bounds} {x : ℝ}
    (loSinLo loSinHi hiSinLo hiSinHi : ℚ)
    (hlo : DiskCovering.Exact.Interval.RationalTrig.checkSinRadian b.lo loSinLo loSinHi = true)
    (hhi : DiskCovering.Exact.Interval.RationalTrig.checkSinRadian b.hi hiSinLo hiSinHi = true)
    (hcheck : -1 ≤ a.lo ∧ a.hi ≤ 1 ∧ 0 ≤ b.lo ∧ b.lo ≤ b.hi ∧ b.hi ≤ 3/2 ∧
      loSinHi ≤ a.lo ∧ a.hi ≤ hiSinLo)
    (hx : Contains a x) : Contains b (Real.arcsin x) := by
  obtain ⟨ha0,ha1,hb0,hbOrder,hb1,hsl,hsh⟩ := hcheck
  have ha0R : (-1 : ℝ) ≤ a.lo := by exact_mod_cast ha0
  have ha1R : (a.hi : ℝ) ≤ 1 := by exact_mod_cast ha1
  have hb0R : (0 : ℝ) ≤ b.lo := by exact_mod_cast hb0
  have hbOrderR : (b.lo : ℝ) ≤ b.hi := by exact_mod_cast hbOrder
  have hb1R : (b.hi : ℝ) ≤ 3/2 := by
    have hq : (2 : ℚ) * b.hi ≤ 3 := by linarith [hb1]
    have hr : (2 : ℝ) * (b.hi : ℝ) ≤ 3 := by exact_mod_cast hq
    linarith
  have hsinlo := (DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound b.lo
    loSinLo loSinHi hlo).2
  have hsinhi := (DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound b.hi
    hiSinLo hiSinHi hhi).1
  have hslR : (loSinHi : ℝ) ≤ a.lo := by exact_mod_cast hsl
  have hshR : (a.hi : ℝ) ≤ hiSinLo := by exact_mod_cast hsh
  have hxDom : x ∈ Set.Icc (-1) 1 :=
    ⟨ha0R.trans hx.1, hx.2.trans ha1R⟩
  have bloDom : (b.lo : ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have bhiDom : (b.hi : ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  exact ⟨(Real.le_arcsin_iff_sin_le bloDom hxDom).2
      (hsinlo.trans (hslR.trans hx.1)),
    (Real.arcsin_le_iff_le_sin hxDom bhiDom).2
      (hx.2.trans (hshR.trans hsinhi))⟩

end DiskCovering.Exact.Interval.ScalarTrigInterval
