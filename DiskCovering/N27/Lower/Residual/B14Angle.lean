module

public import DiskCovering.Energy.Analytic.AnchoredTaylor
public import DiskCovering.N27.Root.Constants
public import DiskCovering.Exact.Interval.GapAngleBox
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-!
Whole-domain deficit-simplex bound for the B14 nine-shell networks.

Every pair uses the SAME fourteen gap variables.  Rational tangent angles
are discovery data only: they need not close up or be stationary.  The full
linear term is paid on the common deficit simplex.  Negative quadratic
terms are paid on their full displacement intervals.  The certificate has
no real-valued fields and contains no geometric or lower-bound assumptions.
-/
namespace DiskCovering.N27.Lower.Residual.B14Angle
open DiskCovering.N27.Root (upperRadiusQ upperRadius)

open scoped BigOperators
open Exact.Interval DiskCovering.Exact

def cap : ℚ := 465791 / 1000000
def piLo : ℚ := 314159265358979323846 / 10^20
def piHi : ℚ := 314159265358979323847 / 10^20
def box : GapAngleBox 14 := ⟨fun _ => 0, fun _ => cap⟩

theorem pi_bounds : (piLo : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piHi : ℝ) := by
  constructor
  · have h := Real.pi_gt_d20
    norm_num [piLo] at ⊢
    linarith
  · have h := Real.pi_lt_d20
    norm_num [piHi] at ⊢
    linarith

noncomputable def Domain (g : Fin 14 → ℝ) : Prop :=
  (∀ i, 0 ≤ g i ∧ g i ≤ (cap : ℝ)) ∧ ∑ i, g i = 2 * Real.pi

noncomputable def angles (g : Fin 14 → ℝ) (i : Fin 14) : ℝ :=
  Exact.Interval.GapAngleBox.segmentSumR g 0 i.val

structure Pair where
  left : Fin 14
  right : Fin 14
  weight : ℚ
  reference : ℚ
  shift : Bounds
  cosine : Bounds
  sine : Bounds
  deriving DecidableEq, Repr

namespace Pair

def width (p : Pair) : ℚ := max (-p.shift.lo) p.shift.hi

def segmentBounds (p : Pair) : ℚ × ℚ :=
  Exact.Interval.GapAngleBox.pairSegmentBounds box (2*piLo) (2*piHi) p.left.val p.right.val

def coefficient (p : Pair) : ℚ :=
  p.cosine.lo - max p.cosine.hi 0 * p.width^2 / 12 -
    absUpper p.sine * p.width / 3

def penalty (p : Pair) : ℚ := min (p.weight * p.coefficient) 0 * p.width^2

def constant (p : Pair) : ℚ :=
  Exact.Interval.GapAngleBox.segmentSumQ (fun _ : Fin 14 => cap) p.left.val p.right.val - p.reference

def inSegment (p : Pair) (i : Fin 14) : Prop :=
  p.left.val ≤ i.val ∧ i.val < p.right.val

instance (p : Pair) (i : Fin 14) : Decidable (p.inSegment i) := by
  unfold inSegment
  infer_instance

def Valid (p : Pair) : Prop :=
  p.left < p.right ∧ 0 ≤ p.weight ∧ p.shift.lo ≤ 0 ∧ 0 ≤ p.shift.hi ∧
  p.shift.lo ≤ p.segmentBounds.1 - p.reference ∧
  p.segmentBounds.2 - p.reference ≤ p.shift.hi ∧
  Exact.Interval.RationalTrig.checkCosRadian p.reference p.cosine.lo p.cosine.hi = true ∧
  Exact.Interval.RationalTrig.checkSinRadian p.reference p.sine.lo p.sine.hi = true

instance (p : Pair) : Decidable p.Valid := by
  unfold Valid
  infer_instance

def energyBounds (p : Pair) : Bounds :=
  scaleBounds (subBounds (pointBounds 1) p.cosine) (2*p.weight)

def linearBounds (p : Pair) : Bounds := scaleBounds p.sine (2*p.weight)

end Pair

structure Certificate where
  pairs : Fin 91 → Pair
  price : ℚ

def sumBounds {n : ℕ} (b : Fin n → Bounds) : Bounds :=
  ⟨∑ i, (b i).lo, ∑ i, (b i).hi⟩

def energyBounds (d : Certificate) : Bounds := sumBounds fun e => (d.pairs e).energyBounds

def constantBounds (d : Certificate) : Bounds :=
  sumBounds fun e => scaleBounds (d.pairs e).linearBounds (d.pairs e).constant

def deficitCoefficientBounds (d : Certificate) (i : Fin 14) : Bounds :=
  sumBounds fun e => if (d.pairs e).inSegment i then
    negBounds (d.pairs e).linearBounds else pointBounds 0

def deficitBounds : Bounds := ⟨14*cap-2*piHi, 14*cap-2*piLo⟩

def lower (d : Certificate) : ℚ :=
  (energyBounds d).lo + (constantBounds d).lo +
    (scaleBounds deficitBounds d.price).lo + ∑ e, (d.pairs e).penalty

def check (d : Certificate) : Bool :=
  decide ((∀ e, (d.pairs e).Valid) ∧
    (∀ i, d.price ≤ (deficitCoefficientBounds d i).lo) ∧
    upperRadiusQ^2 < lower d)

noncomputable section

def displacement (p : Pair) (g : Fin 14 → ℝ) : ℝ :=
  Exact.Interval.GapAngleBox.segmentSumR g p.left.val p.right.val - (p.reference : ℝ)

def deficit (g : Fin 14 → ℝ) (i : Fin 14) : ℝ := (cap : ℝ) - g i

def linear (p : Pair) : ℝ := 2 * (p.weight : ℝ) * Real.sin (p.reference : ℝ)

def deficitCoefficient (d : Certificate) (i : Fin 14) : ℝ :=
  ∑ e, if (d.pairs e).inSegment i then -linear (d.pairs e) else 0

def energy (d : Certificate) (g : Fin 14 → ℝ) : ℝ :=
  ∑ e, 2*(d.pairs e).weight *
    (1-Real.cos (Exact.Interval.GapAngleBox.segmentSumR g (d.pairs e).left.val (d.pairs e).right.val))

theorem sumBounds_sound {n : ℕ} (b : Fin n → Bounds) (x : Fin n → ℝ)
    (h : ∀ i, Contains (b i) (x i)) : Contains (sumBounds b) (∑ i, x i) := by
  constructor
  · simpa only [sumBounds, Rat.cast_sum] using Finset.sum_le_sum (fun i _ => (h i).1)
  · simpa only [sumBounds, Rat.cast_sum] using Finset.sum_le_sum (fun i _ => (h i).2)

theorem angles_sub {g : Fin 14 → ℝ} {i j : Fin 14} (hij : i < j) :
    angles g j - angles g i = Exact.Interval.GapAngleBox.segmentSumR g i.val j.val := by
  unfold angles Exact.Interval.GapAngleBox.segmentSumR
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change (if 0 ≤ k.val ∧ k.val < j.val then g k else 0) -
      (if 0 ≤ k.val ∧ k.val < i.val then g k else 0) =
    (if i.val ≤ k.val ∧ k.val < j.val then g k else 0)
  have hij' : i.val < j.val := hij
  by_cases hi : k.val < i.val
  · have hj : k.val < j.val := lt_trans hi hij'
    have hn : ¬ i.val ≤ k.val := by omega
    simp [hi, hj, hn]
  · by_cases hj : k.val < j.val
    · have hik : i.val ≤ k.val := by omega
      simp [hi, hj, hik]
    · simp [hi, hj]

theorem displacement_bounds (p : Pair) (hp : p.Valid) (g : Fin 14 → ℝ)
    (hg : Domain g) : Contains p.shift (displacement p g) := by
  have hb : box.Contains g := by
    simpa [Exact.Interval.GapAngleBox.contains_iff, box] using hg.1
  have hlo : ((2*piLo : ℚ) : ℝ) ≤ ∑ i, g i := by
    rw [hg.2]
    push_cast
    linarith [pi_bounds.1]
  have hhi : (∑ i, g i) ≤ ((2*piHi : ℚ) : ℝ) := by
    rw [hg.2]
    push_cast
    linarith [pi_bounds.2]
  have hs := Exact.Interval.GapAngleBox.segment_bounds_of_box_sum box (2*piLo) (2*piHi)
    g p.left.val p.right.val hb hlo hhi
  have hl : (p.shift.lo : ℝ) ≤ (p.segmentBounds.1 : ℝ) - p.reference := by
    exact_mod_cast hp.2.2.2.2.1
  have hu : (p.segmentBounds.2 : ℝ) - p.reference ≤ (p.shift.hi : ℝ) := by
    exact_mod_cast hp.2.2.2.2.2.1
  change (p.segmentBounds.1 : ℝ) ≤ _ ∧ _ ≤ (p.segmentBounds.2 : ℝ) at hs
  constructor <;> dsimp [displacement] <;> linarith [hs.1, hs.2]

theorem displacement_abs_le (p : Pair) {t : ℝ} (ht : Contains p.shift t) :
    |t| ≤ (p.width : ℝ) := by
  have hl : -p.width ≤ p.shift.lo := by
    dsimp [Pair.width]
    linarith [le_max_left (-p.shift.lo) p.shift.hi]
  have hu : p.shift.hi ≤ p.width := le_max_right _ _
  exact Exact.Interval.abs_le ht (by exact_mod_cast hl) (by exact_mod_cast hu)

/-- The symmetric sine remainder loses only a scalar payment.  It does not
assume a sign for the actual sine or discard a nonzero linear term. -/
theorem symmetric_sine_support {a t T S : ℝ}
    (hT : |t| ≤ T) (hS : |Real.sin a| ≤ S) :
    -(S*T/3)*t^2 ≤ Real.sin a * (2*(Real.sin t-t)) := by
  have hT0 : 0 ≤ T := (abs_nonneg t).trans hT
  have hS0 : 0 ≤ S := (abs_nonneg _).trans hS
  have he := Energy.Analytic.AnchoredTaylor.sine_linear_error t
  have htp : |t|^3 ≤ T*t^2 := by
    calc
      |t|^3 = |t| * t^2 := by rw [pow_succ, sq_abs]; ring
      _ ≤ T*t^2 := mul_le_mul_of_nonneg_right hT (sq_nonneg t)
  have hprod := mul_le_mul hS he (abs_nonneg (Real.sin t-t)) hS0
  have hbound : |Real.sin a*(2*(Real.sin t-t))| ≤ S*T*t^2/3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hm := mul_le_mul_of_nonneg_left htp hS0
    nlinarith
  have hlo := (_root_.abs_le.mp hbound).1
  nlinarith

theorem pair_penalty (p : Pair) (hp : p.Valid) {t : ℝ}
    (ht : Contains p.shift t) :
    (p.penalty : ℝ) ≤ (p.weight : ℝ) * Energy.Analytic.AnchoredTaylor.remainder p.reference t := by
  have hc := Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ hp.2.2.2.2.2.2.1
  have hs := Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hp.2.2.2.2.2.2.2
  have hT := displacement_abs_le p ht
  have hS := absUpper_sound hs
  have hcos := Energy.Analytic.AnchoredTaylor.cosine_scaled_lower hc.1 hc.2 hT
  have hsin := symmetric_sine_support hT hS
  have hminor : (p.coefficient : ℝ)*t^2 ≤ Energy.Analytic.AnchoredTaylor.remainder p.reference t := by
    rw [Energy.Analytic.AnchoredTaylor.remainder_identity]
    have hmax : ((max p.cosine.hi 0 : ℚ) : ℝ) = max (p.cosine.hi : ℝ) 0 := by
      by_cases hc0 : p.cosine.hi ≤ 0
      · rw [max_eq_right hc0, max_eq_right (by exact_mod_cast hc0)]
        norm_num
      · have hc0' : 0 ≤ p.cosine.hi := le_of_not_ge hc0
        rw [max_eq_left hc0', max_eq_left (by exact_mod_cast hc0')]
    simp only [Pair.coefficient, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
      Rat.cast_pow, Rat.cast_ofNat, hmax]
    linarith
  have hk : (0 : ℝ) ≤ p.weight := by exact_mod_cast hp.2.1
  have hweighted := mul_le_mul_of_nonneg_left hminor hk
  have hT0 : (0 : ℝ) ≤ p.width := (abs_nonneg t).trans hT
  have ht2 : t^2 ≤ (p.width : ℝ)^2 := by
    nlinarith [sq_abs t, mul_nonneg (sub_nonneg.mpr hT) (add_nonneg hT0 (abs_nonneg t))]
  by_cases hm : 0 ≤ p.weight*p.coefficient
  · have hmR : (0 : ℝ) ≤ (p.weight : ℝ)*(p.coefficient : ℝ) := by exact_mod_cast hm
    have hn := mul_nonneg hmR (sq_nonneg t)
    have hp0 : p.penalty = 0 := by simp [Pair.penalty, min_eq_right hm]
    rw [hp0, Rat.cast_zero]
    nlinarith
  · have hmQ : p.weight*p.coefficient ≤ 0 := le_of_not_ge hm
    have hmR : (p.weight : ℝ)*(p.coefficient : ℝ) ≤ 0 := by exact_mod_cast hmQ
    have hpay := mul_le_mul_of_nonpos_left ht2 hmR
    have hp0 : p.penalty = p.weight*p.coefficient*p.width^2 := by
      simp [Pair.penalty, min_eq_left hmQ]
    rw [hp0, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow]
    nlinarith

theorem linear_enclosed (p : Pair) (hp : p.Valid) :
    Contains p.linearBounds (linear p) := by
  have hs := Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hp.2.2.2.2.2.2.2
  have h := scaleBounds_contains hs (2*p.weight)
  simpa only [Pair.linearBounds, linear, Rat.cast_mul, Rat.cast_ofNat,
    mul_assoc, mul_left_comm, mul_comm] using h

theorem reference_energy_enclosed (p : Pair) (hp : p.Valid) :
    Contains p.energyBounds (2*(p.weight : ℝ)*(1-Real.cos (p.reference : ℝ))) := by
  have hc := Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ hp.2.2.2.2.2.2.1
  have h := scaleBounds_contains (subBounds_contains (pointBounds_contains 1) hc) (2*p.weight)
  simpa only [Pair.energyBounds, Rat.cast_sub, Rat.cast_mul, Rat.cast_one,
    Rat.cast_ofNat, mul_assoc, mul_left_comm, mul_comm] using h

theorem displacement_deficit (p : Pair) (g : Fin 14 → ℝ) :
    displacement p g = (p.constant : ℝ) -
      ∑ i : Fin 14, if p.inSegment i then deficit g i else 0 := by
  unfold displacement Pair.constant Exact.Interval.GapAngleBox.segmentSumQ Exact.Interval.GapAngleBox.segmentSumR
  push_cast
  simp only [apply_ite, Rat.cast_zero]
  have hid : (∑ i : Fin 14, if p.inSegment i then (cap : ℝ) else 0) -
      (∑ i : Fin 14, if p.inSegment i then deficit g i else 0) =
      ∑ i : Fin 14, if p.inSegment i then g i else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : p.inSegment i <;> simp [hi, deficit]
  change (∑ i : Fin 14, if p.inSegment i then g i else 0) - (p.reference : ℝ) =
    ((∑ i : Fin 14, if p.inSegment i then (cap : ℝ) else 0) - (p.reference : ℝ)) -
      ∑ i : Fin 14, if p.inSegment i then deficit g i else 0
  linarith

theorem linear_identity (d : Certificate) (g : Fin 14 → ℝ) :
    (∑ e, linear (d.pairs e)*displacement (d.pairs e) g) =
      (∑ e, linear (d.pairs e)*(d.pairs e).constant) +
        ∑ i, deficitCoefficient d i * deficit g i := by
  simp_rw [displacement_deficit, mul_sub, Finset.mul_sum]
  rw [Finset.sum_sub_distrib]
  have he : (∑ e, ∑ i : Fin 14,
      linear (d.pairs e)*(if (d.pairs e).inSegment i then deficit g i else 0)) =
      -(∑ i, deficitCoefficient d i*deficit g i) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [deficitCoefficient, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hi : (d.pairs e).inSegment i <;> simp [hi]
  rw [he]
  ring

theorem deficit_sum_enclosed (g : Fin 14 → ℝ) (hg : Domain g) :
    Contains deficitBounds (∑ i, deficit g i) := by
  have hs : (∑ i, deficit g i) = 14*(cap : ℝ)-2*Real.pi := by
    simp [deficit, Finset.sum_sub_distrib, hg.2]
  rw [hs]
  constructor <;> dsimp [deficitBounds] <;> push_cast <;>
    linarith [pi_bounds.1, pi_bounds.2]

theorem continuous_lower (d : Certificate)
    (hvalid : ∀ e, (d.pairs e).Valid)
    (hprice : ∀ i, d.price ≤ (deficitCoefficientBounds d i).lo)
    (g : Fin 14 → ℝ) (hg : Domain g) : (lower d : ℝ) ≤ energy d g := by
  have he0 := (sumBounds_sound (fun e => (d.pairs e).energyBounds)
    (fun e => 2*(d.pairs e).weight*(1-Real.cos (d.pairs e).reference))
    (fun e => reference_energy_enclosed _ (hvalid e))).1
  have hconst := (sumBounds_sound
    (fun e => scaleBounds (d.pairs e).linearBounds (d.pairs e).constant)
    (fun e => linear (d.pairs e)*(d.pairs e).constant)
    (fun e => scaleBounds_contains (linear_enclosed _ (hvalid e)) _)).1
  have hcoef (i : Fin 14) : Contains (deficitCoefficientBounds d i) (deficitCoefficient d i) := by
    apply sumBounds_sound
    intro e
    by_cases hi : (d.pairs e).inSegment i
    · simpa only [ite_eq_left hi] using negBounds_contains (linear_enclosed _ (hvalid e))
    · simpa only [ite_eq_right hi, Rat.cast_zero] using pointBounds_contains (0 : ℚ)
  have hpriced : (d.price : ℝ)*(∑ i, deficit g i) ≤
      ∑ i, deficitCoefficient d i*deficit g i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : (d.price : ℝ) ≤ deficitCoefficient d i :=
      (by exact_mod_cast hprice i : (d.price : ℝ) ≤ (deficitCoefficientBounds d i).lo).trans
        (hcoef i).1
    exact mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr (hg.1 i).2)
  have htotal := (scaleBounds_contains (deficit_sum_enclosed g hg) d.price).1
  have hp (e : Fin 91) :
      2*(d.pairs e).weight*(1-Real.cos (d.pairs e).reference) +
        linear (d.pairs e)*displacement (d.pairs e) g + (d.pairs e).penalty ≤
        2*(d.pairs e).weight*
          (1-Real.cos (Exact.Interval.GapAngleBox.segmentSumR g (d.pairs e).left.val (d.pairs e).right.val)) := by
    have h := pair_penalty (d.pairs e) (hvalid e)
      (displacement_bounds (d.pairs e) (hvalid e) g hg)
    have ha : ((d.pairs e).reference : ℝ)+displacement (d.pairs e) g =
        Exact.Interval.GapAngleBox.segmentSumR g (d.pairs e).left.val (d.pairs e).right.val := by
      unfold displacement
      ring
    unfold Energy.Analytic.AnchoredTaylor.remainder at h
    rw [ha] at h
    dsimp [linear]
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (e : Fin 91) _ => hp e)
  simp only [Finset.sum_add_distrib, linear_identity] at hsum
  change _ ≤ energy d g at hsum
  change ((energyBounds d).lo : ℝ) ≤ _ at he0
  change ((constantBounds d).lo : ℝ) ≤ _ at hconst
  simp only [lower, Rat.cast_add, Rat.cast_sum]
  nlinarith

theorem check_sound (d : Certificate) (h : check d = true)
    (g : Fin 14 → ℝ) (hg : Domain g) : upperRadius^2 < energy d g := by
  have hh : (∀ e, (d.pairs e).Valid) ∧
      (∀ i, d.price ≤ (deficitCoefficientBounds d i).lo) ∧
      upperRadiusQ^2 < lower d := of_decide_eq_true h
  have hl : upperRadius^2 < (lower d : ℝ) := by
    unfold upperRadius
    exact_mod_cast hh.2.2
  exact hl.trans_le (continuous_lower d hh.1 hh.2.1 g hg)

end
end DiskCovering.N27.Lower.Residual.B14Angle
