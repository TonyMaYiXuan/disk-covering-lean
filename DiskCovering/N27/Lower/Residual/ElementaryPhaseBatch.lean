module

public import DiskCovering.N27.Lower.Residual.DeficitPhaseBatch
public import DiskCovering.N27.Lower.Residual.B14Angle
public import DiskCovering.N27.Lower.Classification.NativeKernelBridge

@[expose] public section

/-! Full elementary Taylor support for arbitrary rational reference angles.
All pairs use one actual gap vector and its one deficit vector. References
need not form a closed reference circle: the complete linear term is kept.
The original physical weights will be bound by the physical consumer. -/
namespace DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch
open scoped BigOperators
open DiskCovering.Exact.Interval DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.N27.Lower.Residual.MomentPhaseBatch

def gapBox (B : ℕ) (cap : ℚ) : GapAngleBox B := ⟨fun _ => 0, fun _ => cap⟩

structure Pair (B : ℕ) where
  left : Fin B
  right : Fin B
  weight : ℚ
  reference : ℚ
  shift : Bounds
  cosine : Bounds
  sine : Bounds
  deriving DecidableEq, Repr

namespace Pair
def width {B : ℕ} (p : Pair B) : ℚ := max (-p.shift.lo) p.shift.hi
def segmentBounds {B : ℕ} (p : Pair B) (cap : ℚ) : ℚ × ℚ :=
  DiskCovering.Exact.Interval.GapAngleBox.pairSegmentBounds (gapBox B cap)
    (2*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.lo) (2*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.hi) p.left.val p.right.val
def inSegment {B : ℕ} (p : Pair B) (i : Fin B) : Prop :=
  p.left.val ≤ i.val ∧ i.val < p.right.val
instance {B : ℕ} (p : Pair B) (i : Fin B) : Decidable (p.inSegment i) := by
  unfold inSegment
  infer_instance
def constant {B : ℕ} (p : Pair B) (cap : ℚ) : ℚ :=
  DiskCovering.Exact.Interval.GapAngleBox.segmentSumQ (fun _ : Fin B => cap) p.left.val p.right.val-p.reference
def energyBounds {B : ℕ} (p : Pair B) : Bounds :=
  scaleBounds (subBounds (pointBounds 1) p.cosine) (2*p.weight)
def linearBounds {B : ℕ} (p : Pair B) : Bounds := scaleBounds p.sine (2*p.weight)
def sineCoefficient {B : ℕ} (p : Pair B) : ℚ :=
  if 0 ≤ p.sine.lo then -(p.sine.hi*p.shift.hi/3)
  else if p.sine.hi ≤ 0 then -(p.sine.lo*p.shift.lo/3)
  else -(absUpper p.sine*p.width/3)
def minorant {B : ℕ} (p : Pair B) : ℚ :=
  p.cosine.lo-max p.cosine.hi 0*p.width^2/12+p.sineCoefficient
def quadratic {B : ℕ} (p : Pair B) : ℚ := p.weight*p.minorant
def constantLower {B : ℕ} (p : Pair B) (cap : ℚ) : ℚ :=
  p.energyBounds.lo+(scaleBounds p.linearBounds (p.constant cap)).lo+p.quadratic*(p.constant cap)^2
def linearLower {B : ℕ} (p : Pair B) (cap : ℚ) : ℚ :=
  -p.linearBounds.hi-2*p.quadratic*(p.constant cap)
def polynomial {B : ℕ} (p : Pair B) (cap : ℚ) : Polynomial B :=
  ⟨p.constantLower cap,
    (fun i => if p.inSegment i then p.linearLower cap else 0),
    (fun i j => if p.inSegment i ∧ p.inSegment j then p.quadratic else 0)⟩
def Valid {B : ℕ} (p : Pair B) (cap : ℚ) : Prop :=
  p.left < p.right ∧ 0 ≤ p.weight ∧ p.shift.lo ≤ 0 ∧ 0 ≤ p.shift.hi ∧
    p.shift.lo ≤ (p.segmentBounds cap).1-p.reference ∧
    (p.segmentBounds cap).2-p.reference ≤ p.shift.hi ∧
    DiskCovering.Exact.Interval.RationalTrig.checkCosRadian p.reference p.cosine.lo p.cosine.hi=true ∧
    DiskCovering.Exact.Interval.RationalTrig.checkSinRadian p.reference p.sine.lo p.sine.hi=true
instance {B : ℕ} (p : Pair B) (cap : ℚ) : Decidable (p.Valid cap) := by
  unfold Valid
  infer_instance

noncomputable def displacement {B : ℕ} (p : Pair B) (g : Fin B → ℝ) : ℝ :=
  DiskCovering.Exact.Interval.GapAngleBox.segmentSumR g p.left.val p.right.val-(p.reference : ℝ)
noncomputable def segmentDeficit {B : ℕ} (p : Pair B) (x : Fin B → ℝ) : ℝ :=
  ∑ i, if p.inSegment i then x i else 0
noncomputable def energy {B : ℕ} (p : Pair B) (g : Fin B → ℝ) : ℝ :=
  2*(p.weight : ℝ)*(1-Real.cos (DiskCovering.Exact.Interval.GapAngleBox.segmentSumR g p.left.val p.right.val))

theorem displacement_bounds {B : ℕ} (p : Pair B) (cap : ℚ) (hp : p.Valid cap)
    (g : Fin B → ℝ) (hg : DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.Domain cap g) :
    Contains p.shift (p.displacement g) := by
  have hb : (gapBox B cap).Contains g := by
    simpa [DiskCovering.Exact.Interval.GapAngleBox.contains_iff, gapBox] using hg.1
  have hlo : ((2*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.lo : ℚ) : ℝ) ≤ ∑ i, g i := by
    rw [hg.2]
    push_cast
    linarith [DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains.1]
  have hhi : (∑ i, g i) ≤ ((2*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.hi : ℚ) : ℝ) := by
    rw [hg.2]
    push_cast
    linarith [DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains.2]
  have hs := DiskCovering.Exact.Interval.GapAngleBox.segment_bounds_of_box_sum (gapBox B cap)
    (2*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.lo) (2*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.hi)
    g p.left.val p.right.val hb hlo hhi
  have hl : (p.shift.lo : ℝ) ≤ ((p.segmentBounds cap).1 : ℝ)-(p.reference : ℝ) := by
    exact_mod_cast hp.2.2.2.2.1
  have hu : ((p.segmentBounds cap).2 : ℝ)-(p.reference : ℝ) ≤ (p.shift.hi : ℝ) := by
    exact_mod_cast hp.2.2.2.2.2.1
  change ((p.segmentBounds cap).1 : ℝ) ≤ _ ∧ _ ≤ ((p.segmentBounds cap).2 : ℝ) at hs
  constructor <;> dsimp [displacement] <;> linarith [hs.1, hs.2]

theorem displacement_abs {B : ℕ} (p : Pair B) {t : ℝ} (ht : Contains p.shift t) :
    |t| ≤ (p.width : ℝ) := by
  have hl : -p.width ≤ p.shift.lo := by
    dsimp [width]
    linarith [le_max_left (-p.shift.lo) p.shift.hi]
  exact DiskCovering.Exact.Interval.abs_le ht (by exact_mod_cast hl) (by exact_mod_cast le_max_right (-p.shift.lo) p.shift.hi)

theorem remainder_lower {B : ℕ} (p : Pair B) (cap : ℚ) (hp : p.Valid cap)
    {t : ℝ} (ht : Contains p.shift t) :
    (p.minorant : ℝ)*t^2 ≤ Energy.Analytic.AnchoredTaylor.remainder p.reference t := by
  have hc := DiskCovering.Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ hp.2.2.2.2.2.2.1
  have hs := DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hp.2.2.2.2.2.2.2
  have hT := p.displacement_abs ht
  have hcos := Energy.Analytic.AnchoredTaylor.cosine_scaled_lower hc.1 hc.2 hT
  have hlo : (p.shift.lo : ℝ) ≤ 0 := by exact_mod_cast hp.2.2.1
  have hhi : (0 : ℝ) ≤ p.shift.hi := by exact_mod_cast hp.2.2.2.1
  have hsin : (p.sineCoefficient : ℝ)*t^2 ≤ Real.sin (p.reference : ℝ)*(2*(Real.sin t-t)) := by
    unfold sineCoefficient
    split_ifs with hpos hneg
    · have hs0 : 0 ≤ Real.sin (p.reference : ℝ) :=
        (by exact_mod_cast hpos : (0 : ℝ) ≤ p.sine.lo).trans hs.1
      simpa only [Rat.cast_neg, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, neg_mul] using
        Energy.Analytic.AnchoredTaylor.sine_scaled_lower_nonneg hs0 hs.2 ht.1 ht.2 hlo hhi
    · have hs0 : Real.sin (p.reference : ℝ) ≤ 0 :=
        hs.2.trans (by exact_mod_cast hneg : (p.sine.hi : ℝ) ≤ 0)
      simpa only [Rat.cast_neg, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, neg_mul] using
        Energy.Analytic.AnchoredTaylor.sine_scaled_lower_nonpos hs0 hs.1 ht.1 ht.2 hlo hhi
    · have h := DiskCovering.N27.Lower.Residual.B14Angle.symmetric_sine_support hT (absUpper_sound hs)
      simpa only [Rat.cast_neg, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, neg_mul] using h
  rw [Energy.Analytic.AnchoredTaylor.remainder_identity]
  have hmax : ((max p.cosine.hi 0 : ℚ) : ℝ) = max (p.cosine.hi : ℝ) 0 := by
    by_cases h : p.cosine.hi ≤ 0
    · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
      norm_num
    · have h' : 0 ≤ p.cosine.hi := le_of_not_ge h
      rw [max_eq_left h', max_eq_left (by exact_mod_cast h')]
  simp only [minorant, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
    Rat.cast_pow, Rat.cast_ofNat, hmax]
  linarith

theorem polynomial_eval {B : ℕ} (p : Pair B) (cap : ℚ) (x : Fin B → ℝ) :
    (p.polynomial cap).eval x = (p.constantLower cap : ℝ)+
      (p.linearLower cap : ℝ)*p.segmentDeficit x+(p.quadratic : ℝ)*(p.segmentDeficit x)^2 := by
  have hlin : (∑ i, ((if p.inSegment i then p.linearLower cap else 0 : ℚ) : ℝ)*x i) =
      (p.linearLower cap : ℝ)*p.segmentDeficit x := by
    unfold segmentDeficit
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : p.inSegment i <;> simp [hi]
  have hquad : (∑ i, ∑ j, ((if p.inSegment i ∧ p.inSegment j then p.quadratic else 0 : ℚ) : ℝ)*x i*x j) =
      (p.quadratic : ℝ)*(p.segmentDeficit x)^2 := by
    simp only [segmentDeficit, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : p.inSegment i <;> by_cases hj : p.inSegment j <;>
      simp [hi, hj, mul_assoc, mul_comm (x i) (x j)]
  exact congrArg₂ (fun a b => (p.constantLower cap : ℝ)+a+b) hlin hquad

theorem displacement_deficit {B : ℕ} (p : Pair B) (cap : ℚ) (g : Fin B → ℝ) :
    p.displacement g = (p.constant cap : ℝ)-p.segmentDeficit (fun i => (cap : ℝ)-g i) := by
  unfold displacement constant DiskCovering.Exact.Interval.GapAngleBox.segmentSumQ DiskCovering.Exact.Interval.GapAngleBox.segmentSumR segmentDeficit
  push_cast
  simp only [apply_ite, Rat.cast_zero]
  have hid : (∑ i : Fin B, if p.inSegment i then (cap : ℝ) else 0)-
      (∑ i : Fin B, if p.inSegment i then (cap : ℝ)-g i else 0) =
        ∑ i : Fin B, if p.inSegment i then g i else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : p.inSegment i <;> simp [hi]
  change (∑ i : Fin B, if p.inSegment i then g i else 0)-(p.reference : ℝ) =
    ((∑ i : Fin B, if p.inSegment i then (cap : ℝ) else 0)-(p.reference : ℝ))-
      (∑ i : Fin B, if p.inSegment i then (cap : ℝ)-g i else 0)
  linarith

/-- Full quadratic lower bound, including every linear residual. -/
theorem polynomial_lower {B : ℕ} (p : Pair B) (cap : ℚ) (hp : p.Valid cap)
    (g : Fin B → ℝ) (hg : DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.Domain cap g) :
    (p.polynomial cap).eval (fun i => (cap : ℝ)-g i) ≤ p.energy g := by
  let x : Fin B → ℝ := fun i => (cap : ℝ)-g i
  have hu : 0 ≤ p.segmentDeficit x := by
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : p.inSegment i
    · simpa only [ite_eq_left hi] using sub_nonneg.mpr (hg.1 i).2
    · simp only [ite_eq_right hi, le_refl]
  have hc := DiskCovering.Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ hp.2.2.2.2.2.2.1
  have hs := DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hp.2.2.2.2.2.2.2
  have he0 : (p.energyBounds.lo : ℝ) ≤
      2*(p.weight : ℝ)*(1-Real.cos (p.reference : ℝ)) := by
    have h := (scaleBounds_contains (subBounds_contains (pointBounds_contains 1) hc) (2*p.weight)).1
    simpa only [energyBounds, Rat.cast_sub, Rat.cast_mul, Rat.cast_one,
      Rat.cast_ofNat, mul_assoc, mul_left_comm, mul_comm] using h
  have hL : Contains p.linearBounds (2*(p.weight : ℝ)*Real.sin (p.reference : ℝ)) := by
    have h := scaleBounds_contains hs (2*p.weight)
    simpa only [linearBounds, Rat.cast_mul, Rat.cast_ofNat,
      mul_assoc, mul_left_comm, mul_comm] using h
  have hLC := (scaleBounds_contains hL (p.constant cap)).1
  have hLu := mul_le_mul_of_nonneg_right hL.2 hu
  have hm := mul_le_mul_of_nonneg_left
    (p.remainder_lower cap hp (p.displacement_bounds cap hp g hg))
    (by exact_mod_cast hp.2.1 : (0 : ℝ) ≤ p.weight)
  have harg : (p.reference : ℝ)+p.displacement g =
      DiskCovering.Exact.Interval.GapAngleBox.segmentSumR g p.left.val p.right.val := by unfold displacement; ring
  rw [Energy.Analytic.AnchoredTaylor.remainder, harg, p.displacement_deficit cap g] at hm
  rw [p.polynomial_eval]
  dsimp only [x] at hu hLu
  simp only [constantLower, linearLower, quadratic, energy, Rat.cast_add,
    Rat.cast_sub, Rat.cast_neg, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
  nlinarith only [hm, he0, hLC, hLu]

@[no_expose, noinline] def validCheckFast {B : ℕ} (p : Pair B) (cap : ℚ) : Bool :=
  decide (p.left < p.right ∧ 0 ≤ p.weight ∧ p.shift.lo ≤ 0 ∧ 0 ≤ p.shift.hi ∧
    p.shift.lo ≤ (p.segmentBounds cap).1 - p.reference ∧
    (p.segmentBounds cap).2 - p.reference ≤ p.shift.hi) &&
  DiskCovering.N27.Lower.NativeKernel.checkCosRadian p.reference p.cosine.lo p.cosine.hi &&
  DiskCovering.N27.Lower.NativeKernel.checkSinRadian p.reference p.sine.lo p.sine.hi

theorem validCheckFast_eq {B : ℕ} (p : Pair B) (cap : ℚ) :
    p.validCheckFast cap = decide (p.Valid cap) := by
  rw [Bool.eq_iff_iff]
  unfold validCheckFast Valid
  rw [Classification.NativeKernelBridge.checkCosRadian_eq,
      Classification.NativeKernelBridge.checkSinRadian_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

end Pair

structure Certificate (B pairs : ℕ) where
  cap : ℚ
  pair : Fin pairs → Pair B
  gapLowerPrice : Fin B → ℚ
  gapUpperPrice : Fin B → ℚ

namespace Certificate
def pairPolynomial {B e : ℕ} (c : Certificate B e) : Polynomial B :=
  MomentPhaseBatch.Polynomial.weightedSum (fun _ => 1) (fun i => (c.pair i).polynomial c.cap)
def gapPenalty {B e : ℕ} (c : Certificate B e) : Polynomial B :=
  ⟨∑ i, c.gapLowerPrice i*c.cap, fun i => c.gapUpperPrice i-c.gapLowerPrice i, fun _ _ => 0⟩
def polynomial {B e : ℕ} (c : Certificate B e) : Polynomial B := c.pairPolynomial.sub c.gapPenalty
def check {B e : ℕ} (c : Certificate B e) : Bool :=
  decide ((∀ i, (c.pair i).Valid c.cap) ∧
    (∀ i, 0 ≤ c.gapLowerPrice i ∧ 0 ≤ c.gapUpperPrice i))
noncomputable def energy {B e : ℕ} (c : Certificate B e) (g : Fin B → ℝ) : ℝ :=
  ∑ i, (c.pair i).energy g

theorem check_sound {B e : ℕ} (c : Certificate B e) (hc : c.check=true)
    (g : Fin B → ℝ) (hg : DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.Domain c.cap g) :
    c.polynomial.eval (fun i => (c.cap : ℝ)-g i) ≤ c.energy g := by
  have hv : (∀ i, (c.pair i).Valid c.cap) ∧
      (∀ i, 0 ≤ c.gapLowerPrice i ∧ 0 ≤ c.gapUpperPrice i) := of_decide_eq_true hc
  have hp := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => (c.pair i).polynomial_lower c.cap (hv.1 i) g hg)
  have hpenalty : 0 ≤ c.gapPenalty.eval (fun i => (c.cap : ℝ)-g i) := by
    have heq : c.gapPenalty.eval (fun i => (c.cap : ℝ)-g i) =
        ∑ i, ((c.gapLowerPrice i : ℝ)*g i+
          (c.gapUpperPrice i : ℝ)*((c.cap : ℝ)-g i)) := by
      simp only [gapPenalty, MomentPhaseBatch.Polynomial.eval, Rat.cast_sum, Rat.cast_mul,
        Rat.cast_sub, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [heq]
    exact Finset.sum_nonneg (fun i _ => add_nonneg
      (mul_nonneg (Rat.cast_nonneg.mpr (hv.2 i).1) (hg.1 i).1)
      (mul_nonneg (Rat.cast_nonneg.mpr (hv.2 i).2) (sub_nonneg.mpr (hg.1 i).2)))
  have heq : c.pairPolynomial.eval (fun i => (c.cap : ℝ)-g i) =
      ∑ i, ((c.pair i).polynomial c.cap).eval (fun j => (c.cap : ℝ)-g j) := by
    simp only [pairPolynomial, MomentPhaseBatch.Polynomial.eval_weightedSum, Rat.cast_one, one_mul]
  rw [← heq] at hp
  rw [polynomial, MomentPhaseBatch.Polynomial.eval_sub]
  exact (sub_le_self _ hpenalty).trans hp

@[no_expose, noinline] def checkFast {B e : ℕ} (c : Certificate B e) : Bool :=
  decide ((∀ i, (c.pair i).validCheckFast c.cap = true) ∧
    (∀ i, 0 ≤ c.gapLowerPrice i ∧ 0 ≤ c.gapUpperPrice i))

theorem checkFast_eq {B e : ℕ} (c : Certificate B e) : c.checkFast = c.check := by
  unfold checkFast check
  simp only [DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.validCheckFast_eq, decide_eq_true_eq]

@[csimp] theorem check_csimp : @check = @checkFast := by
  funext B e c
  exact (checkFast_eq c).symm

end Certificate

end DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch
