module

public import DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch
public import DiskCovering.N27.Lower.Residual.BernsteinSeven

@[expose] public section

/-! A stronger CLOSED-domain quadratic support, keeping every original
constant and linear residual. The base pair retains the original endpoints,
weight, rational reference, displacement interval and trigonometric bounds.
Only its quadratic remainder coefficient is strengthened, by the maximum
of the old elementary minorant and an independently checked seventh-order
Bernstein minorant. No real-valued lower-bound premise is a data field.

The existing ElementaryPhaseBatch definitions and all older generated
certificates are unchanged. -/
namespace DiskCovering.N27.Lower.Residual.SeventhPhaseBatch

open scoped BigOperators
open DiskCovering.Exact.Interval DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.N27.Lower.Residual.MomentPhaseBatch

structure Pair (B : ℕ) where
  base : DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair B
  minorant7 : ℚ
  deriving DecidableEq, Repr

namespace Pair

def minorant {B : ℕ} (p : Pair B) : ℚ := max p.base.minorant p.minorant7
def quadratic {B : ℕ} (p : Pair B) : ℚ := p.base.weight*p.minorant
def constantLower {B : ℕ} (p : Pair B) (cap : ℚ) : ℚ :=
  p.base.energyBounds.lo+(scaleBounds p.base.linearBounds (p.base.constant cap)).lo+
    p.quadratic*(p.base.constant cap)^2
def linearLower {B : ℕ} (p : Pair B) (cap : ℚ) : ℚ :=
  -p.base.linearBounds.hi-2*p.quadratic*(p.base.constant cap)
def polynomial {B : ℕ} (p : Pair B) (cap : ℚ) : Polynomial B :=
  ⟨p.constantLower cap,
    (fun i => if p.base.inSegment i then p.linearLower cap else 0),
    (fun i j => if p.base.inSegment i ∧ p.base.inSegment j then p.quadratic else 0)⟩

def Valid {B : ℕ} (p : Pair B) (cap : ℚ) : Prop :=
  p.base.Valid cap ∧
    DiskCovering.N27.Lower.Residual.BernsteinSeven.check p.base.cosine p.base.sine p.base.shift p.minorant7=true

instance {B : ℕ} (p : Pair B) (cap : ℚ) : Decidable (p.Valid cap) := by
  unfold Valid
  infer_instance

noncomputable def energy {B : ℕ} (p : Pair B) (g : Fin B → ℝ) : ℝ := p.base.energy g

/-- The maximum of TWO proved lower bounds is still a lower bound.
Both inputs cover the entire original closed displacement interval. -/
theorem remainder_lower {B : ℕ} (p : Pair B) (cap : ℚ) (hp : p.Valid cap)
    {t : ℝ} (ht : Contains p.base.shift t) :
    (p.minorant : ℝ)*t^2 ≤ Energy.Analytic.AnchoredTaylor.remainder p.base.reference t := by
  by_cases h : p.minorant7 ≤ p.base.minorant
  · rw [minorant,max_eq_left h]
    exact p.base.remainder_lower cap hp.1 ht
  · have h' : p.base.minorant ≤ p.minorant7 := le_of_not_ge h
    rw [minorant,max_eq_right h']
    exact DiskCovering.N27.Lower.Residual.BernsteinSeven.check_sound p.base.cosine p.base.sine p.base.shift p.minorant7 hp.2
      (DiskCovering.Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ hp.1.2.2.2.2.2.2.1)
      (DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hp.1.2.2.2.2.2.2.2) ht

theorem polynomial_eval {B : ℕ} (p : Pair B) (cap : ℚ) (x : Fin B → ℝ) :
    (p.polynomial cap).eval x = (p.constantLower cap : ℝ)+
      (p.linearLower cap : ℝ)*p.base.segmentDeficit x+
        (p.quadratic : ℝ)*(p.base.segmentDeficit x)^2 := by
  have hlin : (∑ i, ((if p.base.inSegment i then p.linearLower cap else 0 : ℚ) : ℝ)*x i) =
      (p.linearLower cap : ℝ)*p.base.segmentDeficit x := by
    unfold ElementaryPhaseBatch.Pair.segmentDeficit
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : p.base.inSegment i <;> simp [hi]
  have hquad : (∑ i, ∑ j,
      ((if p.base.inSegment i ∧ p.base.inSegment j then p.quadratic else 0 : ℚ) : ℝ)*x i*x j) =
      (p.quadratic : ℝ)*(p.base.segmentDeficit x)^2 := by
    simp only [ElementaryPhaseBatch.Pair.segmentDeficit,pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : p.base.inSegment i <;> by_cases hj : p.base.inSegment j <;>
      simp [hi,hj,mul_assoc,mul_left_comm,mul_comm]
  exact congrArg₂ (fun a b => (p.constantLower cap : ℝ)+a+b) hlin hquad

/-- The complete polynomial support, including constant and linear
reference errors, on the one actual deficit vector. -/
theorem polynomial_lower {B : ℕ} (p : Pair B) (cap : ℚ) (hp : p.Valid cap)
    (g : Fin B → ℝ) (hg : DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.Domain cap g) :
    (p.polynomial cap).eval (fun i => (cap : ℝ)-g i) ≤ p.energy g := by
  let x : Fin B → ℝ := fun i => (cap : ℝ)-g i
  have hu : 0 ≤ p.base.segmentDeficit x := by
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : p.base.inSegment i
    · simpa only [ite_eq_left hi] using sub_nonneg.mpr (hg.1 i).2
    · simp only [ite_eq_right hi,le_refl]
  have hc := DiskCovering.Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ hp.1.2.2.2.2.2.2.1
  have hs := DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hp.1.2.2.2.2.2.2.2
  have he0 : (p.base.energyBounds.lo : ℝ) ≤
      2*(p.base.weight : ℝ)*(1-Real.cos (p.base.reference : ℝ)) := by
    have h := (scaleBounds_contains
      (subBounds_contains (pointBounds_contains 1) hc) (2*p.base.weight)).1
    simpa only [ElementaryPhaseBatch.Pair.energyBounds,Rat.cast_sub,Rat.cast_mul,Rat.cast_one,
      Rat.cast_ofNat,mul_assoc,mul_left_comm,mul_comm] using h
  have hL : Contains p.base.linearBounds
      (2*(p.base.weight : ℝ)*Real.sin (p.base.reference : ℝ)) := by
    have h := scaleBounds_contains hs (2*p.base.weight)
    simpa only [ElementaryPhaseBatch.Pair.linearBounds,Rat.cast_mul,Rat.cast_ofNat,
      mul_assoc,mul_left_comm,mul_comm] using h
  have hLC := (scaleBounds_contains hL (p.base.constant cap)).1
  have hLu := mul_le_mul_of_nonneg_right hL.2 hu
  have hm := mul_le_mul_of_nonneg_left
    (p.remainder_lower cap hp (p.base.displacement_bounds cap hp.1 g hg))
    (by exact_mod_cast hp.1.2.1 : (0 : ℝ) ≤ p.base.weight)
  have harg : (p.base.reference : ℝ)+p.base.displacement g =
      DiskCovering.Exact.Interval.GapAngleBox.segmentSumR g p.base.left.val p.base.right.val := by
    unfold ElementaryPhaseBatch.Pair.displacement
    ring
  rw [Energy.Analytic.AnchoredTaylor.remainder,harg,p.base.displacement_deficit cap g] at hm
  rw [p.polynomial_eval]
  dsimp only [x] at hu hLu
  simp only [constantLower,linearLower,quadratic,energy,ElementaryPhaseBatch.Pair.energy,
    Rat.cast_add,Rat.cast_sub,Rat.cast_neg,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  nlinarith only [hm,he0,hLC,hLu]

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
  ⟨∑ i, c.gapLowerPrice i*c.cap,fun i => c.gapUpperPrice i-c.gapLowerPrice i,fun _ _ => 0⟩
def polynomial {B e : ℕ} (c : Certificate B e) : Polynomial B :=
  c.pairPolynomial.sub c.gapPenalty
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
      simp only [gapPenalty,MomentPhaseBatch.Polynomial.eval,Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,
        Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [heq]
    exact Finset.sum_nonneg (fun i _ => add_nonneg
      (mul_nonneg (Rat.cast_nonneg.mpr (hv.2 i).1) (hg.1 i).1)
      (mul_nonneg (Rat.cast_nonneg.mpr (hv.2 i).2) (sub_nonneg.mpr (hg.1 i).2)))
  have heq : c.pairPolynomial.eval (fun i => (c.cap : ℝ)-g i) =
      ∑ i, ((c.pair i).polynomial c.cap).eval (fun j => (c.cap : ℝ)-g j) := by
    simp only [pairPolynomial,MomentPhaseBatch.Polynomial.eval_weightedSum,Rat.cast_one,one_mul]
  rw [←heq] at hp
  rw [polynomial,MomentPhaseBatch.Polynomial.eval_sub]
  exact (sub_le_self _ hpenalty).trans hp

@[no_expose, noinline] def checkFast {B e : ℕ} (c : Certificate B e) : Bool :=
  decide ((∀ i, (c.pair i).base.validCheckFast c.cap = true ∧
      DiskCovering.N27.Lower.Residual.BernsteinSeven.check (c.pair i).base.cosine (c.pair i).base.sine
        (c.pair i).base.shift (c.pair i).minorant7 = true) ∧
    (∀ i, 0 ≤ c.gapLowerPrice i ∧ 0 ≤ c.gapUpperPrice i))

theorem checkFast_eq {B e : ℕ} (c : Certificate B e) : c.checkFast = c.check := by
  unfold checkFast check DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Pair.Valid
  simp only [ElementaryPhaseBatch.Pair.validCheckFast_eq, decide_eq_true_eq]

@[csimp] theorem check_csimp : @check = @checkFast := by
  funext B e c
  exact (checkFast_eq c).symm

end Certificate

end DiskCovering.N27.Lower.Residual.SeventhPhaseBatch
