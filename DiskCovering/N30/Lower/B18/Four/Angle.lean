module

public import DiskCovering.N30.Lower.B18.Four.Price
public import DiskCovering.Energy.Simplex.CappedLinearBudget
meta import DiskCovering.N30.Lower.B18.Four.Price
meta import DiskCovering.Energy.Simplex.CappedLinearBudget

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Four.B18Actual.FourAngle
open Energy.Graph (weightedEnergy)

open DiskCovering.Energy Energy.Graph DiskCovering.N30.Lower.B18.Four.B18Actual.FourPrice
open scoped BigOperators

def gapCap : ℚ := 7/100
def cutCap : ℚ := 228/1000
def limitRadius : ℚ := 218039432/10^9

/-- Coefficient of one original switch gap in the forward arc. -/
def useGap (a : Nat) (i : Fin 18) : ℚ :=
  if (i.val + 18 - first a) % 18 < steps a then 1 else 0

noncomputable def angle (a : Nat) (g : Fin 18 → ℝ) : ℝ :=
  ∑ i, (useGap a i : ℝ) * g i

def cut (k : Bank) := (DiskCovering.N30.Lower.B18.Four.B18Actual.FourData.packet k).cut
def bit (b : Bool) : ℚ := if b then 1 else 0

def boxFee (k : Bank) (a : Nat) (sign : ℚ) (pay carry : Bool) (i : Fin 18) : ℚ :=
  sign * useGap a i - bit pay * useGap (cut k) i + bit carry

def boxUpper (k : Bank) (a : Nat) (sign : ℚ) (pay carry : Bool) : ℚ :=
  bit pay * cutCap - bit carry + gapCap * ∑ i, max (boxFee k a sign pay carry i) 0

theorem all_boxes : ∀ (k : Bank) (i : Chords k),
    (∃ p t : Bool, boxUpper k (term k i).arc 1 p t ≤ turn (term k i).upperTick) ∧
    (∃ p t : Bool, boxUpper k (term k i).arc (-1) p t ≤ -turn (term k i).lowerTick) := by
  native_decide

private theorem dot_sub (a b : Fin 18 → ℚ) (s t : ℚ) (g : Fin 18 → ℝ) :
    (∑ i, ((s * a i - t * b i : ℚ) : ℝ) * g i) =
      (s : ℝ) * (∑ i, (a i : ℝ) * g i) - (t : ℝ) * (∑ i, (b i : ℝ) * g i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem box_upper (k : Bank) (a : Nat) (sign : ℚ) (pay carry : Bool) (g : Fin 18 → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hG : ∀ i, g i ≤ (gapCap : ℝ)) (total : ∑ i, g i = 1)
    (physicalCut : angle (cut k) g ≤ (cutCap : ℝ)) :
    (sign : ℝ) * angle a g ≤ (boxUpper k a sign pay carry : ℝ) := by
  let c := fun i => sign * useGap a i - bit pay * useGap (cut k) i
  have h := Energy.Simplex.CappedLinearBudget.threshold_upper (fun i => (c i : ℝ)) g
    (gapCap : ℝ) (-(bit carry : ℝ)) hg hG total
  unfold Energy.Simplex.CappedLinearBudget.linear Energy.Simplex.CappedLinearBudget.thresholdUpper at h
  rw [show (∑ i, (c i : ℝ) * g i) = (sign : ℝ) * angle a g -
    (bit pay : ℝ) * angle (cut k) g from dot_sub _ _ _ _ _] at h
  have coeff (i : Fin 18) : (c i : ℝ) - -(bit carry : ℝ) =
      (boxFee k a sign pay carry i : ℝ) := by
    simp [c, boxFee]
  simp_rw [coeff] at h
  have nonneg : (0 : ℝ) ≤ (bit pay : ℝ) := by cases pay <;> norm_num [bit]
  have paid := mul_le_mul_of_nonneg_left physicalCut nonneg
  unfold boxUpper
  push_cast
  linarith only [h, paid]

theorem inside (k : Bank) (i : Chords k) (g : Fin 18 → ℝ)
    (hg : ∀ j, 0 ≤ g j) (hG : ∀ j, g j ≤ (gapCap : ℝ)) (total : ∑ j, g j = 1)
    (physicalCut : angle (cut k) g ≤ (cutCap : ℝ)) :
    (turn (term k i).lowerTick : ℝ) ≤ angle (term k i).arc g ∧
      angle (term k i).arc g ≤ (turn (term k i).upperTick : ℝ) := by
  obtain ⟨⟨p, t, upper⟩, ⟨q, u, lower⟩⟩ := all_boxes k i
  have hi := (box_upper k _ 1 p t g hg hG total physicalCut).trans (Rat.cast_le.mpr upper)
  have lo := (box_upper k _ (-1) q u g hg hG total physicalCut).trans (Rat.cast_le.mpr lower)
  norm_num only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hi lo
  exact ⟨by linarith only [lo], hi⟩

def multiplier (k : Bank) : ℚ := ((DiskCovering.N30.Lower.B18.Four.B18Actual.FourData.packet k).multiplier : ℚ) / 1000
def threshold (k : Bank) : ℚ := ((DiskCovering.N30.Lower.B18.Four.B18Actual.FourData.packet k).threshold : ℚ) / 10^12

def coeff (k : Bank) (j : Fin 18) : ℚ :=
  (∑ i : Chords k, (response k i : ℚ) * slope (term k i) * useGap (term k i).arc j) +
    multiplier k * useGap (cut k) j

def constant (k : Bank) : ℚ :=
  (∑ i : Chords k, (response k i : ℚ) * intercept (term k i)) - multiplier k * cutCap

def bottom (k : Bank) : ℚ :=
  constant k + threshold k + gapCap * ∑ j, min 0 (coeff k j - threshold k)

theorem pays : ∀ k : Bank, 1000000 * limitRadius^2 < bottom k := by native_decide

private theorem accounting (k : Bank) (g : Fin 18 → ℝ) :
    (constant k : ℝ) + ∑ j, (coeff k j : ℝ) * g j =
      (∑ i : Chords k, (response k i : ℝ) *
        ((slope (term k i) : ℝ) * angle (term k i).arc g + (intercept (term k i) : ℝ))) +
      (multiplier k : ℝ) * (angle (cut k) g - (cutCap : ℝ)) := by
  unfold constant coeff angle
  push_cast
  simp_rw [add_mul, mul_add, mul_sub, Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  have swap : (∑ j : Fin 18, ∑ i : Chords k,
      (response k i : ℝ) * (slope (term k i) : ℝ) * (useGap (term k i).arc j : ℝ) * g j) =
      ∑ i : Chords k, ∑ j : Fin 18,
      (response k i : ℝ) * (slope (term k i) : ℝ) * (useGap (term k i).arc j : ℝ) * g j :=
    Finset.sum_comm
  rw [swap]
  simp_rw [mul_assoc]
  ring

/-- A single continuous six-rod cut binds every individual chord box on the entire gap domain. -/
theorem excludes (k : Bank) (z : Fin 88 → Point) (g : Fin 18 → ℝ) {r : ℝ}
    (rge : 0 ≤ r) (rle : r ≤ (limitRadius : ℝ))
    (hg : ∀ j, 0 ≤ g j) (hG : ∀ j, g j ≤ (gapCap : ℝ)) (total : ∑ j, g j = 1)
    (physicalCut : angle (cut k) g ≤ (cutCap : ℝ))
    (original : ∀ i, sqDist (z (edges k i).1) (z (edges k i).2) ≤ r^2)
    (circle : ∀ i, sqDist (z (pairs k i).1) (z (pairs k i).2) =
      Energy.Graph.RoundedSchurAngles.energy 1 (angle (term k i).arc g)) : False := by
  have feet := DiskCovering.N30.Lower.B18.Four.B18Actual.FourPrice.energy_upper k z r original
  unfold weightedEnergy at feet
  simp_rw [circle] at feet
  have line := Finset.sum_le_sum (s := Finset.univ) (fun (i : Chords k) _ =>
    mul_le_mul_of_nonneg_left (DiskCovering.N30.Lower.B18.Four.B18Actual.FourPrice.line_lower k i (inside k i g hg hG total physicalCut))
      (Nat.cast_nonneg (response k i) : (0 : ℝ) ≤ response k i))
  have simplex := Classification.UnifiedKernels.RodResponse.threshold_lower g (fun j => (coeff k j : ℝ))
    (gapCap : ℝ) (threshold k : ℝ) hg hG total
  have fee : (multiplier k : ℝ) * (angle (cut k) g - (cutCap : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by unfold multiplier; positivity) (sub_nonpos.mpr physicalCut)
  have lower : (1000000 : ℝ) * (limitRadius : ℝ)^2 < (bottom k : ℝ) := by exact_mod_cast pays k
  unfold bottom at lower
  push_cast at lower
  have cmp := pow_le_pow_left₀ rge rle 2
  linarith only [lower, simplex, accounting k g, fee, line, feet, cmp]

end DiskCovering.N30.Lower.B18.Four.B18Actual.FourAngle
