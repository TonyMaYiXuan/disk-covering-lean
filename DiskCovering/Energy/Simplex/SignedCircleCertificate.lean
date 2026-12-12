module

public import DiskCovering.Energy.Analytic.SignedCircleTangent
public import DiskCovering.Energy.Simplex.SignedCircleScalarCaps
public import DiskCovering.Energy.Simplex.CappedLinearBudget
public import DiskCovering.Energy.Graph.RationalGramRemainder

@[expose] public section

/-!
# A rational checker for a complete capped circle domain

The checker keeps one common angle vector, the complete linear Taylor
term, signed pair coefficients, and the complete negative quadratic part.
Its only geometric premise is the ORIGINAL capped gap simplex.  No sample
point, optimizer residual, floating eigenvalue, or shrunken interval is a
proof premise.  All data fields below are rational and finitely checked.  The adjacent
independent Python reader replays the same rational arithmetic; it is not
presented as a Lean-kernel compilation result.
-/

namespace DiskCovering.Energy.Simplex.SignedCircleCertificate
open Geometry.Basic (dot)

open scoped BigOperators
open Graph.JointQuadraticForm

def piLower : ℚ := 314159265358979323846 / 10^20
def piUpper : ℚ := 314159265358979323847 / 10^20

structure Pair (n : Nat) where
  left : Fin n
  right : Fin n
  weight : ℚ
  cosLower : ℚ
  cosUpper : ℚ
  sinLower : ℚ
  sinUpper : ℚ
  anchorCosLower : ℚ
  anchorCosUpper : ℚ
  deriving Repr, DecidableEq

structure Certificate (n p : Nat) where
  gapCap : ℚ
  anchor : Fin n → ℚ
  pairs : Fin p → Pair n
  gram : Graph.RationalGramRemainder.Certificate
  negativeUpperThreshold : Fin gram.negative.size → ℚ
  negativeLowerThreshold : Fin gram.negative.size → ℚ
  negativeRadius : Fin gram.negative.size → ℚ
  linearThreshold : ℚ

def prefixSet {n : Nat} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => j.val < i.val)

def betweenSet {n : Nat} (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => a.val ≤ j.val ∧ j.val < b.val)

def subsetLower {n : Nat} (h : ℚ) (s : Finset (Fin n)) : ℚ :=
  max 0 (1 - ((sᶜ).card : ℚ)*h)

def subsetUpper {n : Nat} (h : ℚ) (s : Finset (Fin n)) : ℚ :=
  min 1 ((s.card : ℚ)*h)

def pairLower {n p : Nat} (c : Certificate n p) (e : Fin p) : ℚ :=
  subsetLower c.gapCap (betweenSet (c.pairs e).left (c.pairs e).right)

def pairUpper {n p : Nat} (c : Certificate n p) (e : Fin p) : ℚ :=
  subsetUpper c.gapCap (betweenSet (c.pairs e).left (c.pairs e).right)

def anchorDifference {n p : Nat} (c : Certificate n p) (e : Fin p) : ℚ :=
  c.anchor (c.pairs e).right-c.anchor (c.pairs e).left

def pointRadius {n p : Nat} (c : Certificate n p) (i : Fin n) : ℚ :=
  max |subsetLower c.gapCap (prefixSet i)-c.anchor i|
      |subsetUpper c.gapCap (prefixSet i)-c.anchor i|

def direction {n : Nat} (e : Pair n) (i : Fin n) : ℚ :=
  (if i=e.right then 1 else 0)-(if i=e.left then 1 else 0)

def curvature {n p : Nat} (c : Certificate n p) (e : Fin p) : ℚ :=
  (c.pairs e).weight *
    (if 0 ≤ (c.pairs e).weight then (c.pairs e).cosLower else (c.pairs e).cosUpper)

def curvatureMatrix {n p : Nat} (c : Certificate n p) : QMatrix n :=
  fun i j => ∑ e, curvature c e*direction (c.pairs e) i*direction (c.pairs e) j

def sinMid {n : Nat} (e : Pair n) : ℚ := (e.sinLower+e.sinUpper)/2
def sinError {n : Nat} (e : Pair n) : ℚ := (e.sinUpper-e.sinLower)/2

def gradientMid {n p : Nat} (c : Certificate n p) (i : Fin n) : ℚ :=
  ∑ e, (c.pairs e).weight*sinMid (c.pairs e)*direction (c.pairs e) i

def gradientError {n p : Nat} (c : Certificate n p) (i : Fin n) : ℚ :=
  ∑ e, |(c.pairs e).weight| *sinError (c.pairs e)*|direction (c.pairs e) i|

def dotQ {n : Nat} (v a : Fin n → ℚ) : ℚ := ∑ i, v i*a i

/-- Transport an angle linear form to the SAME original gap vector. -/
def prefixCoefficients {n : Nat} (v : Fin n → ℚ) (j : Fin n) : ℚ :=
  ∑ i, if j.val < i.val then v i else 0

def thresholdUpper {n : Nat} (v : Fin n → ℚ) (h b : ℚ) : ℚ :=
  b+h*∑ i, max (v i-b) 0

def thresholdLower {n : Nat} (v : Fin n → ℚ) (h b : ℚ) : ℚ :=
  b-h*∑ i, max (b-v i) 0

def anchorLower {n p : Nat} (c : Certificate n p) : ℚ :=
  ∑ e, 2*(c.pairs e).weight*
    (1-(if 0≤(c.pairs e).weight then
      (c.pairs e).anchorCosUpper else (c.pairs e).anchorCosLower))

def rawLinearLower {n p : Nat} (c : Certificate n p) : ℚ :=
  thresholdLower (prefixCoefficients (gradientMid c)) c.gapCap c.linearThreshold
    -dotQ (gradientMid c) c.anchor
    -∑ i, gradientError c i*pointRadius c i

def linearLower {n p : Nat} (c : Certificate n p) : ℚ :=
  4*(if rawLinearLower c≤0 then piUpper else piLower)*rawLinearLower c

def negativeBudget {n p : Nat} (c : Certificate n p) : ℚ :=
  (∑ k : Fin c.gram.negative.size,
    c.gram.negative[k].weight*(c.negativeRadius k)^2) +
    c.gram.eta*∑ i, (pointRadius c i)^2

def value {n p : Nat} (c : Certificate n p) : ℚ :=
  anchorLower c+linearLower c-4*piUpper^2*negativeBudget c

def PairConditions {n p : Nat} (c : Certificate n p) (e : Fin p) : Prop :=
  (c.pairs e).left.val < (c.pairs e).right.val ∧
  pairLower c e≤anchorDifference c e ∧ anchorDifference c e≤pairUpper c e ∧
  Analytic.CosineCurvature.check (pairLower c e) (pairUpper c e) (c.pairs e).cosLower=true ∧
  Analytic.SignedCircleTangent.checkCosineUpper (pairLower c e) (pairUpper c e)
    (c.pairs e).cosUpper=true ∧
  Exact.Interval.RationalTrig.checkSinTurn (anchorDifference c e)
    (c.pairs e).sinLower (c.pairs e).sinUpper=true ∧
  Exact.Interval.RationalTrig.checkCosTurn (anchorDifference c e)
    (c.pairs e).anchorCosLower (c.pairs e).anchorCosUpper=true

def NegativeConditions {n p : Nat} (c : Certificate n p)
    (k : Fin c.gram.negative.size) : Prop :=
  0≤c.negativeRadius k ∧
  thresholdUpper (prefixCoefficients (n := n) c.gram.negative[k].at)
    c.gapCap (c.negativeUpperThreshold k)
      -dotQ c.gram.negative[k].at c.anchor≤c.negativeRadius k ∧
  dotQ c.gram.negative[k].at c.anchor
    -thresholdLower (prefixCoefficients (n := n) c.gram.negative[k].at)
      c.gapCap (c.negativeLowerThreshold k)≤c.negativeRadius k

def BaseConditions {n p : Nat} (c : Certificate n p) : Prop :=
  0≤c.gapCap ∧ ∀ e, PairConditions c e

instance {n p : Nat} (c : Certificate n p) : Decidable (BaseConditions c) := by
  unfold BaseConditions PairConditions
  infer_instance

def baseCheck {n p : Nat} (c : Certificate n p) : Bool := decide (BaseConditions c)

theorem base_conditions_of_check {n p : Nat} (c : Certificate n p)
    (hc : baseCheck c=true) : BaseConditions c := of_decide_eq_true hc

def Conditions {n p : Nat} (c : Certificate n p) : Prop :=
  0≤c.gapCap ∧ (∀ e, PairConditions c e) ∧
  Graph.RationalGramRemainder.check (curvatureMatrix c) c.gram=true ∧
  ∀ k, NegativeConditions c k

instance {n p : Nat} (c : Certificate n p) : Decidable (Conditions c) := by
  unfold Conditions PairConditions NegativeConditions
  infer_instance

def check {n p : Nat} (c : Certificate n p) : Bool := decide (Conditions c)

theorem conditions_of_check {n p : Nat} (c : Certificate n p)
    (hc : check c=true) : Conditions c := of_decide_eq_true hc

theorem baseCheck_of_check {n p : Nat} (c : Certificate n p)
    (hc : check c=true) : baseCheck c=true := by
  apply decide_eq_true
  exact ⟨(conditions_of_check c hc).1,(conditions_of_check c hc).2.1⟩

/-- The scalar variant does not inspect a Gram field at all. Empty Gram
arrays and eta=0 may be supplied in its data instances. -/
abbrev scalarCheck {n p : Nat} (c : Certificate n p) : Bool := baseCheck c

def pairRadius {n p : Nat} (c : Certificate n p) (e : Fin p) : ℚ :=
  max |pairLower c e-anchorDifference c e| |pairUpper c e-anchorDifference c e|

def scalarBudget {n p : Nat} (c : Certificate n p) : ℚ :=
  ∑ e, max (-(curvature c e)) 0*(pairRadius c e)^2

def scalarValue {n p : Nat} (c : Certificate n p) : ℚ :=
  anchorLower c+linearLower c-4*piUpper^2*scalarBudget c

noncomputable section

structure CappedTurns {n p : Nat} (c : Certificate n p)
    (g u : Fin n → ℝ) : Prop where
  nonnegative : ∀ i, 0≤g i
  capped : ∀ i, g i≤(c.gapCap : ℝ)
  total : ∑ i, g i=1
  «prefix» : ∀ i, u i=∑ j ∈ prefixSet i, g j

def energy {n p : Nat} (c : Certificate n p) (u : Fin n → ℝ) : ℝ :=
  ∑ e, 2*((c.pairs e).weight : ℝ)*
    (1-Real.cos (2*Real.pi*(u (c.pairs e).right-u (c.pairs e).left)))

def gradient {n p : Nat} (c : Certificate n p) (i : Fin n) : ℝ :=
  ∑ e, ((c.pairs e).weight : ℝ)*
    Real.sin (2*Real.pi*(anchorDifference c e : ℝ))*
    (direction (c.pairs e) i : ℝ)

theorem pi_bounds : (piLower : ℝ)≤Real.pi ∧ Real.pi≤(piUpper : ℝ) := by
  constructor <;> norm_num [piLower,piUpper] <;>
    linarith [Real.pi_gt_d20,Real.pi_lt_d20]

/-- This subset bound is exact on the whole capped simplex.  Using the
cardinality of the actual index subset avoids an unchecked distance label. -/
theorem subset_bounds {n p : Nat} (c : Certificate n p)
    (g u : Fin n → ℝ) (hg : CappedTurns c g u) (s : Finset (Fin n)) :
    (subsetLower c.gapCap s : ℝ)≤∑ i ∈ s, g i ∧
      (∑ i ∈ s, g i)≤(subsetUpper c.gapCap s : ℝ) := by
  classical
  have h0 : 0≤∑ i ∈ s, g i :=
    Finset.sum_nonneg (fun i _ => hg.nonnegative i)
  have hc0 : 0≤∑ i ∈ sᶜ, g i :=
    Finset.sum_nonneg (fun i _ => hg.nonnegative i)
  have hh : (∑ i ∈ s, g i)≤(s.card : ℝ)*(c.gapCap : ℝ) := by
    simpa using Finset.sum_le_sum (s := s) (fun i _ => hg.capped i)
  have hhc : (∑ i ∈ sᶜ, g i)≤((sᶜ).card : ℝ)*(c.gapCap : ℝ) := by
    simpa using Finset.sum_le_sum (s := sᶜ) (fun i _ => hg.capped i)
  have htotal : (∑ i ∈ s, g i)+(∑ i ∈ sᶜ, g i)=1 := by
    rw [Finset.sum_add_sum_compl]
    exact hg.total
  constructor
  · dsimp [subsetLower]
    push_cast
    apply max_le h0
    linarith
  · dsimp [subsetUpper]
    push_cast
    apply le_min
    · linarith
    · exact hh

theorem prefix_difference {n : Nat} (g : Fin n → ℝ) (a b : Fin n)
    (hab : a.val≤b.val) :
    (∑ j ∈ prefixSet b, g j)-(∑ j ∈ prefixSet a, g j)=
      ∑ j ∈ betweenSet a b, g j := by
  simp only [prefixSet,betweenSet,Finset.sum_filter,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hja : j.val < a.val
  · have hjb : j.val < b.val := lt_of_lt_of_le hja hab
    have hnot : ¬ a.val ≤ j.val := Nat.not_le.mpr hja
    simp [hja, hjb, hnot]
  · by_cases hjb : j.val < b.val
    · simp [hja, hjb, Nat.le_of_not_gt hja]
    · simp [hja, hjb]

theorem pair_bounds {n p : Nat} (c : Certificate n p)
    (hc : baseCheck c=true) (g u : Fin n → ℝ) (hg : CappedTurns c g u)
    (e : Fin p) :
    (pairLower c e : ℝ)≤u (c.pairs e).right-u (c.pairs e).left ∧
    u (c.pairs e).right-u (c.pairs e).left≤(pairUpper c e : ℝ) := by
  have he := (base_conditions_of_check c hc).2 e
  rw [hg.prefix (c.pairs e).right,hg.prefix (c.pairs e).left,
    prefix_difference g _ _ (Nat.le_of_lt he.1)]
  exact subset_bounds c g u hg _

theorem point_displacement {n p : Nat} (c : Certificate n p)
    (g u : Fin n → ℝ) (hg : CappedTurns c g u) (i : Fin n) :
    |u i-(c.anchor i : ℝ)| ≤(pointRadius c i : ℝ) := by
  have hb := subset_bounds c g u hg (prefixSet i)
  rw [←hg.prefix i] at hb
  have hl : (subsetLower c.gapCap (prefixSet i) : ℝ)-(c.anchor i : ℝ)≤
      u i-(c.anchor i : ℝ) := sub_le_sub_right hb.1 _
  have hh : u i-(c.anchor i : ℝ)≤
      (subsetUpper c.gapCap (prefixSet i) : ℝ)-(c.anchor i : ℝ) :=
    sub_le_sub_right hb.2 _
  have hr1 : |(subsetLower c.gapCap (prefixSet i) : ℝ)-(c.anchor i : ℝ)| ≤
      (pointRadius c i : ℝ) := by
    exact_mod_cast (le_max_left
      |subsetLower c.gapCap (prefixSet i)-c.anchor i|
      |subsetUpper c.gapCap (prefixSet i)-c.anchor i|)
  have hr2 : |(subsetUpper c.gapCap (prefixSet i) : ℝ)-(c.anchor i : ℝ)| ≤
      (pointRadius c i : ℝ) := by
    exact_mod_cast (le_max_right
      |subsetLower c.gapCap (prefixSet i)-c.anchor i|
      |subsetUpper c.gapCap (prefixSet i)-c.anchor i|)
  apply abs_le.mpr
  have hl' := (abs_le.mp hr1).1
  have hh' := (abs_le.mp hr2).2
  constructor <;> linarith

theorem dot_direction {n : Nat} (e : Pair n) (x : Fin n → ℝ) :
    Graph.JointQuadraticForm.dot (direction e) x=x e.right-x e.left := by
  have h (k : Fin n) :
      (∑ i : Fin n, ((if i = k then (1 : ℚ) else 0 : ℚ) : ℝ) * x i) = x k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [hik]
    · simp
  simp only [Graph.JointQuadraticForm.dot, direction, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, h]

theorem dot_prefix {n p : Nat} (c : Certificate n p)
    (g u : Fin n → ℝ) (hg : CappedTurns c g u) (v : Fin n → ℚ) :
    Graph.JointQuadraticForm.dot v u=Graph.JointQuadraticForm.dot (prefixCoefficients v) g := by
  simp only [Graph.JointQuadraticForm.dot,prefixCoefficients,Rat.cast_sum]
  simp_rw [hg.prefix,Finset.mul_sum,prefixSet,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hji : j < i <;> simp [hji]

theorem dot_sub {n : Nat} (v : Fin n → ℚ) (u a : Fin n → ℝ) :
    Graph.JointQuadraticForm.dot v (fun i => u i-a i)=Graph.JointQuadraticForm.dot v u-Graph.JointQuadraticForm.dot v a := by
  simp only [Graph.JointQuadraticForm.dot,mul_sub,Finset.sum_sub_distrib]

theorem dot_anchor {n : Nat} (v a : Fin n → ℚ) :
    Graph.JointQuadraticForm.dot v (fun i => (a i : ℝ))=(dotQ v a : ℝ) := by
  simp [Graph.JointQuadraticForm.dot,dotQ]

theorem threshold_bounds {n p : Nat} (c : Certificate n p)
    (g u : Fin n → ℝ) (hg : CappedTurns c g u)
    (v : Fin n → ℚ) (b : ℚ) :
    (thresholdLower v c.gapCap b : ℝ)≤Graph.JointQuadraticForm.dot v g ∧
      Graph.JointQuadraticForm.dot v g≤(thresholdUpper v c.gapCap b : ℝ) := by
  have hp := DiskCovering.Energy.Simplex.CappedLinearBudget.threshold_upper
    (fun i => (v i : ℝ)) g (c.gapCap : ℝ) (b : ℝ)
    hg.nonnegative hg.capped hg.total
  have hn := DiskCovering.Energy.Simplex.CappedLinearBudget.threshold_upper
    (fun i => -(v i : ℝ)) g (c.gapCap : ℝ) (-(b : ℝ))
    hg.nonnegative hg.capped hg.total
  simp only [DiskCovering.Energy.Simplex.CappedLinearBudget.linear,neg_mul,Finset.sum_neg_distrib] at hn
  constructor
  · simp only [thresholdLower,Rat.cast_sub,Rat.cast_mul,Rat.cast_sum,
      Rat.cast_max,Rat.cast_zero] 
    dsimp [DiskCovering.Energy.Simplex.CappedLinearBudget.thresholdUpper] at hn
    have hh : (∑ i, max (-(v i : ℝ)-(-(b : ℝ))) 0)=
        ∑ i, max ((b : ℝ)-(v i : ℝ)) 0 := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    rw [hh] at hn
    dsimp [Graph.JointQuadraticForm.dot]
    linarith
  · simpa [DiskCovering.Energy.Simplex.CappedLinearBudget.linear,DiskCovering.Energy.Simplex.CappedLinearBudget.thresholdUpper,
      thresholdUpper,Graph.JointQuadraticForm.dot] using hp

theorem anchor_lower_sound {n p : Nat} (c : Certificate n p)
    (hc : baseCheck c=true) :
    (anchorLower c : ℝ)≤Analytic.SignedCircleTangent.pairSum
      (fun e => ((c.pairs e).weight : ℝ))
      (fun e => (anchorDifference c e : ℝ)) := by
  simp only [anchorLower,Rat.cast_sum,Analytic.SignedCircleTangent.pairSum]
  apply Finset.sum_le_sum
  intro e _
  rcases (base_conditions_of_check c hc).2 e with
    ⟨_,_,_,_,_,_,hcos⟩
  have hb := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hcos
  by_cases hk : 0≤(c.pairs e).weight
  · have hkR : (0 : ℝ)≤(c.pairs e).weight := by exact_mod_cast hk
    simp only [hk,ite_eq_left,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hb.2 1)
      (mul_nonneg (by norm_num) hkR)
  · have hkR : ((c.pairs e).weight : ℝ)≤0 := by
      exact_mod_cast (le_of_not_ge hk)
    simp only [hk,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat]
    exact mul_le_mul_of_nonpos_left (sub_le_sub_left hb.1 1)
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hkR)

theorem curvature_sound {n p : Nat} (c : Certificate n p)
    (hc : baseCheck c=true) (e : Fin p) {y : ℝ}
    (hy : (pairLower c e : ℝ)≤y ∧ y≤(pairUpper c e : ℝ)) :
    (curvature c e : ℝ)≤((c.pairs e).weight : ℝ)*Real.cos (2*Real.pi*y) := by
  rcases (base_conditions_of_check c hc).2 e with
    ⟨_,_,_,hlo,hhi,_,_⟩
  have hl := Analytic.CosineCurvature.check_sound _ _ _ hlo hy
  have hh := Analytic.SignedCircleTangent.checkCosineUpper_sound _ _ _ hhi hy
  by_cases hk : 0≤(c.pairs e).weight
  · have hkR : (0 : ℝ)≤(c.pairs e).weight := by exact_mod_cast hk
    simpa [curvature,hk] using mul_le_mul_of_nonneg_left hl hkR
  · have hkR : ((c.pairs e).weight : ℝ)≤0 := by
      exact_mod_cast (le_of_not_ge hk)
    simpa [curvature,hk] using mul_le_mul_of_nonpos_left hh hkR

theorem sin_mid_error {n p : Nat} (c : Certificate n p)
    (hc : baseCheck c=true) (e : Fin p) :
    |Real.sin (2*Real.pi*(anchorDifference c e : ℝ))-
      (sinMid (c.pairs e) : ℝ)| ≤(sinError (c.pairs e) : ℝ) := by
  rcases (base_conditions_of_check c hc).2 e with
    ⟨_,_,_,_,_,hsin,_⟩
  have hb := Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hsin
  apply abs_le.mpr
  constructor <;> dsimp [sinMid,sinError] <;> push_cast <;> linarith [hb.1,hb.2]

theorem gradient_error {n p : Nat} (c : Certificate n p)
    (hc : baseCheck c=true) (i : Fin n) :
    |gradient c i-(gradientMid c i : ℝ)| ≤(gradientError c i : ℝ) := by
  have he (e : Fin p) :
      |((c.pairs e).weight : ℝ)*
        Real.sin (2*Real.pi*(anchorDifference c e : ℝ))*
        (direction (c.pairs e) i : ℝ)-
        (((c.pairs e).weight*sinMid (c.pairs e)*direction (c.pairs e) i : ℚ) : ℝ)|
      ≤ (|(c.pairs e).weight| *sinError (c.pairs e)*|direction (c.pairs e) i| : ℚ) := by
    have hb := sin_mid_error c hc e
    have hm := mul_le_mul_of_nonneg_left hb (abs_nonneg ((c.pairs e).weight : ℝ))
    have hm' := mul_le_mul_of_nonneg_right hm (abs_nonneg (direction (c.pairs e) i : ℝ))
    have hid : ((c.pairs e).weight : ℝ)*
        Real.sin (2*Real.pi*(anchorDifference c e : ℝ))*(direction (c.pairs e) i : ℝ)-
        (((c.pairs e).weight*sinMid (c.pairs e)*direction (c.pairs e) i : ℚ) : ℝ)=
        ((c.pairs e).weight : ℝ)*
          (Real.sin (2*Real.pi*(anchorDifference c e : ℝ))-(sinMid (c.pairs e) : ℝ))*
          (direction (c.pairs e) i : ℝ) := by push_cast; ring
    rw [hid,abs_mul,abs_mul]
    simpa using hm'
  calc
    |gradient c i-(gradientMid c i : ℝ)| =
      |∑ e, (((c.pairs e).weight : ℝ)*
        Real.sin (2*Real.pi*(anchorDifference c e : ℝ))*(direction (c.pairs e) i : ℝ)-
        (((c.pairs e).weight*sinMid (c.pairs e)*direction (c.pairs e) i : ℚ) : ℝ))| := by
          simp [gradient,gradientMid,Finset.sum_sub_distrib]
    _ ≤ ∑ e, |((c.pairs e).weight : ℝ)*
        Real.sin (2*Real.pi*(anchorDifference c e : ℝ))*(direction (c.pairs e) i : ℝ)-
        (((c.pairs e).weight*sinMid (c.pairs e)*direction (c.pairs e) i : ℚ) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, ((|(c.pairs e).weight| *sinError (c.pairs e)*|direction (c.pairs e) i| : ℚ) : ℝ) :=
      Finset.sum_le_sum (fun e _ => he e)
    _ = _ := by simp [gradientError]

theorem raw_linear_sound {n p : Nat} (c : Certificate n p)
    (hc : baseCheck c=true) (g u : Fin n → ℝ) (hg : CappedTurns c g u) :
    (rawLinearLower c : ℝ)≤
      ∑ i, gradient c i*(u i-(c.anchor i : ℝ)) := by
  have hl := (threshold_bounds c g u hg
    (prefixCoefficients (gradientMid c)) c.linearThreshold).1
  rw [←dot_prefix c g u hg (gradientMid c)] at hl
  have hs : Graph.JointQuadraticForm.dot (gradientMid c) (fun i => u i-(c.anchor i : ℝ))-
      ∑ i, (gradientError c i : ℝ)*(pointRadius c i : ℝ)≤
      ∑ i, gradient c i*(u i-(c.anchor i : ℝ)) := by
    have hi (i : Fin n) :
        (gradientMid c i : ℝ)*(u i-(c.anchor i : ℝ))-
          (gradientError c i : ℝ)*(pointRadius c i : ℝ)≤
        gradient c i*(u i-(c.anchor i : ℝ)) := by
      have he := gradient_error c hc i
      have hd := point_displacement c g u hg i
      have he0 : (0 : ℝ)≤(gradientError c i : ℝ) := (abs_nonneg _).trans he
      have hm : |(gradient c i-(gradientMid c i : ℝ))*(u i-(c.anchor i : ℝ))| ≤
          (gradientError c i : ℝ)*(pointRadius c i : ℝ) := by
        rw [abs_mul]
        exact mul_le_mul he hd (abs_nonneg _) he0
      have hneg := (abs_le.mp hm).1
      nlinarith
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
    simpa only [Graph.JointQuadraticForm.dot,Finset.sum_sub_distrib] using hh
  rw [dot_sub,dot_anchor] at hs
  simp only [rawLinearLower,Rat.cast_sub,Rat.cast_sum,Rat.cast_mul]
  linarith

/-- Exact regrouping of every pair's first derivative.  This is the step
that prevents silently treating a numerical anchor as stationary. -/
theorem linear_identity {n p : Nat} (c : Certificate n p) (u : Fin n → ℝ) :
    (∑ e, 4*Real.pi*((c.pairs e).weight : ℝ)*
      Real.sin (2*Real.pi*(anchorDifference c e : ℝ))*
      ((u (c.pairs e).right-u (c.pairs e).left)-(anchorDifference c e : ℝ)))=
    4*Real.pi*∑ i, gradient c i*(u i-(c.anchor i : ℝ)) := by
  let delta : Fin n → ℝ := fun i => u i-(c.anchor i : ℝ)
  have hd (e : Fin p) :
      ((u (c.pairs e).right-u (c.pairs e).left)-(anchorDifference c e : ℝ))=
      Graph.JointQuadraticForm.dot (direction (c.pairs e)) delta := by
    rw [dot_direction]
    dsimp [delta,anchorDifference]
    push_cast
    ring
  simp_rw [hd]
  simp only [Graph.JointQuadraticForm.dot,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [gradient,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro e _
  dsimp [delta]
  ring

theorem linear_lower_sound {n p : Nat} (c : Certificate n p)
    (hc : baseCheck c=true) (g u : Fin n → ℝ) (hg : CappedTurns c g u) :
    (linearLower c : ℝ)≤
      ∑ e, 4*Real.pi*((c.pairs e).weight : ℝ)*
        Real.sin (2*Real.pi*(anchorDifference c e : ℝ))*
        ((u (c.pairs e).right-u (c.pairs e).left)-(anchorDifference c e : ℝ)) := by
  rw [linear_identity]
  have hl := raw_linear_sound c hc g u hg
  have hm := mul_le_mul_of_nonneg_left hl (show 0≤4*Real.pi by positivity)
  by_cases hh : rawLinearLower c≤0
  · have hhR : (rawLinearLower c : ℝ)≤0 := by exact_mod_cast hh
    have hp := mul_le_mul_of_nonpos_right pi_bounds.2 hhR
    simp only [linearLower, ite_eq_left hh, Rat.cast_mul, Rat.cast_ofNat]
    nlinarith
  · have hhR : (0 : ℝ)≤rawLinearLower c := by exact_mod_cast (le_of_not_ge hh)
    have hp := mul_le_mul_of_nonneg_right pi_bounds.1 hhR
    simp only [linearLower, ite_eq_right hh, Rat.cast_mul, Rat.cast_ofNat]
    nlinarith

theorem negative_projection {n p : Nat} (c : Certificate n p)
    (hc : check c=true) (g u : Fin n → ℝ) (hg : CappedTurns c g u)
    (k : Fin c.gram.negative.size) :
    |Graph.RationalGramRemainder.rowDot c.gram.negative[k]
      (fun i => u i-(c.anchor i : ℝ))| ≤(c.negativeRadius k : ℝ) := by
  rcases (conditions_of_check c hc).2.2.2 k with ⟨_,hpos,hneg⟩
  have hu := (threshold_bounds c g u hg
    (prefixCoefficients (n := n) c.gram.negative[k].at) (c.negativeUpperThreshold k)).2
  have hl := (threshold_bounds c g u hg
    (prefixCoefficients (n := n) c.gram.negative[k].at) (c.negativeLowerThreshold k)).1
  rw [←dot_prefix c g u hg c.gram.negative[k].at] at hu hl
  have hposR : (thresholdUpper (prefixCoefficients (n := n) c.gram.negative[k].at)
      c.gapCap (c.negativeUpperThreshold k) : ℝ)-
      (dotQ c.gram.negative[k].at c.anchor : ℝ)≤(c.negativeRadius k : ℝ) := by
    exact_mod_cast hpos
  have hnegR : (dotQ c.gram.negative[k].at c.anchor : ℝ)-
      (thresholdLower (prefixCoefficients (n := n) c.gram.negative[k].at)
        c.gapCap (c.negativeLowerThreshold k) : ℝ)≤(c.negativeRadius k : ℝ) := by
    exact_mod_cast hneg
  change |Graph.JointQuadraticForm.dot c.gram.negative[k].at (fun i => u i-(c.anchor i : ℝ))| ≤_
  rw [dot_sub,dot_anchor]
  apply abs_le.mpr
  constructor <;> linarith

theorem curvature_eval {n p : Nat} (c : Certificate n p) (u : Fin n → ℝ) :
    qEval (curvatureMatrix c) (fun i => u i-(c.anchor i : ℝ))=
      ∑ e, (curvature c e : ℝ)*
        ((u (c.pairs e).right-u (c.pairs e).left)-(anchorDifference c e : ℝ))^2 := by
  unfold curvatureMatrix
  rw [eval_sum]
  apply Finset.sum_congr rfl
  intro e _
  have hm : (fun i j => curvature c e*direction (c.pairs e) i*direction (c.pairs e) j)=
      (fun i j => curvature c e*outer (direction (c.pairs e)) (direction (c.pairs e)) i j) := by
    funext i j
    dsimp [outer]
    ring
  rw [hm,eval_smul,eval_outer_self,dot_direction]
  congr 2
  dsimp [anchorDifference]
  push_cast
  ring

theorem negative_budget_sound {n p : Nat} (c : Certificate n p)
    (hc : check c=true) (g u : Fin n → ℝ) (hg : CappedTurns c g u) :
    -(negativeBudget c : ℝ)≤
      ∑ e, (curvature c e : ℝ)*
        ((u (c.pairs e).right-u (c.pairs e).left)-(anchorDifference c e : ℝ))^2 := by
  have hgram := (conditions_of_check c hc).2.2.1
  rcases Graph.RationalGramRemainder.conditions_of_check (curvatureMatrix c) c.gram hgram with
    ⟨heta,_hpositive,hnegative,_hs,_hd⟩
  have hetaR : (0 : ℝ)≤c.gram.eta := by exact_mod_cast heta
  have hb := Graph.RationalGramRemainder.check_lower (curvatureMatrix c) c.gram hgram
    (fun i => u i-(c.anchor i : ℝ))
  have hneg : (∑ k : Fin c.gram.negative.size,
      (c.gram.negative[k].weight : ℝ)*
        (Graph.RationalGramRemainder.rowDot c.gram.negative[k] (fun i => u i-(c.anchor i : ℝ)))^2)
      ≤ ∑ k : Fin c.gram.negative.size,
        (c.gram.negative[k].weight : ℝ)*(c.negativeRadius k : ℝ)^2 := by
    apply Finset.sum_le_sum
    intro k _
    have hh := negative_projection c hc g u hg k
    have hr := (abs_nonneg _).trans hh
    have hsq : (Graph.RationalGramRemainder.rowDot c.gram.negative[k]
        (fun i => u i-(c.anchor i : ℝ)))^2≤(c.negativeRadius k : ℝ)^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hr).2 hh
    have hw : (0 : ℝ)≤c.gram.negative[k].weight := by exact_mod_cast (hnegative k).1
    exact mul_le_mul_of_nonneg_left hsq hw
  have hnorm : (∑ i, (u i-(c.anchor i : ℝ))^2)≤∑ i, (pointRadius c i : ℝ)^2 := by
    apply Finset.sum_le_sum
    intro i _
    have hh := point_displacement c g u hg i
    have hr := (abs_nonneg _).trans hh
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hr).2 hh
  have hnorm' := mul_le_mul_of_nonneg_left hnorm hetaR
  change _≤qEval (curvatureMatrix c) (fun i => u i-(c.anchor i : ℝ)) at hb
  rw [curvature_eval] at hb
  simp only [negativeBudget,Rat.cast_add,Rat.cast_mul,Rat.cast_sum,Rat.cast_pow]
  linarith

theorem negative_budget_nonnegative {n p : Nat} (c : Certificate n p)
    (hc : check c=true) : 0≤negativeBudget c := by
  have hgram := (conditions_of_check c hc).2.2.1
  rcases Graph.RationalGramRemainder.conditions_of_check (curvatureMatrix c) c.gram hgram with
    ⟨heta,_hpositive,hnegative,_hs,_hd⟩
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (hnegative k).1 (sq_nonneg _)
  · exact mul_nonneg heta (Finset.sum_nonneg (fun i _ => sq_nonneg _))

/-- End-to-end full-domain soundness.  Finite rational gates, not an
assumed energy lower bound, discharge every analytic obligation. -/
theorem check_sound {n p : Nat} (c : Certificate n p)
    (hc : check c=true) (g u : Fin n → ℝ) (hg : CappedTurns c g u) :
    (value c : ℝ)≤energy c u := by
  have hbase := baseCheck_of_check c hc
  have ha (e : Fin p) : (anchorDifference c e : ℝ) ∈
      Set.Icc (pairLower c e : ℝ) (pairUpper c e : ℝ) := by
    have he := (conditions_of_check c hc).2.1 e
    constructor
    · exact_mod_cast he.2.1
    · exact_mod_cast he.2.2.1
  have hx (e : Fin p) : u (c.pairs e).right-u (c.pairs e).left ∈
      Set.Icc (pairLower c e : ℝ) (pairUpper c e : ℝ) :=
    pair_bounds c hbase g u hg e
  have hm (e : Fin p) (y : ℝ)
      (hy : y ∈ Set.Icc (pairLower c e : ℝ) (pairUpper c e : ℝ)) :
      (curvature c e : ℝ)≤((c.pairs e).weight : ℝ)*Real.cos (2*Real.pi*y) :=
    curvature_sound c hbase e hy
  have hn0 : (0 : ℝ)≤(negativeBudget c : ℝ) := by
    exact_mod_cast negative_budget_nonnegative c hc
  have hh := Analytic.SignedCircleTangent.lower_after_remainders
    (fun e => ((c.pairs e).weight : ℝ))
    (fun e => (pairLower c e : ℝ)) (fun e => (pairUpper c e : ℝ))
    (fun e => (anchorDifference c e : ℝ))
    (fun e => u (c.pairs e).right-u (c.pairs e).left)
    (fun e => (curvature c e : ℝ)) ha hx hm
    (anchorLower c : ℝ) (linearLower c : ℝ) (negativeBudget c : ℝ) (piUpper : ℝ)
    (anchor_lower_sound c hbase) (linear_lower_sound c hbase g u hg)
    (negative_budget_sound c hc g u hg) hn0 pi_bounds.2
  simpa [value,energy,Analytic.SignedCircleTangent.pairSum] using hh

/-- Full continuous circle-domain lower bound with NO matrix positivity
check or per-word Gram witness. This is the source26 replacement route. -/
theorem scalarCheck_sound {n p : Nat} (c : Certificate n p)
    (hc : scalarCheck c=true) (g u : Fin n → ℝ) (hg : CappedTurns c g u) :
    (scalarValue c : ℝ)≤energy c u := by
  have ha (e : Fin p) : (anchorDifference c e : ℝ) ∈
      Set.Icc (pairLower c e : ℝ) (pairUpper c e : ℝ) := by
    have he := (base_conditions_of_check c hc).2 e
    constructor
    · exact_mod_cast he.2.1
    · exact_mod_cast he.2.2.1
  have hx (e : Fin p) : u (c.pairs e).right-u (c.pairs e).left ∈
      Set.Icc (pairLower c e : ℝ) (pairUpper c e : ℝ) :=
    pair_bounds c hc g u hg e
  have hm (e : Fin p) (y : ℝ)
      (hy : y ∈ Set.Icc (pairLower c e : ℝ) (pairUpper c e : ℝ)) :
      (curvature c e : ℝ)≤((c.pairs e).weight : ℝ)*Real.cos (2*Real.pi*y) :=
    curvature_sound c hc e hy
  have hh := DiskCovering.Energy.Simplex.SignedCircleScalarCaps.lower_after_pair_caps
    (fun e => ((c.pairs e).weight : ℝ))
    (fun e => (pairLower c e : ℝ)) (fun e => (pairUpper c e : ℝ))
    (fun e => (anchorDifference c e : ℝ))
    (fun e => u (c.pairs e).right-u (c.pairs e).left)
    (fun e => (curvature c e : ℝ)) ha hx hm
    (anchorLower c : ℝ) (linearLower c : ℝ) (piUpper : ℝ)
    (anchor_lower_sound c hc) (linear_lower_sound c hc g u hg) pi_bounds.2
  simpa [scalarValue,scalarBudget,pairRadius,energy,
    Analytic.SignedCircleTangent.pairSum,DiskCovering.Energy.Simplex.SignedCircleScalarCaps.payment,
    DiskCovering.Energy.Simplex.SignedCircleScalarCaps.intervalRadius] using hh

end
end DiskCovering.Energy.Simplex.SignedCircleCertificate
