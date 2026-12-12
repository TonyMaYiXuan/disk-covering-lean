module

public import DiskCovering.N22.Lower.Exact.PolyhedralGramCertificate
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import DiskCovering.N22.Lower.Energy.CosineIntegralRemainder
public import DiskCovering.Energy.Analytic.QuadraticSimplex

@[expose] public section

/-!
All-domain cosine energy minorants, represented by finite rational data.
The computed matrix is bound to the actual list of positive pair terms,
their trigonometric certificates and their common affine phase coordinates.
No matrix supplied by a proposer is accepted without this binding.

Source proposal, not compiled in the authoring environment.
-/

namespace DiskCovering.N22.Lower.Exact.CosineSimplexCertificate

open scoped BigOperators
open DiskCovering.Exact.Interval

structure Pair (n : ℕ) where
  weight : ℚ
  reference : ℚ
  upper : ℚ
  curvature : ℚ
  direction : Fin n → ℚ
  cosine : Bounds
  sine : Bounds
  endpointCosine : Bounds

def stepBounds {n : ℕ} (p : Pair n) : Bounds :=
  scaleBounds DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds (2*(p.upper-p.reference))

def numeratorBounds {n : ℕ} (p : Pair n) : Bounds :=
  scaleBounds (subBounds (subBounds p.cosine p.endpointCosine)
    (mulBounds p.sine (stepBounds p))) 2

def curvatureLeft {n : ℕ} (p : Pair n) : Bounds :=
  scaleBounds (mulBounds (stepBounds p) (stepBounds p)) p.curvature

def simpleCurvatureCheck {n : ℕ} (p : Pair n) : Bool :=
  if p.reference ≤ p.upper then decide (p.curvature ≤ p.endpointCosine.lo)
  else decide (p.curvature ≤ p.cosine.lo)

def curvatureCheck {n : ℕ} (p : Pair n) : Bool :=
  if p.upper ≤ 1/2 then
    if p.upper = p.reference then decide (p.curvature ≤ p.cosine.lo)
    else DiskCovering.Exact.Interval.RationalTrig.checkCosTurn p.upper p.endpointCosine.lo p.endpointCosine.hi &&
      (simpleCurvatureCheck p || decide ((curvatureLeft p).hi ≤ (numeratorBounds p).lo))
  else decide (p.curvature ≤ -1)

def pairCheck {n : ℕ} (p : Pair n) : Bool :=
  decide (0 ≤ p.weight ∧ 0 ≤ p.reference ∧ p.reference ≤ 1/2 ∧
    0 ≤ p.upper ∧ p.upper ≤ 1) &&
  DiskCovering.Exact.Interval.RationalTrig.checkCosTurn p.reference p.cosine.lo p.cosine.hi &&
  DiskCovering.Exact.Interval.RationalTrig.checkSinTurn p.reference p.sine.lo p.sine.hi && curvatureCheck p

def constantBounds {n : ℕ} (p : Pair n) : Bounds :=
  scaleBounds (subBounds (pointBounds 1) p.cosine) (2*p.weight)

def linearBounds {n : ℕ} (p : Pair n) : Bounds :=
  scaleBounds (mulBounds DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds p.sine) (2*p.weight)

def quadraticBounds {n : ℕ} (p : Pair n) : Bounds :=
  scaleBounds (mulBounds DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds)
    (4*p.weight*p.curvature)

def entryBounds {n : ℕ} (p : Pair n) (i j : Fin n) : Bounds :=
  addBounds (constantBounds p)
    (addBounds (scaleBounds (linearBounds p) (p.direction i+p.direction j))
      (scaleBounds (quadraticBounds p) (p.direction i*p.direction j)))

def entry {n : ℕ} (p : Pair n) (i j : Fin n) : ℚ := (entryBounds p i j).lo

noncomputable def turn {n : ℕ} (p : Pair n) (x : Fin n → ℝ) : ℝ :=
  p.reference + ∑ i, x i*(p.direction i : ℝ)

noncomputable def pairEnergy {n : ℕ} (p : Pair n) (x : Fin n → ℝ) : ℝ :=
  2*(p.weight : ℝ)*(1-Real.cos (2*Real.pi*turn p x))

private theorem pairCheck_parts {n : ℕ} {p : Pair n} (h : pairCheck p = true) :
    (((0 ≤ p.weight ∧ 0 ≤ p.reference ∧ p.reference ≤ 1/2 ∧
      0 ≤ p.upper ∧ p.upper ≤ 1) ∧
      DiskCovering.Exact.Interval.RationalTrig.checkCosTurn p.reference p.cosine.lo p.cosine.hi = true) ∧
      DiskCovering.Exact.Interval.RationalTrig.checkSinTurn p.reference p.sine.lo p.sine.hi = true) ∧
      curvatureCheck p = true := by
  simpa only [pairCheck, Bool.and_eq_true, decide_eq_true_eq] using h

theorem curvature_sound {n : ℕ} (p : Pair n) (hp : pairCheck p = true)
    (hupper : p.upper ≤ 1/2) :
    (p.curvature : ℝ) ≤ DiskCovering.N22.Lower.Energy.CosineIntegralRemainder.coefficient
      (2*Real.pi*(p.reference : ℝ)) (2*Real.pi*(p.upper : ℝ)) := by
  have hc := pairCheck_parts hp
  have hcos : Contains p.cosine (Real.cos (2*Real.pi*(p.reference : ℝ))) :=
    DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hc.1.1.2
  have hsin : Contains p.sine (Real.sin (2*Real.pi*(p.reference : ℝ))) :=
    DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hc.1.2
  by_cases heq : p.upper = p.reference
  · have hmu : p.curvature ≤ p.cosine.lo := by
      simpa only [curvatureCheck, ite_eq_left hupper, ite_eq_left heq,
        decide_eq_true_eq] using hc.2
    rw [heq, DiskCovering.N22.Lower.Energy.CosineIntegralRemainder.coefficient_self]
    exact (by exact_mod_cast hmu : (p.curvature : ℝ) ≤ (p.cosine.lo : ℝ)).trans hcos.1
  · have hm : DiskCovering.Exact.Interval.RationalTrig.checkCosTurn p.upper p.endpointCosine.lo
          p.endpointCosine.hi = true ∧
        (simpleCurvatureCheck p = true ∨
          (curvatureLeft p).hi ≤ (numeratorBounds p).lo) := by
      simpa only [curvatureCheck, ite_eq_left hupper, ite_eq_right heq,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hc.2
    have hend : Contains p.endpointCosine (Real.cos (2*Real.pi*(p.upper : ℝ))) :=
      DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hm.1
    rcases hm.2 with hsimple | hquotient
    · have ha0 : (0 : ℝ) ≤ (p.reference : ℝ) := by exact_mod_cast hc.1.1.1.2.1
      have hau : (p.reference : ℝ) ≤ 1/2 := by
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
          (Rat.cast_le (K := ℝ).mpr (hc.1.1.1.2.2.1))
      have hx0 : (0 : ℝ) ≤ (p.upper : ℝ) := by exact_mod_cast hc.1.1.1.2.2.2.1
      have hxu : (p.upper : ℝ) ≤ 1/2 := by
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
          (Rat.cast_le (K := ℝ).mpr hupper)
      by_cases horder : p.reference ≤ p.upper
      · have hmulo : p.curvature ≤ p.endpointCosine.lo := by
          simpa [simpleCurvatureCheck, horder] using hsimple
        have horderR : (p.reference : ℝ) ≤ (p.upper : ℝ) := by exact_mod_cast horder
        have hbound := DiskCovering.N22.Lower.Energy.CosineIntegralRemainder.cos_upper_le_coefficient
          (a := 2*Real.pi*(p.reference : ℝ)) (x := 2*Real.pi*(p.upper : ℝ))
          (upper := 2*Real.pi*(p.upper : ℝ)) (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left horderR (by positivity)) le_rfl
          (by nlinarith [Real.pi_pos])
        exact (by exact_mod_cast hmulo : (p.curvature : ℝ) ≤ (p.endpointCosine.lo : ℝ)).trans
          (hend.1.trans hbound)
      · have hmulo : p.curvature ≤ p.cosine.lo := by
          simpa [simpleCurvatureCheck, horder] using hsimple
        have horderR : (p.upper : ℝ) ≤ (p.reference : ℝ) := by
          exact_mod_cast (le_of_not_ge horder)
        have hbound := DiskCovering.N22.Lower.Energy.CosineIntegralRemainder.cos_upper_le_coefficient
          (a := 2*Real.pi*(p.reference : ℝ)) (x := 2*Real.pi*(p.upper : ℝ))
          (upper := 2*Real.pi*(p.reference : ℝ)) (by positivity) (by positivity)
          le_rfl (mul_le_mul_of_nonneg_left horderR (by positivity))
          (by nlinarith [Real.pi_pos])
        exact (by exact_mod_cast hmulo : (p.curvature : ℝ) ≤ (p.cosine.lo : ℝ)).trans
          (hcos.1.trans hbound)
    ·
      let d : ℝ := 2*Real.pi*(p.upper : ℝ)-2*Real.pi*(p.reference : ℝ)
      have hd : Contains (stepBounds p) d := by
        convert scaleBounds_contains DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains
          (2*(p.upper-p.reference)) using 1 <;> simp [stepBounds, d]
        ring
      have hn : Contains (numeratorBounds p)
          (2*(Real.cos (2*Real.pi*(p.reference : ℝ))-
            Real.cos (2*Real.pi*(p.upper : ℝ))-
            Real.sin (2*Real.pi*(p.reference : ℝ))*d)) := by
        convert scaleBounds_contains
          (subBounds_contains (subBounds_contains hcos hend) (mulBounds_contains hsin hd))
          2 using 1 <;> simp [numeratorBounds]
        ring
      have hl : Contains (curvatureLeft p) ((p.curvature : ℝ)*d^2) := by
        unfold curvatureLeft
        convert scaleBounds_contains (mulBounds_contains hd hd) p.curvature using 1
        ring
      have hquotientR : ((curvatureLeft p).hi : ℝ) ≤ ((numeratorBounds p).lo : ℝ) :=
        Rat.cast_le (K := ℝ).mpr hquotient
      have hcompare : (p.curvature : ℝ)*d^2 ≤
          2*(Real.cos (2*Real.pi*(p.reference : ℝ))-
            Real.cos (2*Real.pi*(p.upper : ℝ))-
            Real.sin (2*Real.pi*(p.reference : ℝ))*d) :=
        hl.2.trans (hquotientR.trans hn.1)
      have hne : (p.upper : ℝ) ≠ (p.reference : ℝ) := by exact_mod_cast heq
      have hdne : d ≠ 0 := by
        dsimp [d]
        intro h
        apply hne
        have hpi := Real.pi_pos
        nlinarith
      have hs : 0 < d^2 := sq_pos_of_ne_zero hdne
      have hi := DiskCovering.N22.Lower.Energy.CosineIntegralRemainder.remainder_identity
        (2*Real.pi*(p.reference : ℝ)) (2*Real.pi*(p.upper : ℝ))
      change _ = _ / 2 * d^2 at hi
      apply (mul_le_mul_iff_left₀ hs).mp
      nlinarith

theorem tangent_lower {n : ℕ} (p : Pair n) (hp : pairCheck p = true)
    {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ (p.upper : ℝ)) :
    1-Real.cos (2*Real.pi*(p.reference : ℝ)) +
      Real.sin (2*Real.pi*(p.reference : ℝ)) *
        (2*Real.pi*u-2*Real.pi*(p.reference : ℝ)) +
      (p.curvature : ℝ)/2*(2*Real.pi*u-2*Real.pi*(p.reference : ℝ))^2 ≤
      1-Real.cos (2*Real.pi*u) := by
  have hc := pairCheck_parts hp
  have href0 : (0 : ℝ) ≤ (p.reference : ℝ) := by exact_mod_cast hc.1.1.1.2.1
  have href1 : (p.reference : ℝ) ≤ 1/2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ).mpr (hc.1.1.1.2.2.1))
  by_cases hhalf : p.upper ≤ 1/2
  · have hupper : (p.upper : ℝ) ≤ 1/2 := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ).mpr hhalf)
    exact DiskCovering.N22.Lower.Energy.CosineIntegralRemainder.half_turn_lower
      (by positivity) (by nlinarith [Real.pi_pos]) (by positivity)
      (mul_le_mul_of_nonneg_left hu (by positivity))
      (by nlinarith [Real.pi_pos]) (curvature_sound p hp hhalf)
  · have hmu : p.curvature ≤ -1 := by
      simpa only [curvatureCheck, ite_eq_right hhalf, decide_eq_true_eq] using hc.2
    have hmuR : (p.curvature : ℝ) ≤ -1 := by exact_mod_cast hmu
    have hl := DiskCovering.N22.Lower.Energy.CosineIntegralRemainder.universal_lower
      (2*Real.pi*(p.reference : ℝ)) (2*Real.pi*u)
    have hm := mul_le_mul_of_nonneg_right hmuR
      (sq_nonneg (2*Real.pi*u-2*Real.pi*(p.reference : ℝ)))
    nlinarith

noncomputable def c0 {n : ℕ} (p : Pair n) : ℝ :=
  2*(p.weight : ℝ)*(1-Real.cos (2*Real.pi*(p.reference : ℝ)))
noncomputable def c1 {n : ℕ} (p : Pair n) : ℝ :=
  2*(p.weight : ℝ)*Real.pi*Real.sin (2*Real.pi*(p.reference : ℝ))
noncomputable def c2 {n : ℕ} (p : Pair n) : ℝ :=
  4*(p.weight : ℝ)*(p.curvature : ℝ)*Real.pi^2

theorem entry_le {n : ℕ} (p : Pair n) (hp : pairCheck p = true) (i j : Fin n) :
    (entry p i j : ℝ) ≤ c0 p + c1 p*((p.direction i : ℝ)+(p.direction j : ℝ)) +
      c2 p*(p.direction i : ℝ)*(p.direction j : ℝ) := by
  have hc := pairCheck_parts hp
  have hcos : Contains p.cosine (Real.cos (2*Real.pi*(p.reference : ℝ))) :=
    DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hc.1.1.2
  have hsin : Contains p.sine (Real.sin (2*Real.pi*(p.reference : ℝ))) :=
    DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hc.1.2
  have h0 : Contains (constantBounds p) (c0 p) := by
    convert scaleBounds_contains
      (subBounds_contains (pointBounds_contains 1) hcos) (2*p.weight) using 1 <;>
      simp [constantBounds, c0, mul_comm]
  have h1 : Contains (linearBounds p) (c1 p) := by
    convert scaleBounds_contains (mulBounds_contains DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains hsin)
      (2*p.weight) using 1 <;> simp [linearBounds, c1, mul_comm, mul_left_comm, mul_assoc]
  have h2 : Contains (quadraticBounds p) (c2 p) := by
    convert scaleBounds_contains
      (mulBounds_contains DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains)
      (4*p.weight*p.curvature) using 1 <;> simp [quadraticBounds, c2, pow_two, mul_comm, mul_left_comm, mul_assoc]
  have he := addBounds_contains h0
    (addBounds_contains (scaleBounds_contains h1 (p.direction i+p.direction j))
      (scaleBounds_contains h2 (p.direction i*p.direction j)))
  have he' := he.1
  change (entry p i j : ℝ) ≤ _ at he'
  push_cast at he'
  nlinarith only [he']

private theorem quad_eq_average {n : ℕ} (M : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    DiskCovering.Energy.Graph.GramDomination.quad M x = DiskCovering.Energy.Analytic.QuadraticSimplex.average x M := by
  unfold DiskCovering.Energy.Graph.GramDomination.quad DiskCovering.Energy.Analytic.QuadraticSimplex.average
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem pair_minorant {n : ℕ} (p : Pair n) (hp : pairCheck p = true)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hlo : 0 ≤ turn p x) (hhi : turn p x ≤ (p.upper : ℝ)) :
    DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (entry p i j : ℝ)) x ≤ pairEnergy p x := by
  let z : Fin n → ℝ := fun i => (p.direction i : ℝ)
  have hpoint : ∀ i j, (entry p i j : ℝ) ≤
      DiskCovering.Energy.Analytic.QuadraticSimplex.polar z (c0 p) (2*c1 p) (c2 p) i j := by
    intro i j
    convert entry_le p hp i j using 1
    dsimp [DiskCovering.Energy.Analytic.QuadraticSimplex.polar, z]
    ring
  have havg := DiskCovering.Energy.Analytic.QuadraticSimplex.average_mono x hx _ _ hpoint
  rw [DiskCovering.Energy.Analytic.QuadraticSimplex.polar_representation x z hsum] at havg
  rw [quad_eq_average]
  apply havg.trans
  have ht := tangent_lower p hp hlo hhi
  have hw : (0 : ℝ) ≤ (p.weight : ℝ) := by
    exact_mod_cast (pairCheck_parts hp).1.1.1.1
  have hw₂ : 0 ≤ 2*(p.weight : ℝ) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left ht hw₂
  convert hscaled using 1 <;> dsimp [c0, c1, c2, pairEnergy, turn, z]
  ring

def matrixCheck {n terms : ℕ} (pairs : Fin terms → Pair n)
    (Q : Fin n → Fin n → ℚ) (target : ℚ) : Bool :=
  decide (∀ e, pairCheck (pairs e) = true) &&
  decide (∀ i j, Q i j + target ≤ ∑ e, entry (pairs e) i j)

/-- The finite checked matrix bounds the stated cosine energy on the entire
closed phase domain.  The eventual geometric adapter supplies those phases. -/
theorem matrixCheck_sound {n terms : ℕ} (pairs : Fin terms → Pair n)
    (Q : Fin n → Fin n → ℚ) (target : ℚ)
    (hcheck : matrixCheck pairs Q target = true)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hphase : ∀ e, 0 ≤ turn (pairs e) x ∧
      turn (pairs e) x ≤ ((pairs e).upper : ℝ)) :
    DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (Q i j : ℝ)) x + target ≤
      ∑ e, pairEnergy (pairs e) x := by
  have hc : (∀ e, pairCheck (pairs e) = true) ∧
      (∀ i j, Q i j+target ≤ ∑ e, entry (pairs e) i j) := by
    simpa only [matrixCheck, Bool.and_eq_true, decide_eq_true_eq] using hcheck
  have hentry : ∀ i j, (Q i j : ℝ)+(target : ℝ) ≤
      ∑ e, (entry (pairs e) i j : ℝ) := by
    intro i j
    exact_mod_cast hc.2 i j
  have hsumQ := DiskCovering.Energy.Analytic.QuadraticSimplex.average_mono x hx _ _ hentry
  rw [DiskCovering.Energy.Analytic.QuadraticSimplex.average_add, DiskCovering.Energy.Analytic.QuadraticSimplex.average_const x hsum] at hsumQ
  have hswap : DiskCovering.Energy.Analytic.QuadraticSimplex.average x
      (fun i j => ∑ e, (entry (pairs e) i j : ℝ)) =
      ∑ e, DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (entry (pairs e) i j : ℝ)) x := by
    unfold DiskCovering.Energy.Analytic.QuadraticSimplex.average DiskCovering.Energy.Graph.GramDomination.quad
    simp only [Finset.mul_sum]
    calc
      _ = ∑ i, ∑ e, ∑ j, x i*x j*(entry (pairs e) i j : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _ = ∑ e, ∑ i, ∑ j, x i*x j*(entry (pairs e) i j : ℝ) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
  rw [hswap, ← quad_eq_average] at hsumQ
  exact hsumQ.trans (Finset.sum_le_sum (fun e he =>
    pair_minorant (pairs e) (hc.1 e) x hx hsum (hphase e).1 (hphase e).2))

end DiskCovering.N22.Lower.Exact.CosineSimplexCertificate
