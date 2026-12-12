module

public import DiskCovering.N21.Lower.Residual.WholeArc
public import DiskCovering.N21.Lower.Residual.CappedMatrix

@[expose] public section

namespace DiskCovering.N21.Lower.Residual.WholeArcTerm

open scoped BigOperators
open Exact.Interval Energy.Analytic.QuadraticSimplex

abbrev Term := DiskCovering.N21.Lower.Residual.AngleTaylor.Term 14

def endpoint (t : Term) : ℚ :=
  if t.reference ≤ 1 / 2 then t.upperTurn else t.lowerTurn
def extent (t : Term) : ℚ :=
  if t.reference ≤ 1 / 2 then t.upperTurn else 1 - t.lowerTurn
def endpointCosine (t : Term) : Bounds :=
  if t.reference ≤ 1 / 2 then t.endpointUpper else t.endpointLower
def endpointStep (t : Term) : Bounds :=
  scaleBounds Exact.Interval.ScalarTrigInterval.piBounds (2 * (endpoint t - t.reference))
def endpointRemainder (t : Term) : Bounds :=
  subBounds
    (scaleBounds (subBounds (subBounds t.cosine (endpointCosine t))
      (mulBounds t.sine (endpointStep t))) 2)
    (scaleBounds (mulBounds (endpointStep t) (endpointStep t)) t.curvature)

def check (C : ℚ) (t : Term) : Bool :=
  Exact.Interval.RationalTrig.checkSinTurn t.reference t.sine.lo t.sine.hi &&
  Exact.Interval.RationalTrig.checkCosTurn t.reference t.cosine.lo t.cosine.hi &&
  Exact.Interval.RationalTrig.checkCosTurn t.lowerTurn t.endpointLower.lo t.endpointLower.hi &&
  Exact.Interval.RationalTrig.checkCosTurn t.upperTurn t.endpointUpper.lo t.endpointUpper.hi &&
  DiskCovering.N21.Lower.Residual.CappedMatrix.minimumCheckAt C t.phase (t.lowerTurn - t.reference) &&
  DiskCovering.N21.Lower.Residual.CappedMatrix.minimumCheckAt C (fun i => -t.phase i) (t.reference - t.upperTurn) &&
  decide (0 ≤ t.lowerTurn ∧ t.lowerTurn ≤ t.reference ∧
    t.reference ≤ t.upperTurn ∧ t.upperTurn ≤ 1 ∧
    (if extent t ≤ 1 / 2 then
      t.curvature ≤ t.cosine.lo ∧
        (endpoint t = t.reference ∨ 0 ≤ (endpointRemainder t).lo)
     else t.curvature ≤ -1) ∧
    (∀ i j, t.lower i j ≤ (DiskCovering.N21.Lower.Residual.AngleTaylor.coefficientBounds t i j).lo))

theorem sound (C : ℚ) (t : Term) (ht : check C t = true)
    (x : Fin 14 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hcap : ∀ i, x i ≤ (C : ℝ)) (hs : ∑ i, x i = 1) :
    average x (fun i j => (t.lower i j : ℝ)) ≤
      2 * (1 - Real.cos (2 * Real.pi *
        ((t.reference : ℝ) + ∑ i, x i * (t.phase i : ℝ)))) := by
  have hc := ht
  simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hsin,hcos⟩,hlo⟩,hhi⟩,hphaseLo⟩,hphaseHi⟩,hdata⟩
  rcases hdata with ⟨hl0,hlr,hrh,hh1,hm,hcoeff⟩
  have sinB := Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hsin
  have cosB := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hcos
  have cosL := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hlo
  have cosU := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hhi
  let θ : ℝ := (t.reference : ℝ) + ∑ i, x i * (t.phase i : ℝ)
  let a : ℝ := 2 * Real.pi * (t.reference : ℝ)
  let y : ℝ := 2 * Real.pi * θ
  let e : ℝ := 2 * Real.pi * (endpoint t : ℝ)
  have hphaseL := DiskCovering.N21.Lower.Residual.CappedMatrix.minimumCheckAt_sound C t.phase
    (t.lowerTurn - t.reference) hphaseLo x hx hcap hs
  have hphaseH := DiskCovering.N21.Lower.Residual.CappedMatrix.minimumCheckAt_sound C (fun i => -t.phase i)
    (t.reference - t.upperTurn) hphaseHi x hx hcap hs
  simp only [Rat.cast_sub, Rat.cast_neg, mul_neg, Finset.sum_neg_distrib] at hphaseL hphaseH
  have hθ : (t.lowerTurn : ℝ) ≤ θ ∧ θ ≤ (t.upperTurn : ℝ) := by
    dsimp [θ]
    constructor <;> linarith
  have h0R : (0 : ℝ) ≤ t.lowerTurn := by exact_mod_cast hl0
  have hlrR : (t.lowerTurn : ℝ) ≤ t.reference := by exact_mod_cast hlr
  have hrhR : (t.reference : ℝ) ≤ t.upperTurn := by exact_mod_cast hrh
  have h1R : (t.upperTurn : ℝ) ≤ 1 := by exact_mod_cast hh1
  have hpoly := DiskCovering.N21.Lower.Residual.AngleTaylor.polynomial_bound t hsin hcos hcoeff x hx hs
  have hsum : (∑ i, x i * (2 * Real.pi * (t.phase i : ℝ))) = y - a := by
    calc
      _ = 2 * Real.pi * (∑ i, x i * (t.phase i : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = y - a := by dsimp [y,a,θ]; ring
  rw [hsum] at hpoly
  have htangent : 1 - Real.cos a + Real.sin a * (y - a) +
      ((t.curvature : ℝ) / 2) * (y - a)^2 ≤ 1 - Real.cos y := by
    by_cases hsmall : extent t ≤ 1 / 2
    · have hm' : t.curvature ≤ t.cosine.lo ∧
          (endpoint t = t.reference ∨ 0 ≤ (endpointRemainder t).lo) := by
        rwa [ite_eq_left hsmall] at hm
      have hcurvLo : (t.curvature : ℝ) ≤ (t.cosine.lo : ℝ) := by
        exact_mod_cast hm'.1
      have hcurv : (t.curvature : ℝ) ≤ Real.cos a := hcurvLo.trans cosB.1
      have hend : 1 - Real.cos a + Real.sin a * (e - a) +
          ((t.curvature : ℝ) / 2) * (e - a)^2 ≤ 1 - Real.cos e := by
        rcases hm'.2 with heq | hbound
        · have hea : e = a := by simp only [e,a,heq]
          simp [hea]
        · have hecos : Contains (endpointCosine t) (Real.cos e) := by
            by_cases hf : t.reference ≤ 1 / 2
            · simpa only [endpointCosine, endpoint, ite_eq_left hf, e, Contains] using cosU
            · simpa only [endpointCosine, endpoint, ite_eq_right hf, e, Contains] using cosL
          have hstep : Contains (endpointStep t) (e - a) := by
            have h := scaleBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains
              (2 * (endpoint t - t.reference))
            convert h using 1 <;> push_cast <;> dsimp [endpointStep,e,a]
            ring
          have hrem := subBounds_contains
            (scaleBounds_contains
              (subBounds_contains (subBounds_contains cosB hecos)
                (mulBounds_contains sinB hstep)) 2)
            (scaleBounds_contains (mulBounds_contains hstep hstep) t.curvature)
          have hz : (0 : ℝ) ≤ (endpointRemainder t).lo := by exact_mod_cast hbound
          have hnn := hz.trans hrem.1
          change 0 ≤ (Real.cos a - Real.cos e - Real.sin a * (e - a)) * (2 : ℝ) -
            (e - a) * (e - a) * (t.curvature : ℝ) at hnn
          nlinarith only [hnn]
      by_cases hf : t.reference ≤ 1 / 2
      · have htopQ : t.upperTurn ≤ (1 : ℚ) / 2 := by
          simpa only [extent, ite_eq_left hf] using hsmall
        have htop : (t.upperTurn : ℝ) ≤ 1 / 2 := by
          have hcast : (t.upperTurn : ℝ) ≤ (((1 : ℚ) / 2 : ℚ) : ℝ) := by
            exact_mod_cast htopQ
          simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hcast
        have heq : e = 2 * Real.pi * (t.upperTurn : ℝ) := by
          simp only [e, endpoint, ite_eq_left hf]
        have hscale : 0 ≤ 2 * Real.pi := by positivity
        refine DiskCovering.N21.Lower.Residual.WholeArc.lower_of_endpoint (mul_nonneg hscale (h0R.trans hlrR))
          ?_ ?_ ⟨mul_nonneg hscale (h0R.trans hθ.1), ?_⟩ hcurv hend
        · rw [heq]
          exact mul_le_mul_of_nonneg_left hrhR hscale
        · rw [heq]
          calc
            _ ≤ 2 * Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left htop hscale
            _ = Real.pi := by ring
        · rw [heq]
          exact mul_le_mul_of_nonneg_left hθ.2 hscale
      · have heq : e = 2 * Real.pi * (t.lowerTurn : ℝ) := by
          simp only [e, endpoint, ite_eq_right hf]
        have htopQ : (1 : ℚ) - t.lowerTurn ≤ 1 / 2 := by
          simpa only [extent, ite_eq_right hf] using hsmall
        have htop : (1 : ℝ) - t.lowerTurn ≤ 1 / 2 := by
          have hcast : (((1 : ℚ) - t.lowerTurn : ℚ) : ℝ) ≤ (((1 : ℚ) / 2 : ℚ) : ℝ) := by
            exact_mod_cast htopQ
          simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hcast
        have hcos (v : ℝ) : Real.cos (2 * Real.pi - v) = Real.cos v :=
          Real.cos_two_pi_sub v
        have hsin (v : ℝ) : Real.sin (2 * Real.pi - v) = -Real.sin v :=
          Real.sin_two_pi_sub v
        have hcurv' : (t.curvature : ℝ) ≤ Real.cos (2 * Real.pi - a) := by
          rwa [hcos]
        have hend' : 1 - Real.cos (2 * Real.pi - a) +
            Real.sin (2 * Real.pi - a) * ((2 * Real.pi - e) - (2 * Real.pi - a)) +
            ((t.curvature : ℝ) / 2) * ((2 * Real.pi - e) - (2 * Real.pi - a))^2 ≤
              1 - Real.cos (2 * Real.pi - e) := by
          simp only [hcos,hsin]
          nlinarith only [hend]
        have ht := DiskCovering.N21.Lower.Residual.WholeArc.lower_of_endpoint
          (a := 2 * Real.pi - a) (b := 2 * Real.pi - e) (x := 2 * Real.pi - y)
          (by dsimp only [a]; nlinarith only [Real.pi_pos, hrhR.trans h1R])
          (by rw [heq]; dsimp only [a]; nlinarith only [Real.pi_pos, hlrR])
          (by rw [heq]; nlinarith only [Real.pi_pos, htop])
          ⟨by dsimp only [y]; nlinarith only [Real.pi_pos, hθ.2.trans h1R],
           by rw [heq]; dsimp only [y]; nlinarith only [Real.pi_pos, hθ.1]⟩ hcurv' hend'
        simp only [hcos,hsin] at ht
        nlinarith only [ht]
    · have hm' : t.curvature ≤ -1 := by rwa [ite_eq_right hsmall] at hm
      exact DiskCovering.N21.Lower.Residual.WholeArc.universal (by exact_mod_cast hm')
  change average x (fun i j => (t.lower i j : ℝ)) ≤ 2 * (1 - Real.cos y)
  change average x (fun i j => (t.lower i j : ℝ)) ≤
    2 * (1 - Real.cos a) + 2 * Real.sin a * (y - a) +
      (t.curvature : ℝ) * (y - a)^2 at hpoly
  nlinarith only [hpoly, htangent]

end DiskCovering.N21.Lower.Residual.WholeArcTerm
