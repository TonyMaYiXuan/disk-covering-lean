module

public import DiskCovering.Energy.Analytic.RadianCosineEnvelope
public import DiskCovering.Energy.Analytic.QuadraticSimplex
public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

/-! A rational certificate for a quadratic lower bound on an entire angle
simplex.  Endpoints are measured in turns.  The range may cross zero or one;
the checked interval stays in [-1/2,3/2], whose only interior cosine minimum
is at the half turn.  All continuous claims below are proved, not fields of
the finite input. -/

namespace DiskCovering.N21.Lower.Residual.AngleTaylor

open scoped BigOperators
open Exact.Interval Energy.Analytic.QuadraticSimplex

def reducedTurn (u : ℚ) : ℚ :=
  if u < 0 then -u else if u ≤ 1 then u else u - 1

theorem reduced_cos (u : ℚ) :
    Real.cos (2 * Real.pi * (reducedTurn u : ℝ)) =
      Real.cos (2 * Real.pi * (u : ℝ)) := by
  unfold reducedTurn
  split_ifs with hn h1
  · push_cast
    rw [show 2 * Real.pi * -(u : ℝ) = -(2 * Real.pi * (u : ℝ)) by ring,
      Real.cos_neg]
  · rfl
  · push_cast
    rw [show 2 * Real.pi * ((u : ℝ) - 1) = 2 * Real.pi * (u : ℝ) - 2 * Real.pi by ring]
    simp [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]

private theorem cosine_min_on_pi_interval {l u x : ℝ}
    (hl : -Real.pi ≤ l) (hu : u ≤ Real.pi)
    (hx : l ≤ x ∧ x ≤ u) :
    min (Real.cos l) (Real.cos u) ≤ Real.cos x := by
  by_cases hp : 0 ≤ x
  · exact (min_le_right _ _).trans
      (Real.cos_le_cos_of_nonneg_of_le_pi hp hu hx.2)
  · have hxn : 0 ≤ -x := by linarith
    have hln : -l ≤ Real.pi := by linarith
    have hxl : -x ≤ -l := by linarith [hx.1]
    have h := Real.cos_le_cos_of_nonneg_of_le_pi hxn hln hxl
    simp only [Real.cos_neg] at h
    exact (min_le_left _ _).trans h

theorem cosine_window {l u x m : ℝ}
    (hl : -Real.pi ≤ l) (hu : u ≤ 3 * Real.pi)
    (hx : l ≤ x ∧ x ≤ u)
    (hm : if l ≤ Real.pi ∧ Real.pi ≤ u then m ≤ -1
      else m ≤ min (Real.cos l) (Real.cos u)) :
    m ≤ Real.cos x := by
  by_cases hc : l ≤ Real.pi ∧ Real.pi ≤ u
  · have hm' : m ≤ -1 := by simpa [hc] using hm
    exact hm'.trans (Real.neg_one_le_cos x)
  · have he : m ≤ min (Real.cos l) (Real.cos u) := by simpa [hc] using hm
    by_cases hu' : u ≤ Real.pi
    · exact he.trans (cosine_min_on_pi_interval hl hu' hx)
    · have hl' : Real.pi < l := by
        by_contra h
        exact hc ⟨le_of_not_gt h, (lt_of_not_ge hu').le⟩
      have h := cosine_min_on_pi_interval
        (l := 2 * Real.pi - u) (u := 2 * Real.pi - l)
        (x := 2 * Real.pi - x) (by linarith) (by linarith)
        ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp only [Real.cos_two_pi_sub] at h
      rw [min_comm] at h
      exact he.trans h

structure Term (n : ℕ) where
  lowerTurn : ℚ
  upperTurn : ℚ
  reference : ℚ
  sine : Bounds
  cosine : Bounds
  endpointLower : Bounds
  endpointUpper : Bounds
  curvature : ℚ
  phase : Fin n → ℚ
  lower : Fin n → Fin n → ℚ

def phaseBounds {n : ℕ} (t : Term n) (i : Fin n) : Bounds :=
  scaleBounds Exact.Interval.ScalarTrigInterval.piBounds (2 * t.phase i)

def coefficientBounds {n : ℕ} (t : Term n) (i j : Fin n) : Bounds :=
  addBounds (scaleBounds (subBounds (pointBounds 1) t.cosine) 2)
    (addBounds
      (mulBounds t.sine (addBounds (phaseBounds t i) (phaseBounds t j)))
      (scaleBounds (mulBounds (phaseBounds t i) (phaseBounds t j)) t.curvature))

def check {n : ℕ} (t : Term n) : Bool :=
  Exact.Interval.RationalTrig.checkSinTurn t.reference t.sine.lo t.sine.hi &&
  Exact.Interval.RationalTrig.checkCosTurn t.reference t.cosine.lo t.cosine.hi &&
  Exact.Interval.RationalTrig.checkCosTurn (reducedTurn t.lowerTurn)
    t.endpointLower.lo t.endpointLower.hi &&
  Exact.Interval.RationalTrig.checkCosTurn (reducedTurn t.upperTurn)
    t.endpointUpper.lo t.endpointUpper.hi &&
  decide ((-1 / 2 : ℚ) ≤ t.lowerTurn ∧ t.upperTurn ≤ 3 / 2 ∧
    t.lowerTurn ≤ t.reference ∧ t.reference ≤ t.upperTurn ∧
    (∀ i, t.lowerTurn - t.reference ≤ t.phase i ∧
      t.phase i ≤ t.upperTurn - t.reference) ∧
    (if t.lowerTurn ≤ 1 / 2 ∧ 1 / 2 ≤ t.upperTurn then t.curvature ≤ -1
      else t.curvature ≤ min t.endpointLower.lo t.endpointUpper.lo) ∧
    (∀ i j, t.lower i j ≤ (coefficientBounds t i j).lo))

theorem simplex_interval {n : ℕ} (x z : Fin n → ℝ) (l u : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (hz : ∀ i, l ≤ z i ∧ z i ≤ u) :
    l ≤ ∑ i, x i * z i ∧ ∑ i, x i * z i ≤ u := by
  constructor
  · calc
      l = ∑ i, x i * l := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hz i).1 (hx i))
  · calc
      _ ≤ ∑ i, x i * u := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hz i).2 (hx i))
      _ = u := by rw [← Finset.sum_mul, hs, one_mul]

/-- Rational coefficient checking is independent of the particular
analytic proof used for the Taylor remainder. -/
theorem polynomial_bound {n : ℕ} (t : Term n)
    (hsin : Exact.Interval.RationalTrig.checkSinTurn t.reference t.sine.lo t.sine.hi = true)
    (hcos : Exact.Interval.RationalTrig.checkCosTurn t.reference t.cosine.lo t.cosine.hi = true)
    (hcoeff : ∀ i j, t.lower i j ≤ (coefficientBounds t i j).lo)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    average x (fun i j => (t.lower i j : ℝ)) ≤
      2 * (1 - Real.cos (2 * Real.pi * (t.reference : ℝ))) +
        2 * Real.sin (2 * Real.pi * (t.reference : ℝ)) *
          (∑ i, x i * (2 * Real.pi * (t.phase i : ℝ))) +
        (t.curvature : ℝ) * (∑ i, x i * (2 * Real.pi * (t.phase i : ℝ))) ^ 2 := by
  have sinB := Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hsin
  have cosB := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hcos
  let z : Fin n → ℝ := fun i => 2 * Real.pi * (t.phase i : ℝ)
  let a : ℝ := 2 * Real.pi * (t.reference : ℝ)
  have hterm (i j : Fin n) : (t.lower i j : ℝ) ≤
      polar z (2 * (1 - Real.cos a)) (2 * Real.sin a) t.curvature i j := by
    have hzi : Contains (phaseBounds t i) (z i) := by
      simpa [phaseBounds, z, mul_assoc, mul_left_comm, mul_comm] using
        scaleBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains (2 * t.phase i)
    have hzj : Contains (phaseBounds t j) (z j) := by
      simpa [phaseBounds, z, mul_assoc, mul_left_comm, mul_comm] using
        scaleBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains (2 * t.phase j)
    have hb := addBounds_contains
      (scaleBounds_contains (subBounds_contains (pointBounds_contains 1) cosB) 2)
      (addBounds_contains (mulBounds_contains sinB (addBounds_contains hzi hzj))
        (scaleBounds_contains (mulBounds_contains hzi hzj) t.curvature))
    have hlow : (t.lower i j : ℝ) ≤ ((coefficientBounds t i j).lo : ℝ) := by
      exact_mod_cast hcoeff i j
    have hB : Contains (coefficientBounds t i j)
        (polar z (2 * (1 - Real.cos a)) (2 * Real.sin a) t.curvature i j) := by
      convert hb using 1 <;> dsimp [coefficientBounds, polar, a]
      ring
    exact hlow.trans hB.1
  have hpoly := average_mono x hx _ _ hterm
  rw [polar_representation x z hs] at hpoly
  exact hpoly

theorem sound {n : ℕ} (t : Term n) (ht : check t = true)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    average x (fun i j => (t.lower i j : ℝ)) ≤
      2 * (1 - Real.cos (2 * Real.pi *
        ((t.reference : ℝ) + ∑ i, x i * (t.phase i : ℝ)))) := by
  have hc := ht
  simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨hsin, hcos⟩, hcl⟩, hcu⟩, hdata⟩
  rcases hdata with ⟨hl, hu, hlr, hru, hp, hm, hcoeff⟩
  have sinB : Contains t.sine (Real.sin (2 * Real.pi * (t.reference : ℝ))) :=
    Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hsin
  have cosB : Contains t.cosine (Real.cos (2 * Real.pi * (t.reference : ℝ))) :=
    Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hcos
  have cosL := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hcl
  have cosU := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hcu
  rw [reduced_cos] at cosL cosU
  let z : Fin n → ℝ := fun i => 2 * Real.pi * (t.phase i : ℝ)
  let a : ℝ := 2 * Real.pi * (t.reference : ℝ)
  let l : ℝ := 2 * Real.pi * (t.lowerTurn : ℝ)
  let u : ℝ := 2 * Real.pi * (t.upperTurn : ℝ)
  have hlR : -(1 / 2 : ℝ) ≤ (t.lowerTurn : ℝ) := by
    have h : ((-1 / 2 : ℚ) : ℝ) ≤ (t.lowerTurn : ℝ) := by exact_mod_cast hl
    norm_num at h ⊢
    exact h
  have huR : (t.upperTurn : ℝ) ≤ 3 / 2 := by
    have h : (t.upperTurn : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := by exact_mod_cast hu
    norm_num at h ⊢
    exact h
  have hlrR : (t.lowerTurn : ℝ) ≤ (t.reference : ℝ) := by exact_mod_cast hlr
  have hruR : (t.reference : ℝ) ≤ (t.upperTurn : ℝ) := by exact_mod_cast hru
  have hpR (i : Fin n) : l - a ≤ z i ∧ z i ≤ u - a := by
    have hpi : (t.lowerTurn : ℝ) - t.reference ≤ (t.phase i : ℝ) ∧
        (t.phase i : ℝ) ≤ (t.upperTurn : ℝ) - t.reference := by exact_mod_cast hp i
    dsimp [l, a, u, z]
    constructor <;> nlinarith [Real.pi_pos]
  have hrange := simplex_interval x z (l - a) (u - a) hx hs hpR
  have hcurv : ∀ y ∈ Set.Icc l u, (t.curvature : ℝ) ≤ Real.cos y := by
    intro y hy
    apply cosine_window (by dsimp [l]; nlinarith [Real.pi_pos])
      (by dsimp [u]; nlinarith [Real.pi_pos]) hy
    by_cases hc : t.lowerTurn ≤ (1 / 2 : ℚ) ∧ (1 / 2 : ℚ) ≤ t.upperTurn
    · have hh : t.curvature ≤ -1 := by simpa only [ite_eq_left hc] using hm
      have hhR : (t.curvature : ℝ) ≤ -1 := by exact_mod_cast hh
      have hcond : l ≤ Real.pi ∧ Real.pi ≤ u := by
        have hR : (t.lowerTurn : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (t.upperTurn : ℝ) := by
          constructor
          · have h : (t.lowerTurn : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hc.1
            norm_num at h ⊢
            exact h
          · have h : ((1 / 2 : ℚ) : ℝ) ≤ (t.upperTurn : ℝ) := by exact_mod_cast hc.2
            norm_num at h ⊢
            exact h
        dsimp [l, u]
        constructor <;> nlinarith [Real.pi_pos]
      simpa [hcond] using hhR
    · have hh : t.curvature ≤ min t.endpointLower.lo t.endpointUpper.lo := by
        have hh' := hm
        simp only [ite_eq_right hc] at hh'
        exact hh'
      have hhR : (t.curvature : ℝ) ≤ min (t.endpointLower.lo : ℝ) t.endpointUpper.lo := by
        exact_mod_cast hh
      have hcond : ¬ (l ≤ Real.pi ∧ Real.pi ≤ u) := by
        intro h
        apply hc
        have hR : (t.lowerTurn : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (t.upperTurn : ℝ) := by
          dsimp [l, u] at h
          constructor <;> nlinarith [Real.pi_pos, h.1, h.2]
        constructor
        · have h : (t.lowerTurn : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by norm_num; exact hR.1
          exact_mod_cast h
        · have h : ((1 / 2 : ℚ) : ℝ) ≤ (t.upperTurn : ℝ) := by norm_num; exact hR.2
          exact_mod_cast h
      simpa [hcond, l, u] using hhR.trans (min_le_min cosL.1 cosU.1)
  have hterm (i j : Fin n) : (t.lower i j : ℝ) ≤
      polar z (2 * (1 - Real.cos a)) (2 * Real.sin a) t.curvature i j := by
    have hzi : Contains (phaseBounds t i) (z i) := by
      simpa [phaseBounds, z, mul_assoc, mul_left_comm, mul_comm] using
        scaleBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains (2 * t.phase i)
    have hzj : Contains (phaseBounds t j) (z j) := by
      simpa [phaseBounds, z, mul_assoc, mul_left_comm, mul_comm] using
        scaleBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains (2 * t.phase j)
    have hb := addBounds_contains
      (scaleBounds_contains (subBounds_contains (pointBounds_contains 1) cosB) 2)
      (addBounds_contains (mulBounds_contains sinB (addBounds_contains hzi hzj))
        (scaleBounds_contains (mulBounds_contains hzi hzj) t.curvature))
    have hlow : (t.lower i j : ℝ) ≤ ((coefficientBounds t i j).lo : ℝ) := by
      exact_mod_cast hcoeff i j
    have hB : Contains (coefficientBounds t i j)
        (polar z (2 * (1 - Real.cos a)) (2 * Real.sin a) t.curvature i j) := by
      convert hb using 1 <;> dsimp [coefficientBounds, polar, a]
      ring
    exact hlow.trans hB.1
  have hpoly := average_mono x hx _ _ hterm
  rw [polar_representation x z hs] at hpoly
  have htangent := Energy.Analytic.RadianCosineEnvelope.oneSubCos_ge_tangent_of_interval_curvature
    (lo := l) (hi := u) (a := a) (x := a + ∑ i, x i * z i)
    (m := (t.curvature : ℝ))
    (by dsimp [l, a]; nlinarith [Real.pi_pos])
    (by dsimp [u, a]; nlinarith [Real.pi_pos])
    (by linarith [hrange.1]) (by linarith [hrange.2]) hcurv
  have heq : a + ∑ i, x i * z i =
      2 * Real.pi * ((t.reference : ℝ) + ∑ i, x i * (t.phase i : ℝ)) := by
    dsimp [a, z]
    rw [mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← heq]
  nlinarith [htangent]

end DiskCovering.N21.Lower.Residual.AngleTaylor
