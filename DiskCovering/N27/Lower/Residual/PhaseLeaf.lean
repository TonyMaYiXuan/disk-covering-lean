module

public import DiskCovering.Exact.Interval.AffineBound
public import DiskCovering.Energy.Analytic.CosineCurvature
public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N27.Lower.Classification.NativeKernelBridge

@[expose] public section

/-!
A finite, continuous common-phase leaf checker. It proves the full turn
interval curvature, uses an exact rational Gram factor for the corrected
Hessian, pays every gradient residual on the actual box, and subtracts the
complete projection half-width cost. No continuous lower bound is stored
in a certificate field. The geometric derivation of the domain and of the
Schur conductances is a separate obligation.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseLeaf
open Geometry.Basic (dot)
open scoped BigOperators
open Exact.Interval

abbrev QVec (n : ℕ) := Fin n → ℚ
abbrev RVec (n : ℕ) := Fin n → ℝ

def dotQ {n : ℕ} (a b : QVec n) : ℚ := ∑ i, a i * b i
noncomputable def dotR {n : ℕ} (a : QVec n) (x : RVec n) : ℝ :=
  ∑ i, (a i : ℝ) * x i

def sumBounds {n : ℕ} (b : Fin n → Bounds) : Bounds :=
  ⟨∑ i, (b i).lo, ∑ i, (b i).hi⟩

theorem sumBounds_sound {n : ℕ} (b : Fin n → Bounds) (x : RVec n)
    (h : ∀ i, Contains (b i) (x i)) : Contains (sumBounds b) (∑ i, x i) := by
  constructor
  · simpa only [sumBounds, Rat.cast_sum] using
      Finset.sum_le_sum (fun i _ => (h i).1)
  · simpa only [sumBounds, Rat.cast_sum] using
      Finset.sum_le_sum (fun i _ => (h i).2)

theorem dotR_cast {n : ℕ} (a b : QVec n) :
    dotR a (fun i => (b i : ℝ)) = (dotQ a b : ℝ) := by
  simp only [dotR, dotQ, Rat.cast_sum, Rat.cast_mul]

theorem dotR_sub {n : ℕ} (a : QVec n) (x y : RVec n) :
    dotR a (fun i => x i-y i) = dotR a x-dotR a y := by
  simp only [dotR, mul_sub, Finset.sum_sub_distrib]

structure CosineData (n e : ℕ) where
  frequency : Fin e → QVec n
  weight : QVec e
  lo : QVec e
  hi : QVec e
  curvature : QVec e
  point : QVec n
  cosine : Fin e → Bounds
  sine : Fin e → Bounds
  hessianWeight : QVec e

namespace CosineData

def phaseAt {n e : ℕ} (d : CosineData n e) (j : Fin e) : ℚ :=
  dotQ (d.frequency j) d.point

def hessianBound {n e : ℕ} (d : CosineData n e) (j : Fin e) : Bounds :=
  scaleBounds (mulBounds (nonnegativePowBounds Exact.Interval.ScalarTrigInterval.piBounds 2)
    (pointBounds (d.weight j*d.curvature j))) 8

def check {n e : ℕ} (d : CosineData n e) : Bool :=
  decide (∀ j, 0 ≤ d.weight j ∧ d.lo j ≤ d.phaseAt j ∧ d.phaseAt j ≤ d.hi j ∧
    d.hessianWeight j ≤ (d.hessianBound j).lo) &&
  decide (∀ j, Energy.Analytic.CosineCurvature.check (d.lo j) (d.hi j) (d.curvature j) = true ∧
    Exact.Interval.RationalTrig.checkCosTurn (d.phaseAt j) (d.cosine j).lo (d.cosine j).hi = true ∧
    Exact.Interval.RationalTrig.checkSinTurn (d.phaseAt j) (d.sine j).lo (d.sine j).hi = true)

noncomputable def phase {n e : ℕ} (d : CosineData n e) (j : Fin e) (x : RVec n) : ℝ :=
  dotR (d.frequency j) x

noncomputable def energy {n e : ℕ} (d : CosineData n e) (x : RVec n) : ℝ :=
  ∑ j, 2*(d.weight j : ℝ)*(1-Real.cos (2*Real.pi*d.phase j x))

noncomputable def gradient {n e : ℕ} (d : CosineData n e) (i : Fin n) : ℝ :=
  ∑ j, 4*Real.pi*(d.weight j : ℝ)*Real.sin (2*Real.pi*(d.phaseAt j : ℝ))*
    (d.frequency j i : ℝ)

noncomputable def Domain {n e : ℕ} (d : CosineData n e) (x : RVec n) : Prop :=
  ∀ j, (d.lo j : ℝ) ≤ d.phase j x ∧ d.phase j x ≤ (d.hi j : ℝ)

def energyAtBounds {n e : ℕ} (d : CosineData n e) : Bounds :=
  sumBounds fun j => scaleBounds (subBounds (pointBounds 1) (d.cosine j)) (2*d.weight j)

def gradientBounds {n e : ℕ} (d : CosineData n e) (i : Fin n) : Bounds :=
  sumBounds fun j => scaleBounds (mulBounds Exact.Interval.ScalarTrigInterval.piBounds (d.sine j))
    (4*d.weight j*d.frequency j i)

private theorem checks {n e : ℕ} (d : CosineData n e) (h : d.check = true) :
    (∀ j, 0 ≤ d.weight j ∧ d.lo j ≤ d.phaseAt j ∧ d.phaseAt j ≤ d.hi j ∧
      d.hessianWeight j ≤ (d.hessianBound j).lo) ∧
    (∀ j, Energy.Analytic.CosineCurvature.check (d.lo j) (d.hi j) (d.curvature j) = true ∧
      Exact.Interval.RationalTrig.checkCosTurn (d.phaseAt j) (d.cosine j).lo (d.cosine j).hi = true ∧
      Exact.Interval.RationalTrig.checkSinTurn (d.phaseAt j) (d.sine j).lo (d.sine j).hi = true) := by
  simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using h

theorem energyAtBounds_sound {n e : ℕ} (d : CosineData n e) (h : d.check = true) :
    Contains d.energyAtBounds (d.energy (fun i => (d.point i : ℝ))) := by
  apply sumBounds_sound
  intro j
  have hc := Exact.Interval.RationalTrig.cosTurnBounds_sound (d.phaseAt j)
    (d.cosine j).lo (d.cosine j).hi ((checks d h).2 j).2.1
  have ht := scaleBounds_contains
    (subBounds_contains (pointBounds_contains 1) hc) (2*d.weight j)
  simpa only [phase, dotR_cast, phaseAt, Rat.cast_mul, Rat.cast_ofNat,
    Rat.cast_one, mul_comm] using ht

theorem gradientBounds_sound {n e : ℕ} (d : CosineData n e) (h : d.check = true)
    (i : Fin n) : Contains (d.gradientBounds i) (d.gradient i) := by
  apply sumBounds_sound
  intro j
  have hs := Exact.Interval.RationalTrig.sinTurnBounds_sound (d.phaseAt j)
    (d.sine j).lo (d.sine j).hi ((checks d h).2 j).2.2
  have ht := scaleBounds_contains
    (mulBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains hs)
      (4*d.weight j*d.frequency j i)
  convert ht using 1 ; push_cast ; ring

theorem hessianWeight_le {n e : ℕ} (d : CosineData n e) (h : d.check = true)
    (j : Fin e) : (d.hessianWeight j : ℝ) ≤
      8*Real.pi^2*(d.weight j : ℝ)*(d.curvature j : ℝ) := by
  have hp := nonnegativePowBounds_contains
    (a := Exact.Interval.ScalarTrigInterval.piBounds) (by norm_num [Exact.Interval.ScalarTrigInterval.piBounds])
    Exact.Interval.ScalarTrigInterval.pi_contains 2
  have hm := mulBounds_contains hp (pointBounds_contains (d.weight j*d.curvature j))
  have hs := scaleBounds_contains hm 8
  have hlo : (d.hessianWeight j : ℝ) ≤ (d.hessianBound j).lo := by
    exact_mod_cast ((checks d h).1 j).2.2.2
  have hactual : Contains (d.hessianBound j)
      (8*Real.pi^2*(d.weight j : ℝ)*(d.curvature j : ℝ)) := by
    have heq : Real.pi^2 * ((d.weight j*d.curvature j : ℚ) : ℝ) * (8 : ℝ) =
        8*Real.pi^2*(d.weight j : ℝ)*(d.curvature j : ℝ) := by
      push_cast
      ring
    rw [← heq]
    simpa only [hessianBound, Rat.cast_ofNat] using hs
  exact hlo.trans hactual.1

/-- Full-domain second-order support for the true finite cosine energy. -/
theorem quadratic_tangent {n e : ℕ} (d : CosineData n e) (h : d.check = true)
    (x : RVec n) (hx : d.Domain x) :
    d.energy (fun i => (d.point i : ℝ)) +
      Exact.Interval.AffineBound.dot d.gradient (fun i => x i-(d.point i : ℝ)) +
      (1/2 : ℝ)*∑ j, (d.hessianWeight j : ℝ)*
        (dotR (d.frequency j) (fun i => x i-(d.point i : ℝ)))^2 ≤ d.energy x := by
  let δ : RVec n := fun i => x i-(d.point i : ℝ)
  have ht (j : Fin e) :
      2*(d.weight j : ℝ)*(1-Real.cos (2*Real.pi*(d.phaseAt j : ℝ))) +
      4*Real.pi*(d.weight j : ℝ)*Real.sin (2*Real.pi*(d.phaseAt j : ℝ))*
        dotR (d.frequency j) δ +
      (d.hessianWeight j : ℝ)/2*(dotR (d.frequency j) δ)^2 ≤
      2*(d.weight j : ℝ)*(1-Real.cos (2*Real.pi*d.phase j x)) := by
    have hj := (checks d h).1 j
    have hc := (checks d h).2 j
    have ht := Energy.Analytic.CosineCurvature.pair_tangent (d.lo j) (d.hi j) (d.curvature j) hc.1
      (d.weight j : ℝ) (d.phaseAt j : ℝ) (d.phase j x)
      (by exact_mod_cast hj.1) ⟨by exact_mod_cast hj.2.1, by exact_mod_cast hj.2.2.1⟩
      (hx j)
    have hδ : dotR (d.frequency j) δ = d.phase j x-(d.phaseAt j : ℝ) := by
      simp only [δ, dotR_sub, phase, dotR_cast, phaseAt]
    rw [← hδ] at ht
    have hm := mul_le_mul_of_nonneg_right (hessianWeight_le d h j)
      (sq_nonneg (dotR (d.frequency j) δ))
    linarith
  have hsum :
      (∑ j : Fin e, (2*(d.weight j : ℝ)*(1-Real.cos (2*Real.pi*(d.phaseAt j : ℝ))) +
        4*Real.pi*(d.weight j : ℝ)*Real.sin (2*Real.pi*(d.phaseAt j : ℝ))*
          dotR (d.frequency j) δ +
        (d.hessianWeight j : ℝ)/2*(dotR (d.frequency j) δ)^2)) ≤
      ∑ j : Fin e, 2*(d.weight j : ℝ)*(1-Real.cos (2*Real.pi*d.phase j x)) :=
    Finset.sum_le_sum (fun j _ => ht j)
  have hlinear :
      (∑ j, 4*Real.pi*(d.weight j : ℝ)*Real.sin (2*Real.pi*(d.phaseAt j : ℝ))*
        dotR (d.frequency j) δ) = Exact.Interval.AffineBound.dot d.gradient δ := by
    simp only [dotR, Finset.mul_sum, Exact.Interval.AffineBound.dot, gradient, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hquad : (∑ j, (d.hessianWeight j : ℝ)/2*(dotR (d.frequency j) δ)^2) =
      (1/2 : ℝ)*∑ j, (d.hessianWeight j : ℝ)*(dotR (d.frequency j) δ)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [Finset.sum_add_distrib, hlinear, hquad] at hsum
  simpa only [energy, phase, dotR_cast, phaseAt, δ] using hsum

@[no_expose, noinline] def checkFast {n e : ℕ} (d : CosineData n e) : Bool :=
  decide (∀ j, 0 ≤ d.weight j ∧ d.lo j ≤ d.phaseAt j ∧ d.phaseAt j ≤ d.hi j ∧
    d.hessianWeight j ≤ (d.hessianBound j).lo) &&
  decide (∀ j,
    (DiskCovering.N27.Lower.NativeKernel.rle 0 (d.lo j) &&
     DiskCovering.N27.Lower.NativeKernel.rle (d.lo j) (d.hi j) &&
     DiskCovering.N27.Lower.NativeKernel.rle (d.hi j) 1 &&
     (if DiskCovering.N27.Lower.NativeKernel.rle (d.hi j) (Rat.divInt 1 2) then
        DiskCovering.N27.Lower.NativeKernel.checkCosTurn (d.hi j) (d.curvature j) 2
      else if DiskCovering.N27.Lower.NativeKernel.rle (Rat.divInt 1 2) (d.lo j) then
        DiskCovering.N27.Lower.NativeKernel.checkCosTurn (d.lo j) (d.curvature j) 2
      else DiskCovering.N27.Lower.NativeKernel.rle (d.curvature j) (-1))) = true ∧
    DiskCovering.N27.Lower.NativeKernel.checkCosTurn (d.phaseAt j) (d.cosine j).lo (d.cosine j).hi = true ∧
    DiskCovering.N27.Lower.NativeKernel.checkSinTurn (d.phaseAt j) (d.sine j).lo (d.sine j).hi = true)

theorem checkFast_eq {n e : ℕ} (d : CosineData n e) : d.checkFast = d.check := by
  unfold checkFast check
  simp only [Classification.NativeKernelBridge.cosineCurvature_check_eq]
  simp only [Classification.NativeKernelBridge.checkCosTurn_eq,
    Classification.NativeKernelBridge.checkSinTurn_eq]

@[csimp] theorem check_csimp : @check = @checkFast := by
  funext n e d
  exact (checkFast_eq d).symm

end CosineData

/-- Half-width penalty, valid at both closed endpoints. -/
theorem projection_penalty {lo hi y beta : ℝ}
    (hlo : lo ≤ y) (hhi : y ≤ hi) (hb : 0 ≤ beta) :
    beta/2*(y-(lo+hi)/2)^2 ≤ beta*(hi-lo)^2/8 := by
  have hp := mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)
  have hs : (y-(lo+hi)/2)^2 ≤ (hi-lo)^2/4 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ beta/2 by positivity)
  nlinarith


end DiskCovering.N27.Lower.Residual.PhaseLeaf
