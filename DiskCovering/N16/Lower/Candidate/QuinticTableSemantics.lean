module

public import DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics
meta import DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.QuinticTableSemantics

open DiskCovering.N16.Root

open scoped BigOperators
open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.Input
open DiskCovering.N16.Lower.Candidate.QuinticData
open Energy.Simplex.QuinticSimplex

abbrev RadiusIndex := Fin 3
abbrev CountIndex := Fin 6

def piLower : ℚ := 314159265358979323846 / 10^20
def piUpper : ℚ := 314159265358979323847 / 10^20
def surplusLower : ℚ := 12 * (DiskCovering.N16.Lower.Candidate.Input.cap : ℚ) - 2*piUpper
def surplusUpper : ℚ := 12 * (DiskCovering.N16.Lower.Candidate.Input.cap : ℚ) - 2*piLower

def radiusLower (r : RadiusIndex) : ℚ := surplusLower * r.val / 2
def radiusUpper (r : RadiusIndex) : ℚ := surplusUpper * r.val / 2

def averageCoefficient (p q k : Nat) : ℚ :=
  (∑ j ∈ Finset.range (k+1),
      (-1 : ℚ)^j * (Nat.choose q j : ℚ) *
        (Nat.choose p (k-j) : ℚ)) /
    ((Nat.factorial k : ℚ) * (Nat.choose 5 k : ℚ))

def intervalAdd (x y : ℚ × ℚ) : ℚ × ℚ := (x.1+y.1, x.2+y.2)

def intervalTerm (c lo hi : ℚ) : ℚ × ℚ :=
  if 0 ≤ c then (c*lo,c*hi) else (c*hi,c*lo)

def tableTermInterval (r : RadiusIndex) (p q k : Nat) : ℚ × ℚ :=
  let sign : ℚ := if k % 2 = 0 then (-1 : ℚ)^(k/2)
    else (-1 : ℚ)^((k-1)/2)
  intervalTerm (sign * averageCoefficient p q k)
    ((radiusLower r) ^ k) ((radiusUpper r) ^ k)

def signedTableCoefficient (p q k : Nat) : ℚ :=
  if k % 2 = 0 then (-1 : ℚ)^(k/2) * averageCoefficient p q k
  else (-1 : ℚ)^((k-1)/2) * averageCoefficient p q k

def tablePolynomial (_r : RadiusIndex) (p q : CountIndex)
    (parity : Nat) (R : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 6, if k % 2 = parity then
    (signedTableCoefficient p.val q.val k : ℝ) * R^k else 0

def tableInterval (r : RadiusIndex) (p q : CountIndex)
    (parity : Nat) : ℚ × ℚ :=
  ∑ k ∈ Finset.range 6, if k % 2 = parity then
    tableTermInterval r p q k else (0,0)

def tableCosLower (r : RadiusIndex) (p q : CountIndex) : ℚ :=
  (tableInterval r p q 0).1
def tableCosUpper (r : RadiusIndex) (p q : CountIndex) : ℚ :=
  (tableInterval r p q 0).2
def tableSinLower (r : RadiusIndex) (p q : CountIndex) : ℚ :=
  (tableInterval r p q 1).1
def tableSinUpper (r : RadiusIndex) (p q : CountIndex) : ℚ :=
  (tableInterval r p q 1).2

def tableRoundSlack : ℚ := 1 / 100000000

def tableSemanticCheck : Bool :=
  allFin (fun t : RadiusIndex × CountIndex × CountIndex =>
    let r := t.1
    let p := t.2.1
    let q := t.2.2
    decide (if p.val + q.val ≤ 5 then
      tableCosLower r p q - tableRoundSlack ≤
          (cosTable r p q : ℚ) / tableScale ∧
        (cosTable r p q : ℚ) / tableScale ≤ tableCosUpper r p q + tableRoundSlack ∧
        tableSinLower r p q - tableRoundSlack ≤
          (sinTable r p q : ℚ) / tableScale ∧
        (sinTable r p q : ℚ) / tableScale ≤ tableSinUpper r p q + tableRoundSlack
      else True))

theorem tableSemanticCheck_true : tableSemanticCheck = true := by
  native_decide

theorem surplus_lower_nonneg : 0 ≤ surplusLower := by
  norm_num [surplusLower, DiskCovering.N16.Lower.Candidate.Input.cap, piUpper]

theorem tableTermInterval_sound (r : RadiusIndex) (p q : CountIndex)
    (k : Nat) (R : ℝ)
    (hlo : (radiusLower r : ℝ) ≤ R)
    (hhi : R ≤ (radiusUpper r : ℝ)) :
    ((tableTermInterval r p q k).1 : ℝ) ≤
        (signedTableCoefficient p.val q.val k : ℝ) * R^k ∧
      (signedTableCoefficient p.val q.val k : ℝ) * R^k ≤
        ((tableTermInterval r p q k).2 : ℝ) := by
  have hrl : 0 ≤ (radiusLower r : ℝ) := by
    have hq : 0 ≤ radiusLower r := by
      dsimp [radiusLower]
      exact div_nonneg
        (mul_nonneg (by norm_num [surplusLower, DiskCovering.N16.Lower.Candidate.Input.cap, piUpper])
          (by positivity)) (by norm_num)
    exact_mod_cast hq
  have hru : 0 ≤ (radiusUpper r : ℝ) := by
    have hq : 0 ≤ radiusUpper r := by
      dsimp [radiusUpper]
      exact div_nonneg
        (mul_nonneg (by norm_num [surplusUpper, DiskCovering.N16.Lower.Candidate.Input.cap, piLower])
          (by positivity)) (by norm_num)
    exact_mod_cast hq
  have hR : 0 ≤ R := hrl.trans hlo
  have hpowlo : (radiusLower r : ℝ)^k ≤ R^k :=
    pow_le_pow_left₀ hrl hlo k
  have hpowhi : R^k ≤ (radiusUpper r : ℝ)^k :=
    pow_le_pow_left₀ hR hhi k
  by_cases hc : 0 ≤ signedTableCoefficient p.val q.val k
  · have hcR : 0 ≤ (signedTableCoefficient p.val q.val k : ℝ) := by
      exact_mod_cast hc
    have hdef : tableTermInterval r p q k =
        intervalTerm (signedTableCoefficient p.val q.val k)
          ((radiusLower r)^k) ((radiusUpper r)^k) := by
      simp [tableTermInterval, signedTableCoefficient]
    rw [hdef]
    simp [intervalTerm, hc]
    constructor
    · exact mul_le_mul_of_nonneg_left hpowlo hcR
    · exact mul_le_mul_of_nonneg_left hpowhi hcR
  · have hcR : (signedTableCoefficient p.val q.val k : ℝ) ≤ 0 := by
      exact_mod_cast (le_of_not_ge hc)
    have hdef : tableTermInterval r p q k =
        intervalTerm (signedTableCoefficient p.val q.val k)
          ((radiusLower r)^k) ((radiusUpper r)^k) := by
      simp [tableTermInterval, signedTableCoefficient]
    rw [hdef]
    simp [intervalTerm, hc]
    constructor
    · exact mul_le_mul_of_nonpos_left hpowhi hcR
    · exact mul_le_mul_of_nonpos_left hpowlo hcR

theorem tablePolynomial_interval (r : RadiusIndex) (p q : CountIndex)
    (parity : Nat) (R : ℝ)
    (hlo : (radiusLower r : ℝ) ≤ R)
    (hhi : R ≤ (radiusUpper r : ℝ)) :
    ((tableInterval r p q parity).1 : ℝ) ≤
        tablePolynomial r p q parity R ∧
      tablePolynomial r p q parity R ≤
        ((tableInterval r p q parity).2 : ℝ) := by
  have hterm (k : Nat) :
      ((if k % 2 = parity then tableTermInterval r p q k else (0,0)).1 : ℝ) ≤
        (if k % 2 = parity then
          (signedTableCoefficient p.val q.val k : ℝ) * R^k else 0) ∧
      (if k % 2 = parity then
          (signedTableCoefficient p.val q.val k : ℝ) * R^k else 0) ≤
        ((if k % 2 = parity then tableTermInterval r p q k else (0,0)).2 : ℝ) := by
    by_cases hk : k % 2 = parity
    · simpa [hk] using tableTermInterval_sound r p q k R hlo hhi
    · simp [hk]
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.range 6)) =>
    (hterm k).1)
  have hsum' := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.range 6)) =>
    (hterm k).2)
  simpa [tableInterval, tablePolynomial, Finset.sum_ite_irrel,
    Prod.fst_sum, Prod.snd_sum] using And.intro hsum hsum'

theorem pi_bounds : (piLower : ℝ) < Real.pi ∧ Real.pi < (piUpper : ℝ) := by
  constructor <;> norm_num [piLower, piUpper] <;>
    linarith [Real.pi_gt_d20, Real.pi_lt_d20]

theorem surplus_bounds :
    (surplusLower : ℝ) ≤ DiskCovering.N16.Lower.Candidate.simplexSurplus ∧
      DiskCovering.N16.Lower.Candidate.simplexSurplus ≤ (surplusUpper : ℝ) := by
  have hp := pi_bounds
  norm_num [piLower, piUpper] at hp
  norm_num [surplusLower, surplusUpper, DiskCovering.N16.Lower.Candidate.simplexSurplus,
    DiskCovering.N16.Lower.Candidate.Input.cap, piLower, piUpper] at ⊢
  constructor <;> linarith

end DiskCovering.N16.Lower.Candidate.QuinticTableSemantics
