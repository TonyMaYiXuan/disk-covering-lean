module

public import DiskCovering.N15.Root.CertificateCore

@[expose] public section

/-! Materialized finite tables for the same rational check. -/
namespace DiskCovering.N15.Root

open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Capture a finite function in an array once, then use indexed reads. -/
def cacheFn {α : Type} (f : Fin 148 → α) : Fin 148 → α :=
  let values := Array.ofFn f
  fun i => values[i.val]'(by simp [values])

@[simp] theorem cacheFn_apply {α : Type} (f : Fin 148 → α) (i : Fin 148) :
    cacheFn f i = f i := by
  simp [cacheFn, Array.getElem_ofFn]

def Certificate.cachedCenter (c : Certificate) (values : Fin 148 → ℚ) (j : ℕ) : ℚ :=
  if h : j < 148 then values ⟨j, h⟩ else c.center j

@[simp] theorem Certificate.cachedCenter_eq (c : Certificate) :
    c.cachedCenter (cacheFn fun i : Fin 148 => c.center i.val) = c.center := by
  funext j
  by_cases h : j < 148 <;> simp [cachedCenter, h]

/-- One shared set of precomputed rational rows. -/
structure CertificateCache where
  inverse : Fin 148 → Fin 148 → ℚ
  values : Fin 148 → ℚ
  jacobian : Fin 148 → Fin 148 → ℚ
  mass : Fin 148 → ℚ

def Certificate.prepare (c : Certificate) : CertificateCache :=
  let center := c.cachedCenter (cacheFn fun i : Fin 148 => c.center i.val)
  let rows := cacheFn fun i : Fin 148 => polynomials.getD i.val ⟨0, [], []⟩
  let inverse := cacheFn fun i : Fin 148 => cacheFn fun j : Fin 148 => c.inverse i j
  let values := cacheFn fun i : Fin 148 => (rows i).eval center
  let jacobian := cacheFn fun i : Fin 148 => cacheFn fun j : Fin 148 =>
    (rows i).partial center j.val
  let mass := cacheFn fun i : Fin 148 => (rows i).curvature
  ⟨inverse, values, jacobian, mass⟩

def CertificateCache.checkRow (p : CertificateCache) (e : ℕ) (i : Fin 148) : Bool :=
  let ρ : ℚ := 1 / 10 ^ e
  let error := ∑ j : Fin 148,
    |(if i = j then 1 else 0) - ∑ k : Fin 148, p.inverse i k * p.jacobian k j|
  let residual := |∑ k : Fin 148, p.inverse i k * p.values k|
  let curvature := ∑ k : Fin 148, |p.inverse i k| * p.mass k
  decide (error + ρ * curvature < 1) &&
    decide (residual + ρ * error + ρ ^ 2 * curvature < ρ)

def Certificate.checkRow (c : Certificate) (e : ℕ) (i : Fin 148) : Bool :=
  let ρ : ℚ := 1 / 10 ^ e
  decide (c.linearError i + ρ * c.curvature i < 1) &&
    decide (c.residual i + ρ * c.linearError i + ρ ^ 2 * c.curvature i < ρ)

/-- Each cached row is exactly the original rational proposition. -/
theorem Certificate.cachedRow_eq (c : Certificate) (e : ℕ) (i : Fin 148) :
    c.prepare.checkRow e i = c.checkRow e i := by
  simp only [Certificate.prepare, CertificateCache.checkRow, Certificate.checkRow,
    cacheFn_apply, cachedCenter_eq, Certificate.linearError, Certificate.residual,
    Certificate.curvature, Certificate.value, Certificate.jacobian]
  rfl

def CertificateCache.checkAt (p : CertificateCache) (e : ℕ) : Bool :=
  (List.finRange 148).all (p.checkRow e)

def Certificate.checkAtCached (c : Certificate) (e : ℕ) : Bool :=
  c.prepare.checkAt e

theorem Certificate.checkAtCached_eq (c : Certificate) (e : ℕ) :
    c.checkAtCached e = c.checkAt e := by
  change (List.finRange 148).all (fun i => c.prepare.checkRow e i) =
    (List.finRange 148).all (fun i => c.checkRow e i)
  have hfun : (fun i : Fin 148 => c.prepare.checkRow e i) =
      (fun i : Fin 148 => c.checkRow e i) := by
    funext i
    exact c.cachedRow_eq e i
  exact congrArg (fun f : Fin 148 → Bool => (List.finRange 148).all f) hfun

/-- Both box radii share the same materialized rows and matrices. -/
def Certificate.checkCached (c : Certificate) : Bool :=
  let p := c.prepare
  decide (c.midpointNumerators.length = 148) &&
  decide (0 < c.midpointDenominator) &&
  decide (c.inverseNumerators.size = 148) &&
  c.inverseNumerators.all (fun row => decide (row.size = 148)) &&
  decide (0 < c.inverseDenominator) &&
  polynomials.all (Quadratic.check 148) && p.checkAt 60 && p.checkAt 80

/-- The cached computation is equivalent to the original entire check. -/
theorem Certificate.checkCached_eq (c : Certificate) :
    c.checkCached = check c := by
  change (decide (c.midpointNumerators.length = 148) &&
    decide (0 < c.midpointDenominator) &&
    decide (c.inverseNumerators.size = 148) &&
    c.inverseNumerators.all (fun row => decide (row.size = 148)) &&
    decide (0 < c.inverseDenominator) &&
    polynomials.all (Quadratic.check 148) && c.checkAtCached 60 && c.checkAtCached 80) = _
  rw [checkAtCached_eq, checkAtCached_eq]
  rfl

end DiskCovering.N15.Root
