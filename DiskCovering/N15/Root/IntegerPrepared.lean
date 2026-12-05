module

public import DiskCovering.N15.Root.IntegerCheck

@[expose] public section

/-! Shared one-time preparation and sparse per-row computation. -/
namespace DiskCovering.N15.Root
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def Certificate.cachedCenterInt (c : Certificate) (values : Fin 148 → ℤ) (j : ℕ) : ℤ :=
  if h : j < 148 then values ⟨j, h⟩ else c.centerInt j

@[simp] theorem Certificate.cachedCenterInt_eq (c : Certificate) :
    c.cachedCenterInt (cacheFn fun i : Fin 148 => c.centerInt i.val) = c.centerInt := by
  funext j
  by_cases h : j < 148 <;> simp [cachedCenterInt, h]

structure IntegerCache where
  center : ℕ → ℤ
  rows : Fin 148 → Quadratic
  value : Fin 148 → ℤ
  mass : Fin 148 → ℤ

def Certificate.prepareInteger (c : Certificate) : IntegerCache :=
  let center := c.cachedCenterInt (cacheFn fun i : Fin 148 => c.centerInt i.val)
  let rows := cacheFn fun i : Fin 148 => polynomials.getD i.val ⟨0, [], []⟩
  let value := cacheFn fun i : Fin 148 => valueNumerator (rows i) center c.qxInt
  let mass := cacheFn fun i : Fin 148 => (rows i).curvatureNumerator
  ⟨center, rows, value, mass⟩

def IntegerCache.components (p : IntegerCache) (c : Certificate) (i : Fin 148) : ℤ × ℤ × ℤ :=
  let y := cacheFn fun k : Fin 148 => c.inverseInt i k
  let yj := derivativeFolds (Array.replicate 148 0)
    ((List.finRange 148).map fun k => (p.rows k, y k)) p.center c.qxInt
  let U : ℤ := ∑ j : Fin 148,
    |(if i = j then c.qyInt * c.qxInt else 0) - yj.getD j.val 0|
  let V : ℤ := |∑ k : Fin 148, y k * p.value k|
  let W : ℤ := ∑ k : Fin 148, |y k| * p.mass k
  (U, V, W)

theorem Certificate.preparedComponents_eq (c : Certificate) (i : Fin 148) :
    c.prepareInteger.components c i = (c.errorInt i, c.residualInt i, c.curvatureInt i) := by
  simp only [Certificate.prepareInteger, IntegerCache.components, cacheFn_apply,
    cachedCenterInt_eq, Certificate.errorInt, Certificate.integerJacRow,
    Certificate.residualInt, Certificate.valueInt, Certificate.curvatureInt, Certificate.massInt]

end DiskCovering.N15.Root
