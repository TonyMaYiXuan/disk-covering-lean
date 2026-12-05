module

public import DiskCovering.N15.Root.CertificateCached
public import DiskCovering.N15.Root.SparseScaling
public import DiskCovering.N15.Root.SparseValue
public import DiskCovering.N15.Root.IntegerCurvature

@[expose] public section

/-! Actual certificate data interpreted as shared-denominator integers. -/
namespace DiskCovering.N15.Root
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def Certificate.centerInt (c : Certificate) (j : ℕ) : ℤ :=
  c.midpointNumerators.getD j 0

def Certificate.inverseInt (c : Certificate) (i j : Fin 148) : ℤ :=
  (c.inverseNumerators.getD i.val #[]).getD j.val 0

def Certificate.qxInt (c : Certificate) : ℤ := c.midpointDenominator

def Certificate.qyInt (c : Certificate) : ℤ := c.inverseDenominator

def Certificate.valueInt (c : Certificate) (i : Fin 148) : ℤ :=
  valueNumerator (polynomials.getD i.val ⟨0, [], []⟩) c.centerInt c.qxInt

def Certificate.partialInt (c : Certificate) (i j : Fin 148) : ℤ :=
  partialNumerator (polynomials.getD i.val ⟨0, [], []⟩) c.centerInt c.qxInt j.val

def Certificate.massInt (_c : Certificate) (i : Fin 148) : ℤ :=
  (polynomials.getD i.val ⟨0, [], []⟩).curvatureNumerator

/-- Sparse accumulation of one integer YJ row; values and weights are those
of the same certificate used by the original rational checker. -/
def Certificate.integerJacRow (c : Certificate) (i : Fin 148) : Array ℤ :=
  let rows := cacheFn fun k : Fin 148 => polynomials.getD k.val ⟨0, [], []⟩
  let y := cacheFn fun k : Fin 148 => c.inverseInt i k
  derivativeFolds (Array.replicate 148 0)
    ((List.finRange 148).map fun k => (rows k, y k)) c.centerInt c.qxInt

theorem Certificate.integerJacRow_get (c : Certificate) (i j : Fin 148) :
    (c.integerJacRow i).getD j.val 0 =
      ∑ k : Fin 148, c.inverseInt i k * c.partialInt k j := by
  unfold integerJacRow
  simp only [cacheFn_apply]
  have hj : j.val < (Array.replicate 148 (0 : ℤ)).size := by simp
  rw [derivativeFolds_read _ _ _ _ _ hj]
  simp only [List.map_map, Function.comp_def, Certificate.partialInt]
  rw [← List.sum_toFinset _ (List.nodup_finRange 148), List.toFinset_finRange]
  simp [Array.getD_eq_getD_getElem?, j.isLt]

theorem Certificate.valueInt_scale (c : Certificate)
    (hq : c.midpointDenominator ≠ 0) (i : Fin 148) :
    c.value i * (c.midpointDenominator : ℚ) ^ 2 = (c.valueInt i : ℚ) := by
  have hqInt : c.qxInt ≠ 0 := by
    change (c.midpointDenominator : ℤ) ≠ 0
    exact_mod_cast hq
  have hc : (fun k => (c.centerInt k : ℚ) / (c.qxInt : ℚ)) = c.center := by
    funext k
    simp [Certificate.centerInt, Certificate.qxInt, Certificate.center]
  have h := valueNumerator_scale (polynomials.getD i.val ⟨0, [], []⟩)
    c.centerInt c.qxInt hqInt
  rw [hc] at h
  simpa [Certificate.value, Certificate.valueInt, Certificate.qxInt] using h

theorem Certificate.partialInt_scale (c : Certificate)
    (hq : c.midpointDenominator ≠ 0) (i j : Fin 148) :
    c.jacobian i j * (c.midpointDenominator : ℚ) = (c.partialInt i j : ℚ) := by
  have hqInt : c.qxInt ≠ 0 := by
    change (c.midpointDenominator : ℤ) ≠ 0
    exact_mod_cast hq
  have hc : (fun k => (c.centerInt k : ℚ) / (c.qxInt : ℚ)) = c.center := by
    funext k
    simp [Certificate.centerInt, Certificate.qxInt, Certificate.center]
  have h := partialNumerator_scale (polynomials.getD i.val ⟨0, [], []⟩)
    c.centerInt c.qxInt hqInt j.val
  rw [hc] at h
  simpa [Certificate.jacobian, Certificate.partialInt, Certificate.qxInt] using h

theorem Certificate.massInt_cast (c : Certificate) (i : Fin 148) :
    (c.massInt i : ℚ) = (polynomials.getD i.val ⟨0, [], []⟩).curvature := by
  exact (Quadratic.curvature_eq_numerator _).symm

end DiskCovering.N15.Root
