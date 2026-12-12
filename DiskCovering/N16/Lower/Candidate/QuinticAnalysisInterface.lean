module

public import DiskCovering.N16.Lower.Candidate.QuinticModePolar
public import DiskCovering.N16.Lower.Candidate.QuinticFiniteFacts

@[expose] public section

/-! Concrete inputs to the remaining quintic curvature proof. Ordered
anchor tuples use the existing unordered block bijection; the rounding
goal is about the actual real polarization, not only table coefficients. -/

namespace DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface

open DiskCovering.N16.Root

noncomputable section
open scoped BigOperators Matrix
open Energy.Simplex.QuinticSimplex
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics
open DiskCovering.N16.Lower.Candidate.QuinticPolarPrelude
open DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding
open DiskCovering.N16.Lower.Candidate.QuinticSemantics
open DiskCovering.N16.Lower.Candidate.QuinticState
open DiskCovering.N16.Lower.Candidate.QuinticFiniteFacts

abbrev AnchorIndex := Fin 12
abbrev ModeIndex := Fin 2278
abbrev FreeIndex := Fin 11

def tupleBlock (i j k l q : AnchorIndex) : Fin 4368 :=
  blockOf (rowSymIndex ![i, j, k, l, q])

def roundedMode (m : ModeIndex) (i j k l q : AnchorIndex) : ℚ :=
  modeRounded (tupleBlock i j k l q) m 0 1 2 3 4

def vertexRadius (m : ModeIndex) : ℝ :=
  DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2

def MatrixBindingGoal : Prop :=
  ∀ b : Fin 4368, coefficientMatrixAt b 0 1 2 3 4 =
    (1 / coefficientScale) • matrixAt b

def ModeRoundingGoal (δ : ModeIndex → ℝ) : Prop :=
  ∀ m i j k l q, |(roundedMode m i j k l q : ℝ) -
    polar5 (modeVertex m)
      (modeAmplitude m * Real.cos (modePhase m))
      (-modeAmplitude m * Real.sin (modePhase m))
      (-modeAmplitude m * Real.cos (modePhase m) / 2)
      (modeAmplitude m * Real.sin (modePhase m) / 6)
      (modeAmplitude m * Real.cos (modePhase m) / 24)
      (-modeAmplitude m * Real.sin (modePhase m) / 120) i j k l q| ≤ δ m

def RemainderGoal : Prop :=
  ∀ m, |modeAmplitude m| * (vertexRadius m)^6 / 720 ≤ (modeRemainder m : ℝ)

def MatrixLowerGoal : Prop :=
  ∀ (i j k l q : AnchorIndex) (h : FreeIndex → ℝ),
    (safetyR : ℝ) * ∑ d, h d^2 ≤
      Energy.Simplex.SimplexBernstein.quadraticForm
        ((quinticCoefficientMatrix modeFrequency roundedMode modeRemainder
          i j k l q).map ((↑) : ℚ → ℝ)) h

/-- `ε` reserves the later response error; `γ` is the desired remaining
curvature. Neither quantity changes the original candidate goal. -/
def CurvatureBudgetGoal (δ : ModeIndex → ℝ) (γ ε : ℝ) : Prop :=
  γ + ε + ∑ m, δ m * ∑ d, (modeFrequency m d : ℝ)^2 ≤ (safetyR : ℝ)

theorem matrix_positive_of_binding (hbinding : MatrixBindingGoal)
    (b : Fin 4368) :
    ((coefficientMatrixAt b 0 1 2 3 4).map ((↑) : ℚ → ℝ)).PosDef := by
  rw [hbinding b]
  have hmap : (((1 / coefficientScale) • matrixAt b).map ((↑) : ℚ → ℝ)) =
      (1 / (coefficientScale : ℝ)) • ((matrixAt b).map ((↑) : ℚ → ℝ)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    rfl
  rw [hmap]
  exact (matrix_positive b).smul (by norm_num [coefficientScale])

private theorem map_sub_smul_one (A : Matrix FreeIndex FreeIndex ℚ) (a : ℚ) :
    (A - a • 1).map ((↑) : ℚ → ℝ) =
      A.map ((↑) : ℚ → ℝ) - (a : ℝ) • 1 := by
  ext i j
  by_cases hij : i = j <;>
    simp [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, hij]

theorem matrix_lower_of_binding (hbinding : MatrixBindingGoal) : MatrixLowerGoal := by
  intro i j k l q h
  let b := tupleBlock i j k l q
  have hp := (matrix_positive_of_binding hbinding b).posSemidef
  have hnonneg : 0 ≤ Energy.Simplex.SimplexBernstein.quadraticForm
      ((coefficientMatrixAt b 0 1 2 3 4).map ((↑) : ℚ → ℝ)) h := by
    simpa [Energy.Simplex.SimplexBernstein.quadraticForm] using hp.dotProduct_mulVec_nonneg h
  have he : ((coefficientMatrixAt b 0 1 2 3 4).map ((↑) : ℚ → ℝ)) =
      (quinticCoefficientMatrix modeFrequency roundedMode modeRemainder
        i j k l q).map ((↑) : ℚ → ℝ) - (safetyR : ℝ) • 1 := by
    exact map_sub_smul_one _ _
  rw [he, Energy.Simplex.SimplexBernstein.quadraticForm_sub_smul_one] at hnonneg
  linarith

theorem quintic_curvature_of_bounds (δ : ModeIndex → ℝ)
    (hδ : ∀ m, 0 ≤ δ m) (hround : ModeRoundingGoal δ)
    (hremainder : RemainderGoal) (hmatrix : MatrixLowerGoal)
    (x : AnchorIndex → ℝ) (h : FreeIndex → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) :
    ((safetyR : ℝ) - ∑ m, δ m * ∑ d, (modeFrequency m d : ℝ)^2) *
        ∑ d, h d^2 ≤
      Energy.Simplex.SimplexBernstein.quadraticForm
        (quinticCosineMatrix modeFrequency modeAmplitude
          (fun m => (modePhase m : ℝ)) modeVertex x) h := by
  exact quintic_quadratic_lower modeFrequency modeAmplitude
    (fun m => (modePhase m : ℝ)) vertexRadius δ modeVertex
    roundedMode modeRemainder (safetyR : ℝ) x h hx hsum hδ
    mode_vertex_bound hround hremainder (fun i j k l q => hmatrix i j k l q h)

theorem quintic_curvature_of_binding (δ : ModeIndex → ℝ)
    (hδ : ∀ m, 0 ≤ δ m) (hround : ModeRoundingGoal δ)
    (hremainder : RemainderGoal) (hbinding : MatrixBindingGoal)
    (x : AnchorIndex → ℝ) (h : FreeIndex → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) :
    ((safetyR : ℝ) - ∑ m, δ m * ∑ d, (modeFrequency m d : ℝ)^2) *
        ∑ d, h d^2 ≤
      Energy.Simplex.SimplexBernstein.quadraticForm
        (quinticCosineMatrix modeFrequency modeAmplitude
          (fun m => (modePhase m : ℝ)) modeVertex x) h :=
  quintic_curvature_of_bounds δ hδ hround hremainder
    (matrix_lower_of_binding hbinding) x h hx hsum

theorem quintic_curvature_with_budget (δ : ModeIndex → ℝ) (γ ε : ℝ)
    (hδ : ∀ m, 0 ≤ δ m) (hround : ModeRoundingGoal δ)
    (hremainder : RemainderGoal) (hbinding : MatrixBindingGoal)
    (hbudget : CurvatureBudgetGoal δ γ ε)
    (x : AnchorIndex → ℝ) (h : FreeIndex → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) :
    (γ + ε) * ∑ d, h d^2 ≤
      Energy.Simplex.SimplexBernstein.quadraticForm
        (quinticCosineMatrix modeFrequency modeAmplitude
          (fun m => (modePhase m : ℝ)) modeVertex x) h := by
  apply le_trans _ (quintic_curvature_of_binding δ hδ hround hremainder
    hbinding x h hx hsum)
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun d _ => sq_nonneg (h d)))
  exact le_sub_iff_add_le.mpr hbudget

end
end DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface
