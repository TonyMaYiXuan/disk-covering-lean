module

public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N11.Lower.Candidate.CandidateInput

/-! Small exact labels shared by the Lean target and the external candidate
verifier. The quadratic Hessian/affine rod certificate and original dyadic witness remain in
the exact certificate input; these constants only bind its schema. -/

def gapCap : ℚ := 19489 / 25000
def varianceCoefficient : ℚ := 1 / 6
def rodSquaredFactor : ℚ := 2
def hessianLowerBound : ℚ := 1 / 20000
def thresholdSquareUpper : ℚ := 1443877286317993 / 10^16
def bernsteinDegree : ℕ := 2
def bernsteinMatrixCount : ℕ := 45
def rodBernsteinDegree : ℕ := 1
def rodCount : ℕ := 45
def candidateBoundaryCount : ℕ := 9
def candidateInteriorCount : ℕ := 2
def candidateOrbit : ℕ := 2547
def noncandidateCount : ℕ := 54

theorem bernstein_matrix_count :
    Nat.choose (candidateBoundaryCount + bernsteinDegree - 1) bernsteinDegree =
      bernsteinMatrixCount := by
  decide

theorem rod_scalar_check_count : rodCount * candidateBoundaryCount = 405 := by
  decide

theorem candidate_identity :
    candidateBoundaryCount = 9 ∧ candidateInteriorCount = 2 ∧
      candidateOrbit = 2547 ∧ noncandidateCount = 54 := by
  decide

end DiskCovering.N11.Lower.Candidate.CandidateInput
