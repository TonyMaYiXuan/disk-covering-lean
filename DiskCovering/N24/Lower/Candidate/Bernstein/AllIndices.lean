module

public import DiskCovering.N24.Lower.Candidate.Bernstein.Source
public import DiskCovering.N24.Lower.Candidate.Bernstein.SymmetricIndices
meta import DiskCovering.N24.Lower.Candidate.Bernstein.Source
meta import DiskCovering.N24.Lower.Candidate.Bernstein.SymmetricIndices
meta import DiskCovering.N24.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.Bernstein

private theorem all_rows_native :
    DiskCovering.N24.Lower.NativeKernel.bernsteinAllFast source.trig (packHessian source) (packScalar source)
      (prepareCells source) = true := by
  native_decide

theorem checked (v : Index) : check source v=true :=
  all_of_rows (bernsteinAllFast_sound source all_rows_native) v

theorem coefficient_lower (v : Index) (h : Direction → ℝ) :
    (safety : ℝ)*∑ i, h i^2 ≤ ∑ i, ∑ j, (matrix source v i j : ℝ)*h i*h j :=
  (check_sound source v (checked v)).1 h

theorem coefficient_rod_upper (v : Index) (e : Rod) : scalar source v e ≤ rodLimit :=
  (check_sound source v (checked v)).2 e

end DiskCovering.N24.Lower.Candidate.Bernstein
