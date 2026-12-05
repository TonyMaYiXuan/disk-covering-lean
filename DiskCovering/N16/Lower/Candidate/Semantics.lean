module

public import DiskCovering.Energy.Simplex.SimplexBernstein
public import DiskCovering.N16.Root.Interface
public import DiskCovering.N16.Lower.Candidate.Lower

@[expose] public section

/-! N16 names for the shared simplex-Bernstein bridge.

The mathematical content lives in `DiskCovering.Energy.SimplexBernstein`; this
module keeps the N16 index name and the candidate semantic target, and
re-exports the shared declarations for existing N16 consumers. -/

namespace DiskCovering.N16

open DiskCovering.N16.Candidate DiskCovering.N16.Root
namespace Candidate.Certificate

abbrev SimplexIndex (ι : Type*) (d : ℕ) [Fintype ι] [DecidableEq ι] :=
  DiskCovering.SimplexBernstein.SimplexIndex ι d

export DiskCovering.SimplexBernstein
  (quadraticForm simplexBernsteinWeight simplexBernsteinBasis
   simplexBernsteinBasis_nonneg simplexBernsteinBasis_sum
   quadraticForm_sub_smul_one bernstein_hessian_quadratic_lower
   simplex_bernstein_hessian_quadratic_lower
   bernstein_hessian_quadratic_lower_with_error
   convex_line_min_of_deriv_zero
   bernstein_hessian_quadratic_lower_of_ldl
   bernstein_hessian_quadratic_lower_with_error_of_ldl)

/- The finite candidate module stays independent of the root and global
   lower-bound chain.  This named target belongs to the semantic layer, where
   those premises are intentionally imported. -/
def BernsteinSemanticGoal : Prop :=
  ∀ _hroot : Root.RootFiniteFacts,
    Root.RootBalanceFacts → Candidate.HarmonicCertificate

end Candidate.Certificate
end DiskCovering.N16
