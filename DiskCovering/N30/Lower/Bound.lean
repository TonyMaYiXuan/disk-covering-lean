module

public import DiskCovering.Proof.Optimality
import DiskCovering.N30.Lower.B17.PreparedCases.BoundaryCases
import DiskCovering.N30.Lower.B17.Base16.MotherReduction
public import DiskCovering.N30.Lower.B17.Exclusion
public import DiskCovering.N30.Lower.B18.Exclusion

@[expose] public section

namespace DiskCovering.N30.Lower
open Root (radius)
open DiskCovering.Proof (NoStrictCover StrictCaseCover)

open B17.PreparedCases.Classification DiskCovering.N30.Lower.Classification B16.Individual.Classification

/-- Every strict thirty-site competitor with sixteen boundary owners is impossible. -/
theorem sixteen_excluded {ρ : ℝ} (M : StrictModel ρ) (h : M.count = 30 ∧ M.diagram.B = 16) : False :=
  B17.Base16.B16.MotherReduction.strict_impossible M (M.same_count.trans h.1) h.2

/-- The three possible boundary-owner counts exclude every strict thirty-site competitor. -/
public theorem no_strict_cover : NoStrictCover 30 radius := by
  apply Proof.StrictCaseCover.no_strict_cover remaining_case_cover
  intro ρ k M hr h
  cases k with
  | thirty j =>
    have hm : M.diagram.m = 30 := M.same_count.trans h.1
    fin_cases j
    · exact sixteen_excluded M h
    · exact B17.excluded ρ M hr hm (show M.diagram.B = 17 from h.2)
    · exact B18.B18Actual.excluded ρ M hr hm (show M.diagram.B = 18 from h.2)

end DiskCovering.N30.Lower
