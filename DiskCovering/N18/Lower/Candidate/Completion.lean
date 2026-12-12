module

public import DiskCovering.N18.Lower.Candidate.DataTree
public import DiskCovering.N18.Lower.Candidate.Embedding
public import DiskCovering.N18.Lower.Candidate.PhysicalIsolation
public import DiskCovering.N18.Lower.Classification.DataCensus
meta import DiskCovering.N18.Lower.Candidate.DataTree
meta import DiskCovering.N18.Lower.Candidate.PhysicalIsolation
meta import DiskCovering.N18.Lower.Classification.DataCensus

@[expose] public section

namespace DiskCovering.N18.Lower.Candidate
open Root (radius radius_lt_U)
open Geometry.Basic (length_nonneg)
open Residual.Forest

theorem actualTree_graph : Data.actualTree.graph = fullGraph := by native_decide

theorem candidate_census_binding :
    (Classification.Census.graphAt 5058).B = 12 ∧
    Data.actualTree.graph.faces = (Classification.Census.graphAt 5058).faces := by
  native_decide

/-- General complete-domain candidate exclusion.  The public theorem below
instantiates this helper with the proved same-root 72-rod local theorem.
The 548 force leaves and 62 whole-box ball inclusions are checked here. -/
theorem excludes_of_local (hlocal : LocalLowerBound) {r : ℝ}
    (R : Realization Data.actualTree.graph r) (hr : r < radius)
    (hm : Data.actualTree.matrix.Contains R.theta) : False := by
  apply Data.actualTree.excludes_of_local actualTree_check R
    (hr.trans radius_lt_U).le hm
  intro hnear
  have hr0 : 0 ≤ r := (length_nonneg _).trans
    (R.rods ⟨0, by rw [actualTree_graph]; decide⟩)
  have hlocal' (g : Graph 11) (hg : g = fullGraph) (R' : Realization g r)
      (hball : anchorDistance R'.point ≤ (isolationRadius : ℝ)^2) : False := by
    subst g
    exact local_excludes_full hlocal R' hr0 hr hball
  exact hlocal' _ actualTree_graph R hnear

/-- Unconditional candidate lower bound on its complete actual angular
domain.  The local input above is discharged by the same-root 72-rod
coercivity theorem, whose 90-dimensional matrix is checked entry by entry. -/
theorem excludes {r : ℝ}
    (R : Realization Data.actualTree.graph r) (hr : r < radius)
    (hm : Data.actualTree.matrix.Contains R.theta) : False :=
  excludes_of_local localLowerBound R hr hm

end DiskCovering.N18.Lower.Candidate
