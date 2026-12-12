module

public import DiskCovering.N21.Lower.Candidate.StationarityBase

@[expose] public section

namespace DiskCovering.N21.Lower.Candidate.Stationarity
open Energy.Graph (divergence scalarDivergence)
open Geometry.Basic (vsmul vsub)
open scoped BigOperators
open Root DiskCovering.N21.Lower.Candidate.StationarityAlgebra

theorem witness_net (f : Fin 14) : net (DiskCovering.N21.Lower.Candidate.Data.witnessNode f) =
    ((∑ s : Fin 3, (DiskCovering.N21.Lower.Candidate.Stress.triangleWeightExpr f s).eval exactRoot *
      ((Root.Upper.witness f).1 - (centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f s)).1)),
     (∑ s : Fin 3, (DiskCovering.N21.Lower.Candidate.Stress.triangleWeightExpr f s).eval exactRoot *
      ((Root.Upper.witness f).2 - (centers (DiskCovering.N21.Lower.Candidate.Data.activeFace f s)).2))) := by
  have hsrc (k : Fin 68) : (DiskCovering.N21.Lower.Candidate.Data.rod k).1 ≠ DiskCovering.N21.Lower.Candidate.Data.witnessNode f :=
    DiskCovering.N21.Lower.Candidate.StationarityRoles.center_ne_witness _ _
  apply Prod.ext <;>
    simp only [net, divergence, scalarDivergence,
      hsrc, ite_false,
      Finset.sum_const_zero, zero_sub] <;>
    rw [DiskCovering.N21.Lower.Candidate.StationarityRoles.endpoint_sum, DiskCovering.N21.Lower.Candidate.StationarityRoles.witness_role_sum] <;>
    simp only [DiskCovering.N21.Lower.Candidate.StationarityRoles.roleForce, DiskCovering.N21.Lower.Candidate.StationarityRoles.roleCenter,
      DiskCovering.N21.Lower.Candidate.StationarityRoles.rolePoint, DiskCovering.N21.Lower.Candidate.Stress.roleWeightExpr, vsmul, vsub] <;>
    simp only [Fin.sum_univ_three] <;> ring


theorem anchor_net (j : Fin 13) : net (DiskCovering.N21.Lower.Candidate.Data.anchorNode j) =
    ((DiskCovering.N21.Lower.Candidate.Stress.boundaryWeightExpr j 0).eval exactRoot *
        ((Root.Upper.anchor j).1 - (centers (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 0)).1) +
      (DiskCovering.N21.Lower.Candidate.Stress.boundaryWeightExpr j 1).eval exactRoot *
        ((Root.Upper.anchor j).1 - (centers (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 1)).1),
     (DiskCovering.N21.Lower.Candidate.Stress.boundaryWeightExpr j 0).eval exactRoot *
        ((Root.Upper.anchor j).2 - (centers (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 0)).2) +
      (DiskCovering.N21.Lower.Candidate.Stress.boundaryWeightExpr j 1).eval exactRoot *
        ((Root.Upper.anchor j).2 - (centers (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 1)).2)) := by
  have hsrc (k : Fin 68) : (DiskCovering.N21.Lower.Candidate.Data.rod k).1 ≠ DiskCovering.N21.Lower.Candidate.Data.anchorNode j :=
    DiskCovering.N21.Lower.Candidate.StationarityRoles.center_ne_anchor _ _
  apply Prod.ext <;>
    simp only [net, divergence, scalarDivergence,
      hsrc, ite_false,
      Finset.sum_const_zero, zero_sub] <;>
    rw [DiskCovering.N21.Lower.Candidate.StationarityRoles.endpoint_sum, DiskCovering.N21.Lower.Candidate.StationarityRoles.anchor_role_sum] <;>
    simp only [DiskCovering.N21.Lower.Candidate.StationarityRoles.roleForce, DiskCovering.N21.Lower.Candidate.StationarityRoles.roleCenter,
      DiskCovering.N21.Lower.Candidate.StationarityRoles.rolePoint, DiskCovering.N21.Lower.Candidate.Stress.roleWeightExpr, vsmul, vsub] <;>
    rw [Fin.sum_univ_two] <;> ring

end DiskCovering.N21.Lower.Candidate.Stationarity
