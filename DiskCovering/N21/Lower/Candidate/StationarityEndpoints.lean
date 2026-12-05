module

public import DiskCovering.N21.Lower.Candidate.StationarityBase

@[expose] public section

namespace DiskCovering.N21.Candidate.Stationarity
open scoped BigOperators
open Root StationarityAlgebra

theorem witness_net (f : Fin 14) : net (Data.witnessNode f) =
    ((∑ s : Fin 3, (Stress.triangleWeightExpr f s).eval exactRoot *
      ((Upper.witness f).1 - (centers (Data.activeFace f s)).1)),
     (∑ s : Fin 3, (Stress.triangleWeightExpr f s).eval exactRoot *
      ((Upper.witness f).2 - (centers (Data.activeFace f s)).2))) := by
  have hsrc (k : Fin 68) : (Data.rod k).1 ≠ Data.witnessNode f :=
    StationarityRoles.center_ne_witness _ _
  apply Prod.ext <;>
    simp only [net, divergence, scalarDivergence,
      hsrc, ite_false,
      Finset.sum_const_zero, zero_sub] <;>
    rw [StationarityRoles.endpoint_sum, StationarityRoles.witness_role_sum] <;>
    simp only [StationarityRoles.roleForce, StationarityRoles.roleCenter,
      StationarityRoles.rolePoint, Stress.roleWeightExpr, vsmul, vsub] <;>
    simp only [Fin.sum_univ_three] <;> ring


theorem anchor_net (j : Fin 13) : net (Data.anchorNode j) =
    ((Stress.boundaryWeightExpr j 0).eval exactRoot *
        ((Upper.anchor j).1 - (centers (Data.boundaryPair j 0)).1) +
      (Stress.boundaryWeightExpr j 1).eval exactRoot *
        ((Upper.anchor j).1 - (centers (Data.boundaryPair j 1)).1),
     (Stress.boundaryWeightExpr j 0).eval exactRoot *
        ((Upper.anchor j).2 - (centers (Data.boundaryPair j 0)).2) +
      (Stress.boundaryWeightExpr j 1).eval exactRoot *
        ((Upper.anchor j).2 - (centers (Data.boundaryPair j 1)).2)) := by
  have hsrc (k : Fin 68) : (Data.rod k).1 ≠ Data.anchorNode j :=
    StationarityRoles.center_ne_anchor _ _
  apply Prod.ext <;>
    simp only [net, divergence, scalarDivergence,
      hsrc, ite_false,
      Finset.sum_const_zero, zero_sub] <;>
    rw [StationarityRoles.endpoint_sum, StationarityRoles.anchor_role_sum] <;>
    simp only [StationarityRoles.roleForce, StationarityRoles.roleCenter,
      StationarityRoles.rolePoint, Stress.roleWeightExpr, vsmul, vsub] <;>
    rw [Fin.sum_univ_two] <;> ring

end DiskCovering.N21.Candidate.Stationarity
