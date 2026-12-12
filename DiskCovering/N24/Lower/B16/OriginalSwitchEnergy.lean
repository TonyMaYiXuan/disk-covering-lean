module

public import DiskCovering.N24.Lower.B16.OriginalWindows
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

namespace DiskCovering.N24.Lower.B16.OriginalSwitchEnergy
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N24.Lower.Exact.Kernels.SignedBudget DiskCovering.N24.Lower.B16.PathExclusion
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)

theorem next_port (i : Fin 16) :
    D.boundary.next (port D hb i)=port D hb (finRotate 16 i) := by
  apply Fin.ext
  change (i.val+1)%D.B=(finRotate 16 i).val
  rw [hb,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]

private def contribution (i : Fin D.B) :=
  cross (boundaryPoint (D.boundary.turns i.castSucc)) (D.boundary.switch i)/2 +
  sqDist (boundaryPoint (D.boundary.turns i.castSucc)) (D.boundary.switch i)/5

private theorem edge_order : DiskCovering.N24.Lower.B16.StressPacket.edges =
    List.ofFn (fun i : Fin 16 => (pin i,pin (finRotate 16 i))) := by decide +kernel

/-- Row edge i runs from switch i to switch (i+1). Its original arc has owner
i+1, including the edge from switch 15 to switch 0. -/
theorem floor (hu : D.rho≤comparisonRadius) (z : DiskCovering.N24.Lower.B16.StressPacket.V → Point)
    (hpin : ∀ i,z (pin i)=D.boundary.switch (port D hb i)) :
    (energyFloor:ℝ)≤(DiskCovering.N24.Lower.B16.StressPacket.edges.map (edgeEnergy z)).sum := by
  rw [edge_order,List.map_ofFn,List.sum_ofFn]
  let e := (finRotate 16).trans (finCongr hb.symm)
  calc
    (energyFloor:ℝ) ≤ ∑ i,contribution D i := original_polygon_floor D hu hb
    _ = ∑ i : Fin 16,contribution D (e i) := (Equiv.sum_comp e (contribution D)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change contribution D (port D hb (finRotate 16 i)) =
        edgeEnergy z (pin i,pin (finRotate 16 i))
      simp only [contribution,edgeEnergy,hpin]
      rw [D.boundary.switch_eq_next_start (port D hb i),next_port]

end
end DiskCovering.N24.Lower.B16.OriginalSwitchEnergy
