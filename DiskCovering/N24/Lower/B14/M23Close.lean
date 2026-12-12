module

public import DiskCovering.N24.Lower.B14.M23Ledger
public import DiskCovering.N24.Lower.B14.M23Local

@[expose] public section

namespace DiskCovering.N24.Lower.B14
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N24.Lower.B14.M23Ledger

/-- Every actual competitor with fourteen boundary owners uses at least 24
centers. Its chosen original boundary faces either have a collision, which
pinches two consecutive owner directions, or are fourteen distinct faces. -/
theorem twenty_four_le {R : ℝ} (D : RadialStrictVoronoiCover 24 R)
    (hR : R≤comparisonRadius) (hb : D.B=14) : 24≤D.m := by
  classical
  by_contra! less
  obtain ⟨C,h⟩ := four_actual_layers D hb (D.rho_lt.le.trans hR)
  have hc : C.rim.size=8 ∧ D.m=23 := by dsimp at h; omega
  by_cases outerInj : Function.Injective (outer D)
  · apply M23Ledger.no_ear D C.rim hR hb hc.2 (originalBlock_subset _) hc.1 outerInj
    · intro i
      obtain ⟨_,bc,ac⟩ := M23Ledger.distinct D i
      have H := M23Local.direct D hR i (outer D i) (third D i) (third_mem D i)
        (ends D i).1 (ends D i).2 ac.symm bc.symm
      have H' := outer_corners D i
      dsimp only [edge,pointCost,realArea]
      linarith only [H,H']
    · intro i
      have mem : C.rim.support i∈(C.rim.outsideFace i).val := by rw [C.rim.outside_vertices]; simp
      have H := M23Local.inner D hR (C.rim.outsideFace i) (C.rim.support i) mem
      dsimp only [pointCost,realArea]
      rw [rim_corners D C.rim (originalBlock_subset _) i]
      linarith only [H]
  · exact M23Ledger.ear D hR hb hc.2 outerInj
      (fun i => (M23Local.sectors D hR i).1) (fun i => (M23Local.sectors D hR i).2)

end DiskCovering.N24.Lower.B14
