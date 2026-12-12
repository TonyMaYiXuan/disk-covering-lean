module

public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow
meta import DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow
public import DiskCovering.N27.Lower.Classification.Bundle01
meta import DiskCovering.N27.Lower.Classification.Bundle01

@[expose] public section


/-! All actual owner neighbors share ONE consecutive window. The B=18
counterexample is deliberately outside the theorem's scope. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ShortPaths
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem window_table (B : ℕ) (hlo : 14≤B) (hhi : B≤17) :
    DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.check B (B-12)=true := by
  interval_cases B <;> native_decide

variable {R : ℝ} (C : ActualCompetitor R)

/-- The same first label works for EVERY owner neighbor of v. No symmetry
or independent recentering for different neighbors is allowed. -/
theorem owner_neighbor_common_window (hB : C.owners.card≤17)
    (v : Fin C.siteCount) :
    ∃a : Fin C.ownerCycle.count, ∀i : Fin C.ownerCycle.count,
      VoronoiAdjacent C.centers (C.ownerCycle.owner i) v →
      DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward a i≤C.owners.card-12 := by
  classical
  let S : Finset (Fin C.ownerCycle.count) := Finset.univ.filter
    (fun i => VoronoiAdjacent C.centers (C.ownerCycle.owner i) v)
  have hlo : 14≤C.ownerCycle.count := by rw [C.ownerCycle_count]; exact C.owners_range.1
  have hhi : C.ownerCycle.count≤17 := by rw [C.ownerCycle_count]; exact hB
  obtain ⟨a,ha⟩ := DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.common_window
    (window_table C.ownerCycle.count hlo hhi) (by omega) S (by
      intro i hi j hj
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      have hh := C.owner_common_neighbor_span hi'
        (voronoiDualGraph_symmetric C.centers hj')
      simpa only [DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.distance,DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan,
        C.ownerCycle_count] using hh)
  refine ⟨a,?_⟩
  intro i hi
  simpa only [C.ownerCycle_count] using ha i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
