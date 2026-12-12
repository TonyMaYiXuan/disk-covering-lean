module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFramesNineData
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFramesNineData

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFramesNine
open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFrames
open DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFramesNineData
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked : family.check=true := by native_decide

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem actual_entry_reframed (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
    (hk : D.size=9) (hd : C.blockDeep.card=1)
    (hdeep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.centers ⊆ C.block)
    (shift : Fin D.size) (reverse : Bool) :
    ∃ i : Fin 2002, ∀ a b : Fin 10, (original i).adj a b = true ↔
      VoronoiAdjacent C.centers (DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFrames.physical C D hk shift reverse a)
        (DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFrames.physical C D hk shift reverse b) :=
  OneDeepCoreFrames.Family.actual_entry_reframed (C:=C) family checked D hk hd hdeep (Or.inl rfl) shift reverse



end
end DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFramesNine
