module

public import DiskCovering.N27.Lower.PhaseClosure.OneDeepCoreFramesNineData
meta import DiskCovering.N27.Lower.PhaseClosure.OneDeepCoreFramesNineData

@[expose] public section

namespace DiskCovering.N27.PhaseClosure.OneDeepCoreFramesNine
open Classification UnitDiskVoronoi OneDeepCoreFrames
open OneDeepCoreFramesNineData
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked : family.check=true := by native_decide

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem actual_entry_reframed (D : CentralPatchBoundary.Data C.centers C.block)
    (hk : D.size=9) (hd : C.blockDeep.card=1)
    (hdeep : CentralBarrier.deepSites C.centers ⊆ C.block)
    (shift : Fin D.size) (reverse : Bool) :
    ∃ i : Fin 2002, ∀ a b : Fin 10, (original i).adj a b = true ↔
      VoronoiAdjacent C.centers (OneDeepCoreFrames.physical C D hk shift reverse a)
        (OneDeepCoreFrames.physical C D hk shift reverse b) :=
  Family.actual_entry_reframed (C:=C) family checked D hk hd hdeep (Or.inl rfl) shift reverse



end
end DiskCovering.N27.PhaseClosure.OneDeepCoreFramesNine
