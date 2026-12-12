module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreFramesEightData
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreFramesEightData

@[expose] public section


/-! Arbitrary actual two-deep cover -> original catalogue in the SAME
caller-supplied shell frame. All swaps are absorbed into one final bit. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreFramesEight
open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreFrames
open DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreFramesEightData
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked : family.check = true := by native_decide

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem actual_entry_reframed (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
    (hk : D.size=8) (hd : C.blockDeep.card=2)
    (hdeep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.centers ⊆ C.block)
    (shift : Fin D.size) (reverse : Bool) :
    ∃ t : DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.Target 1320, ∀ a b : Fin 10,
      (DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData.original t.original).graph.adj a b = true ↔
        VoronoiAdjacent C.centers
          (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreFrames.physical C D hk hd shift reverse t.flip a)
          (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreFrames.physical C D hk hd shift reverse t.flip b) := by
  let E : ActualTwoDeepGraph C 8 := ⟨D,hk,hd,false⟩
  obtain ⟨old,hentry⟩ := DiskCovering.N27.Lower.Residual.PhaseClosure.ActualEightCore.actual_entry E hdeep
  obtain ⟨next,hnext⟩ := family.complete checked old.original (Fin.cast hk shift) reverse
  let flip : Bool := Bool.xor old.flip next.flip
  let t : DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.Target 1320 := ⟨next.original,Bool.xor E.ordered.deepFlip flip⟩
  have hmap (a : Fin 10) :
      DiskCovering.N27.Lower.Residual.PhaseClosure.ActualEightCore.physical E old (relabel (Fin.cast hk shift) reverse next.flip a) =
        DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreFrames.physical C D hk hd shift reverse t.flip a := by
    change E.ordered.site (labelPermutation 8 old.flip
      (relabel (Fin.cast hk shift) reverse next.flip a)) = _
    rw [relabel_compose_deep]
    exact ordered_physical C D hk hd shift reverse flip a
  refine ⟨t,?_⟩
  intro a b
  have hrow : (DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData.original next.original).graph.adj a b =
      (DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData.original old.original).graph.adj
        (relabel (Fin.cast hk shift) reverse next.flip a)
        (relabel (Fin.cast hk shift) reverse next.flip b) := hnext a b
  change (DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData.original next.original).graph.adj a b = true ↔ _
  rw [hrow]
  exact (hentry _ _).trans (by rw [hmap a,hmap b])



end
end DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreFramesEight
