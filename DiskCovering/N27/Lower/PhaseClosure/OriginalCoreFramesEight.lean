module

public import DiskCovering.N27.Lower.PhaseClosure.OriginalCoreFramesEightData
meta import DiskCovering.N27.Lower.PhaseClosure.OriginalCoreFramesEightData

@[expose] public section


/-! Arbitrary actual two-deep cover -> original catalogue in the SAME
caller-supplied shell frame. All swaps are absorbed into one final bit. -/
namespace DiskCovering.N27.PhaseClosure.OriginalCoreFramesEight
open Classification UnitDiskVoronoi CoreTransport OriginalCoreFrames
open OriginalCoreFramesEightData
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked : family.check = true := by native_decide

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem actual_entry_reframed (D : CentralPatchBoundary.Data C.centers C.block)
    (hk : D.size=8) (hd : C.blockDeep.card=2)
    (hdeep : CentralBarrier.deepSites C.centers ⊆ C.block)
    (shift : Fin D.size) (reverse : Bool) :
    ∃ t : CoreTransport.Target 1320, ∀ a b : Fin 10,
      (EightOriginalData.original t.original).graph.adj a b = true ↔
        VoronoiAdjacent C.centers
          (OriginalCoreFrames.physical C D hk hd shift reverse t.flip a)
          (OriginalCoreFrames.physical C D hk hd shift reverse t.flip b) := by
  let E : ActualTwoDeepGraph C 8 := ⟨D,hk,hd,false⟩
  obtain ⟨old,hentry⟩ := ActualEightCore.actual_entry E hdeep
  obtain ⟨next,hnext⟩ := family.complete checked old.original (Fin.cast hk shift) reverse
  let flip : Bool := Bool.xor old.flip next.flip
  let t : CoreTransport.Target 1320 := ⟨next.original,Bool.xor E.ordered.deepFlip flip⟩
  have hmap (a : Fin 10) :
      ActualEightCore.physical E old (relabel (Fin.cast hk shift) reverse next.flip a) =
        OriginalCoreFrames.physical C D hk hd shift reverse t.flip a := by
    change E.ordered.site (labelPermutation 8 old.flip
      (relabel (Fin.cast hk shift) reverse next.flip a)) = _
    rw [relabel_compose_deep]
    exact ordered_physical C D hk hd shift reverse flip a
  refine ⟨t,?_⟩
  intro a b
  have hrow : (EightOriginalData.original next.original).graph.adj a b =
      (EightOriginalData.original old.original).graph.adj
        (relabel (Fin.cast hk shift) reverse next.flip a)
        (relabel (Fin.cast hk shift) reverse next.flip b) := hnext a b
  change (EightOriginalData.original next.original).graph.adj a b = true ↔ _
  rw [hrow]
  exact (hentry _ _).trans (by rw [hmap a,hmap b])



end
end DiskCovering.N27.PhaseClosure.OriginalCoreFramesEight
