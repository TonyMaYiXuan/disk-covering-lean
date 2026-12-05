module

public import DiskCovering.N27.Lower.B15.Classification.B15TenDiagram
public import DiskCovering.N27.Lower.B15.Classification.B15TenCoreChecks

@[expose] public section

/-! Entire actual parent (15,10,2,0), including every owner-ear choice,
all actual shell chords, and both global orders of the same two deep
physical centers.  No finite source-cover or annulus hypothesis remains.
-/
namespace DiskCovering.N27.Classification
open Residual UnitDiskVoronoi Exact.TwoDeepGraph B15TenFinite B15TenLayerData
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace FifteenTenTwoDeepDiagram
variable {R : ℝ} {C : ActualCompetitor R}

theorem excluded (D : FifteenTenTwoDeepDiagram C) : False := by
  have hfront := (of_decide_eq_true (all_front D.word).2) D.ear
    (B15TenAnnulus.good_support D.core D.ear D.active_set)
  rcases hfront with hfront|hstate
  · obtain ⟨i,_hi,hsource⟩ := List.any_eq_true.mp hfront
    apply D.source_excluded i rimOnly ?_ hsource
    intro a b hab
    exact (D.core.graph_adj_iff a b).mp
      (rimOnly_adj_le D.core.graph D.core.graph_incidence a b hab)
  · obtain ⟨s,_hslot,hw,he⟩ := hstate
    have h := B15TenSharedCoverage.complete table all_core s (D.flags s) D.core.graph
      (D.shell_eq s hw he) (D.skeleton_good s hw he) D.core.graph_structural
    obtain ⟨i,_hi,hsource⟩ := List.any_eq_true.mp h
    rw [hw,he] at hsource
    exact D.source_excluded i D.core.graph
      (fun a b hab => (D.core.graph_adj_iff a b).mp hab) hsource

end FifteenTenTwoDeepDiagram

namespace ActualCompetitor
variable {R : ℝ} (C : ActualCompetitor R)

theorem fifteen_ten_twoDeep_excluded (hB : C.owners.card=15)
    (hk : C.interfaceShell.card=10) (hd : C.blockDeep.card=2)
    (ha : C.outsideBlock.card=0) : False := by
  obtain ⟨w,r,hr⟩ := B15TenSupportClassification.actual_survivor C hB hk ha
  let boundary : ActualBoundaryDiagram C (B15TenTargets.support w) :=
    ⟨hB,hk,B15TenRelabel.toBoundary r,hr⟩
  let core : ActualTwoDeepDiagram C (B15TenTargets.support w) := ⟨boundary,hd,false⟩
  obtain ⟨e,he,hreal⟩ := B15TenAnnulus.actual_choice core r rfl
  let D : FifteenTenTwoDeepDiagram C := ⟨w,r,core,rfl,ha,e,he,hreal⟩
  exact D.excluded

end ActualCompetitor
end
end DiskCovering.N27.Classification
