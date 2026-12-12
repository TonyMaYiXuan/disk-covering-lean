module

public import DiskCovering.N27.Lower.B16.OneDeep.Coverage
meta import DiskCovering.N27.Lower.B16.OneDeep.Coverage
public import DiskCovering.N27.Lower.Classification.OneDeepNeighborActual
meta import DiskCovering.N27.Lower.Classification.OneDeepNeighborActual
public import DiskCovering.N27.Lower.Residual.AttachmentSupportOrder
meta import DiskCovering.N27.Lower.Residual.AttachmentSupportOrder

@[expose] public section


/-! Unconditional exclusion of both B16 nine-shell single-deep parents.
The actual a=0 or unique-attachment cyclic-order theorem supplies the
same OII support word.  The complete central graph, its owner constraints
and its conditional degree are all derived from this one competitor.
The finite source choice is consumed through one fixed 27-label map. -/
namespace DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepActual
open DiskCovering.N27.Lower.Classification (ActualBoundaryDiagram ActualCompetitor parents)
open DiskCovering.N27.Lower.Residual DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.N27.Lower.Exact.BoundaryDihedral DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepFinite DiskCovering.N27.Lower.Classification.BoundarySourceRealization
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.N27.Lower.Classification.OrderedSupportWords DiskCovering.N27.Lower.Classification.ShortPaths
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
variable {R : ℝ} (C : ActualCompetitor R)
variable (hB : C.owners.card=16) (hk : C.interfaceShell.card=9)
variable (w : Word) (r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 16 9)
variable (hr : Relabels r (support w) (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk))

def boundary : ActualBoundaryDiagram C (support w) where
  owner_count := hB
  shell_count := hk
  relabel := toBoundary (by decide) (by decide) (by decide) r
  support_binding := hr

def vertex (i : Fin 27) : Fin C.siteCount :=
  if ho : i.val<16 then (boundary C hB hk w r hr).owner ⟨i.val,ho⟩
  else if hs : i.val<25 then (boundary C hB hk w r hr).shell ⟨i.val-16,by omega⟩
  else C.originLabel

theorem vertex_owner (i : Fin 16) :
    vertex C hB hk w r hr (DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepFinite.ownerLabel i)=(boundary C hB hk w r hr).owner i := by
  change (if h : i.val < 16 then (boundary C hB hk w r hr).owner ⟨i.val,h⟩ else _) =
    (boundary C hB hk w r hr).owner i
  rw [dite_eq_left i.isLt]

theorem vertex_shell (j : Fin 9) :
    vertex C hB hk w r hr (DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepFinite.shellLabel j)=
      (boundary C hB hk w r hr).shell j := by
  have hnot : ¬16+j.val<16 := by omega
  have hlt : 16+j.val<25 := by have := j.isLt;omega
  change (if ho : 16+j.val < 16 then (boundary C hB hk w r hr).owner ⟨16+j.val,ho⟩
    else if hs : 16+j.val < 25 then (boundary C hB hk w r hr).shell ⟨16+j.val-16,by omega⟩
    else C.originLabel) = (boundary C hB hk w r hr).shell j
  rw [dite_eq_right hnot,dite_eq_left hlt]
  exact congrArg (boundary C hB hk w r hr).shell (Fin.ext (by change 16+j.val-16=j.val; omega))

theorem vertex_deep : vertex C hB hk w r hr DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepFinite.deepLabel=C.originLabel := by
  simp [vertex,DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepFinite.deepLabel,centralLabel,DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.deepLabel]

theorem vertex_central (j : Fin 10) :
    vertex C hB hk w r hr (centralLabel j)=DiskCovering.N27.Lower.Classification.OneDeepDiagram.center (boundary C hB hk w r hr) j := by
  refine Fin.addCases (m := 9) (n := 1) ?_ ?_ j
  · intro a
    change vertex C hB hk w r hr (DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepFinite.shellLabel a) =
      DiskCovering.N27.Lower.Classification.OneDeepDiagram.center (boundary C hB hk w r hr) (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.shellLabel a)
    rw [vertex_shell,DiskCovering.N27.Lower.Classification.OneDeepDiagram.center_shell]
  · intro a
    have ha : a=(0 : Fin 1) := Subsingleton.elim _ _
    subst a
    change vertex C hB hk w r hr DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepFinite.deepLabel =
      DiskCovering.N27.Lower.Classification.OneDeepDiagram.center (boundary C hB hk w r hr) (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.deepLabel 9)
    rw [vertex_deep,DiskCovering.N27.Lower.Classification.OneDeepDiagram.center_deep]

theorem owner_step (i : Fin 16) :
    VoronoiAdjacent C.centers ((boundary C hB hk w r hr).owner i)
      ((boundary C hB hk w r hr).owner (finRotate 16 i)) := by
  let D := boundary C hB hk w r hr
  have ha := DiskCovering.N27.Lower.Classification.BoundaryGraph.actual_owner_edge C hB hk (D.relabel.frame.anchor i)
  change VoronoiAdjacent C.centers
    (DiskCovering.N27.Lower.Classification.BoundaryLabels.center C hB hk (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerLabel (D.relabel.owner i)))
    (DiskCovering.N27.Lower.Classification.BoundaryLabels.center C hB hk
      (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerLabel (D.relabel.owner (finRotate 16 i))))
  rcases D.relabel.owner_edge i with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · rw [h₀,h₁]
    exact ha
  · rw [h₀,h₁]
    exact voronoiDualGraph_symmetric C.centers ha

theorem triple_realized (a b c : Fin 27) (f : C.Face)
    (hf : f.val={vertex C hB hk w r hr a,vertex C hB hk w r hr b,
      vertex C hB hk w r hr c}) :
    FaceRealized C (vertex C hB hk w r hr) {a.val,b.val,c.val} := by
  apply face_of_actual C _ _ f
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with hj|hj|hj <;> have he := Fin.ext hj
  all_goals rw [he,hf]
  all_goals simp

theorem outer_realized : FacesRealized C (vertex C hB hk w r hr) (outerFaces w) := by
  intro F hF
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hF
  apply triple_realized C hB hk w r hr _ _ _ ((boundary C hB hk w r hr).outerFace j)
  simpa only [vertex_shell,vertex_owner] using (boundary C hB hk w r hr).outer_labels j

theorem owner_edges_realized : FacesRealized C (vertex C hB hk w r hr) ownerEdges := by
  intro F hF
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hF
  apply face_of_pair C _ (DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepFinite.ownerLabel i) (DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepFinite.ownerLabel (finRotate 16 i))
  rw [vertex_owner,vertex_owner]
  exact Or.inr (owner_step C hB hk w r hr i)

theorem target_realized (hdeep : C.blockDeep.card=1) (need : List (Fin 10×Fin 10))
    (hneed : need.all (fun p => decide (p∈DiskCovering.N27.Lower.Classification.OneDeepGraph.actual (boundary C hB hk w r hr) hdeep))=true) :
    FacesRealized C (vertex C hB hk w r hr) (targetFaces w need) := by
  intro F hF
  rcases Finset.mem_union.mp hF with hout|hin
  · rcases Finset.mem_union.mp hout with hout|howner
    · exact outer_realized C hB hk w r hr F hout
    · exact owner_edges_realized C hB hk w r hr F howner
  · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hin
    have hedge := of_decide_eq_true (List.all_eq_true.mp hneed p (List.mem_toFinset.mp hp))
    apply face_of_pair C _ (centralLabel p.1) (centralLabel p.2)
    rw [vertex_central,vertex_central]
    exact Or.inr (DiskCovering.N27.Lower.Classification.OneDeepGraph.actual_edge (boundary C hB hk w r hr) hdeep _ _ hedge)

theorem span_invariant (a c : Fin 16) : cyclicSpan (owner r a) (owner r c)=cyclicSpan a c := by
  have h : ∀ reverse : Bool,∀ base a c : Fin 16,
      cyclicSpan (DiskCovering.N27.Lower.Exact.BoundaryDihedral.map reverse base a) (DiskCovering.N27.Lower.Exact.BoundaryDihedral.map reverse base c)=
        cyclicSpan a c := by native_decide
  exact h r.ownerReverse r.ownerBase a c

theorem admissible_actual (hdeep : C.blockDeep.card=1) (haux : C.outsideBlock.card≤1) :
    admissible w (DiskCovering.N27.Lower.Classification.OneDeepGraph.actual (boundary C hB hk w r hr) hdeep)=true := by
  let D := boundary C hB hk w r hr
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    intro hinj
    have hnormalized : normalized r (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk)=support w :=
      relabel_normalized (by decide : 16≤17) r hr
    have hraw : Function.Injective (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk) := by
      apply (reindex_injective_iff (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk)
        (edgeEquiv (by decide : 9≤17) r) (ownerEquiv (by decide : 16≤17) r).symm).mp
      change Function.Injective (normalized r (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk))
      rw [hnormalized]
      exact hinj
    rw [DiskCovering.N27.Lower.Classification.OneDeepGraph.actual_neighbors_card]
    exact C.sixteen_nine_neighbor_degree_seven hB hk hdeep haux
      (C.cycleSupportOwner_injective_of_labels hB hk hraw)
  · refine (Finset.checkAll_eq_true _ _).mpr (fun p hp => decide_eq_true (fun ha hc => ?_))
    let a : Fin 9 := ⟨p.1.val,ha⟩
    let c : Fin 9 := ⟨p.2.val,hc⟩
    have hpa : p.1=DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.shellLabel a := Fin.ext rfl
    have hpc : p.2=DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.shellLabel c := Fin.ext rfl
    have hadj := DiskCovering.N27.Lower.Classification.OneDeepGraph.actual_edge D hdeep p.1 p.2 hp
    rw [hpa,hpc,DiskCovering.N27.Lower.Classification.OneDeepDiagram.center_shell,DiskCovering.N27.Lower.Classification.OneDeepDiagram.center_shell] at hadj
    by_cases hnear : finRotate 9 a=c ∨ finRotate 9 c=a
    · exact Or.inl hnear
    right
    constructor
    · apply Finset.disjoint_left.mpr
      intro o hoa hoc
      exact D.chord_no_common_owner hnear hadj o
        (DiskCovering.N27.Lower.Classification.OneDeepDiagram.incident_owner_adj D a o hoa)
        (DiskCovering.N27.Lower.Classification.OneDeepDiagram.incident_owner_adj D c o hoc)
    · intro o ho q hq
      let path : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk (D.owner o) (D.owner q) :=
        .cons (DiskCovering.N27.Lower.Classification.OneDeepDiagram.incident_owner_adj D a o ho)
          (.cons hadj (.cons (voronoiDualGraph_symmetric C.centers
            (DiskCovering.N27.Lower.Classification.OneDeepDiagram.incident_owner_adj D c q hq)) .nil))
      have h := D.owner_path_span_three (by decide : 16≤16) path (Nat.le_refl 3)
      change cyclicSpan (owner r o) (owner r q)≤6 at h
      rwa [span_invariant r] at h

attribute [local irreducible] Data.Classification.B16OneDeepData.clauses DiskCovering.N27.Lower.Classification.OneDeepGraph.family

theorem excluded_of_order (hdeep : C.blockDeep.card=1) (haux : C.outsideBlock.card≤1)
    (horder : Residual.MixedSupportOrder.CyclicOrdered (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk)) : False := by
  obtain ⟨w,r,hr⟩ := K9.Classification.B16NineSupportClassification.actual_relabel_of_order C hB hk horder
  let D := boundary C hB hk w r hr
  let G := DiskCovering.N27.Lower.Classification.OneDeepGraph.actual D hdeep
  have hG : G∈DiskCovering.N27.Lower.Classification.OneDeepGraph.family 9 (by decide) :=
    DiskCovering.N27.Lower.Classification.OneDeepGraph.actual_mem D hdeep (by decide) DiskCovering.N27.Lower.Classification.OneDeepCentralReindex.checked_nine
  have hv : admissible w G=true := admissible_actual C hB hk w r hr hdeep haux
  obtain ⟨i,hi,hword,hsupported⟩ := DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepCoverage.complete w G hG hv
  let s := Data.Classification.B16OneDeepData.clauses i
  have hs : s.check = true := Data.Classification.B16OneDeepData.maps_checked i
  have howner (j : Fin 16) :
      vertex C hB hk w r hr (DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepFinite.ownerLabel j) =
        Residual.CompetitorGeometry.owner C D.count (owner r j) := by
    rw [vertex_owner]
    exact D.owner_binding j
  have hfaces : FacesRealized C (vertex C hB hk w r hr) s.faces := by
    change FacesRealized C (vertex C hB hk w r hr) (targetFaces s.word s.need)
    have hw : s.word = w := hword
    rw [hw]
    exact target_realized C hB hk w r hr hdeep s.need hsupported
  exact B16OneDeepFinite.Clause.excluded C D.count s hs r (vertex C hB hk w r hr) howner hfaces

include hB hk in
theorem excluded (hdeep : C.blockDeep.card=1) (haux : C.outsideBlock.card≤1) : False := by
  apply excluded_of_order C hB hk hdeep haux
  by_cases hzero : C.outsideBlock.card=0
  · exact Residual.MixedSupportOrder.phase_raw_cyclic_ordered C hB hk
      (by decide : (16,9)∈Residual.PhaseSupportDomain.parents) hzero
  · have hone : C.outsideBlock.card=1 := by omega
    have hcounts := Residual.PhaseSupportDomain.actual_counts C hB hk
      (by decide : (16,9)∈Residual.PhaseSupportDomain.parents)
    have hused : 6≤(used (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk)).card := by
      rw [show Residual.PhaseSupportDomain.allowedCounts 16 9=[(7,2),(8,1),(9,0)] by decide] at hcounts
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hcounts
      omega
    exact Residual.AttachmentSupportOrder.raw_cyclic_ordered C hB hk hone (by decide : 16≤17) hused

end
end DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepActual

namespace DiskCovering.N27.Lower.B16.OneDeep.Classification.ActualCompetitor
open DiskCovering.N27.Lower.Classification.ActualCompetitor (blockDeep interfaceShell outsideBlock owners)
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
noncomputable section
theorem sixteen_nine_oneDeep_excluded {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=16) (hk : C.interfaceShell.card=9)
    (hdeep : C.blockDeep.card=1) (haux : C.outsideBlock.card≤1) : False :=
  DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepActual.excluded C hB hk hdeep haux
end
end DiskCovering.N27.Lower.B16.OneDeep.Classification.ActualCompetitor
