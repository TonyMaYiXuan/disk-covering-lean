module

public import DiskCovering.N22.Lower.Classification.FillingGraphs

@[expose] public section

/-!
Euler characteristic and the exact number of actual filling faces.  The
proof uses the two connected actual subgraphs and their F₂ cycle spaces.
The complement has an extra independent cycle: the original C, whose
unique filling uses the nonempty selected face family.  Thus no Jordan or
disk-topology assumption is inserted into the finite normal-form input.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

private theorem all_face_boundaries_independent :
    LinearIndependent (ZMod 2) (@actualEdgeFaceBoundary D.m D.center) :=
  actualFaceBoundary_independent D.distinct D.prepared.general_position.no_three
    D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three

theorem filling_euler_upper (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices) :
    C.fillingFaces.card+C.fillingVertices.card≤C.fillingEdges.card+1 := by
  let _ : Nonempty C.fillingVertices := ⟨⟨D.originSite,Finset.mem_insert_self _ _⟩⟩
  let src := DiskCovering.N22.Lower.Classification.SubgraphChains.source actualEdgeSrc C.fillingVertices C.fillingEdges
    (fun e he => (C.filling_edge_endpoints hinterior e he).1)
  let dst := DiskCovering.N22.Lower.Classification.SubgraphChains.source actualEdgeDst C.fillingVertices C.fillingEdges
    (fun e he => (C.filling_edge_endpoints hinterior e he).2)
  let v : C.fillingFaces → ActualEdge D.center → ZMod 2 :=
    fun f => actualEdgeFaceBoundary f.val
  have hv : LinearIndependent (ZMod 2) v :=
    (all_face_boundaries_independent (D := D)).comp Subtype.val Subtype.val_injective
  have hsupport (f:C.fillingFaces) (e:ActualEdge D.center) (he:e∉C.fillingEdges) :
      v f e=0 := by
    apply ite_eq_right
    intro hfe
    exact he ((C.mem_fillingEdges e).mpr ⟨f.val,f.property,hfe⟩)
  have hclosed (f:C.fillingFaces) :
      (incidence src dst).mulVecLin (DiskCovering.N22.Lower.Classification.SubgraphChains.restrict C.fillingEdges (v f))=0 := by
    exact DiskCovering.N22.Lower.Classification.SubgraphChains.closed_restrict actualEdgeSrc actualEdgeDst
      C.fillingVertices C.fillingEdges _ _ (v f) (hsupport f)
      (actualFaceBoundary_closed D.prepared.general_position.no_three f.val)
  have h := DiskCovering.N22.Lower.Classification.SubgraphChains.independent_cycles_card src dst
    (DiskCovering.N22.Lower.Classification.SubgraphChains.source_ne actualEdgeSrc actualEdgeDst C.fillingVertices
      C.fillingEdges _ _ actualEdge_ne)
    (C.filling_graph_connected hoff hinterior)
    (fun f => DiskCovering.N22.Lower.Classification.SubgraphChains.restrict C.fillingEdges (v f))
    (DiskCovering.N22.Lower.Classification.SubgraphChains.independent_restrict C.fillingEdges v hv hsupport) hclosed
  simpa only [Fintype.card_coe] using h

theorem complement_euler_upper (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices) :
    Fintype.card {f:D.Face // f∉C.fillingFaces}+C.complementVertices.card≤
      C.complementEdges.card := by
  have hroot : C.cycle.vertex ⟨0,C.cycle.length_pos⟩∈C.complementVertices := by
    have hne : C.cycle.vertex ⟨0,C.cycle.length_pos⟩≠D.originSite := by
      intro h
      exact hoff ((C.mem_cycleVertices _).mpr ⟨⟨0,C.cycle.length_pos⟩,h⟩)
    simp [complementVertices,hne]
  let _ : Nonempty C.complementVertices := ⟨⟨_,hroot⟩⟩
  let src := DiskCovering.N22.Lower.Classification.SubgraphChains.source actualEdgeSrc C.complementVertices C.complementEdges
    (fun e he => (C.complement_edge_endpoints hoff e he).1)
  let dst := DiskCovering.N22.Lower.Classification.SubgraphChains.source actualEdgeDst C.complementVertices C.complementEdges
    (fun e he => (C.complement_edge_endpoints hoff e he).2)
  let v := DiskCovering.N22.Lower.Classification.SubgraphChains.withSubfamilySum
    (@actualEdgeFaceBoundary D.m D.center) C.fillingFaces
  have hv : LinearIndependent (ZMod 2) v :=
    DiskCovering.N22.Lower.Classification.SubgraphChains.withSubfamilySum_independent _ (all_face_boundaries_independent (D := D))
      C.fillingFaces C.fillingFaces_nonempty
  have hnone : v none=C.edgeChain := C.fillingFaces_boundary
  have hsupport (f:Option {f:D.Face // f∉C.fillingFaces})
      (e:ActualEdge D.center) (he:e∉C.complementEdges) : v f e=0 := by
    cases f with
    | none =>
      rw [hnone]
      apply C.edgeChain_zero_off_cycleEdges
      intro hc
      exact he (C.cycleEdges_subset_complementEdges hc)
    | some f =>
      apply ite_eq_right
      intro hfe
      exact he (C.complement_face_edges f.val f.property e hfe)
  have hclosed (f:Option {f:D.Face // f∉C.fillingFaces}) :
      (incidence src dst).mulVecLin (DiskCovering.N22.Lower.Classification.SubgraphChains.restrict C.complementEdges (v f))=0 := by
    apply DiskCovering.N22.Lower.Classification.SubgraphChains.closed_restrict actualEdgeSrc actualEdgeDst
      C.complementVertices C.complementEdges _ _ (v f) (hsupport f)
    cases f with
    | none => rw [hnone]; exact C.edgeChain_closed
    | some f => exact actualFaceBoundary_closed D.prepared.general_position.no_three f.val
  have h := DiskCovering.N22.Lower.Classification.SubgraphChains.independent_cycles_card src dst
    (DiskCovering.N22.Lower.Classification.SubgraphChains.source_ne actualEdgeSrc actualEdgeDst C.complementVertices
      C.complementEdges _ _ actualEdge_ne)
    (C.complement_graph_connected hoff hinterior)
    (fun f => DiskCovering.N22.Lower.Classification.SubgraphChains.restrict C.complementEdges (v f))
    (DiskCovering.N22.Lower.Classification.SubgraphChains.independent_restrict C.complementEdges v hv hsupport) hclosed
  simp only [Fintype.card_coe,Fintype.card_option] at h
  change (Fintype.card {f : D.Face // f∉C.fillingFaces}+1)+C.complementVertices.card ≤
    C.complementEdges.card+1 at h
  omega

theorem face_partition_card :
    Fintype.card {f:D.Face // f∉C.fillingFaces}+C.fillingFaces.card=
      Fintype.card D.Face := by
  let e : {f:D.Face // f∉C.fillingFaces}≃(C.fillingFacesᶜ : Finset D.Face) := {
    toFun := fun f => ⟨f.val,Finset.mem_compl.mpr f.property⟩
    invFun := fun f => ⟨f.val,Finset.mem_compl.mp f.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hcard : Fintype.card {f:D.Face // f∉C.fillingFaces}=(C.fillingFacesᶜ).card := by
    exact (Fintype.card_congr e).trans (Fintype.card_coe _)
  rw [hcard]
  have h := Finset.card_compl_add_card C.fillingFaces
  exact h

/-- The actual filling has Euler characteristic one. -/
theorem filling_euler (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices) :
    C.fillingFaces.card+C.fillingVertices.card=C.fillingEdges.card+1 := by
  have hF := C.filling_euler_upper hoff hinterior
  have hO := C.complement_euler_upper hoff hinterior
  have hV := C.fillingVertices_card hoff
  have hW := C.complementVertices_card
  have hE := C.edge_partition_card
  have hP := C.face_partition_card
  have hGlobal := D.actualLink_euler
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin] at hGlobal
  change D.m+Fintype.card D.Face=Fintype.card (ActualEdge D.center)+1 at hGlobal
  omega

theorem filling_edge_incidence (e : ActualEdge D.center) (he : e∈C.fillingEdges) :
    (C.fillingFaces.filter (fun f => e.val∈f.linkTriangle.edges)).card=
      if e∈C.cycleEdges then 1 else 2 := by
  let S := C.fillingFaces.filter (fun f => e.val∈f.linkTriangle.edges)
  have hpos : 0<S.card := by
    obtain ⟨f,hf,hfe⟩ := (C.mem_fillingEdges e).mp he
    exact Finset.card_pos.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,hfe⟩⟩
  have hsub : S⊆D.pairFaces (actualEdgeSrc e) (actualEdgeDst e) := by
    intro f hf
    have hfe := (Finset.mem_filter.mp hf).2
    rw [← actualEdge_endpoints e] at hfe
    exact (D.mem_pairFaces f _ _).mpr ((f.linkTriangle_edge _ _).mp hfe).2
  have hle : S.card≤2 := (Finset.card_le_card hsub).trans
    (D.pairFaces_card_le_two _ _ (actualEdge_ne e))
  have hparity : (S.card : ZMod 2)=C.edgeChain e := by
    have h := congrFun C.fillingFaces_boundary e
    simpa [S,actualEdgeFaceBoundary,Finset.sum_apply] using h
  have hcases : S.card=1 ∨ S.card=2 := by omega
  change S.card=if e∈C.cycleEdges then 1 else 2
  by_cases hc : e∈C.cycleEdges
  · rw [ite_eq_left hc]
    obtain ⟨i,rfl⟩ := (C.mem_cycleEdges e).mp hc
    rw [C.edgeChain_skeletonEdge] at hparity
    rcases hcases with h | h
    · exact h
    · rw [h] at hparity
      exact ((by decide : ((2 : ℕ) : ZMod 2) ≠ 1) hparity).elim
  · rw [ite_eq_right hc]
    rw [C.edgeChain_zero_off_cycleEdges e hc] at hparity
    rcases hcases with h | h
    · simp [h] at hparity
    · exact h

private theorem actual_triangle_edge_card (f : D.Face) : f.linkTriangle.edges.card=3 := by
  have h01 := f.labels.injective.ne (by decide : (0:Fin 3)≠1)
  have h02 := f.labels.injective.ne (by decide : (0:Fin 3)≠2)
  have h12 := f.labels.injective.ne (by decide : (1:Fin 3)≠2)
  simp [DiskCovering.N22.Lower.Classification.ActualFace.linkTriangle,Geometry.FiniteComplex.FiniteLinkEuler.Triangle.edges,
    h01,h02,h12,Ne.symm h01,Ne.symm h02]

theorem filling_face_edge_card (f : D.Face) (hf : f∈C.fillingFaces) :
    (C.fillingEdges.filter (fun e => e.val∈f.linkTriangle.edges)).card=3 := by
  let S := C.fillingEdges.filter (fun e => e.val∈f.linkTriangle.edges)
  have himage : S.image Subtype.val=f.linkTriangle.edges := by
    ext e
    constructor
    · rintro he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp ha).2
    · intro he
      have heG : e∈(actualLinkSkeleton D.center).edgeSet :=
        (f.linkTriangle.valid_iff_edges_subset (actualLinkSkeleton D.center)).mp
          (f.linkTriangle_valid D.prepared.general_position.no_three) e he
      let a : ActualEdge D.center := ⟨e,heG⟩
      have ha : a∈C.fillingEdges := (C.mem_fillingEdges a).mpr ⟨f,hf,he⟩
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,he⟩,rfl⟩
  have h := Finset.card_image_of_injective S (@Subtype.val_injective _ _)
  rw [himage,actual_triangle_edge_card f] at h
  exact h.symm

theorem filling_triangle_incidence :
    3*C.fillingFaces.card+C.cycle.length=2*C.fillingEdges.card := by
  have hdouble : (∑ e∈C.fillingEdges,
      ((C.fillingFaces.filter (fun f => e.val∈f.linkTriangle.edges)).card : ℤ))=
        3*(C.fillingFaces.card : ℤ) := by
    calc
      _ = ∑ e∈C.fillingEdges,∑ f∈C.fillingFaces,
          if e.val∈f.linkTriangle.edges then (1:ℤ) else 0 := by
            apply Finset.sum_congr rfl
            intro e _
            simp
      _ = ∑ f∈C.fillingFaces,∑ e∈C.fillingEdges,
          if e.val∈f.linkTriangle.edges then (1:ℤ) else 0 := by rw [Finset.sum_comm]
      _ = ∑ f∈C.fillingFaces,(3:ℤ) := by
        apply Finset.sum_congr rfl
        intro f hf
        have h := C.filling_face_edge_card f hf
        simpa using congrArg (fun n:ℕ => (n:ℤ)) h
      _ = _ := by simp [mul_comm]
  have hcycleSum : (∑ e∈C.fillingEdges,
      if e∈C.cycleEdges then (1:ℤ) else 0)=(C.cycle.length:ℤ) := by
    have hfilter : C.fillingEdges.filter (fun e => e∈C.cycleEdges)=C.cycleEdges := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun he => ⟨C.cycleEdges_subset_fillingEdges he,he⟩⟩
    rw [← Finset.sum_filter,hfilter]
    simp [C.cycleEdges_card]
  have hinc : (∑ e∈C.fillingEdges,
      ((C.fillingFaces.filter (fun f => e.val∈f.linkTriangle.edges)).card : ℤ))=
      2*(C.fillingEdges.card:ℤ)-(C.cycle.length:ℤ) := by
    calc
      _ = ∑ e∈C.fillingEdges,((2:ℤ)-if e∈C.cycleEdges then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro e he
        rw [C.filling_edge_incidence e he]
        split_ifs <;> norm_num
      _ = _ := by rw [Finset.sum_sub_distrib,hcycleSum]; simp [mul_comm]
  have h : 3*(C.fillingFaces.card:ℤ)+(C.cycle.length:ℤ)=2*(C.fillingEdges.card:ℤ) := by
    linarith
  exact_mod_cast h

/-- In D1 and D3 there are exactly as many actual III filling triangles
as original boundary-cycle edges. -/
theorem fillingFaces_card_eq_length (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices) :
    C.fillingFaces.card=C.cycle.length := by
  have he := C.filling_euler hoff hinterior
  have hv := C.fillingVertices_card hoff
  have hi := C.filling_triangle_incidence
  omega

theorem thirteen_eight_filling_card (hB : D.B=13) (hk : C.cycle.length=8) :
    C.fillingFaces.card=8 := by
  rw [C.fillingFaces_card_eq_length (C.thirteen_eight_origin_off hB hk)
    (C.thirteen_eight_complete_count hB hk).2.2,hk]

theorem fourteen_seven_filling_card (hB : D.B=14) (hk : C.cycle.length=7) :
    C.fillingFaces.card=7 := by
  rw [C.fillingFaces_card_eq_length (C.fourteen_seven_origin_off hB hk)
    (C.fourteen_seven_complete_count hB hk).2.2,hk]

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
