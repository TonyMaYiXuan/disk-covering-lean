module

public import DiskCovering.N22.Lower.Classification.InnerEar
public import DiskCovering.N22.Lower.Classification.OwnerFreeFilling

@[expose] public section

/-!
There is no extra II chord outside the actual filling.  An alleged chord
can be closed by two original C prefixes.  Its unique actual face filling
is owner-free.  Projection to the filling's original edge set must remain
closed, because every III face either lies in the filling or shares no
edge with it.  The same projection removes the alleged chord and leaves
an open C path, a contradiction.

This is a finite-chain proof of the required separation.  It does not
assume a planar annulus or a prescribed triangulation normal form.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical
noncomputable section

def actualEdgeUnit {m : ℕ} {centers : Fin m → Point} (a : ActualEdge centers) :
    ActualEdge centers → ZMod 2 := fun e => if e=a then 1 else 0

theorem actualEdgeUnit_incidence {m : ℕ} {centers : Fin m → Point}
    (a : ActualEdge centers) (v : Fin m) :
    ((incidence actualEdgeSrc actualEdgeDst).mulVecLin (actualEdgeUnit a)) v=
      (if v=actualEdgeSrc a then (1:ZMod 2) else 0)+
      (if v=actualEdgeDst a then 1 else 0) := by
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,actualEdgeUnit]
  rw [Finset.sum_eq_single a]
  · simp only [ite_true,mul_one,incidence]
    by_cases hs : v=actualEdgeSrc a
    · simp [hs,actualEdge_ne a]
    · by_cases hd : v=actualEdgeDst a
      · simp [hd,Ne.symm (actualEdge_ne a)]
      · simp [hs,hd]
  · intro e _ he
    simp [he]
  · intro h
    exact (h (Finset.mem_univ _)).elim

def edgeProjection {E : Type*} [Fintype E] [DecidableEq E] (T : Finset E) :
    (E → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) where
  toFun := fun z e => if e∈T then z e else 0
  map_add' := by intro a b; funext e; by_cases he:e∈T <;> simp [he]
  map_smul' := by intro a b; funext e; by_cases he:e∈T <;> simp [he]

theorem edgeProjection_eq_self {E : Type*} [Fintype E] [DecidableEq E]
    (T : Finset E) (z : E → ZMod 2) (hz : ∀ e∉T,z e=0) :
    edgeProjection T z=z := by
  funext e
  by_cases he:e∈T
  · simp [edgeProjection,he]
  · simp [edgeProjection,he,hz e he]

theorem edgeProjection_eq_zero {E : Type*} [Fintype E] [DecidableEq E]
    (T : Finset E) (z : E → ZMod 2) (hz : ∀ e∈T,z e=0) :
    edgeProjection T z=0 := by
  funext e
  by_cases he:e∈T
  · simp [edgeProjection,he,hz e he]
  · simp [edgeProjection,he]

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem III_face_on_cycle_edge_is_inside (i : Fin C.cycle.length)
    (f : D.Face) (hf : f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D))
    (hfe : (C.skeletonEdge i).val∈f.linkTriangle.edges) :
    f=(C.support i).inside := by
  let e := (C.cycle.vertex i,C.cycle.vertex (finRotate C.cycle.length i))
  have hne : e.1≠e.2 := (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).1 e (C.cycle.edge_mem i)
  have hp := ((f.linkTriangle_edge _ _).mp hfe).2
  have hpos : e∈f.positiveEdges := by
    rcases (f.positive_edge_iff_pair e hne).mpr hp with h | h
    · exact h
    · exact False.elim ((Finset.mem_filter.mp (C.cycle.edge_mem i)).2
        (Finset.mem_biUnion.mpr ⟨f,hf,h⟩))
  have hins : e∈(C.support i).inside.positiveEdges := by
    have hpins : e.1∈(C.support i).inside.val ∧ e.2∈(C.support i).inside.val := by
      rw [(C.support i).inside_eq]
      simp [e]
    rcases ((C.support i).inside.positive_edge_iff_pair e hne).mpr hpins with h | h
    · exact h
    · exact False.elim ((Finset.mem_filter.mp (C.cycle.edge_mem i)).2
        (Finset.mem_biUnion.mpr ⟨(C.support i).inside,(C.support i).insideIII,h⟩))
  exact positive_actual_edge_unique D.distinct D.prepared.general_position.no_three
    D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three
    f (C.support i).inside e hpos hins

theorem support_inside_in_filling (i : Fin C.cycle.length) :
    (C.support i).inside∈C.fillingFaces := by
  obtain ⟨f,hf,h1,h2⟩ := C.filling_cycle_edge_has_face i
  have hfe : (C.skeletonEdge i).val∈f.linkTriangle.edges :=
    (f.linkTriangle_edge _ _).mpr
      ⟨(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).1 _ (C.cycle.edge_mem i),h1,h2⟩
  have h := C.III_face_on_cycle_edge_is_inside i f (C.fillingFaces_subset_III hf) hfe
  simpa only [h] using hf

/-- An unselected III face has no edge in the filling graph. -/
theorem III_face_outside_filling_disjoint (f : D.Face) (hf : f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D))
    (hnot : f∉C.fillingFaces) (e : ActualEdge D.center) (he : e∈C.fillingEdges) :
    e.val∉f.linkTriangle.edges := by
  intro hef
  by_cases hc : e∈C.cycleEdges
  · obtain ⟨i,rfl⟩ := (C.mem_cycleEdges e).mp hc
    have h := C.III_face_on_cycle_edge_is_inside i f hf hef
    exact hnot (by simpa only [h] using C.support_inside_in_filling i)
  · obtain ⟨g,hg,hge⟩ := (C.mem_fillingEdges e).mp he
    exact hnot (C.filling_propagates_across_noncycle_edge e hc g f hg hge hef)

def prefixChain (n : ℕ) : ActualEdge D.center → ZMod 2 :=
  ∑ j∈Finset.range n,C.edgeUnitChain (C.phaseIndex j)

theorem prefixChain_incidence (n : ℕ) (v : Fin D.m) :
    ((incidence actualEdgeSrc actualEdgeDst).mulVecLin (C.prefixChain n)) v=
      (if v=C.cycle.vertex (C.phaseIndex 0) then (1:ZMod 2) else 0)+
      (if v=C.cycle.vertex (C.phaseIndex n) then 1 else 0) := by
  induction n with
  | zero =>
    simp only [prefixChain,Finset.range_zero,Finset.sum_empty,map_zero,Pi.zero_apply]
    split_ifs <;> decide +kernel
  | succ n ih =>
    have hstep : C.prefixChain (n+1)=C.prefixChain n+C.edgeUnitChain (C.phaseIndex n) := by
      simp only [prefixChain,Finset.sum_range_succ]
    rw [hstep,map_add,Pi.add_apply,ih,C.edgeUnitChain_incidence,C.phaseIndex_next]
    split_ifs <;> decide +kernel

theorem prefixChain_owner_zero (n : ℕ) (e : ActualEdge D.center)
    (x : Fin D.m) (hx : x∈D.boundaryOwners) (hxe : x∈e.val) :
    C.prefixChain n e=0 := by
  simp only [prefixChain,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  apply ite_eq_right
  intro he
  rw [he] at hxe
  rcases Sym2.mem_iff.mp hxe with h | h
  · exact C.vertex_is_interior (C.phaseIndex j) (h ▸ hx)
  · exact C.vertex_is_interior (finRotate C.cycle.length (C.phaseIndex j)) (h ▸ hx)

theorem prefixChain_supported_filling (n : ℕ) (e : ActualEdge D.center)
    (he : e∉C.fillingEdges) : C.prefixChain n e=0 := by
  simp only [prefixChain,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  apply ite_eq_right
  intro h
  apply he
  simpa only [h] using C.cycleEdges_subset_fillingEdges
    (show C.skeletonEdge (C.phaseIndex j)∈C.cycleEdges by simp [cycleEdges])

/-- Projection preserves closedness for every owner-free actual filling. -/
theorem ownerFree_filling_projection_closed
    (coeff : D.Face → ZMod 2) (chain : ActualEdge D.center → ZMod 2)
    (hboundary : (∑ f,coeff f • actualEdgeFaceBoundary f)=chain)
    (hownerZero : ∀ e x,x∈D.boundaryOwners → x∈e.val → chain e=0) :
    (incidence actualEdgeSrc actualEdgeDst).mulVecLin
      (edgeProjection C.fillingEdges chain)=0 := by
  rw [← hboundary,map_sum]
  simp only [map_smul]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro f _
  by_cases hF : f∈C.fillingFaces
  · have hp : edgeProjection C.fillingEdges (actualEdgeFaceBoundary f)=
        actualEdgeFaceBoundary f := by
      apply edgeProjection_eq_self
      intro e he
      apply ite_eq_right
      intro hfe
      exact he ((C.mem_fillingEdges e).mpr ⟨f,hF,hfe⟩)
    rw [hp,map_smul,actualFaceBoundary_closed D.prepared.general_position.no_three,smul_zero]
  · by_cases hIII : f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)
    · have hp : edgeProjection C.fillingEdges (actualEdgeFaceBoundary f)=0 := by
        apply edgeProjection_eq_zero
        intro e he
        exact ite_eq_right (C.III_face_outside_filling_disjoint f hIII hF e he)
      rw [hp,smul_zero,map_zero]
    · have hz := DiskCovering.N22.Lower.Classification.StrictVoronoiCover.OwnerFreeFilling.coefficient_zero_of_not_III
        D coeff chain hboundary hownerZero f hIII
      rw [hz,zero_smul,map_zero]

/-- Every actual edge with two interior endpoints belongs to the same
actual filling.  The endpoint labels are not renumbered. -/
theorem interior_edge_in_filling
    (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices)
    (e : ActualEdge D.center)
    (hs : actualEdgeSrc e∈D.interiorSites) (hd : actualEdgeDst e∈D.interiorSites) :
    e∈C.fillingEdges := by
  by_contra he
  have hsX : actualEdgeSrc e≠D.originSite := by
    intro h
    exact he (C.origin_incident_edge_in_filling hoff e
      ((actualEdge_mem e _).mp (Or.inl h.symm)))
  have hdX : actualEdgeDst e≠D.originSite := by
    intro h
    exact he (C.origin_incident_edge_in_filling hoff e
      ((actualEdge_mem e _).mp (Or.inr h.symm)))
  have hsC : actualEdgeSrc e∈C.cycleVertices := by
    rw [hinterior] at hs
    exact (Finset.mem_insert.mp hs).resolve_left hsX
  have hdC : actualEdgeDst e∈C.cycleVertices := by
    rw [hinterior] at hd
    exact (Finset.mem_insert.mp hd).resolve_left hdX
  obtain ⟨i,hi⟩ := (C.mem_cycleVertices _).mp hsC
  obtain ⟨j,hj⟩ := (C.mem_cycleVertices _).mp hdC
  let chain := actualEdgeUnit e+C.prefixChain i.val+C.prefixChain j.val
  have hclosed : (incidence actualEdgeSrc actualEdgeDst).mulVecLin chain=0 := by
    funext v
    simp only [chain,map_add,Pi.add_apply,Pi.zero_apply,actualEdgeUnit_incidence,
      C.prefixChain_incidence,C.phaseIndex_value,hi,hj]
    split_ifs <;> decide +kernel
  have hownerZero (a : ActualEdge D.center) (x : Fin D.m)
      (hx : x∈D.boundaryOwners) (hxa : x∈a.val) : chain a=0 := by
    have hp := C.prefixChain_owner_zero i.val a x hx hxa
    have hq := C.prefixChain_owner_zero j.val a x hx hxa
    have hunit : actualEdgeUnit e a=0 := by
      apply ite_eq_right
      intro hae
      rw [hae] at hxa
      rcases (actualEdge_mem e x).mpr hxa with h | h
      · have hxnot := (Finset.mem_sdiff.mp hs).2
        exact hxnot (h ▸ hx)
      · have hxnot := (Finset.mem_sdiff.mp hd).2
        exact hxnot (h ▸ hx)
    simp only [chain,Pi.add_apply,hunit,hp,hq,add_zero]
  obtain ⟨coeff,hcoeff,_⟩ := D.actualCycle_existsUnique_filling chain hclosed
  have hprojected := C.ownerFree_filling_projection_closed coeff chain hcoeff hownerZero
  have hu : edgeProjection C.fillingEdges (actualEdgeUnit e)=0 := by
    apply edgeProjection_eq_zero
    intro a ha
    apply ite_eq_right
    intro hae
    exact he (hae ▸ ha)
  have hp : edgeProjection C.fillingEdges (C.prefixChain i.val)=C.prefixChain i.val :=
    edgeProjection_eq_self _ _ (C.prefixChain_supported_filling i.val)
  have hq : edgeProjection C.fillingEdges (C.prefixChain j.val)=C.prefixChain j.val :=
    edgeProjection_eq_self _ _ (C.prefixChain_supported_filling j.val)
  simp only [chain,map_add,hu,hp,hq,zero_add] at hprojected
  have hv := congrFun hprojected (actualEdgeSrc e)
  simp only [Pi.add_apply,C.prefixChain_incidence,C.phaseIndex_value,
    hi,hj,Pi.zero_apply,eq_self,ite_true,ite_eq_right (actualEdge_ne e)] at hv
  split_ifs at hv <;> exact (by decide +kernel : (1 : ZMod 2) ≠ 0) hv

/-- The selected filling is the whole III block in the one-extra-site
branches.  In particular no separate exterior III island is presumed away.
-/
theorem IIIfaces_eq_fillingFaces
    (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices) :
    (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)=C.fillingFaces := by
  apply Finset.Subset.antisymm
  · intro f hf
    by_contra hnot
    let a := f.labels 0
    let b := f.labels 1
    have hab : a≠b := f.labels.injective.ne (by decide)
    let e : ActualEdge D.center := ⟨s(a,b),by
      exact (SimpleGraph.mem_edgeSet (G := actualLinkSkeleton D.center)).2
        ⟨hab,D.witness f,D.witness_nearest f (f.labels_mem 0),
        D.witness_nearest f (f.labels_mem 1)⟩⟩
    have heF : e∈C.fillingEdges := by
      apply C.interior_edge_in_filling hoff hinterior
      all_goals
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_univ _,?_⟩
      · apply ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) f).mp hf
        have h := (actualEdge_mem e (actualEdgeSrc e)).mp (Or.inl rfl)
        rcases Sym2.mem_iff.mp h with h | h
        · simpa only [h] using f.labels_mem 0
        · simpa only [h] using f.labels_mem 1
      · apply ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) f).mp hf
        have h := (actualEdge_mem e (actualEdgeDst e)).mp (Or.inr rfl)
        rcases Sym2.mem_iff.mp h with h | h
        · simpa only [h] using f.labels_mem 0
        · simpa only [h] using f.labels_mem 1
    exact C.III_face_outside_filling_disjoint f hf hnot e heF
      ((f.linkTriangle_edge a b).mpr ⟨hab,f.labels_mem 0,f.labels_mem 1⟩)
  · exact C.fillingFaces_subset_III

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
