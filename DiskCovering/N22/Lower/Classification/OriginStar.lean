module

public import DiskCovering.N22.Lower.Classification.OriginFilling

@[expose] public section

/-!
The complete actual star of the marked interior site belongs to the same
III filling.  Off the boundary cycle, the F₂ boundary coefficient vanishes
at every incident edge.  The real interior Voronoi link is connected, so
one selected incident face propagates to all incident faces.  The ordered
link supplied below is the existing actual link extraction, with each
neighbor retaining its original site label.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped BigOperators Classical
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem edgeChain_zero_of_endpoint_off_cycle (e : ActualEdge D.center)
    (x : Fin D.m) (hx : x∉C.cycleVertices) (hxe : x∈e.val) : C.edgeChain e=0 := by
  simp only [edgeChain,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply ite_eq_right
  intro he
  have hpair : x=C.cycle.vertex i ∨ x=C.cycle.vertex (finRotate C.cycle.length i) := by
    rw [he] at hxe
    exact Sym2.mem_iff.mp hxe
  rcases hpair with h | h
  · exact hx ((C.mem_cycleVertices x).mpr ⟨i,h.symm⟩)
  · exact hx ((C.mem_cycleVertices x).mpr ⟨finRotate C.cycle.length i,h.symm⟩)

theorem offcycle_pair_coeff_sum_zero (x j : Fin D.m) (hx : x∉C.cycleVertices)
    (hxj : x≠j) (hex : ∃ f : D.Face,x∈f.val ∧ j∈f.val) :
    (∑ f∈D.pairFaces x j,C.fillingCoeff f)=0 := by
  obtain ⟨f,hxf,hjf⟩ := hex
  let e : ActualEdge D.center := ⟨s(x,j),by
    exact (SimpleGraph.mem_edgeSet (G := actualLinkSkeleton D.center)).2
      ⟨hxj,D.witness f,D.witness_nearest f hxf,D.witness_nearest f hjf⟩⟩
  have hb := congrFun C.fillingCoeff_boundary e
  have hz := C.edgeChain_zero_of_endpoint_off_cycle e x hx (by simp [e])
  rw [hz] at hb
  simpa [DiskCovering.N22.Lower.Classification.StrictVoronoiCover.pairFaces,Finset.sum_filter,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,actualEdgeFaceBoundary,e,DiskCovering.N22.Lower.Classification.ActualFace.linkTriangle_edge,hxj] using hb

theorem offcycle_pair_selected_propagates (x j : Fin D.m) (hx : x∉C.cycleVertices)
    (hxj : x≠j) (f g : D.Face) (hf : C.fillingCoeff f=1)
    (hxf : x∈f.val) (hjf : j∈f.val) (hxg : x∈g.val) (hjg : j∈g.val) :
    C.fillingCoeff g=1 := by
  by_cases hfg : f=g
  · simpa only [← hfg] using hf
  have hsub : ({f,g} : Finset D.Face)⊆D.pairFaces x j := by
    intro h hh
    rcases Finset.mem_insert.mp hh with he | hh
    · exact he.symm ▸ (D.mem_pairFaces f x j).mpr ⟨hxf,hjf⟩
    · have he := Finset.mem_singleton.mp hh
      subst h
      exact (D.mem_pairFaces g x j).mpr ⟨hxg,hjg⟩
  have hEq : D.pairFaces x j={f,g} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le hsub
    simpa [hfg] using D.pairFaces_card_le_two x j hxj
  have hz := C.offcycle_pair_coeff_sum_zero x j hx hxj ⟨f,hxf,hjf⟩
  rw [hEq] at hz
  rcases C.fillingCoeff_zero_or_one g with hg | hg
  · simp [hfg,hf,hg] at hz
  · exact hg

/-- Every face in the complete actual star of `originSite` is selected.
No missing incident face is hidden in a prescribed fan table. -/
theorem originSite_star_complete (hoff : D.originSite∉C.cycleVertices)
    (f : D.Face) (hxf : D.originSite∈f.val) : f∈C.fillingFaces := by
  let N := Neighbor D.center D.originSite
  let Selected : N → Prop := fun j =>
    ∃ g : D.Face,C.fillingCoeff g=1 ∧ D.originSite∈g.val ∧ j.val∈g.val
  obtain ⟨g0,hg0,hxg0⟩ := C.originSite_incident_filling hoff
  obtain ⟨a,ha,haX,_⟩ := face_exists_third_label g0 D.originSite D.originSite
  let a' : N := ⟨a,⟨haX.symm,D.witness g0,D.witness_nearest g0 hxg0,
    D.witness_nearest g0 ha⟩⟩
  have hsel0 : Selected a' := ⟨g0,(Finset.mem_filter.mp hg0).2,hxg0,ha⟩
  have hstep {j k : N} (hjk : (activeLink D.center D.originSite).Adj j k)
      (hs : Selected j) : Selected k := by
    obtain ⟨g,hg,hxg,hjg⟩ := hs
    obtain ⟨_,h,hxh,hjh,hkh⟩ := (activeLink_adj_iff j k).mp hjk
    have hh := C.offcycle_pair_selected_propagates D.originSite j.val hoff
      j.property.1 g h hg hxg hjg hxh hjh
    exact ⟨h,hh,hxh,hkh⟩
  have hwalk {j k : N} (p : (activeLink D.center D.originSite).Walk j k) :
      Selected j → Selected k := by
    induction p with
    | nil => exact id
    | cons hedge p ih => intro hs; exact ih (hstep hedge hs)
  have hall (j : N) : Selected j := by
    obtain ⟨p⟩ := (activeLink_connected D.normalizedCover D.originSite_not_owner).preconnected a' j
    exact hwalk p hsel0
  obtain ⟨b,hb,hbX,_⟩ := face_exists_third_label f D.originSite D.originSite
  let b' : N := ⟨b,⟨hbX.symm,D.witness f,D.witness_nearest f hxf,
    D.witness_nearest f hb⟩⟩
  obtain ⟨g,hg,hxg,hbg⟩ := hall b'
  have hf := C.offcycle_pair_selected_propagates D.originSite b hoff hbX.symm
    g f hg hxg hbg hxf hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩

theorem originSite_neighbor_in_cycle (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices)
    (j : Neighbor D.center D.originSite) : ∃ i : Fin C.cycle.length,C.cycle.vertex i=j.val := by
  obtain ⟨f,hxf,hjf⟩ := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face
    D.normalizedCover D.originSite_not_owner
    (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr j.property)
  have hf := C.originSite_star_complete hoff f hxf
  rcases C.filling_vertices_one_remaining hinterior f hf j.val hjf with hself | ⟨i,hi⟩
  · exact False.elim (j.property.1 hself.symm)
  · exact ⟨i,hi.symm⟩

/-- A complete ordered actual link, together with its inclusion in the
same filling and its original cycle labels.  All three assertions are
derived; in particular the list is not an assumed fan normal form. -/
theorem originSite_ordered_star (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices) :
    ∃ xs : List (Neighbor D.center D.originSite),xs.Nodup ∧ 3≤xs.length ∧
      (∀ x,x∈xs) ∧
      (∀ x y,(activeLink D.center D.originSite).Adj x y ↔
        s(x,y)∈(Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map (fun ab => s(ab.1,ab.2))) ∧
      (Finset.univ.filter (fun f : D.Face => D.originSite∈f.val)).image Subtype.val =
        ((Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map
          (fun ab => ({D.originSite,ab.1.val,ab.2.val} : Finset (Fin D.m)))).toFinset ∧
      (∀ x∈xs,∃ i : Fin C.cycle.length,C.cycle.vertex i=x.val) ∧
      (∀ f : D.Face,D.originSite∈f.val → f∈C.fillingFaces) := by
  obtain ⟨xs,hn,hl,hall,hedge,hfaces⟩ :=
    exists_ordered_internal_link D.normalizedCover D.originSite_not_owner
  exact ⟨xs,hn,hl,hall,hedge,hfaces,
    fun x _ => C.originSite_neighbor_in_cycle hoff hinterior x,
    C.originSite_star_complete hoff⟩

theorem thirteen_eight_ordered_star (hB : D.B=13) (hk : C.cycle.length=8) :
    ∃ xs : List (Neighbor D.center D.originSite),xs.Nodup ∧ 3≤xs.length ∧
      (∀ x,x∈xs) ∧
      (Finset.univ.filter (fun f : D.Face => D.originSite∈f.val)).image Subtype.val =
        ((Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map
          (fun ab => ({D.originSite,ab.1.val,ab.2.val} : Finset (Fin D.m)))).toFinset ∧
      (∀ x∈xs,∃ i : Fin C.cycle.length,C.cycle.vertex i=x.val) ∧
      (∀ f : D.Face,D.originSite∈f.val → f∈C.fillingFaces) := by
  obtain ⟨xs,hn,hl,hall,_,hfaces,hlabels,hfill⟩ := C.originSite_ordered_star
    (C.thirteen_eight_origin_off hB hk) (C.thirteen_eight_complete_count hB hk).2.2
  exact ⟨xs,hn,hl,hall,hfaces,hlabels,hfill⟩

theorem fourteen_seven_ordered_star (hB : D.B=14) (hk : C.cycle.length=7) :
    ∃ xs : List (Neighbor D.center D.originSite),xs.Nodup ∧ 3≤xs.length ∧
      (∀ x,x∈xs) ∧
      (Finset.univ.filter (fun f : D.Face => D.originSite∈f.val)).image Subtype.val =
        ((Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map
          (fun ab => ({D.originSite,ab.1.val,ab.2.val} : Finset (Fin D.m)))).toFinset ∧
      (∀ x∈xs,∃ i : Fin C.cycle.length,C.cycle.vertex i=x.val) ∧
      (∀ f : D.Face,D.originSite∈f.val → f∈C.fillingFaces) := by
  obtain ⟨xs,hn,hl,hall,_,hfaces,hlabels,hfill⟩ := C.originSite_ordered_star
    (C.fourteen_seven_origin_off hB hk) (C.fourteen_seven_complete_count hB hk).2.2
  exact ⟨xs,hn,hl,hall,hfaces,hlabels,hfill⟩

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
