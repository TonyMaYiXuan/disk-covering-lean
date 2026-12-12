module

public import DiskCovering.Geometry.UnitDiskVoronoi.DirectedBoundary
public import DiskCovering.Geometry.FiniteComplex.FiniteFaceCochains
public import DiskCovering.N18.Lower.Classification.ActualDiskCarrier
public import DiskCovering.N18.Lower.Classification.InnerDiskConnected

@[expose] public section

/-! An actual simple supported circle selected from the reduced boundary
of **all** III faces.  A dual F₂ cochain ensures that its unique actual III
filling contains an origin face.  Guards and all rods stay attached to the
same original complementary BII faces. -/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (length)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.N18.Lower.Classification.InnerDiskChains
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

def innerFaces : Finset (Face P) := Finset.univ.filter (III P)
def innerBoundary : Finset (Vertex P × Vertex P) :=
  Geometry.UnitDiskVoronoi.actualDirectedBoundary (innerFaces P)

theorem innerBoundary_balanced : Balanced (innerBoundary P) :=
  Geometry.UnitDiskVoronoi.actualDirectedBoundary_balanced P.diagram.general_position.injective
    P.diagram.general_position.no_three P.diagram.general_position.no_four
    P.diagram.general_position.no_boundary_three (innerFaces P)

theorem innerBoundary_ne (e : Vertex P × Vertex P) (he : e ∈ innerBoundary P) : e.1 ≠ e.2 :=
  (Geometry.UnitDiskVoronoi.actualDirectedBoundary_simple P.diagram.general_position.no_three
    (innerFaces P)).1 e he

theorem innerBoundary_no_reverse (e : Vertex P × Vertex P) (he : e ∈ innerBoundary P) :
    e.swap ∉ innerBoundary P :=
  (Geometry.UnitDiskVoronoi.actualDirectedBoundary_simple P.diagram.general_position.no_three
    (innerFaces P)).2 e he

theorem innerBoundary_face (e : Vertex P × Vertex P) (he : e ∈ innerBoundary P) :
    ∃ f : Face P, III P f ∧ e ∈ Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges f := by
  obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
  exact ⟨f, (Finset.mem_filter.mp hf).2, hef⟩

theorem innerBoundary_endpoints (e : Vertex P × Vertex P) (he : e ∈ innerBoundary P) :
    e.1 ∉ P.diagram.toPreparedCover.boundaryOwners ∧
      e.2 ∉ P.diagram.toPreparedCover.boundaryOwners := by
  obtain ⟨f, hf, he⟩ := innerBoundary_face P e he
  obtain ⟨_, _, _, _, hfirst, hsecond, _⟩ :=
    Geometry.UnitDiskVoronoi.VoronoiFace.positive_edge_side P.diagram.general_position.no_three f e he
  exact ⟨fun h => Finset.disjoint_left.mp hf hfirst h,
    fun h => Finset.disjoint_left.mp hf hsecond h⟩

theorem innerBoundary_adj (e : Vertex P × Vertex P) (he : e ∈ innerBoundary P) :
    (graph P).Adj e.1 e.2 := by
  obtain ⟨f, _, hef⟩ := innerBoundary_face P e he
  have hp := (Geometry.UnitDiskVoronoi.VoronoiFace.positive_edge_iff_pair f e (innerBoundary_ne P e he)).1
    (Or.inl hef)
  exact (triangle P f).adj_of_mem_vertices (graph P) (triangle_valid P f)
    (innerBoundary_ne P e he) (by simpa only [vertices_eq] using hp.1)
    (by simpa only [vertices_eq] using hp.2)

/-- The guard is a real boundary owner and the support is the unique
complementary actual face at this edge. -/
structure EdgeSupport (u v : Vertex P) where
  guard : Fin P.boundary.count
  face : Face P
  first_mem : u ∈ face.val
  second_mem : v ∈ face.val
  owner_mem : P.boundary.owner guard ∈ face.val

theorem innerBoundary_supported (e : Vertex P × Vertex P) (he : e ∈ innerBoundary P) :
    Nonempty (EdgeSupport P e.1 e.2) := by
  obtain ⟨f, hf, hef⟩ := innerBoundary_face P e he
  have hne := innerBoundary_ne P e he
  have hm := (Geometry.UnitDiskVoronoi.VoronoiFace.positive_edge_iff_pair f e hne).1 (Or.inl hef)
  have hnotbound := inner_pair_not_boundary P (innerBoundary_endpoints P e he).1 hne
  obtain ⟨g, hgf, hgi, hgj⟩ : ∃ g : Face P, g ≠ f ∧ e.1 ∈ g.val ∧ e.2 ∈ g.val := by
    rcases Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension.face_pair_boundary_or_second
      P.diagram.normalizedCover f hm.1 hm.2 hne with hunit | hg
    · exact (hnotbound ((boundary_pair_iff P e.1 e.2 hne).2 hunit)).elim
    · exact hg
  have hgrev : e.swap ∈ Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges g := by
    rcases (Geometry.UnitDiskVoronoi.VoronoiFace.positive_edge_iff_pair g e hne).2 ⟨hgi, hgj⟩ with hg | hg
    · exact (hgf (Geometry.UnitDiskVoronoi.positive_actual_edge_unique
        P.diagram.general_position.injective P.diagram.general_position.no_three
        P.diagram.general_position.no_four P.diagram.general_position.no_boundary_three
        g f e hg hef)).elim
    · exact hg
  have hgnot : ¬ III P g := by
    intro hg
    have hcancel := (Finset.mem_filter.mp he).2
    apply hcancel
    exact Finset.mem_biUnion.mpr ⟨g, by simp [innerFaces, hg], hgrev⟩
  have houter : ∃ k ∈ g.val, k ∈ P.diagram.toPreparedCover.boundaryOwners := by
    by_contra! hn
    exact hgnot (Finset.disjoint_left.mpr hn)
  obtain ⟨k, hkg, hk⟩ := houter
  obtain ⟨b, hb⟩ := (P.boundary.owner_range k).1 hk
  exact ⟨⟨b, g, hgi, hgj, hb.symm ▸ hkg⟩⟩

abbrev InnerCycle := SimpleCycle (innerBoundary P)

def InnerCycle.edge (C : InnerCycle P) (i : Fin C.length) : Edge P :=
  ⟨s(C.vertex i,C.vertex (finRotate C.length i)),
    by simpa only [SimpleGraph.mem_edgeSet] using innerBoundary_adj P _ (C.edge_mem i)⟩

def InnerCycle.chain (C : InnerCycle P) : Edge P → ZMod 2 :=
  ∑ i, edgeUnit (C.edge P i)

theorem InnerCycle.chain_closed (C : InnerCycle P) :
    (Geometry.FiniteComplex.FiniteCycleFilling.incidence (src P) (dst P)).mulVecLin (C.chain P) = 0 := by
  rw [InnerCycle.chain, map_sum]
  simp_rw [incidence_edgeUnit (src P) (dst P) (fun e => (edge_adj P e).ne)]
  have hpair (i : Fin C.length) :
      vertexUnit (src P (C.edge P i)) + vertexUnit (dst P (C.edge P i)) =
        vertexUnit (C.vertex i) + vertexUnit (C.vertex (finRotate C.length i)) := by
    have h := edge_endpoints P (C.edge P i)
    rcases Sym2.eq_iff.mp h with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rw [hs, ht]
    · rw [hs, ht, add_comm]
  simp_rw [hpair]
  rw [Finset.sum_add_distrib]
  have hs : (∑ i, vertexUnit (C.vertex (finRotate C.length i))) = ∑ i, vertexUnit (C.vertex i) :=
    Equiv.sum_comp (finRotate C.length) (fun i => vertexUnit (C.vertex i))
  rw [hs]
  funext v
  exact f2_add_self _

theorem InnerCycle.chain_supported (C : InnerCycle P) (e : Edge P)
    (he : C.chain P e ≠ 0) : ∃ i : Fin C.length, e = C.edge P i := by
  by_contra! hnone
  apply he
  simp [InnerCycle.chain, Finset.sum_apply, edgeUnit, hnone]

theorem InnerCycle.chain_II (C : InnerCycle P) : IsIIChain P (C.chain P) := by
  intro e he
  by_contra hnonzero
  obtain ⟨i, rfl⟩ := C.chain_supported P e hnonzero
  obtain ⟨v, hv, hve⟩ := he
  have hends := innerBoundary_endpoints P _ (C.edge_mem i)
  rcases Sym2.mem_iff.mp hve with h | h
  · exact hends.1 (h ▸ hv)
  · exact hends.2 (h ▸ hv)

theorem InnerCycle.raw_chain (C : InnerCycle P) (e : Sym2 (Vertex P)) :
    liftChain P (C.chain P) e =
      ∑ i : Fin C.length, if e = s(C.vertex i,C.vertex (finRotate C.length i)) then 1 else 0 := by
  by_cases he : e ∈ (graph P).edgeSet
  · simp [liftChain, he, InnerCycle.chain, Finset.sum_apply, edgeUnit,
      InnerCycle.edge, Subtype.ext_iff]
  · have hn (i : Fin C.length) : e ≠ s(C.vertex i,C.vertex (finRotate C.length i)) := by
      intro h
      exact he (h ▸ (C.edge P i).property)
    rw [liftChain, dite_eq_right he]
    symm
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (hn i)

theorem InnerCycle.weighted_chain (C : InnerCycle P) (w : Sym2 (Vertex P) → ZMod 2) :
    (∑ e, w e * liftChain P (C.chain P) e) =
      ∑ i : Fin C.length, w s(C.vertex i,C.vertex (finRotate C.length i)) := by
  simp_rw [C.raw_chain P, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem face_cochain_exists (D : P.OriginFace) :
    ∃ w : Sym2 (Vertex P) → ZMod 2, ∀ f : Face P,
      (∑ e, if incident P f e then w e else 0) = if f = D.face then 1 else 0 :=
  Geometry.FiniteComplex.FiniteFaceCochains.prescribed_face_values (incident P) (free_edge P)
    (fun f => if f = D.face then 1 else 0)

theorem origin_III (D : P.OriginFace) : III P D.face := by
  apply Finset.disjoint_left.mpr
  intro i hi houter
  have hin := D.inner i hi
  exact (Finset.mem_sdiff.mp hin).2 houter

theorem weighted_boundary_total (D : P.OriginFace) (w : Sym2 (Vertex P) → ZMod 2)
    (hw : ∀ f : Face P, (∑ e, if incident P f e then w e else 0) =
      if f = D.face then 1 else 0) :
    (∑ e ∈ innerBoundary P, w s(e.1,e.2)) = 1 := by
  change (∑ e ∈ Geometry.UnitDiskVoronoi.actualDirectedBoundary (innerFaces P), w s(e.1,e.2)) = 1
  rw [Geometry.FiniteComplex.FiniteFaceCochains.directed_boundary_sum_group P.diagram.general_position
    (innerFaces P) (fun e => w s(e.1,e.2)) (by
      intro e
      simp only [Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap, ZMod.neg_eq_self_mod_two])]
  have hface (f : Face P) :
      (∑ e ∈ Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges f, w s(e.1,e.2)) =
        if f = D.face then 1 else 0 := by
    rw [Geometry.FiniteComplex.FiniteFaceCochains.positive_edges_sum]
    have heq : (∑ e ∈ (triangle P f).edges, w e) =
        ∑ e, if incident P f e then w e else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext e
      simp [incident]
    exact heq.trans (hw f)
  simp_rw [hface]
  simp [innerFaces, origin_III P D]

theorem cochain_evaluates_origin (D : P.OriginFace) (w : Sym2 (Vertex P) → ZMod 2)
    (hw : ∀ f : Face P, (∑ e, if incident P f e then w e else 0) =
      if f = D.face then 1 else 0) (coeff : Face P → ZMod 2) :
    (∑ e, w e * rawBoundary P coeff e) = coeff D.face := by
  simp only [rawBoundary, DiskCovering.N18.Lower.Classification.InnerDiskChains.boundary, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ f, coeff f * (∑ e, if incident P f e then w e else 0) := by
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : incident P f e <;> simp [he, mul_comm]
    _ = coeff D.face := by simp_rw [hw]; simp

/-- The selected circle is retained together with its genuine unique
III filling and the very same origin face. -/
structure SupportedExtraction where
  circle : InnerCycle P
  coeff : Face P → ZMod 2
  fill_eq : (∑ f, coeff f • faceBoundary P f) = circle.chain P
  onlyIII : ∀ f, coeff f ≠ 0 → III P f
  origin : P.OriginFace
  origin_selected : coeff origin.face ≠ 0

theorem supportedExtraction_exists : Nonempty (SupportedExtraction P) := by
  obtain ⟨D⟩ := originFace_exists P
  obtain ⟨w, hw⟩ := face_cochain_exists P D
  have hweight : (∑ e ∈ innerBoundary P, w s(e.1,e.2)) ≠ 0 := by
    rw [weighted_boundary_total P D w hw]
    norm_num
  obtain ⟨C, hC⟩ := Geometry.FiniteComplex.FiniteFaceCochains.nonzero_weight_cycle (innerBoundary P)
    (fun u v => w s(u,v)) (innerBoundary_balanced P) hweight
  change InnerCycle P at C
  obtain ⟨coeff, hfill, _⟩ := existsUnique_cycle_filling P (C.chain P) (C.chain_closed P)
  have hIII := ii_filling_only_III P coeff (C.chain P) hfill (C.chain_II P)
  have horigin : coeff D.face ≠ 0 := by
    rw [← cochain_evaluates_origin P D w hw coeff, rawBoundary_eq_lift P coeff (C.chain P) hfill,
      C.weighted_chain P w]
    exact hC
  exact ⟨⟨C, coeff, hfill, hIII, D, horigin⟩⟩

end
end DiskCovering.N18.Lower.Classification.ActualDisk
