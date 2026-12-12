module

public import DiskCovering.N22.Lower.Residual.BoundaryTriangleChain
public import DiskCovering.N22.Lower.Residual.D3InnerEarLower
public import DiskCovering.N22.Lower.Classification.OutsideFaceTypes

@[expose] public section

/-!
A real BB chord skipping one original boundary owner cuts off a real BBB
face in D3.  The proof fills the actual three-edge F₂ chain.  No other owner
can occur in that filling; the actual full wheel propagates a zero face
coefficient through all interior sites.  The nonzero filling therefore
consists of the one triangle on the three original owner labels.
-/

namespace DiskCovering.N22.Lower.Residual.Classification
open DiskCovering.N22.Lower.Classification (ActualFace StrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped BigOperators Classical
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover (ActualAngularCycle boundary_face_forward fourteen_owner_edge_short originSite originSite_not_owner owner_mem_boundaryOwners)
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover.ActualAngularCycle (K actual_scalar_census cycleVertices fourteen_seven_complete_count mem_cycleVertices mem_supportOwners nextOwner positiveEdges positive_cross_face_cases supportOwners)

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem owner_triangle_is_face (hB : D.B=14) (hk : C.cycle.length=7)
    (a b c : Fin D.B)
    (hab : voronoiDualGraph D.center (D.boundary.owner a) (D.boundary.owner b))
    (hbc : voronoiDualGraph D.center (D.boundary.owner b) (D.boundary.owner c))
    (hca : voronoiDualGraph D.center (D.boundary.owner c) (D.boundary.owner a)) :
    ∃ f : D.Face,f.val={D.boundary.owner a,D.boundary.owner b,D.boundary.owner c} := by
  let T : (DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.ActualTriangleLoop D) :=
    ⟨D.boundary.owner a,D.boundary.owner b,D.boundary.owner c,hab,hbc,hca⟩
  let owners : Finset (Fin D.B) := {a,b,c}
  let sites : Finset (Fin D.m) := {D.boundary.owner a,D.boundary.owner b,D.boundary.owner c}
  have hab' : a≠b := fun h => hab.1 (congrArg D.boundary.owner h)
  have hbc' : b≠c := fun h => hbc.1 (congrArg D.boundary.owner h)
  have hac' : a≠c := fun h => hca.1 (congrArg D.boundary.owner h.symm)
  have hcardOwners : owners.card=3 := by simp [owners,hab',hbc',hac']
  have hcensus := C.actual_scalar_census
  unfold DiskCovering.N22.Lower.Residual.CountClassification.Survives at hcensus
  have hK : C.K=7 := by omega
  obtain ⟨coeff,hboundary,f₀,hf₀⟩ := T.exists_nonzero_filling
  have hz (v : Fin D.m) (hv : v∉sites) :
      ∀ e : DiskCovering.N22.Lower.Classification.ActualEdge D.center,v∈e.val→T.chain e=0 := by
    refine T.chain_zero_at_vertex v ?_ ?_ ?_
    · intro h
      exact hv (by simp [sites,T,h])
    · intro h
      exact hv (by simp [sites,T,h])
    · intro h
      exact hv (by simp [sites,T,h])
  have howner (o : Fin D.B) (ho : o∉owners) (f : D.Face)
      (hof : D.boundary.owner o∈f.val) : coeff f=0 := by
    refine DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.BoundaryEarFilling.owner_coeff_zero D coeff T.chain hboundary o ?_ f hof
    refine hz (D.boundary.owner o) ?_
    intro hsite
    simp only [sites,Finset.mem_insert,Finset.mem_singleton] at hsite
    rcases hsite with h | h | h
    · exact ho (by simp [owners,D.owner_injective h])
    · exact ho (by simp [owners,D.owner_injective h])
    · exact ho (by simp [owners,D.owner_injective h])
  have hzInterior (v : Fin D.m) (hv : v∉D.boundaryOwners) :
      ∀ e : DiskCovering.N22.Lower.Classification.ActualEdge D.center,v∈e.val→T.chain e=0 := by
    refine hz v ?_
    intro hsite
    simp only [sites,Finset.mem_insert,Finset.mem_singleton] at hsite
    rcases hsite with h | h | h
    · exact hv (h.symm ▸ D.owner_mem_boundaryOwners a)
    · exact hv (h.symm ▸ D.owner_mem_boundaryOwners b)
    · exact hv (h.symm ▸ D.owner_mem_boundaryOwners c)
  have hex : ∃ i : Fin C.cycle.length,(C.support i).owner∉owners := by
    by_contra! hnone
    have hsub : C.supportOwners⊆owners := by
      intro o ho
      obtain ⟨i,hi⟩ := (C.mem_supportOwners o).mp ho
      simpa only [hi] using hnone i
    have hle := Finset.card_le_card hsub
    change C.K≤owners.card at hle
    omega
  obtain ⟨i₀,hi₀⟩ := hex
  let g₀ := (C.support i₀).outside
  have hg₀ : coeff g₀=0 := howner (C.support i₀).owner hi₀ g₀ (by
    rw [(C.support i₀).outside_eq]
    simp)
  have hi₀g : C.cycle.vertex i₀∈g₀.val := by rw [(C.support i₀).outside_eq]; simp
  have hwheel := (fourteen_seven_full_wheel C) hB hk
  obtain ⟨w₀,hw₀⟩ := hwheel i₀
  have hw₀zero : coeff w₀=0 :=
    (DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.BoundaryEarFilling.incident_coeff_eq D coeff T.chain hboundary
      (C.cycle.vertex i₀) (hzInterior _ (C.vertex_is_interior i₀))
      w₀ g₀ (by rw [hw₀]; simp) hi₀g).trans hg₀
  have hXnot : D.originSite∉D.boundaryOwners := D.originSite_not_owner
  have hXzero (f : D.Face) (hf : D.originSite∈f.val) : coeff f=0 :=
    (DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.BoundaryEarFilling.incident_coeff_eq D coeff T.chain hboundary D.originSite
      (hzInterior _ hXnot) f w₀ hf (by rw [hw₀]; simp)).trans hw₀zero
  have hCzero (i : Fin C.cycle.length) (f : D.Face) (hf : C.cycle.vertex i∈f.val) :
      coeff f=0 := by
    obtain ⟨w,hw⟩ := hwheel i
    have hwzero := hXzero w (by rw [hw]; simp)
    exact (DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.BoundaryEarFilling.incident_coeff_eq D coeff T.chain hboundary
      (C.cycle.vertex i) (hzInterior _ (C.vertex_is_interior i))
      f w hf (by rw [hw]; simp)).trans hwzero
  have hcount := (C.fourteen_seven_complete_count hB hk).2.2
  have hIzero (v : Fin D.m) (hv : v∉D.boundaryOwners) (f : D.Face) (hvf : v∈f.val) :
      coeff f=0 := by
    have hvI : v∈D.interiorSites := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩
    rw [hcount] at hvI
    rcases Finset.mem_insert.mp hvI with h | h
    · exact hXzero f (by simpa only [← h] using hvf)
    · obtain ⟨i,hi⟩ := (C.mem_cycleVertices v).mp h
      exact hCzero i f (by simpa only [hi] using hvf)
  have hsub : f₀.val⊆sites := by
    intro v hv
    by_cases hownerV : v∈D.boundaryOwners
    · obtain ⟨o,ho⟩ := (D.owner_iff v).mp hownerV
      by_cases hmem : o∈owners
      · simp only [owners,Finset.mem_insert,Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl <;> simp [sites,← ho]
      · exact False.elim (hf₀ (howner o hmem f₀ (by simpa only [ho] using hv)))
    · exact False.elim (hf₀ (hIzero v hownerV f₀ hv))
  refine ⟨f₀,?_⟩
  apply Finset.eq_of_subset_of_card_le hsub
  have hsites : sites.card=3 := by simp [sites,hab.1,hbc.1,hca.1.symm]
  simpa only [hsites,D.face_card f₀] using (le_refl (3:ℕ))

/-- The directed chord points from the last owner back to the first in
the actual BBB ear.  It is the orientation opposite to the central core. -/
theorem fourteen_owner_chord_face (hB : D.B=14) (hk : C.cycle.length=7)
    (a : Fin D.B)
    (hedge : voronoiDualGraph D.center (D.boundary.owner a)
      (D.boundary.owner (D.boundary.next (D.boundary.next a)))) :
    ∃ f : D.Face,
      f.val={D.boundary.owner a,D.boundary.owner (D.boundary.next a),
        D.boundary.owner (D.boundary.next (D.boundary.next a))} ∧
      (D.boundary.owner (D.boundary.next (D.boundary.next a)),D.boundary.owner a)∈
        f.positiveEdges := by
  have hcount : 1 < D.boundary.count := by change 1 < D.B; omega
  have hstep (o : Fin D.B) : voronoiDualGraph D.center (D.boundary.owner o)
      (D.boundary.owner (D.boundary.next o)) :=
    ⟨D.boundary.neighbor_labels_ne hcount o,D.boundary.switch o,
      (D.boundary.switch_cells o).1,(D.boundary.switch_cells o).2⟩
  obtain ⟨f,hf⟩ := (owner_triangle_is_face C) hB hk a (D.boundary.next a)
    (D.boundary.next (D.boundary.next a)) (hstep a) (hstep (D.boundary.next a))
      (voronoiDualGraph_symmetric D.center hedge)
  have hforward := D.boundary_face_forward a f (by rw [hf]; simp) (by rw [hf]; simp)
  obtain ⟨t,hat,hbt,hft,hbtpos,htapos⟩ := DiskCovering.N22.Lower.Classification.ActualFace.next_positive_edges f _ hforward
  have htf : t∈f.val := by rw [hft]; simp
  rw [hf] at htf
  simp only [Finset.mem_insert,Finset.mem_singleton] at htf
  have ht : t=D.boundary.owner (D.boundary.next (D.boundary.next a)) := by
    rcases htf with ht | ht | ht
    · exact (hat ht.symm).elim
    · exact (hbt ht.symm).elim
    · exact ht
  exact ⟨f,hf,by simpa only [ht] using htapos⟩

/-- A positive actual IOO step advances by one original owner, or by two
with the skipped owner belonging to its actual BBB ear. -/
theorem fourteen_positive_cross_face_step (hB : D.B=14) (hk : C.cycle.length=7)
    (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices)
    (i : Fin C.cycle.length) (o : Fin D.B) (hstop : o≠C.nextOwner i)
    (f : D.Face) (hpos : (C.cycle.vertex i,D.boundary.owner o)∈f.positiveEdges) :
    f.val={C.cycle.vertex i,D.boundary.owner o,D.boundary.owner (D.boundary.next o)} ∨
      ∃ g : D.Face,
        f.val={C.cycle.vertex i,D.boundary.owner o,
          D.boundary.owner (D.boundary.next (D.boundary.next o))} ∧
        g.val={D.boundary.owner o,D.boundary.owner (D.boundary.next o),
          D.boundary.owner (D.boundary.next (D.boundary.next o))} := by
  rcases C.positive_cross_face_cases hoff hinterior i o f hpos with h | ⟨p,hop,hface,hopp⟩
  · exact (hstop h.1).elim
  · have hadj : voronoiDualGraph D.center (D.boundary.owner o) (D.boundary.owner p) :=
      ⟨D.owner_injective.ne hop,D.witness f,
        D.witness_nearest f (by rw [hface]; simp),D.witness_nearest f (by rw [hface]; simp)⟩
    rcases D.fourteen_owner_edge_short hB o p hadj with hp | hp | hp | hp
    · left
      simpa only [← hp] using hface
    · have hrev := D.boundary_face_forward p f (by rw [hface]; simp) (by rw [hp,hface]; simp)
      have hrev' : (D.boundary.owner p,D.boundary.owner o)∈f.positiveEdges := by
        simpa only [hp] using hrev
      exact (DiskCovering.N22.Lower.Classification.ActualFace.positiveEdges_no_reverse f _ hopp hrev').elim
    · obtain ⟨g,hg,hgpos⟩ := (fourteen_owner_chord_face C) hB hk o (by simpa only [hp] using hadj)
      exact Or.inr ⟨g,by simpa only [← hp] using hface,hg⟩
    · obtain ⟨g,hg,hgpos⟩ := (fourteen_owner_chord_face C) hB hk p (by
        simpa only [hp] using voronoiDualGraph_symmetric D.center hadj)
      have hsame : f=g := DiskCovering.N22.Lower.Classification.positive_actual_edge_unique D.distinct
        D.prepared.general_position.no_three D.prepared.general_position.no_four
        D.prepared.general_position.no_boundary_three f g _ hopp
          (by simpa only [hp] using hgpos)
      have hi : C.cycle.vertex i∈g.val := by rw [← hsame,hface]; simp
      rw [hg] at hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      apply False.elim
      apply C.vertex_is_interior i
      rcases hi with hi | hi | hi
      · exact hi.symm ▸ D.owner_mem_boundaryOwners p
      · exact hi.symm ▸ D.owner_mem_boundaryOwners (D.boundary.next p)
      · exact hi.symm ▸ D.owner_mem_boundaryOwners (D.boundary.next (D.boundary.next p))

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Residual.Classification
