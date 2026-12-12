module

public import DiskCovering.N22.Lower.Classification.ActualCycleFilling
public import DiskCovering.Geometry.Radial.BoundaryFaceIncidence

@[expose] public section

/-!
The owner exclusion argument for an arbitrary actual F₂ filling.  The only
chain hypothesis is that its coefficients vanish on every actual edge
incident to a boundary owner.  This generalization is needed for auxiliary
closed chains obtained by adjoining a real interior chord to a C path.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (PreparedCover sqNorm unitDisk_iff vadd vsmul vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped BigOperators Classical Topology
noncomputable section

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

def pairFaces (i j : Fin D.m) : Finset D.Face :=
  Finset.univ.filter (fun f => i∈f.val ∧ j∈f.val)

theorem mem_pairFaces (f : D.Face) (i j : Fin D.m) :
    f∈D.pairFaces i j ↔ i∈f.val ∧ j∈f.val := by simp [pairFaces]

theorem pairFaces_card_le_two (i j : Fin D.m) (hij : i≠j) :
    (D.pairFaces i j).card ≤ 2 := by
  have himage : (D.pairFaces i j).image Subtype.val=voronoiPairFaces D.center i j := by
    ext s
    constructor
    · intro hs
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_filter.mpr ⟨f.property,(D.mem_pairFaces f i j).mp hf⟩
    · intro hs
      have hp := Finset.mem_filter.mp hs
      exact Finset.mem_image.mpr ⟨⟨s,hp.1⟩,
        (D.mem_pairFaces _ i j).mpr hp.2,rfl⟩
  have hcard := Finset.card_image_of_injective (D.pairFaces i j)
    (@Subtype.val_injective _ _)
  rw [himage] at hcard
  rw [← hcard]
  exact voronoiPairFaces_card_le_two D.center D.distinct
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three hij

theorem cell_frontier_of_unit {i : Fin D.m} {p : Point}
    (hp : sqNorm p=1) (hcell : VoronoiCell D.center i p) :
    p∈frontier {q : Point | VoronoiCell D.center i q} := by
  have hp0 : p≠(0,0) := by
    intro he
    simp [he,sqNorm] at hp
  obtain ⟨t,ht,hfront⟩ := Geometry.CentralPatch.StarBoundaryCover.ray_frontier
    (Geometry.CentralPatch.StarBoundaryCover.voronoiCell_isCompact D.center i) (0,0) p hcell hp0
  have hmem : VoronoiCell D.center i (Geometry.CentralPatch.StarBoundaryCover.ray (0,0) p t) := by
    have hh := hfront.1
    rwa [(voronoiCell_isClosed D.center i).closure_eq] at hh
  have hunit := (unitDisk_iff _).mp hmem.1
  have hid : sqNorm (Geometry.CentralPatch.StarBoundaryCover.ray (0,0) p t)=t^2*sqNorm p := by
    dsimp [Geometry.CentralPatch.StarBoundaryCover.ray,vadd,vsub,vsmul,sqNorm]
    ring
  rw [hid,hp,mul_one] at hunit
  have ht1 : t=1 := by nlinarith
  simpa only [ht1,Geometry.CentralPatch.StarBoundaryCover.ray_one] using hfront

end StrictVoronoiCover

namespace StrictVoronoiCover.OwnerFreeFilling

variable (D : StrictVoronoiCover)
  (coeff : D.Face → ZMod 2) (chain : ActualEdge D.center → ZMod 2)
  (hboundary : (∑ f,coeff f • actualEdgeFaceBoundary f)=chain)
  (hownerZero : ∀ e x,x∈D.boundaryOwners → x∈e.val → chain e=0)

theorem coefficient_zero_or_one (f : D.Face) : coeff f=0 ∨ coeff f=1 := by
  have hval := (coeff f).val_lt
  have hcases : (coeff f).val=0 ∨ (coeff f).val=1 := by omega
  rcases hcases with h | h
  · left
    apply ZMod.val_injective
    simpa using h
  · right
    apply ZMod.val_injective
    rw [ZMod.val_one_eq_one_mod]
    exact h

include hboundary hownerZero

theorem owner_pair_coeff_sum_zero (x j : Fin D.m) (hx : x∈D.boundaryOwners)
    (hxj : x≠j) (hex : ∃ f : D.Face, x∈f.val ∧ j∈f.val) :
    (∑ f∈D.pairFaces x j,coeff f)=0 := by
  obtain ⟨f,hxf,hjf⟩ := hex
  let e : ActualEdge D.center := ⟨s(x,j),by
    rw [SimpleGraph.mem_edgeSet]
    exact ⟨hxj,D.witness f,D.witness_nearest f hxf,D.witness_nearest f hjf⟩⟩
  have hb := congrFun hboundary e
  have hz := hownerZero e x hx (by simp [e])
  rw [hz] at hb
  simpa [pairFaces,Finset.sum_filter,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,actualEdgeFaceBoundary,e,DiskCovering.N22.Lower.Classification.ActualFace.linkTriangle_edge,hxj] using hb

theorem owner_pair_selected_propagates (x j : Fin D.m) (hx : x∈D.boundaryOwners)
    (hxj : x≠j) (f g : D.Face) (hf : coeff f=1)
    (hxf : x∈f.val) (hjf : j∈f.val) (hxg : x∈g.val) (hjg : j∈g.val) :
    coeff g=1 := by
  by_cases hfg : f=g
  · simpa only [← hfg] using hf
  have hsub : ({f,g} : Finset D.Face) ⊆ D.pairFaces x j := by
    intro h hh
    rcases Finset.mem_insert.mp hh with he | hh
    · rw [he]
      exact (D.mem_pairFaces f x j).mpr ⟨hxf,hjf⟩
    · have he := Finset.mem_singleton.mp hh
      subst h
      exact (D.mem_pairFaces g x j).mpr ⟨hxg,hjg⟩
  have hEq : D.pairFaces x j={f,g} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le hsub
    simpa [hfg] using D.pairFaces_card_le_two x j hxj
  have hz := owner_pair_coeff_sum_zero D coeff chain hboundary hownerZero x j hx hxj ⟨f,hxf,hjf⟩
  rw [hEq] at hz
  rcases coefficient_zero_or_one D coeff g with hg | hg
  · simp [hfg,hf,hg] at hz
  · exact hg

theorem selected_owner_pair_avoids_unit (x j : Fin D.m) (hx : x∈D.boundaryOwners)
    (hxj : x≠j) (f : D.Face) (hf : coeff f=1)
    (hxf : x∈f.val) (hjf : j∈f.val) :
    ∀ p : Point, sqNorm p=1 → VoronoiCell D.center x p →
      VoronoiCell D.center j p → False := by
  intro p hp hxp hjp
  have hunique (g : D.Face) (hg : g∈D.pairFaces x j) : g=f := by
    have hg' := (D.mem_pairFaces g x j).mp hg
    exact Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique D.normalizedCover
      hxj hp hxp hjp g f hg'.1 hg'.2 hxf hjf
  have hEq : D.pairFaces x j={f} := by
    ext g
    simp only [Finset.mem_singleton]
    constructor
    · exact hunique g
    · intro hg
      subst g
      exact (D.mem_pairFaces f x j).mpr ⟨hxf,hjf⟩
  have hz := owner_pair_coeff_sum_zero D coeff chain hboundary hownerZero x j hx hxj ⟨f,hxf,hjf⟩
  simp [hEq,hf] at hz

/-- No face selected by the actual filling can contain a boundary owner.
The separating sets live on the true convex Voronoi cell frontier. -/
theorem coefficient_one_has_no_owner (f : D.Face) (hf : coeff f=1)
    (x : Fin D.m) (hxf : x∈f.val) : x∉D.boundaryOwners := by
  intro hx
  let N := Neighbor D.center x
  let Selected : N → Prop := fun j =>
    ∃ g : D.Face, coeff g=1 ∧ x∈g.val ∧ j.val∈g.val
  let Edge : N → Set Point := fun j =>
    {p | VoronoiCell D.center x p ∧ VoronoiCell D.center j.val p}
  let Circle : Set Point := {p | VoronoiCell D.center x p ∧ sqNorm p=1}
  let A : Set Point := ⋃ j : N, if Selected j then Edge j else ∅
  let B : Set Point := Circle ∪ ⋃ j : N, if Selected j then ∅ else Edge j
  have hEdge (j : N) : IsClosed (Edge j) :=
    (voronoiCell_isClosed D.center x).inter (voronoiCell_isClosed D.center j.val)
  have hCircle : IsClosed Circle :=
    (voronoiCell_isClosed D.center x).inter
      (isClosed_eq (by fun_prop [sqNorm]) continuous_const)
  have hA : IsClosed A := by
    apply isClosed_iUnion_of_finite
    intro j
    by_cases hj : Selected j <;> simp [hj,hEdge]
  have hB : IsClosed B := by
    apply IsClosed.union hCircle
    apply isClosed_iUnion_of_finite
    intro j
    by_cases hj : Selected j <;> simp [hj,hEdge]
  have hfront := cell_frontier_connected D.normalizedCover x
  have hcover : frontier {p : Point | VoronoiCell D.center x p} ⊆ A∪B := by
    intro p hp
    have hpx : VoronoiCell D.center x p := by
      have hh := hp.1
      rwa [(voronoiCell_isClosed D.center x).closure_eq] at hh
    rcases Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.frontier_unit_or_neighbor hp with hunit | ⟨j,hj,hpj⟩
    · exact Or.inr (Or.inl ⟨hpx,hunit⟩)
    · let j' : N := ⟨j,Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hj⟩
      by_cases hs : Selected j'
      · left
        apply Set.mem_iUnion.mpr
        exact ⟨j',by simp [hs,Edge,j',hpx,hpj]⟩
      · right
        right
        apply Set.mem_iUnion.mpr
        exact ⟨j',by simp [hs,Edge,j',hpx,hpj]⟩
  have hAne : (frontier {p : Point | VoronoiCell D.center x p}∩A).Nonempty := by
    obtain ⟨j,hjf,hjx,_⟩ := face_exists_third_label f x x
    let j' : N := ⟨j,⟨hjx.symm,D.witness f,D.witness_nearest f hxf,
      D.witness_nearest f hjf⟩⟩
    have hs : Selected j' := ⟨f,hf,hxf,hjf⟩
    refine ⟨D.witness f,shared_point_frontier D.normalizedCover hjx.symm
      (D.witness_nearest f hxf) (D.witness_nearest f hjf),?_⟩
    apply Set.mem_iUnion.mpr
    exact ⟨j',by simp [hs,Edge,j',D.witness_nearest f hxf,D.witness_nearest f hjf]⟩
  have hBne : (frontier {p : Point | VoronoiCell D.center x p}∩B).Nonempty := by
    have hcontact : ∃ p : Point,sqNorm p=1 ∧ VoronoiCell D.center x p := by
      simpa [Geometry.Radial.RadialStrictVoronoiCover.boundaryOwners,Geometry.Basic.PreparedCover.boundaryOwners,unitBoundaryCells] using hx
    obtain ⟨p,hunit,hpx⟩ := hcontact
    exact ⟨p,D.cell_frontier_of_unit hunit hpx,Or.inl ⟨hpx,hunit⟩⟩
  obtain ⟨p,_,hpA,hpB⟩ :=
    (isPreconnected_closed_iff.mp hfront.2) A B hA hB hcover hAne hBne
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hpA
  have hsj : Selected j := by
    by_contra hn
    simp [hn] at hj
  have hpj : VoronoiCell D.center x p ∧ VoronoiCell D.center j.val p := by
    simpa [hsj,Edge] using hj
  obtain ⟨g,hg,hxg,hjg⟩ := hsj
  rcases hpB with hcircle | hpother
  · exact selected_owner_pair_avoids_unit D coeff chain hboundary hownerZero x j.val hx j.property.1
      g hg hxg hjg p hcircle.2 hpj.1 hpj.2
  · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hpother
    have hnsk : ¬ Selected k := by
      intro hs
      simp [hs] at hk
    have hpk : VoronoiCell D.center x p ∧ VoronoiCell D.center k.val p := by
      simpa [hnsk,Edge] using hk
    have hjk : j.val≠k.val := by
      intro he
      have hsub : j=k := Subtype.ext he
      exact hnsk (hsub ▸ (show Selected j from ⟨g,hg,hxg,hjg⟩))
    obtain ⟨h,hh,_⟩ := D.triple_tie_exhaustive j.property.1 hjk k.property.1
      hpj.1 hpj.2 hpk.2
    have hxh : x∈h.val := by rw [hh]; simp
    have hjh : j.val∈h.val := by rw [hh]; simp
    have hkh : k.val∈h.val := by rw [hh]; simp
    have hcoeff := owner_pair_selected_propagates D coeff chain hboundary hownerZero x j.val hx j.property.1
      g h hg hxg hjg hxh hjh
    exact hnsk ⟨h,hcoeff,hxh,hkh⟩


/-- Every nonzero coefficient belongs to an actual all-interior face. -/
theorem coefficient_zero_of_not_III (f : D.Face) (hf : f∉(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)) : coeff f=0 := by
  rcases coefficient_zero_or_one D coeff f with h | h
  · exact h
  · apply False.elim
    apply hf
    apply ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) f).mpr
    intro x hx
    exact coefficient_one_has_no_owner D coeff chain hboundary hownerZero f h x hx

end StrictVoronoiCover.OwnerFreeFilling
end
end DiskCovering.N22.Lower.Classification
