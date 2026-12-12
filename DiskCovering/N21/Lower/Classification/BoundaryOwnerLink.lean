module

public import DiskCovering.N21.Lower.Classification.OuterCapEar
public import DiskCovering.Geometry.FiniteComplex.FiniteLink
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkLists
public import DiskCovering.Geometry.Radial.RadialFaceExtension

@[expose] public section

/-!
Every actual boundary owner's complete neighbor link is a spanning path.

The two endpoints are its previous and next owners on the original unit
circle.  Pair incidence supplies degree one at those endpoints and degree
two elsewhere.  Finite odd-degree parity first puts both endpoints in one
component.  The connected frontier of the actual convex Voronoi cell then
rules out all additional components: its unit-circle part belongs to that
same component, and intersections of shared-cell pieces are actual faces.

The resulting ordered list and its face identity retain the original site
labels.  No planar-embedding, link-connectivity or annulus hypothesis is an
input.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.FiniteComplex.FiniteLinkEuler
open Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

def boundaryPrev (i : Fin D.B) : Fin D.B := (finRotate D.B).symm i

@[simp] theorem next_boundaryPrev (i : Fin D.B) :
    D.boundary.next (D.boundaryPrev i)=i := by
  rw [D.next_eq_rotate]
  exact (finRotate D.B).apply_symm_apply i

@[simp] theorem boundaryPrev_next (i : Fin D.B) :
    D.boundaryPrev (D.boundary.next i)=i := by
  rw [D.next_eq_rotate]
  exact (finRotate D.B).symm_apply_apply i

theorem boundaryPrev_ne_next (i : Fin D.B) :
    D.boundaryPrev i≠D.boundary.next i := by
  intro he
  have hthree : 3≤D.B := by
    have hseven := D.boundary.seven_le_count D.normalizedCover D.rho_half
    change 7 ≤ D.B at hseven
    omega
  apply D.boundary.next_next_ne_self hthree (D.boundaryPrev i)
  rw [D.next_boundaryPrev]
  exact he.symm

def previousOwnerNeighbor (i : Fin D.B) :
    Neighbor D.center (D.boundary.owner i) := by
  refine ⟨D.boundary.owner (D.boundaryPrev i),?_⟩
  have h := D.owner_adjacent_next (D.boundaryPrev i)
  rw [D.next_boundaryPrev] at h
  exact (siteGraph D.center).adj_symm h

def nextOwnerNeighbor (i : Fin D.B) :
    Neighbor D.center (D.boundary.owner i) :=
  ⟨D.boundary.owner (D.boundary.next i),D.owner_adjacent_next i⟩

@[simp] theorem previousOwnerNeighbor_val (i : Fin D.B) :
    (D.previousOwnerNeighbor i).val=D.boundary.owner (D.boundaryPrev i) := rfl

@[simp] theorem nextOwnerNeighbor_val (i : Fin D.B) :
    (D.nextOwnerNeighbor i).val=D.boundary.owner (D.boundary.next i) := rfl

theorem ownerLink_endpoints_ne (i : Fin D.B) :
    D.previousOwnerNeighbor i≠D.nextOwnerNeighbor i := by
  intro he
  exact D.boundaryPrev_ne_next i
    (D.owner_injective (congrArg Subtype.val he))

/-- A shared unit point can belong only to one of the two original cyclic
neighbors.  This uses the real boundary responsibility arcs. -/
theorem unit_neighbor_prev_or_next (i : Fin D.B) {j : Fin D.m}
    (hij : D.boundary.owner i≠j) {p : Point} (hp : sqNorm p=1)
    (hpi : VoronoiCell D.center (D.boundary.owner i) p)
    (hpj : VoronoiCell D.center j p) :
    j=D.boundary.owner (D.boundaryPrev i) ∨
      j=D.boundary.owner (D.boundary.next i) := by
  classical
  have hjB : j∈D.boundaryOwners := by
    change j∈unitBoundaryCells D.center
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,hp,hpj⟩
  obtain ⟨k,hk⟩ := (D.owner_iff j).mp hjB
  have hik : i≠k := by
    intro he
    exact hij ((congrArg D.boundary.owner he).trans hk)
  rcases D.boundary.shared_unit_indices_adjacent D.normalizedCover D.rho_half
      i k hik hp hpi (by simpa only [hk] using hpj) with hh | hh
  · exact Or.inr (hk.symm.trans (congrArg D.boundary.owner hh.symm))
  · left
    have hkprev : k=D.boundaryPrev i := by
      apply D.boundary.next_injective
      rw [hh,D.next_boundaryPrev]
    exact hk.symm.trans (congrArg D.boundary.owner hkprev)

/-- The actual pair-face family has one member at a unit-boundary edge. -/
theorem unit_pair_face_count {i j : Fin D.m} (hij : i≠j)
    {p : Point} (hp : sqNorm p=1)
    (hi : VoronoiCell D.center i p) (hj : VoronoiCell D.center j p) :
    (Finset.univ.filter (fun f : D.Face=>i∈f.val ∧ j∈f.val)).card=1 := by
  classical
  obtain ⟨q,k,_,hki,hkj,hqi,hqj,hqk⟩ :=
    Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices.boundary_switch_has_inner_triple
      D.normalizedCover D.rho_half hij hp hi hj
  obtain ⟨f,hf,_⟩ := D.triple_tie_exhaustive
    hij hkj.symm hki.symm hqi hqj hqk
  have hfi : i∈f.val := by rw [hf]; simp
  have hfj : j∈f.val := by rw [hf]; simp
  apply Finset.card_eq_one.mpr
  refine ⟨f,?_⟩
  ext g
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · rintro ⟨hgi,hgj⟩
    exact Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique D.normalizedCover
      hij hp hi hj g f hgi hgj hfi hfj
  · rintro rfl
    exact ⟨hfi,hfj⟩

/-- Every actual edge with no unit-circle endpoint has its two different
physical three-owner faces.  The pair need not contain an interior site. -/
theorem nonunit_pair_face_count {i j : Fin D.m}
    (hij : VoronoiAdjacent D.center i j)
    (hno : ∀ p,sqNorm p=1→¬(VoronoiCell D.center i p ∧
      VoronoiCell D.center j p)) :
    (Finset.univ.filter (fun f : D.Face=>i∈f.val ∧ j∈f.val)).card=2 := by
  classical
  let Q : Finset D.Face := Finset.univ.filter (fun f=>i∈f.val ∧ j∈f.val)
  have himage : Q.image Subtype.val=voronoiPairFaces D.center i j := by
    ext s
    constructor
    · intro hs
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_filter.mpr ⟨f.prop,(Finset.mem_filter.mp hf).2⟩
    · intro hs
      have hh := Finset.mem_filter.mp hs
      let f : D.Face := ⟨s,hh.1⟩
      exact Finset.mem_image.mpr
        ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.2⟩,rfl⟩
  have hcard : (Q.image Subtype.val).card=Q.card :=
    Finset.card_image_of_injOn (by
      intro f _ g _ he
      exact Subtype.ext he)
  have hupper : Q.card≤2 := by
    rw [←hcard,himage]
    exact voronoiPairFaces_card_le_two D.center D.distinct
      D.normalizedCover.no_three_collinear D.normalizedCover.no_four_cocircular
      D.normalizedCover.no_boundary_circumcenter hij.1
  obtain ⟨pmin,pmax,hmini,hminj,hminKind,hmaxi,hmaxj,hmaxKind⟩ :=
    shared_pair_cell_extrema_are_boundary_or_face D.center D.distinct
      D.normalizedCover.no_three_collinear hij.1 hij.2
  obtain ⟨f,hfi,hfj,_⟩ : ∃ f : D.Face,
      i∈f.val ∧ j∈f.val ∧ f.witness=pmin := by
    rcases hminKind with hbd | hf
    · exact False.elim (hno pmin hbd ⟨hmini,hminj⟩)
    · exact hf
  obtain ⟨g,hgf,hgi,hgj⟩ : ∃ g : D.Face,g≠f ∧ i∈g.val ∧ j∈g.val := by
    rcases Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension.face_pair_boundary_or_second D.normalizedCover
        f hfi hfj hij.1 with ⟨p,hp,hpi,hpj⟩ | hg
    · exact False.elim (hno p hp ⟨hpi,hpj⟩)
    · exact hg
  have hsub : ({f,g} : Finset D.Face)⊆Q := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfi,hfj⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgi,hgj⟩
  have hlower : 2≤Q.card := by
    have hh := Finset.card_le_card hsub
    simpa [hgf,hgf.symm] using hh
  exact le_antisymm hupper hlower

open Classical in
theorem ownerLink_degree_eq_faces (i : Fin D.B)
    (a : Neighbor D.center (D.boundary.owner i)) :
    (activeLink D.center (D.boundary.owner i)).degree a=
      (Finset.univ.filter (fun f : D.Face=>
        D.boundary.owner i∈f.val ∧ a.val∈f.val)).card := by
  classical
  calc
    _=(triangleLinkGraph (faceTriangle (centers:=D.center))
        (D.boundary.owner i)).degree a.val :=
      activeLinkGraph_degree (faceTriangle (centers:=D.center)) (siteGraph D.center)
        (faceTriangle_valid D.normalizedCover) (D.boundary.owner i) a
    _=_ := by
      simpa only [faceTriangle_vertices] using
        triangleLink_degree (faceTriangle (centers:=D.center)) (siteGraph D.center)
          (D.boundary.owner i) a.val a.property.1
          (faceTriangle_valid D.normalizedCover) faceTriangle_unique

open Classical in
theorem ownerLink_previous_degree (i : Fin D.B) :
    (activeLink D.center (D.boundary.owner i)).degree (D.previousOwnerNeighbor i)=1 := by
  rw [D.ownerLink_degree_eq_faces]
  have hp := D.boundary.switch_cells (D.boundaryPrev i)
  rw [D.next_boundaryPrev] at hp
  exact D.unit_pair_face_count (D.previousOwnerNeighbor i).property.1
    (D.boundary.switch_unit (D.boundaryPrev i)) hp.2 hp.1

open Classical in
theorem ownerLink_next_degree (i : Fin D.B) :
    (activeLink D.center (D.boundary.owner i)).degree (D.nextOwnerNeighbor i)=1 := by
  rw [D.ownerLink_degree_eq_faces]
  exact D.unit_pair_face_count (D.nextOwnerNeighbor i).property.1
    (D.boundary.switch_unit i) (D.boundary.switch_cells i).1
    (D.boundary.switch_cells i).2

open Classical in
theorem ownerLink_other_degree (i : Fin D.B)
    (a : Neighbor D.center (D.boundary.owner i))
    (ha : a≠D.previousOwnerNeighbor i) (hb : a≠D.nextOwnerNeighbor i) :
    (activeLink D.center (D.boundary.owner i)).degree a=2 := by
  rw [D.ownerLink_degree_eq_faces]
  apply D.nonunit_pair_face_count a.property
  intro p hp hh
  rcases D.unit_neighbor_prev_or_next i a.property.1 hp hh.1 hh.2 with he | he
  · exact ha (Subtype.ext he)
  · exact hb (Subtype.ext he)

/-- Parity supplies a real path between the two unit-arc endpoints even
before the possible remaining components have been excluded. -/
theorem ownerLink_endpoints_reachable (i : Fin D.B) :
    (activeLink D.center (D.boundary.owner i)).Reachable
      (D.previousOwnerNeighbor i) (D.nextOwnerNeighbor i) := by
  classical
  apply Geometry.FiniteComplex.FiniteLinkGraph.reachable_of_only_two_odd
    (activeLink D.center (D.boundary.owner i))
    (D.previousOwnerNeighbor i) (D.nextOwnerNeighbor i)
  · rw [D.ownerLink_previous_degree]
    decide
  · intro a ha
    by_cases hp : a=D.previousOwnerNeighbor i
    · exact Or.inl hp
    by_cases hn : a=D.nextOwnerNeighbor i
    · exact Or.inr hn
    have hh := D.ownerLink_other_degree i a hp hn
    rw [hh] at ha
    norm_num at ha

/-- The full active link of an actual boundary owner is connected.  The
unit-circle piece is attached to the component already containing both
real boundary neighbors; convex frontier connectedness excludes the rest. -/
theorem ownerLink_connected (i : Fin D.B) :
    (activeLink D.center (D.boundary.owner i)).Connected := by
  classical
  let a := D.previousOwnerNeighbor i
  let b := D.nextOwnerNeighbor i
  let G := activeLink D.center (D.boundary.owner i)
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
  refine ⟨a,?_⟩
  intro target
  by_contra hnot
  let Reach : Neighbor D.center (D.boundary.owner i)→Prop :=
    fun j=>G.Reachable a j
  let Piece : Neighbor D.center (D.boundary.owner i)→Set Point :=
    fun j=>{p | VoronoiCell D.center (D.boundary.owner i) p ∧
      VoronoiCell D.center j.val p}
  let U : Set Point := {p | VoronoiCell D.center (D.boundary.owner i) p ∧ sqNorm p=1}
  let A : Set Point := U ∪ ⋃ j,if Reach j then Piece j else ∅
  let B : Set Point := ⋃ j,if Reach j then ∅ else Piece j
  have ha : Reach a := SimpleGraph.Reachable.rfl
  have hb : Reach b := D.ownerLink_endpoints_reachable i
  have hPiece (j : Neighbor D.center (D.boundary.owner i)) : IsClosed (Piece j) :=
    (voronoiCell_isClosed D.center (D.boundary.owner i)).inter
      (voronoiCell_isClosed D.center j.val)
  have hU : IsClosed U :=
    (voronoiCell_isClosed D.center (D.boundary.owner i)).inter
      (isClosed_eq (by fun_prop [sqNorm]) continuous_const)
  have hA : IsClosed A := by
    apply hU.union
    apply isClosed_iUnion_of_finite
    intro j
    by_cases hj : Reach j <;> simp [hj,hPiece]
  have hB : IsClosed B := by
    apply isClosed_iUnion_of_finite
    intro j
    by_cases hj : Reach j <;> simp [hj,hPiece]
  have hcover : frontier {p : Point | VoronoiCell D.center (D.boundary.owner i) p}
      ⊆A∪B := by
    intro p hp
    have hpi : VoronoiCell D.center (D.boundary.owner i) p := by
      have hh := hp.1
      rwa [(voronoiCell_isClosed D.center (D.boundary.owner i)).closure_eq] at hh
    rcases Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.frontier_unit_or_neighbor hp with hu | ⟨j,hj,hpj⟩
    · exact Or.inl (Or.inl ⟨hpi,hu⟩)
    · let v : Neighbor D.center (D.boundary.owner i) :=
        ⟨j,Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hj⟩
      by_cases hr : Reach v
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr
          ⟨v,by simp [hr,Piece,v,hpi,hpj]⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨v,by simp [hr,Piece,v,hpi,hpj]⟩)
  have hAne : (frontier {p : Point | VoronoiCell D.center (D.boundary.owner i) p}∩A).Nonempty := by
    obtain ⟨p,hpi,hpa⟩ := a.property.2
    refine ⟨p,shared_point_frontier D.normalizedCover a.property.1 hpi hpa,?_⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨a,by simp [ha,Piece,hpi,hpa]⟩)
  have hBne : (frontier {p : Point | VoronoiCell D.center (D.boundary.owner i) p}∩B).Nonempty := by
    obtain ⟨p,hpi,hpt⟩ := target.property.2
    refine ⟨p,shared_point_frontier D.normalizedCover target.property.1 hpi hpt,?_⟩
    exact Set.mem_iUnion.mpr ⟨target,by simp [Reach,Piece,hnot,hpi,hpt]⟩
  obtain ⟨p,_,hpA,hpB⟩ :=
    (isPreconnected_closed_iff.mp
      (cell_frontier_connected D.normalizedCover (D.boundary.owner i)).2)
      A B hA hB hcover hAne hBne
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hpB
  by_cases hry : Reach y
  · simp [hry] at hy
  · have hpy : VoronoiCell D.center (D.boundary.owner i) p ∧
        VoronoiCell D.center y.val p := by simpa [hry,Piece] using hy
    rcases hpA with hpU | hpReach
    · rcases D.unit_neighbor_prev_or_next i y.property.1 hpU.2 hpU.1 hpy.2 with he | he
      · exact hry (by have hyA : y=a := Subtype.ext he; simpa only [hyA] using ha)
      · exact hry (by have hyB : y=b := Subtype.ext he; simpa only [hyB] using hb)
    · obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hpReach
      by_cases hrx : Reach x
      · have hpx : VoronoiCell D.center (D.boundary.owner i) p ∧
            VoronoiCell D.center x.val p := by simpa [hrx,Piece] using hx
        have hxy : x≠y := by intro he; exact hry (he ▸ hrx)
        have hedge := activeLink_adj_of_shared_point D.normalizedCover
          hxy hpx.1 hpx.2 hpy.2
        exact hry (hrx.trans hedge.reachable)
      · simp [hrx] at hx

/-- A literal path through every physical neighbor, together with the
complete list of actual incident faces.  The endpoints remain the previous
and next owners on the original responsibility circle. -/
theorem exists_ordered_owner_link (i : Fin D.B) :
    ∃ xs : List (Neighbor D.center (D.boundary.owner i)),
      xs.Nodup ∧ 2≤xs.length ∧
      xs.head?=some (D.previousOwnerNeighbor i) ∧
      xs.getLast?=some (D.nextOwnerNeighbor i) ∧
      (∀ x,x∈xs) ∧
      (∀ x y,(activeLink D.center (D.boundary.owner i)).Adj x y ↔
        s(x,y)∈(xs.zip xs.tail).map (fun ab=>s(ab.1,ab.2))) ∧
      (Finset.univ.filter (fun f : D.Face=>D.boundary.owner i∈f.val)).image Subtype.val=
        ((xs.zip xs.tail).map
          (fun ab=>({D.boundary.owner i,ab.1.val,ab.2.val} : Finset (Fin D.m)))).toFinset := by
  classical
  obtain ⟨xs,hnodup,hlen,hfirst,hlast,hall,hedges⟩ :=
    Geometry.FiniteComplex.FiniteLinkOrder.exists_ordered_path_of_endpoint_degrees
      (activeLink D.center (D.boundary.owner i))
      (D.previousOwnerNeighbor i) (D.nextOwnerNeighbor i)
      (D.ownerLink_endpoints_ne i) (D.ownerLink_connected i)
      (D.ownerLink_previous_degree i) (D.ownerLink_next_degree i)
      (D.ownerLink_other_degree i)
  refine ⟨xs,hnodup,hlen,hfirst,hlast,hall,hedges,?_⟩
  have hf := incident_faces_eq_link_pairs (faceTriangle (centers:=D.center))
    (siteGraph D.center) (D.boundary.owner i) (faceTriangle_valid D.normalizedCover)
    (xs.zip xs.tail) hedges
  simpa only [faceTriangle_vertices] using! hf

end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
