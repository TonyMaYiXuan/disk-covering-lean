module

public import DiskCovering.N15.Lower.Classification.ActualFaces
public import DiskCovering.Geometry.UnitDiskVoronoi.Orientation
public import DiskCovering.Geometry.Radial.RadialFaceExtension
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-!
The reduced positively oriented boundary of the actual all-inner faces.

The common providers are cardinality-polymorphic geometric theorems.
The face type is the same actual `VoronoiFace c` throughout. No radius-specific
finite model, proposed triangulation, or count is used.

Opposite occurrences are cancelled before an edge weight is evaluated.
Every retained edge has a real III face on its left and a real BII face on
its right, with its original common Voronoi witness. The finite cycle result
below retains the actual site labels. The area specialization is deliberately
called an area result: nonzero area alone does not imply nonzero winding
about the prescribed origin.
-/

namespace DiskCovering.N15.Lower.Classification
open Geometry.Basic (PreparedCover cross length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open scoped BigOperators
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section

namespace ActualBoundaryData
open Geometry.Basic (PreparedCover cross length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

abbrev ActualFace := D.prepared.toPreparedCover.Face

def IsInner (i : Fin D.prepared.m) : Prop :=
  i ∉ D.prepared.toPreparedCover.boundaryOwners

def IsInnerFace (f : D.ActualFace) : Prop :=
  ∀ i ∈ f.val, D.IsInner i

def innerFaces : Finset D.ActualFace := by
  classical
  exact Finset.univ.filter D.IsInnerFace

@[simp] theorem mem_innerFaces (f : D.ActualFace) :
    f ∈ D.innerFaces ↔ D.IsInnerFace f := by
  classical
  simp [innerFaces]

def reducedInnerEdges : Finset (Fin D.prepared.m × Fin D.prepared.m) :=
  Geometry.UnitDiskVoronoi.actualDirectedBoundary D.innerFaces

theorem reducedInnerEdges_balanced : Balanced D.reducedInnerEdges := by
  intro v
  exact Geometry.UnitDiskVoronoi.actualDirectedBoundary_balanced
    D.prepared.general_position.injective
    D.prepared.general_position.no_three
    D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three D.innerFaces v

theorem reducedInnerEdges_simple :
    (∀ e ∈ D.reducedInnerEdges, e.1 ≠ e.2) ∧
    (∀ e ∈ D.reducedInnerEdges, e.swap ∉ D.reducedInnerEdges) :=
  Geometry.UnitDiskVoronoi.actualDirectedBoundary_simple D.prepared.general_position.no_three D.innerFaces

theorem reducedInnerEdge_face {e : Fin D.prepared.m × Fin D.prepared.m}
    (he : e ∈ D.reducedInnerEdges) :
    ∃ f : D.ActualFace, D.IsInnerFace f ∧
      e ∈ Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges f := by
  classical
  have heall := (Finset.mem_filter.mp he).1
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp heall
  exact ⟨f,(D.mem_innerFaces f).mp hf,hef⟩

theorem reducedInnerEdge_inner {e : Fin D.prepared.m × Fin D.prepared.m}
    (he : e ∈ D.reducedInnerEdges) : D.IsInner e.1 ∧ D.IsInner e.2 := by
  obtain ⟨f,hf,hef⟩ := D.reducedInnerEdge_face he
  obtain ⟨_,k,_,_,hi,hj,_,_⟩ :=
    Geometry.UnitDiskVoronoi.VoronoiFace.positive_edge_side D.prepared.general_position.no_three f e hef
  exact ⟨hf e.1 hi,hf e.2 hj⟩

/-- A real support face, with its owner indexed by the same actual boundary
cycle. Its three rods are consequences of the prepared covering, not fields.
-/
structure InnerEdgeSupport (e : Fin D.prepared.m × Fin D.prepared.m) where
  inside : D.ActualFace
  inside_inner : D.IsInnerFace inside
  inside_edge : e ∈ Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges inside
  outside : D.ActualFace
  outside_edge : e.swap ∈ Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges outside
  guard : Fin D.boundaryCount
  first_mem : e.1 ∈ outside.val
  second_mem : e.2 ∈ outside.val
  guard_mem : D.cycle.owner guard ∈ outside.val

/-- An inner endpoint cannot participate in a common-cell point on the
unit circle. This uses its actual nonowner status. -/
theorem inner_pair_no_boundary {i j : Fin D.prepared.m} (hi : D.IsInner i)
    (p : Point) (hp : sqNorm p = 1) :
    ¬ (VoronoiCell D.prepared.center i p ∧ VoronoiCell D.prepared.center j p) := by
  intro h
  apply hi
  simp only [Geometry.Basic.PreparedCover.boundaryOwners,unitBoundaryCells,
    Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨p,hp,h.1⟩

/-- Every uncancelled III edge has a genuine BII face on its other side.
The other endpoint of the real common-cell segment supplies the second
face. It cannot be III because that would cancel the edge.
-/
theorem reducedInnerEdge_support {e : Fin D.prepared.m × Fin D.prepared.m}
    (he : e ∈ D.reducedInnerEdges) : Nonempty (D.InnerEdgeSupport e) := by
  classical
  obtain ⟨f,hf,hef⟩ := D.reducedInnerEdge_face he
  obtain ⟨hne,k,_,_,hif,hjf,_,_⟩ :=
    Geometry.UnitDiskVoronoi.VoronoiFace.positive_edge_side D.prepared.general_position.no_three f e hef
  have hsecond := Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension.face_pair_boundary_or_second
    D.prepared.normalizedCover f hif hjf hne
  have hnotboundary : ¬ ∃ p, sqNorm p = 1 ∧
      VoronoiCell D.prepared.center e.1 p ∧ VoronoiCell D.prepared.center e.2 p := by
    rintro ⟨p, hp, hpi, hpj⟩
    exact D.inner_pair_no_boundary (hf e.1 hif) p hp ⟨hpi, hpj⟩
  obtain ⟨g, hgf, hgi, hgj⟩ := hsecond.resolve_left hnotboundary
  have hreverse : e.swap ∈ Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges g := by
    rcases (Geometry.UnitDiskVoronoi.VoronoiFace.positive_edge_iff_pair g e hne).mpr ⟨hgi,hgj⟩ with
      hforward | hreverse
    · exact False.elim (hgf (Geometry.UnitDiskVoronoi.positive_actual_edge_unique
        D.prepared.general_position.injective D.prepared.general_position.no_three
        D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three
        g f e hforward hef))
    · exact hreverse
  have hnotInner : ¬ D.IsInnerFace g := by
    intro hg
    have hgmem : g ∈ D.innerFaces := (D.mem_innerFaces g).mpr hg
    have hrevAll : e.swap ∈ Geometry.UnitDiskVoronoi.actualDirectedEdges D.innerFaces :=
      Finset.mem_biUnion.mpr ⟨g,hgmem,hreverse⟩
    exact (Finset.mem_filter.mp he).2 hrevAll
  have hguard : ∃ b ∈ g.val, b ∈ D.prepared.toPreparedCover.boundaryOwners := by
    by_contra h
    apply hnotInner
    intro b hb hbo
    exact h ⟨b, hb, hbo⟩
  obtain ⟨b,hbg,hbo⟩ := hguard
  obtain ⟨a,ha⟩ := (D.cycle.owner_range b).mp hbo
  exact ⟨{
    inside := f
    inside_inner := hf
    inside_edge := hef
    outside := g
    outside_edge := hreverse
    guard := a
    first_mem := hgi
    second_mem := hgj
    guard_mem := by rw [ha]; exact hbg
  }⟩

variable {D}

theorem InnerEdgeSupport.guard_ne_first
    {e : Fin D.prepared.m × Fin D.prepared.m} (S : D.InnerEdgeSupport e) :
    D.cycle.owner S.guard ≠ e.1 := by
  intro h
  have hboundary := (D.cycle.owner_range (D.cycle.owner S.guard)).mpr ⟨S.guard,rfl⟩
  obtain ⟨_,_,_,_,hi,_,_,_⟩ := Geometry.UnitDiskVoronoi.VoronoiFace.positive_edge_side
    D.prepared.general_position.no_three S.inside e S.inside_edge
  apply S.inside_inner e.1 hi
  change e.1 ∈ unitBoundaryCells D.prepared.center
  simpa only [h] using hboundary

theorem InnerEdgeSupport.guard_ne_second
    {e : Fin D.prepared.m × Fin D.prepared.m} (S : D.InnerEdgeSupport e) :
    D.cycle.owner S.guard ≠ e.2 := by
  intro h
  have hboundary := (D.cycle.owner_range (D.cycle.owner S.guard)).mpr ⟨S.guard,rfl⟩
  obtain ⟨_,_,_,_,_,hj,_,_⟩ := Geometry.UnitDiskVoronoi.VoronoiFace.positive_edge_side
    D.prepared.general_position.no_three S.inside e S.inside_edge
  apply S.inside_inner e.2 hj
  change e.2 ∈ unitBoundaryCells D.prepared.center
  simpa only [h] using hboundary

theorem InnerEdgeSupport.rods
    {e : Fin D.prepared.m × Fin D.prepared.m} (S : D.InnerEdgeSupport e) :
    sqDist (D.prepared.toPreparedCover.faceWitness S.outside) (D.prepared.center e.1) ≤ ρ^2 ∧
    sqDist (D.prepared.toPreparedCover.faceWitness S.outside) (D.prepared.center e.2) ≤ ρ^2 ∧
    sqDist (D.prepared.toPreparedCover.faceWitness S.outside)
      (D.prepared.center (D.cycle.owner S.guard)) ≤ ρ^2 :=
  ⟨D.actual_face_rods S.outside S.first_mem,
    D.actual_face_rods S.outside S.second_mem,
    D.actual_face_rods S.outside S.guard_mem⟩

variable (D)

/-- Any simple cycle of the reduced boundary uses at most the actual number
of inner sites; the ambient budget 15 is not used to pad the cycle. -/
theorem reducedInnerCycle_length_le (c : SimpleCycle D.reducedInnerEdges) :
    c.length ≤ D.innerCount := by
  classical
  let S := Finset.univ.image c.vertex
  have hsub : S ⊆ Finset.univ \ D.prepared.toPreparedCover.boundaryOwners := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      (D.reducedInnerEdge_inner (c.edge_mem i)).1⟩
  have hcard : S.card = c.length := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ c.vertex_injective]
    simp
  have hcompl :
      (Finset.univ \ D.prepared.toPreparedCover.boundaryOwners).card = D.innerCount := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [innerCount,D.boundaryCount_eq_actual_owners]
  rw [← hcard,← hcompl]
  exact Finset.card_le_card hsub

theorem reducedInnerCycle_length_ge_three (c : SimpleCycle D.reducedInnerEdges) :
    3 ≤ c.length := by
  apply c.length_ge_three
  · intro i hi
    exact (D.reducedInnerEdges_simple.1 (i,i) hi) rfl
  · intro i j hij
    exact D.reducedInnerEdges_simple.2 (i,j) hij

theorem reducedInnerCycle_length_le_five (hρ : ρ < radiusMajorant)
    (c : SimpleCycle D.reducedInnerEdges) : c.length ≤ 5 :=
  (D.reducedInnerCycle_length_le c).trans (D.innerCount_le_five hρ)

/-- Cancellation and finite-cycle extraction for an actual antisymmetric
weight. The nonzero face sum remains explicit here: it is not stored as a
geometric field or confused with the area specialization below. -/
theorem nonzero_weight_cycle_of_face_sum
    (w : Fin D.prepared.m → Fin D.prepared.m → ℝ)
    (hw : ∀ i j, w j i = -w i j)
    (hsum : (∑ f ∈ D.innerFaces,
      ∑ e ∈ Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges f,w e.1 e.2) ≠ 0) :
    ∃ c : SimpleCycle D.reducedInnerEdges,
      (∑ i : Fin c.length,w (c.vertex i) (c.vertex (finRotate c.length i))) ≠ 0 := by
  have hcancel := Geometry.UnitDiskVoronoi.actualDirectedBoundary_sum
    D.prepared.general_position.injective D.prepared.general_position.no_three
    D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three
    D.innerFaces (fun e => w e.1 e.2) (fun e => hw e.1 e.2)
  apply exists_nonzero_weight_cycle D.reducedInnerEdges w D.reducedInnerEdges_balanced
  change (∑ e ∈ Geometry.UnitDiskVoronoi.actualDirectedBoundary D.innerFaces, w e.1 e.2) ≠ 0
  rw [hcancel]
  exact hsum

/-- A nonempty actual III family has a cycle of nonzero shoelace area.
This theorem does not assert anything about that cycle's winding at zero. -/
theorem nonzero_area_cycle (hne : D.innerFaces.Nonempty) :
    ∃ c : SimpleCycle D.reducedInnerEdges,
      (∑ i : Fin c.length,cross (D.prepared.center (c.vertex i))
        (D.prepared.center (c.vertex (finRotate c.length i)))) ≠ 0 := by
  apply D.nonzero_weight_cycle_of_face_sum
    (fun i j => cross (D.prepared.center i) (D.prepared.center j))
  · intro i j
    unfold cross
    ring
  · apply ne_of_gt
    have hpos (f : D.ActualFace) :
        0 < ∑ e ∈ Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges f,
          cross (D.prepared.center e.1) (D.prepared.center e.2) :=
      Geometry.UnitDiskVoronoi.VoronoiFace.positive_edges_area D.prepared.general_position.no_three f
    apply (Finset.sum_pos_iff_of_nonneg (fun f _ => (hpos f).le)).2
    obtain ⟨f,hf⟩ := hne
    exact ⟨f,hf,hpos f⟩

/-- The existing origin-face carrier theorem supplies nonemptiness of the
actual III family, including when zero is on an internal face edge. -/
theorem innerFaces_nonempty_of_origin_face (hρ : ρ < 1/3)
    (f : D.ActualFace) (H : FaceCombination D.prepared.toPreparedCover f (0,0)) :
    D.innerFaces.Nonempty := by
  refine ⟨f,(D.mem_innerFaces f).mpr ?_⟩
  intro i hi
  exact origin_face_has_no_boundary_owner D.prepared.toPreparedCover hρ f H hi

end ActualBoundaryData

end
end DiskCovering.N15.Lower.Classification
