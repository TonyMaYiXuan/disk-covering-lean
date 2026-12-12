module

public import DiskCovering.N16.Lower.Classification.InnerFanActual
public import DiskCovering.N16.Lower.Classification.CanonicalCoreFan
public import DiskCovering.N16.Lower.Classification.CanonicalLinks
public import DiskCovering.N16.Lower.Classification.CanonicalFaceTransport
public import DiskCovering.N16.Lower.Classification.CanonicalFaceGeometry

@[expose] public section

/-! Assemble the actual strict-cover geometry into the fixed `GeometryGoal`.
All centers, anchors, faces, links and the core fan come from the same
perturbed actual configuration. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular length)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- The actual two-core geometry, consuming only the independent small-cycle
capacity theorem required by the original interface. -/
theorem geometryGoal : GeometryGoal := by
  intro smallCycles inputCenters r hcover hradius
  obtain ⟨m, ρ, centers, hrρ, hρ, ⟨model⟩, hnoThree, hnoFour, hnoBoundary⟩ :=
    arbitrary_strict_cover_has_general_position_owner_walk hcover hradius
  have hsmall := model.three_radius_lt_one
  obtain ⟨circle, hm, hcounts, hangle, hinner⟩ :=
    model.actual_inner_cycle_counts smallCycles hnoThree hnoFour hnoBoundary hsmall
  subst m
  have hB : model.ownerEntrySequence.length ≤ 16 := by
    rcases hcounts with h | h <;> omega
  have hsize : model.ownerEntrySequence.length + circle.length = 16 := by
    rcases hcounts with h | h <;> omega
  have hlen : circle.length = 4 ∨ circle.length = 5 := by
    rcases hcounts with h | h <;> omega
  have hcoverInner := model.inner_cycle_covers_sites hnoBoundary circle hsize hinner
  obtain ⟨pivot, hfan⟩ := actualInner_cycle_fan model.centers_injective
    hnoThree hnoFour hnoBoundary circle hcoverInner hlen
  obtain ⟨e, hfirst⟩ := model.exists_anchor_site_equiv
  have hfirst' : ∀ i : Fin model.ownerEntrySequence.length,
      normalizedCoverCenters model (e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩) = model.anchorOwner i := by
    intro i
    exact hfirst i
  obtain ⟨order, horder⟩ := model.innerCycle_aligned_order e hnoBoundary hB hfirst'
    circle hsize hinner pivot
  obtain ⟨anchors, harc⟩ := model.reindexed_boundary e hnoBoundary hB hfirst'
  obtain ⟨links⟩ := model.canonical_links e hnoThree hnoFour hnoBoundary hB hfirst'
  let actualCenters : Fin 16 → Point := fun i => normalizedCoverCenters model (e i)
  let actualFaces : List Face := canonicalFaces actualCenters
  have hdata := model.reindexed_normalized_data e hnoThree hnoFour hnoBoundary
  have hnThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (actualCenters i) (actualCenters j) (actualCenters k) ≠ 0 := by
    intro i j k hij hjk hik
    exact hdata.2.2.2.no_three i j k hij hjk hik
  have hnFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (actualCenters i) (actualCenters j) (actualCenters k) (actualCenters l) :=
    hdata.2.2.2.no_four
  have hnBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (actualCenters i) (actualCenters j) (actualCenters k) :=
    hdata.2.2.2.no_boundary_triple
  have hcore := model.canonical_core_fan_of_raw e hnoThree hnoFour hnoBoundary hB hfirst'
    hlen circle.length_pos circle.vertex pivot order horder hfan
  refine ⟨ρ, hrρ, hρ, ⟨{
    radius_nonneg := model.cover.1
    radius_lt := hρ
    B := model.ownerEntrySequence.length
    I := circle.length
    counts := hcounts
    boundary_le := hB
    inner_pos := circle.length_pos
    centers := actualCenters
    cover := hdata.1
    normalized := hdata.2.2.1
    private_points := hdata.2.1
    general_position := hdata.2.2.2
    boundary := anchors
    boundary_owners := ?_
    owner_arc := harc
    faces := actualFaces
    faces_sorted := canonicalFaces_sorted actualCenters
    faces_nodup := canonicalFaces_nodup actualCenters
    faces_canonical := ?_
    faces_complete := canonicalFaces_complete actualCenters
    witness := canonicalFaceWitness actualCenters
    witness_in_disk := ?_
    witness_equidistant := ?_
    witness_nearest := ?_
    witness_rods := ?_
    all_sites_used := ?_
    boundary_edge_once := ?_
    other_edge_zero_or_two := ?_
    shared_edge_opposite := ?_
    link := links.link
    link_nodup := links.nodup
    link_nonempty := links.nonempty
    boundary_link_length := links.boundary_length
    internal_link_length := links.inner_length
    link_members := links.members
    link_faces := links.faces_eq
    boundary_link_endpoints := links.endpoints
    euler := model.canonical_face_euler e hnoThree hnoFour hnoBoundary
    inner_order := order
    core_fan := hcore
  }⟩⟩
  · intro i
    exact model.reindexed_boundary_owners e hnoBoundary hB hfirst' i
  · intro f hf
    exact actualFace_bounds ((canonicalFaces_complete actualCenters f).mp hf)
  · intro h
    exact (canonicalFaceWitness_properties actualCenters h).1
  · intro h i j hi hj
    exact canonicalFaceWitness_equidistant actualCenters h i j hi hj
  · intro h i hi j
    exact ((canonicalFaceWitness_properties actualCenters h).2 i hi).2 j
  · intro h i hi
    exact canonicalFaceWitness_rods hdata.1 h i hi
  · intro i
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil (links.link i) (links.nonempty i)
    obtain ⟨_, f, hf, hi, _⟩ := (links.members i j).mp hj
    exact ⟨f, hf, hi⟩
  · intro a b hab
    exact model.canonical_boundary_edge_once e hnoThree hnoFour hnoBoundary hB hfirst' a b hab
  · intro a b hab
    exact model.canonical_other_edge_zero_or_two e hnoThree hnoFour hnoBoundary hB hfirst' a b hab
  · intro f hf g hg hfg a b c d hfvertices hgvertices
    exact canonicalFaces_shared_edge_opposite hdata.2.2.2.distinct hnThree hnFour hnBoundary
      f hf g hg hfg a b c d hfvertices hgvertices

end
end DiskCovering.N16.Lower.Classification
