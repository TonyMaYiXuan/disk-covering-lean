module

public import DiskCovering.N16.Lower.Classification.InnerSupportedCycle
public import DiskCovering.N16.Lower.Classification.BoundaryOwnerBinding

@[expose] public section

/-! Bind a directed actual III-boundary cycle to the independent small-cycle
contract, retaining the original faces and boundary owners through rotation. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular length sqNorm vadd vsmul vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

noncomputable section

private theorem CyclicBoundaryOwnerWalk.contact_has_anchor_owner
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {k : Fin m} {q : Point} (hq : sqNorm q = 1) (hcell : VoronoiCell centers k q) :
    ∃ i : Fin model.ownerEntrySequence.length,
      model.anchorOwner i = normalizedCoverCenters model k := by
  classical
  have hk : k ∈ unitBoundaryCells centers := by
    simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨q, hq, hcell⟩
  obtain ⟨gap, hgap⟩ := model.all_boundary_cells_are_positive_arc_owners hnoBoundary k hk
  have himage : k ∈ Finset.univ.image model.gapOwner :=
    Finset.mem_image.mpr ⟨gap, Finset.mem_univ _, hgap⟩
  obtain ⟨entry, hentry, howner⟩ := model.ownerEntry_target_surjective k himage
  have hseq := (model.ownerEntrySequence_mem entry).mpr hentry
  obtain ⟨i, hi⟩ := List.get_of_mem hseq
  refine ⟨i, ?_⟩
  have howner' : model.entryOwner i = k := by
    change model.gapOwner (model.ownerEntrySequence.get i) = k
    rw [hi, howner]
  change model.boundaryCycleSite (model.nextEntryIndex i) = normalizedCoverCenters model k
  rw [model.boundaryCycleSite_next_eq_entryOwner, howner']

private theorem rotate_vadd_vsmul (turn t : ℝ) (x y : Point) :
    rotatePoint turn (vadd (vsmul (1-t) x) (vsmul t y)) =
      vadd (vsmul (1-t) (rotatePoint turn x)) (vsmul t (rotatePoint turn y)) := by
  apply Prod.ext <;>
    simp [rotatePoint, Geometry.UnitDiskVoronoi.rotatePoint, vadd, vsmul] <;> ring

/-- Every real supported nonzero III cycle gives a nonzero small-cycle input
with exactly the same boundary anchors and a rotated copy of each true face
witness. -/
theorem CyclicBoundaryOwnerWalk.inner_cycle_small_input
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hsmall : 3*r < 1)
    (c : Geometry.FiniteComplex.FiniteDirectedCycles.SimpleCycle
      (actualDirectedBoundary (innerVoronoiFaces centers)))
    (hangle : (∑ i : Fin c.length, signedIncrement (centers (c.vertex i))
      (centers (c.vertex (finRotate c.length i)))) ≠ 0) :
    ∃ s : SmallCycleInput c.length,
      s.B = model.ownerEntrySequence.length ∧
      (∑ i : Fin c.length, signedIncrement (s.point i) (s.point (next i))) ≠ 0 := by
  classical
  let B := model.ownerEntrySequence.length
  let turn := -(model.entryTurn ⟨0, by
    have h := model.ownerEntrySequence_length_ge_eleven; omega⟩)
  have hnext (i : Fin c.length) : finRotate c.length i = next i := by
    apply Fin.ext
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    rfl
  have hs (i : Fin c.length) := inner_boundary_actual_support model.cover
    model.centers_injective model.centers_in_disk hnoThree hnoFour hnoBoundary
    (c.vertex i, c.vertex (finRotate c.length i)) (c.edge_mem i)
  choose owner witness anchor hq hcell heq1 heq2 hrod1 hrod2 hrodo hroda using hs
  have howner (i : Fin c.length) : ∃ j : Fin B,
      model.anchorOwner j = normalizedCoverCenters model (owner i) :=
    model.contact_has_anchor_owner hnoBoundary (hq i) (hcell i)
  choose support hsupport using howner
  have hnormalized : ∀ v : Fin m, normalizedCoverCenters model v =
      rotatePoint turn (centers v) := fun _ => rfl
  have hzero : rotatePoint turn (0,0) = (0,0) := by
    simp [rotatePoint, Geometry.UnitDiskVoronoi.rotatePoint]
  let pts : Fin c.length → Point := fun i => normalizedCoverCenters model (c.vertex i)
  let wits : Fin c.length → Point := fun i => rotatePoint turn (witness i)
  have hsegments (i : Fin c.length) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
      vadd (vsmul (1-t) (pts i)) (vsmul t (pts (next i))) ≠ (0,0) := by
    have hraw := (inner_boundary_angle_and_segment model.cover model.centers_injective
      model.centers_in_disk hnoThree hnoFour hnoBoundary hsmall _ (c.edge_mem i)).2 t ht ht1
    rw [hnext] at hraw
    intro hbad
    apply hraw
    apply rotatePoint_injective turn
    rw [rotate_vadd_vsmul, hzero]
    simpa [pts, hnormalized] using hbad
  have hpoint (i : Fin c.length) : pts i ≠ (0,0) := by
    have h := hsegments i 0 (by norm_num) (by norm_num)
    simpa [vadd, vsmul] using h
  have hsum : (∑ i : Fin c.length, signedIncrement (pts i) (pts (next i))) ≠ 0 := by
    intro hz
    apply hangle
    calc
      (∑ i : Fin c.length, signedIncrement (centers (c.vertex i))
          (centers (c.vertex (finRotate c.length i)))) =
        ∑ i : Fin c.length, signedIncrement (pts i) (pts (next i)) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [pts, hnormalized, signedIncrement_rotatePoint, hnext]
      _ = 0 := hz
  refine ⟨{
    ρ := r
    radius_nonneg := model.cover.1
    radius_lt := model.radius_below_candidate
    B := B
    boundary_ge := model.ownerEntrySequence_length_ge_eleven
    owner := model.anchorOwner
    owner_injective := model.anchorOwner_injective
    boundary := model.boundaryAnchors hnoBoundary
    point := pts
    point_injective := ?_
    point_nonzero := hpoint
    edge_avoids_origin := hsegments
    support := support
    witness := wits
    witness_first := ?_
    witness_second := ?_
    witness_first_rod := ?_
    witness_second_rod := ?_
    witness_owner_rod := ?_
  }, rfl, hsum⟩
  · intro i j hij
    apply c.vertex_injective
    exact model.normalized_cover_and_private.2.2.2 hij
  · intro i
    change sqDist (rotatePoint turn (witness i))
      (normalizedCoverCenters model (c.vertex i)) =
        sqDist (rotatePoint turn (witness i)) (model.anchorOwner (support i))
    rw [hsupport i, hnormalized, hnormalized, rotatePoint_sqDist, rotatePoint_sqDist]
    exact heq1 i
  · intro i
    change sqDist (rotatePoint turn (witness i))
      (normalizedCoverCenters model (c.vertex (next i))) =
        sqDist (rotatePoint turn (witness i)) (model.anchorOwner (support i))
    rw [hsupport i, hnormalized, hnormalized, rotatePoint_sqDist, rotatePoint_sqDist, ←hnext]
    exact heq2 i
  · intro i
    change length (vsub (rotatePoint turn (witness i))
      (normalizedCoverCenters model (c.vertex i))) ≤ r
    rw [hnormalized, length_vsub_rotatePoint]
    exact hrod1 i
  · intro i
    change length (vsub (rotatePoint turn (witness i))
      (normalizedCoverCenters model (c.vertex (next i)))) ≤ r
    rw [hnormalized, length_vsub_rotatePoint, ←hnext]
    exact hrod2 i
  · intro i
    change length (vsub (rotatePoint turn (witness i))
      (model.anchorOwner (support i))) ≤ r
    rw [hsupport i, hnormalized, length_vsub_rotatePoint]
    exact hrodo i

/-- The independent small-cycle capacity theorem forces the actual nonzero
cycle to exhaust all remaining sites: (B,I) = (11,5) or (12,4), m = 16. -/
theorem CyclicBoundaryOwnerWalk.actual_inner_cycle_counts
    (smallCycles : SmallCycleGoal)
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hsmall : 3*r < 1) :
    ∃ c : Geometry.FiniteComplex.FiniteDirectedCycles.SimpleCycle
        (actualDirectedBoundary (innerVoronoiFaces centers)),
      m = 16 ∧
      ((model.ownerEntrySequence.length = 11 ∧ c.length = 5) ∨
        (model.ownerEntrySequence.length = 12 ∧ c.length = 4)) ∧
      (∑ i : Fin c.length, signedIncrement (centers (c.vertex i))
        (centers (c.vertex (finRotate c.length i)))) ≠ 0 ∧
      ∀ i, ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers (c.vertex i) q := by
  obtain ⟨c, hlen, hangle, hcount, hinner⟩ :=
    model.exists_actual_inner_cycle hnoThree hnoFour hnoBoundary hsmall
  obtain ⟨s, hB, hnonzero⟩ :=
    model.inner_cycle_small_input hnoThree hnoFour hnoBoundary hsmall c hangle
  have hc3 : c.length ≠ 3 := by
    intro h
    exact hnonzero (eligible_small_cycle_winding_zero smallCycles c.length s (Or.inl h))
  have hc4 : model.ownerEntrySequence.length = 11 → c.length ≠ 4 := by
    intro hB11 hlen4
    have hsB : s.B ≤ 11 := by rw [hB, hB11]
    exact hnonzero (eligible_small_cycle_winding_zero smallCycles c.length s
      (Or.inr ⟨hlen4, hsB⟩))
  have hBge := model.ownerEntrySequence_length_ge_eleven
  have hmle := model.count_at_most_sixteen
  refine ⟨c, ?_, ?_, hangle, hinner⟩
  · omega
  · omega

end
end DiskCovering.N16.Lower.Classification
