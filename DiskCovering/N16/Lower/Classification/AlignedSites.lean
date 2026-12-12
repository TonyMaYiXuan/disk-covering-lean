module

public import DiskCovering.N16.Lower.Classification.Geometry
public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.BoundaryOwnerBinding
public import DiskCovering.N16.Lower.Classification.Face
public import DiskCovering.N16.Lower.Classification.BoundaryArc

@[expose] public section

/-! Reindex the actual sixteen centers so the first boundary slots are the
owners of the matching normalized anchor intervals. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular length sqNorm)
open Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell unitBoundaryCells)

open DiskCovering.N16.Root



noncomputable section

/-- The three-radius condition used by the actual face support follows from
the already fixed candidate radius; it is not an extra geometric premise. -/
theorem CyclicBoundaryOwnerWalk.three_radius_lt_one
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) : 3*r < 1 := by
  have hr := Classification.force_upper_of_below_radius model.radius_below_candidate
  have hnum : (Input.forceUpper : ℝ) < 1/3 := by
    norm_num [Input.forceUpper]
  nlinarith

theorem CyclicBoundaryOwnerWalk.exists_anchor_site_equiv
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) :
    ∃ e : Fin 16 ≃ Fin 16,
      ∀ i : Fin model.ownerEntrySequence.length,
        normalizedCoverCenters model (e ⟨i.val, by
          have hB : model.ownerEntrySequence.length ≤ 16 := by
            rw [model.ownerEntrySequence_length]
            simpa using Finset.card_le_univ
              (positiveBoundaryCells centers model.arcLo model.arcHi)
          omega⟩) = model.anchorOwner i := by
  let B := model.ownerEntrySequence.length
  have hB : B ≤ 16 := by
    dsimp [B]
    rw [model.ownerEntrySequence_length]
    simpa using Finset.card_le_univ (positiveBoundaryCells centers model.arcLo model.arcHi)
  let b : Fin B → Fin 16 := fun i => model.boundaryCycleSiteIndex (model.nextEntryIndex i)
  have hb : Function.Injective b := by
    intro i j hij
    have hn := model.boundaryCycleSiteIndex_injective hij
    have hp := congrArg model.previousEntryIndex hn
    simpa [model.previousEntryIndex_nextEntryIndex] using hp
  let padding : Fin (16-16) → Fin 16 := fun i => Fin.elim0 i
  obtain ⟨site, hsurj, hfirst⟩ := exists_surjective_site_map hB (le_refl 16) b hb padding
  have hinj : Function.Injective site := (Finite.injective_iff_surjective).mpr hsurj
  let e : Fin 16 ≃ Fin 16 := Equiv.ofBijective site ⟨hinj, hsurj⟩
  refine ⟨e, ?_⟩
  intro i
  change normalizedCoverCenters model (site ⟨i.val, by omega⟩) = model.anchorOwner i
  rw [hfirst i]
  symm
  exact model.boundaryCycleSite_eq_normalized_site (model.nextEntryIndex i)

/-- Reordering the same normalized centers by a bijection preserves the
cover, private points and all actual general-position conditions. -/
theorem CyclicBoundaryOwnerWalk.reindexed_normalized_data
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    let c := fun i => normalizedCoverCenters model (e i)
    covers 16 c r ∧ PrivateWitnesses c r ∧ (∀ i, inUnitDisk (c i)) ∧
      Model.GeneralPosition c := by
  let c := fun i => normalizedCoverCenters model (e i)
  have hn := model.normalized_cover_and_private
  have hg := model.normalized_general_position hnoThree hnoFour hnoBoundary
  have hcover : covers 16 c r := by
    refine ⟨hn.1.1, ?_⟩
    intro p hp
    obtain ⟨i, hi⟩ := hn.1.2 p hp
    refine ⟨e.symm i, ?_⟩
    simpa [c] using hi
  have hprivate : PrivateWitnesses c r := by
    intro i
    obtain ⟨p, hp, hi, hother⟩ := hn.2.1 (e i)
    refine ⟨p, hp, hi, ?_⟩
    intro j hji
    exact hother (e j) (fun h => hji (e.injective h))
  refine ⟨hcover, hprivate, (fun i => hn.2.2.1 (e i)), ?_⟩
  refine ⟨hn.2.2.2.comp e.injective, ?_, ?_, ?_⟩
  · intro i j k hij hjk hik
    exact hg.1 (e i) (e j) (e k) (e.injective.ne hij) (e.injective.ne hjk)
      (e.injective.ne hik)
  · intro i j k l hij hik hil hjk hjl hkl
    exact hg.2.1 (e i) (e j) (e k) (e l) (e.injective.ne hij)
      (e.injective.ne hik) (e.injective.ne hil) (e.injective.ne hjk)
      (e.injective.ne hjl) (e.injective.ne hkl)
  · intro i j k hij hjk hik
    exact hg.2.2 (e i) (e j) (e k) (e.injective.ne hij) (e.injective.ne hjk)
      (e.injective.ne hik)

private theorem voronoiCell_reindex (centers : Fin 16 → Point)
    (e : Fin 16 ≃ Fin 16) (i : Fin 16) (p : Point) :
    VoronoiCell (fun j => centers (e j)) i p ↔ VoronoiCell centers (e i) p := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro j
    simpa using h.2 (e.symm j)
  · intro h
    exact ⟨h.1, fun j => h.2 (e j)⟩

/-- The reindexed first B centers carry the original normalized anchor
record and the real Voronoi owner arcs over its full intervals. -/
theorem CyclicBoundaryOwnerWalk.reindexed_boundary
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hB : model.ownerEntrySequence.length ≤ 16)
    (hfirst : ∀ i : Fin model.ownerEntrySequence.length,
      normalizedCoverCenters model (e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩) = model.anchorOwner i) :
    ∃ a : Model.BoundaryAnchors model.ownerEntrySequence.length
        (fun i => normalizedCoverCenters model (e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩)) r,
      ∀ (i : Fin model.ownerEntrySequence.length) (θ : ℝ),
        a.angle ⟨i.val, by omega⟩ ≤ θ →
        θ ≤ a.angle ⟨i.val+1, by omega⟩ →
        VoronoiCell (fun j => normalizedCoverCenters model (e j))
          ⟨i.val, lt_of_lt_of_le i.isLt hB⟩ (Model.circlePoint θ) := by
  let orig := model.boundaryAnchors hnoBoundary
  let a : Model.BoundaryAnchors model.ownerEntrySequence.length
      (fun i => normalizedCoverCenters model (e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩)) r := {
    angle := orig.angle
    first := orig.first
    last := orig.last
    gap_pos := orig.gap_pos
    gap_cap := orig.gap_cap
    left_rod := by
      intro i
      rw [hfirst i]
      exact orig.left_rod i
    right_rod := by
      intro i
      rw [hfirst i]
      exact orig.right_rod i
  }
  refine ⟨a, ?_⟩
  intro i θ hlo hhi
  have hidx : e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩ = model.anchorCenterIndex i := by
    apply model.normalized_cover_and_private.2.2.2
    exact (hfirst i).trans (model.anchorOwner_eq_center i)
  apply (voronoiCell_reindex (normalizedCoverCenters model) e _ _).mpr
  rw [hidx]
  exact model.anchor_owner_arc hnoBoundary i θ hlo hhi

private theorem CyclicBoundaryOwnerWalk.contact_has_anchor_index
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {k : Fin 16} {q : Point} (hq : sqNorm q = 1) (hcell : VoronoiCell centers k q) :
    ∃ i : Fin model.ownerEntrySequence.length, model.anchorCenterIndex i = k := by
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
  change model.entryOwner (model.previousEntryIndex (model.nextEntryIndex i)) = k
  rw [model.previousEntryIndex_nextEntryIndex]
  change model.gapOwner (model.ownerEntrySequence.get i) = k
  rw [hi, howner]

/-- After the anchor-aligned reindexing, exactly the first B actual sites
own a point of the unit circle. -/
theorem CyclicBoundaryOwnerWalk.reindexed_boundary_owners
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hB : model.ownerEntrySequence.length ≤ 16)
    (hfirst : ∀ i : Fin model.ownerEntrySequence.length,
      normalizedCoverCenters model (e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩) = model.anchorOwner i)
    (v : Fin 16) :
    (∃ p : Point, sqNorm p = 1 ∧
      VoronoiCell (fun j => normalizedCoverCenters model (e j)) v p) ↔
      v.val < model.ownerEntrySequence.length := by
  let turn := -(model.entryTurn ⟨0, by
    have h := model.ownerEntrySequence_length_ge_eleven; omega⟩)
  have hidx (i : Fin model.ownerEntrySequence.length) :
      e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩ = model.anchorCenterIndex i := by
    apply model.normalized_cover_and_private.2.2.2
    exact (hfirst i).trans (model.anchorOwner_eq_center i)
  constructor
  · rintro ⟨p, hp, hcell⟩
    have hnorm : VoronoiCell (normalizedCoverCenters model) (e v) p :=
      (voronoiCell_reindex (normalizedCoverCenters model) e v p).mp hcell
    have hraw : VoronoiCell centers (e v) (rotatePoint (-turn) p) := by
      apply (rotatePoint_voronoi turn centers (e v) (rotatePoint (-turn) p)).mp
      rw [rotatePoint_inverse]
      change VoronoiCell (normalizedCoverCenters model) (e v) p
      exact hnorm
    have hunit : sqNorm (rotatePoint (-turn) p) = 1 := by
      simpa [sqNorm_rotatePoint] using hp
    obtain ⟨i, hi⟩ := model.contact_has_anchor_index hnoBoundary hunit hraw
    have heq : e v = e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩ := hi.symm.trans (hidx i).symm
    have hv := congrArg Fin.val (e.injective heq)
    rw [hv]
    exact i.isLt
  · intro hv
    let i : Fin model.ownerEntrySequence.length := ⟨v.val, hv⟩
    let a := model.boundaryAnchors hnoBoundary
    let p := Model.circlePoint (a.angle ⟨i.val, by omega⟩)
    have hp : sqNorm p = 1 := by
      simp [p, sqNorm, Model.circlePoint, Real.cos_sq_add_sin_sq]
    refine ⟨p, hp, ?_⟩
    have hvslot : (⟨i.val, lt_of_lt_of_le i.isLt hB⟩ : Fin 16) = v := Fin.ext rfl
    rw [←hvslot]
    apply (voronoiCell_reindex (normalizedCoverCenters model) e _ _).mpr
    rw [hidx i]
    exact (model.anchor_owner_endpoints hnoBoundary i).1

end
end DiskCovering.N16.Lower.Classification
