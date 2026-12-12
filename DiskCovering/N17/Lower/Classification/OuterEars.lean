module

public import DiskCovering.N17.Lower.Classification.OuterTwelveActive
meta import DiskCovering.N17.Lower.Classification.OuterTwelveActive
public import DiskCovering.N17.Lower.Classification.OuterEleven
meta import DiskCovering.N17.Lower.Classification.OuterEleven

@[expose] public section

/-! Additional actual ear geometry over the verified B12 ear baseline.

The original triangle filling, B12 ear stars, active owner definitions,
and B11 no-outer-triangle theorem are reused from their unique providers.
This file supplies the new three-arc bounds, actual endpoint rod paths,
and uniqueness of the retained active-ring mixed face.
-/

namespace DiskCovering.N17.Lower.Classification
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteLinkEuler
open Geometry.FiniteComplex.FiniteCycleFilling Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

namespace OuterEarIndices

theorem three_arc_count : ∀ i : Fin 12,
    (next12 (next12 (next12 i.val)) + 12 - i.val) % 12 = 3 := by native_decide

theorem three_wraps : ∀ i : Fin 12,
    (if next12 i.val < i.val then (1 : ℕ) else 0) +
      (if next12 (next12 i.val) < next12 i.val then 1 else 0) +
      (if next12 (next12 (next12 i.val)) < next12 (next12 i.val) then 1 else 0) =
      if next12 (next12 (next12 i.val)) < i.val then 1 else 0 := by native_decide

end OuterEarIndices

noncomputable section
open scoped Classical

namespace PreparedCover
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem forwardTurn_next_eq_arc (i : Fin G.boundary.count) :
    G.forwardTurn i (G.next i) = G.arc i := by
  by_cases hi : i.val + 1 < G.boundary.count
  · have hn : (G.next i).val = i.val + 1 := Nat.mod_eq_of_lt hi
    simp only [forwardTurn, hn, show ¬ i.val + 1 < i.val by omega, ite_false, add_zero]
    simp only [arc, ← G.ownerTurn_at, Fin.val_succ, Fin.val_castSucc]
  · have hilast : i.val + 1 = G.boundary.count := by have := i.isLt; omega
    have hn : (G.next i).val = 0 := by simp only [next, Fin.val_mk, hilast, Nat.mod_self]
    have hipos : 0 < i.val := by
      have hb := G.boundary_count_ge_eleven
      change 11 ≤ G.boundary.count at hb
      omega
    simp only [forwardTurn, hn, hipos, ite_true]
    have hp := G.ownerTurn_period
    have ha : G.arc i = G.ownerTurn (i.val + 1) - G.ownerTurn i.val := by
      simp only [arc, ← G.ownerTurn_at, Fin.val_succ, Fin.val_castSucc]
    rw [ha, hilast, hp]
    ring

theorem three_arc_forward (hB : G.boundary.count = 12) (i : Fin G.boundary.count) :
    G.arc i + G.arc (G.next i) + G.arc (G.next (G.next i)) =
      G.forwardTurn i (G.next (G.next (G.next i))) := by
  rw [← G.forwardTurn_next_eq_arc, ← G.forwardTurn_next_eq_arc, ← G.forwardTurn_next_eq_arc]
  let j : Fin 12 := ⟨i.val, by simpa only [hB] using i.isLt⟩
  have hw := DiskCovering.N17.Lower.Classification.OuterEarIndices.three_wraps j
  have hw' :
      (if (G.next i).val < i.val then (1 : ℝ) else 0) +
        (if (G.next (G.next i)).val < (G.next i).val then 1 else 0) +
        (if (G.next (G.next (G.next i))).val < (G.next (G.next i)).val then 1 else 0) =
        if (G.next (G.next (G.next i))).val < i.val then 1 else 0 := by
    have hnat :
        (if (G.next i).val < i.val then (1 : ℕ) else 0) +
          (if (G.next (G.next i)).val < (G.next i).val then 1 else 0) +
          (if (G.next (G.next (G.next i))).val < (G.next (G.next i)).val then 1 else 0) =
          if (G.next (G.next (G.next i))).val < i.val then 1 else 0 := by
      simp only [next, Fin.val_mk, hB, DiskCovering.N17.Lower.Classification.OuterEarIndices.next12, j] at hw ⊢
      exact hw
    exact_mod_cast hnat
  dsimp only [forwardTurn]
  linarith

theorem ear_arc_bound (hB : G.boundary.count = 12)
    (i : Fin G.boundary.count) (hear : G.IsEar i) :
    G.arc i + G.arc (G.next i) + G.arc (G.next (G.next i)) < 2037 / 10000 := by
  rw [G.three_arc_forward hB i]
  apply G.four_rods_forward_short i (G.next (G.next (G.next i)))
    (G.outer_edge_four_rods i (G.next (G.next i)) hear)
  let j : Fin 12 := ⟨i.val, by simpa only [hB] using i.isLt⟩
  have h := DiskCovering.N17.Lower.Classification.OuterEarIndices.three_arc_count j
  have hc : G.forwardCount i (G.next (G.next (G.next i))) = 3 := by
    simpa only [forwardCount, next, Fin.val_mk, hB, DiskCovering.N17.Lower.Classification.OuterEarIndices.next12, j] using h
  omega

/-- Both choices of ear endpoint are supplied.  The far anchor uses the
same actual BBB face witness, so it has exactly three original rods. -/
theorem ear_endpoint_anchor_rods (hB : G.boundary.count = 12)
    (i : Fin G.boundary.count) (hear : G.IsEar i) :
    (length (vsub (G.startAnchor i) (G.centers (G.boundary.owner i))) ≤ ρ ∧
      length (vsub (G.startAnchor (G.next (G.next (G.next i))))
        (G.centers (G.boundary.owner i))) ≤ 3 * ρ) ∧
    (length (vsub (G.startAnchor (G.next (G.next (G.next i))))
        (G.centers (G.boundary.owner (G.next (G.next i))))) ≤ ρ ∧
      length (vsub (G.startAnchor i)
        (G.centers (G.boundary.owner (G.next (G.next i))))) ≤ 3 * ρ) := by
  let f := G.earFace hB i hear
  have hi : G.boundary.owner i ∈ f.val := by rw [G.earFace_val]; simp
  have hc : G.boundary.owner (G.next (G.next i)) ∈ f.val := by rw [G.earFace_val]; simp
  have hra : length (vsub (G.startAnchor i) (G.centers (G.boundary.owner i))) ≤ ρ :=
    G.cell_rod (G.boundary.arc_endpoints i).1
  have hrc := (G.anchor_rods (G.next (G.next i))).1
  have hpa := G.face_witness_rods f _ hi
  have hpc := G.face_witness_rods f _ hc
  have hdist : length (vsub (G.centers (G.boundary.owner i))
      (G.centers (G.boundary.owner (G.next (G.next i))))) ≤ 2 * ρ := by
    have h := length_vsub_triangle (G.centers (G.boundary.owner i)) f.witness
      (G.centers (G.boundary.owner (G.next (G.next i))))
    rw [length_vsub_swap (G.centers (G.boundary.owner i)) f.witness] at h
    linarith
  have hfarA := length_vsub_triangle (G.anchor (G.next (G.next i)))
    (G.centers (G.boundary.owner (G.next (G.next i)))) (G.centers (G.boundary.owner i))
  have hfarC := length_vsub_triangle (G.startAnchor i) (G.centers (G.boundary.owner i))
    (G.centers (G.boundary.owner (G.next (G.next i))))
  rw [length_vsub_swap (G.centers (G.boundary.owner (G.next (G.next i))))
    (G.centers (G.boundary.owner i))] at hfarA
  have hend : G.startAnchor (G.next (G.next (G.next i))) = G.anchor (G.next (G.next i)) := by
    rw [G.next_eq_finRotate (G.next (G.next i)), G.start_anchor_next]
  rw [hend]
  exact ⟨⟨hra, by linarith⟩, ⟨hrc, by linarith⟩⟩

theorem activeNext_injective_on_active (_hB : G.boundary.count = 12)
    (i j : Fin G.boundary.count) (hi : G.ActiveOwner i) (hj : G.ActiveOwner j)
    (heq : G.activeNext i = G.activeNext j) : i = j := by
  by_cases hei : G.IsEar i <;> by_cases hej : G.IsEar j
  · simp only [activeNext, hei, hej, ite_true] at heq
    exact G.next_injective (G.next_injective heq)
  · simp only [activeNext, hei, hej, ite_true, ite_false] at heq
    have he : G.next i = j := G.next_injective heq
    exact (hj ⟨i, hei, he⟩).elim
  · simp only [activeNext, hei, hej, ite_true, ite_false] at heq
    have he : i = G.next j := G.next_injective heq
    exact (hi ⟨j, hej, he.symm⟩).elim
  · simp only [activeNext, hei, hej, ite_false] at heq
    exact G.next_injective heq

/-- At an original boundary edge, an all-outer face has one of its two
endpoints as an ear middle.  This uses the B12 span bound on its other
two actual edges. -/
theorem outer_face_at_boundary_edge_middle (hB : G.boundary.count = 12)
    (i : Fin G.boundary.count) (f : G.Face)
    (hi : G.boundary.owner i ∈ f.val) (hn : G.boundary.owner (G.next i) ∈ f.val)
    (hout : ∀ v ∈ f.val, ¬ G.InnerSite v) :
    G.EarMiddle i ∨ G.EarMiddle (G.next i) := by
  have hs := f.linkTriangle.third_spec (actualLinkSkeleton G.centers)
    (f.linkTriangle_valid G.normalized.no_three_collinear) _ _ (G.adjacent_owners_ne i)
    (by simpa only [f.linkTriangle_vertices] using hi)
    (by simpa only [f.linkTriangle_vertices] using hn)
  let v := f.linkTriangle.thirdVertex (G.boundary.owner i) (G.boundary.owner (G.next i))
  have hv : v ∈ f.val := by simpa only [f.linkTriangle_vertices] using hs.1
  have hvout : v ∈ unitBoundaryCells G.centers := by
    simpa only [InnerSite, not_not] using hout v hv
  obtain ⟨k, hk⟩ := (G.boundary.owner_range v).mp hvout
  have hik : VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner k) := by
    apply f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
      (f.linkTriangle_valid G.normalized.no_three_collinear)
    · simpa only [hk] using hs.2.1.symm
    · simpa only [f.linkTriangle_vertices] using hi
    · simpa only [f.linkTriangle_vertices, hk] using hv
  have hnk : VoronoiAdjacent G.centers (G.boundary.owner (G.next i)) (G.boundary.owner k) := by
    apply f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
      (f.linkTriangle_valid G.normalized.no_three_collinear)
    · simpa only [hk] using hs.2.2.1.symm
    · simpa only [f.linkTriangle_vertices] using hn
    · simpa only [f.linkTriangle_vertices, hk] using hv
  let i' : Fin 12 := ⟨i.val, by simpa only [hB] using i.isLt⟩
  let k' : Fin 12 := ⟨k.val, by simpa only [hB] using k.isLt⟩
  have hki : k'.val ≠ i'.val := by
    intro he
    exact hik.1 (congrArg G.boundary.owner (Fin.ext he.symm))
  have hkn : k'.val ≠ DiskCovering.N17.Lower.Classification.OuterEarIndices.next12 i'.val := by
    intro he
    have he' : k = G.next i := Fin.ext (by simpa only [next, Fin.val_mk, hB,
      DiskCovering.N17.Lower.Classification.OuterEarIndices.next12, i', k'] using he)
    exact hnk.1 (congrArg G.boundary.owner he'.symm)
  have hcommon := DiskCovering.N17.Lower.Classification.OuterEarIndices.common_neighbor_one i' k' hki hkn
    (by simpa only [hB, i', k'] using G.outer_edge_twoNear hB i k hik)
    (by simpa only [hB, next, Fin.val_mk, DiskCovering.N17.Lower.Classification.OuterEarIndices.next12, i', k'] using
      G.outer_edge_twoNear hB (G.next i) k hnk)
  rcases hcommon with h | h
  · have he : G.next k = i := Fin.ext
      (by simpa only [next, Fin.val_mk, hB, DiskCovering.N17.Lower.Classification.OuterEarIndices.next12, i', k'] using h)
    have hear : G.IsEar k := by
      change VoronoiAdjacent G.centers (G.boundary.owner k)
        (G.boundary.owner (G.next (G.next k)))
      rw [he]
      exact voronoiDualGraph_symmetric G.centers hnk
    exact Or.inl ⟨k, hear, he⟩
  · have he : k = G.next (G.next i) := Fin.ext
      (by simpa only [next, Fin.val_mk, hB, DiskCovering.N17.Lower.Classification.OuterEarIndices.next12, i', k'] using h)
    have hear : G.IsEar i := by
      change VoronoiAdjacent G.centers (G.boundary.owner i)
        (G.boundary.owner (G.next (G.next i)))
      rw [← he]
      exact hik
    exact Or.inr ⟨i, hear, rfl⟩

/-- Every retained active-ring edge has exactly one actual face with an
inner vertex.  Thus it has exactly one genuine BBI face.  The discarded
face of an ear base is identified as that same ear, not as a new face. -/
theorem active_edge_unique_mixed_face (hB : G.boundary.count = 12)
    (i : Fin G.boundary.count) (hi : G.ActiveOwner i) :
    ∃! f : G.Face, G.boundary.owner i ∈ f.val ∧
      G.boundary.owner (G.activeNext i) ∈ f.val ∧
      ∃ v ∈ f.val, G.InnerSite v := by
  by_cases hear : G.IsEar i
  · have hnext : G.activeNext i = G.next (G.next i) := by simp only [activeNext, hear, ite_true]
    let ear := G.earFace hB i hear
    let faces : Finset G.Face := Finset.univ.filter
      (fun f => s(G.boundary.owner i, G.boundary.owner (G.next (G.next i))) ∈ f.linkTriangle.edges)
    have hear_mem : ear ∈ faces := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      apply (ear.linkTriangle_edge _ _).mpr
      refine ⟨hear.1, ?_, ?_⟩ <;> rw [G.earFace_val] <;> simp
    have hcard : faces.card = 2 := by
      have h := G.actualLink_pair_incidence G.normalized.no_three_collinear
        G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter _ _ hear
      have hn : ({G.boundary.owner i, G.boundary.owner (G.next (G.next i))} : Finset (Fin 17)) ∉
          G.boundaryEdges := fun hm => G.twelve_chord_not_boundary hB i
            ((G.pair_mem_boundaryEdges hear.1).mp hm)
      simpa only [faces, hn, ite_false] using h
    have herase : (faces.erase ear).card = 1 := by
      rw [Finset.card_erase_of_mem hear_mem, hcard]
    obtain ⟨f, hf, huniq⟩ := Finset.card_eq_one_iff_existsUnique.mp herase
    have hf' := Finset.mem_erase.mp hf
    have hfedge := (Finset.mem_filter.mp hf'.2).2
    have hends := (f.linkTriangle_edge _ _).mp hfedge
    have hinner : ∃ v ∈ f.val, G.InnerSite v := by
      by_contra hn
      have hout : ∀ v ∈ f.val, ¬ G.InnerSite v := by
        intro v hv hin
        exact hn ⟨v, hv, hin⟩
      have hval := G.outer_face_at_two_chord hB i f hends.2.1 hends.2.2 hout
      exact hf'.1 (Subtype.ext (hval.trans (G.earFace_val hB i hear).symm))
    refine ⟨f, ⟨hends.2.1, by simpa only [hnext] using hends.2.2, hinner⟩, ?_⟩
    intro g hg
    apply huniq g
    apply Finset.mem_erase.mpr
    constructor
    · intro he
      obtain ⟨v, hv, hin⟩ := hg.2.2
      rw [he] at hv
      exact G.earFace_outer hB i hear v hv hin
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, (g.linkTriangle_edge _ _).mpr ⟨hear.1, hg.1, ?_⟩⟩
      simpa only [hnext] using hg.2.1
  · have hnext : G.activeNext i = G.next i := by simp only [activeNext, hear, ite_false]
    have hnactive : G.ActiveOwner (G.next i) := by
      simpa only [hnext] using G.activeNext_active hB i
    obtain ⟨f, hf, huniq⟩ := G.actualLink_boundary_face_unique G.normalized.no_three_collinear
      G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter i
    have hends := (f.linkTriangle_edge _ _).mp hf
    have hinner : ∃ v ∈ f.val, G.InnerSite v := by
      by_contra hn
      have hout : ∀ v ∈ f.val, ¬ G.InnerSite v := by
        intro v hv hin
        exact hn ⟨v, hv, hin⟩
      exact (G.outer_face_at_boundary_edge_middle hB i f hends.2.1 hends.2.2 hout).elim
        hi hnactive
    refine ⟨f, ⟨hends.2.1, by simpa only [hnext] using hends.2.2, hinner⟩, ?_⟩
    intro g hg
    apply huniq g
    apply (g.linkTriangle_edge _ _).mpr
    exact ⟨G.adjacent_owners_ne i, hg.1, by simpa only [hnext] using hg.2.1⟩

end PreparedCover
end
end DiskCovering.N17.Lower.Classification
