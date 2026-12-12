module

public import DiskCovering.Geometry.CentralPatch.CentralPatchRimCycle
public import DiskCovering.N30.Lower.Classification.TwoFanSatellite.Edges
public import DiskCovering.N30.Lower.Classification.TwoFanSatellite.Propagation

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanSatellite
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchLink DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical BigOperators
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
noncomputable section

theorem rim_cycle_complete_via_filling {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hfillPatch : Fills c (originalBlock root))
    (hcard : 3 ≤ (originalBlock root).card)
    (C : SimpleCycle (rim c (originalBlock root))) :
    rim c (originalBlock root) = C.edges := by
  let Q := originalBlock root
  obtain ⟨a, hfill, ha⟩ := hfillPatch (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain h C) (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain_closed h C) (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain_support h C)
  have hpair : ∀ f : VoronoiFace c, f.val ⊆ Q →
      ∀ g : VoronoiFace c, g.val ⊆ Q →
      ∀ x y : Fin n, x ≠ y → x ∈ f.val → y ∈ f.val →
        x ∈ g.val → y ∈ g.val → a f ≠ 0 → a g ≠ 0 := by
    intro f hfQ g hgQ x y hxy hxf hyf hxg hyg hfn
    by_cases hfg : f = g
    · simpa only [hfg] using hfn
    have hadj : VoronoiAdjacent c x y := ⟨hxy, f.witness,
      f.witness_mem h.no_three_collinear _ hxf,
      f.witness_mem h.no_three_collinear _ hyf⟩
    let e : Edge c := edgeOfAdjacent hadj
    have hcycle0 : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain h C e = 0 := by
      by_contra hn
      obtain ⟨i, hi⟩ := DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain_nonzero h C e hn
      have he := edge_eq_or_swap (rim_endpoints h (C.edge_mem i)).2.2 hadj hi
      have hrim : (x, y) ∈ rim c Q ∨ (y, x) ∈ rim c Q := by
        rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Or.inl (by simpa only [hx, hy] using C.edge_mem i)
        · exact Or.inr (by simpa only [hx, hy] using C.edge_mem i)
      have hone := (pair_card_one_iff_rim h hxy).mpr hrim
      have hsub : ({f, g} : Finset (VoronoiFace c)) ⊆ pairFaces c Q x y := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact mem_pairFaces.mpr ⟨hfQ, hxf, hyf⟩
        · have heq := Finset.mem_singleton.mp hk
          subst k
          exact mem_pairFaces.mpr ⟨hgQ, hxg, hyg⟩
      have htwo := Finset.card_le_card hsub
      have hpairCard : ({f, g} : Finset (VoronoiFace c)).card = 2 := by simp [hfg]
      rw [hpairCard, hone] at htwo
      omega
    have he0 : edgeCoefficient a e = 0 := by
      rw [edgeCoefficient_of_filling a (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain h C) hfill, hcycle0]
    exact nonzero_across_edge h a e he0
      (by simp [touch, e, edgeOfAdjacent, Finset.insert_subset_iff, Finset.singleton_subset_iff, hxf, hyf])
      (by simp [touch, e, edgeOfAdjacent, Finset.insert_subset_iff, Finset.singleton_subset_iff, hxg, hyg]) hfn
  let i0 : Fin C.length := ⟨0, C.length_pos⟩
  obtain ⟨f0, hf0Q, hf0edge⟩ := rim_inside_face (C.edge_mem i0)
  obtain ⟨_, _, hx0, hy0, _, _⟩ := directed_edge_owners h f0 hf0edge
  have hf0pair : f0 ∈ pairFaces c Q (C.vertex i0) (C.vertex (finRotate C.length i0)) :=
    mem_pairFaces.mpr ⟨hf0Q, hx0, hy0⟩
  have hf0coeff := rim_edge_coefficient h Q a ha
    (rim_endpoints h (C.edge_mem i0)).2.2 (C.edge_mem i0) f0 hf0pair
  have hf0nonzero : a f0 ≠ 0 := by
    have he := edgeCoefficient_of_filling a (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain h C) hfill (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.RimCycle.edge h C i0)
    rw [DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain_at_edge] at he
    change edgeCoefficient a (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.RimCycle.edge h C i0) = a f0 at hf0coeff
    rw [hf0coeff] at he
    rw [he]
    norm_num
  have hall (f : VoronoiFace c) (hfQ : f.val ⊆ Q) : a f ≠ 0 :=
    all_faces_via_filling h root hroot hfillPatch hcard
      (fun f => a f ≠ 0) hpair f0 f hf0Q hfQ hf0nonzero
  apply Finset.Subset.antisymm ?_ C.edges_subset
  rintro ⟨x, y⟩ hxy
  obtain ⟨f, hfQ, hfe⟩ := rim_inside_face hxy
  obtain ⟨_, _, hxf, hyf, _, _⟩ := directed_edge_owners h f hfe
  let e : Edge c := edgeOfAdjacent (rim_endpoints h hxy).2.2
  have hecoeff := rim_edge_coefficient h Q a ha (rim_endpoints h hxy).2.2 hxy f
    (mem_pairFaces.mpr ⟨hfQ, hxf, hyf⟩)
  have hchain : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain h C e ≠ 0 := by
    rw [← edgeCoefficient_of_filling a (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain h C) hfill, hecoeff]
    exact hall f hfQ
  obtain ⟨i, hi⟩ := DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.RimCycle.chain_nonzero h C e hchain
  have horder := rim_order_of_edge_eq h (C.edge_mem i) hxy hi
  apply Finset.mem_image.mpr
  exact ⟨i, Finset.mem_univ _, Prod.ext horder.1 horder.2⟩

theorem exists_rim_cycle_via_filling {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hfillPatch : Fills c (originalBlock root))
    (hcard : 3 ≤ (originalBlock root).card) :
    ∃ C : SimpleCycle (rim c (originalBlock root)), rim c (originalBlock root) = C.edges := by
  obtain ⟨C⟩ := exists_simpleCycle (rim_balanced h (originalBlock root))
    (rim_nonempty_via_filling h root hroot hfillPatch hcard)
  exact ⟨C, rim_cycle_complete_via_filling h root hroot hfillPatch hcard C⟩

end
end DiskCovering.N30.Lower.Classification.TwoFanSatellite
