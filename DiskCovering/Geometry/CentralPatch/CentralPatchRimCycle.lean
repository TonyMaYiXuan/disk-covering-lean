module

public import DiskCovering.Geometry.CentralPatch.CentralPatchRim

@[expose] public section

/-!
The computed rim is one simple cycle.  A balanced rim first supplies an
actual simple subcycle.  Its original F₂ edge chain fills inside the same
central block.  Connected actual face links propagate a nonzero filling
coefficient to every block face, forcing every computed rim edge to occur
in the chosen subcycle.
-/

namespace DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi Radial.RadialNormalization UnitDiskVoronoi.VoronoiInteriorLink UnitDiskVoronoi.VoronoiFaceOrientation
open UnitDiskVoronoi.VoronoiCycleFilling UnitDiskVoronoi.VoronoiFaceCoefficients UnitDiskVoronoi.VoronoiWalkChains
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchLink DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open FiniteComplex.FiniteBoundaryIntegral FiniteComplex.FiniteDirectedCycles
open scoped Classical BigOperators
noncomputable section

theorem edge_eq_or_swap {n : ℕ} {c : Fin n → Point} {a b x y : Fin n}
    (hab : VoronoiAdjacent c a b) (hxy : VoronoiAdjacent c x y)
    (he : edgeOfAdjacent hab = edgeOfAdjacent hxy) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have hv := congrArg Subtype.val he
  have ha : a = x ∨ a = y := by
    have hh : a ∈ (edgeOfAdjacent hxy).val := by rw [← hv]; simp [edgeOfAdjacent]
    simpa [edgeOfAdjacent] using hh
  have hb : b = x ∨ b = y := by
    have hh : b ∈ (edgeOfAdjacent hxy).val := by rw [← hv]; simp [edgeOfAdjacent]
    simpa [edgeOfAdjacent] using hh
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact False.elim (hab.1 (ha.trans hb.symm))
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact False.elim (hab.1 (ha.trans hb.symm))

theorem rim_order_of_edge_eq {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)} {a b x y : Fin n}
    (hab : (a, b) ∈ rim c Q) (hxy : (x, y) ∈ rim c Q)
    (he : edgeOfAdjacent (rim_endpoints h hab).2.2 =
      edgeOfAdjacent (rim_endpoints h hxy).2.2) : a = x ∧ b = y := by
  rcases edge_eq_or_swap (rim_endpoints h hab).2.2 (rim_endpoints h hxy).2.2 he with hh | hh
  · exact hh
  · exact False.elim (rim_no_reverse hxy (by simpa only [hh.1, hh.2] using hab))

namespace RimCycle
open DiskCovering.Geometry.Basic (length)

def edge {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)}
    (C : SimpleCycle (rim c Q)) (i : Fin C.length) : Edge c :=
  edgeOfAdjacent (rim_endpoints h (C.edge_mem i)).2.2

theorem edge_injective {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)} (C : SimpleCycle (rim c Q)) :
    Function.Injective (edge h C) := by
  intro i j hij
  exact C.vertex_injective
    (rim_order_of_edge_eq h (C.edge_mem i) (C.edge_mem j) hij).1

def chain {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)}
    (C : SimpleCycle (rim c Q)) : Edge c → ZMod 2 := ∑ i, atom (edge h C i)

theorem chain_at_edge {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)}
    (C : SimpleCycle (rim c Q)) (i : Fin C.length) : chain h C (edge h C i) = 1 := by
  simp [chain, atom, (edge_injective h C).eq_iff]

theorem chain_nonzero {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)}
    (C : SimpleCycle (rim c Q)) (e : Edge c) (he : chain h C e ≠ 0) :
    ∃ i, edge h C i = e := by
  by_contra! hn
  apply he
  have hn' (i : Fin C.length) : e ≠ edge h C i := (hn i).symm
  simp [chain, atom, hn']

theorem chain_support {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)}
    (C : SimpleCycle (rim c Q)) (e : Edge c) (he : ¬ e.val ⊆ Q) :
    chain h C e = 0 := by
  by_contra hn
  obtain ⟨i, rfl⟩ := chain_nonzero h C e hn
  apply he
  obtain ⟨ha, hb, _⟩ := rim_endpoints h (C.edge_mem i)
  simpa [edge, edgeOfAdjacent, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    using And.intro ha hb

theorem chain_closed {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)}
    (C : SimpleCycle (rim c Q)) :
    (FiniteComplex.FiniteCycleFilling.incidence UnitDiskVoronoi.VoronoiCycleFilling.Edge.src UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin (chain h C) = 0 := by
  rw [chain, map_sum]
  simp_rw [edge, incidence_atom]
  funext v
  simp only [Finset.sum_apply, Pi.add_apply, Pi.zero_apply]
  rw [Finset.sum_add_distrib]
  have hrot : (∑ i : Fin C.length, endpoint (C.vertex (finRotate C.length i)) v) =
      ∑ i : Fin C.length, endpoint (C.vertex i) v :=
    Equiv.sum_comp (finRotate C.length) (fun i => endpoint (C.vertex i) v)
  rw [hrot, zmodTwo_add_self]

end RimCycle

theorem rim_edge_coefficient {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (Q : Finset (Fin n))
    (a : VoronoiFace c → ZMod 2)
    (ha : ∀ f : VoronoiFace c, ¬ f.val ⊆ Q → a f = 0)
    {x y : Fin n} (hxy : VoronoiAdjacent c x y) (he : (x, y) ∈ rim c Q)
    (f : VoronoiFace c) (hf : f ∈ pairFaces c Q x y) :
    edgeCoefficient a (edgeOfAdjacent hxy) = a f := by
  have hc := pair_card_one_of_rim h he
  have hunique (g : VoronoiFace c) (hg : g ∈ pairFaces c Q x y) : g = f := by
    have hle : (pairFaces c Q x y).card ≤ 1 := by omega
    exact Finset.card_le_one.mp hle g hg f hf
  have hft : touch f (edgeOfAdjacent hxy) := by
    have hh := mem_pairFaces.mp hf
    simpa [touch, edgeOfAdjacent, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      using hh.2
  calc
    _ = a f * faceBoundary f (edgeOfAdjacent hxy) := by
      unfold edgeCoefficient
      apply Finset.sum_eq_single f
      · intro g hg hgf
        by_cases hgQ : g.val ⊆ Q
        · by_cases hgt : touch g (edgeOfAdjacent hxy)
          · exact False.elim (hgf (hunique g (mem_pairFaces.mpr
              ⟨hgQ, by simpa [touch, edgeOfAdjacent, Finset.insert_subset_iff,
                Finset.singleton_subset_iff] using hgt⟩)))
          · simp [faceBoundary, hgt]
        · simp [ha g hgQ]
      · intro hfnot
        exact False.elim (hfnot (Finset.mem_univ f))
    _ = a f := by simp [faceBoundary, hft]

theorem rim_cycle_complete {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (hcard : 3 ≤ (originalBlock root).card)
    (C : SimpleCycle (rim c (originalBlock root))) :
    rim c (originalBlock root) = C.edges := by
  let Q := originalBlock root
  obtain ⟨a, hfill, ha⟩ := exists_patch_filling h Q (originalBlock_subset root)
    hdeep (RimCycle.chain h C) (RimCycle.chain_closed h C) (RimCycle.chain_support h C)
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
    have hcycle0 : RimCycle.chain h C e = 0 := by
      by_contra hn
      obtain ⟨i, hi⟩ := RimCycle.chain_nonzero h C e hn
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
      rw [edgeCoefficient_of_filling a (RimCycle.chain h C) hfill, hcycle0]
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
    have he := edgeCoefficient_of_filling a (RimCycle.chain h C) hfill (RimCycle.edge h C i0)
    rw [RimCycle.chain_at_edge] at he
    change edgeCoefficient a (RimCycle.edge h C i0) = a f0 at hf0coeff
    rw [hf0coeff] at he
    rw [he]
    norm_num
  have hall (f : VoronoiFace c) (hfQ : f.val ⊆ Q) : a f ≠ 0 :=
    DiskCovering.Geometry.CentralPatch.CentralPatchFacePropagation.all_faces h root hroot hdeep hcard
      (fun f => a f ≠ 0) hpair f0 f hf0Q hfQ hf0nonzero
  apply Finset.Subset.antisymm ?_ C.edges_subset
  rintro ⟨x, y⟩ hxy
  obtain ⟨f, hfQ, hfe⟩ := rim_inside_face hxy
  obtain ⟨_, _, hxf, hyf, _, _⟩ := directed_edge_owners h f hfe
  let e : Edge c := edgeOfAdjacent (rim_endpoints h hxy).2.2
  have hecoeff := rim_edge_coefficient h Q a ha (rim_endpoints h hxy).2.2 hxy f
    (mem_pairFaces.mpr ⟨hfQ, hxf, hyf⟩)
  have hchain : RimCycle.chain h C e ≠ 0 := by
    rw [← edgeCoefficient_of_filling a (RimCycle.chain h C) hfill, hecoeff]
    exact hall f hfQ
  obtain ⟨i, hi⟩ := RimCycle.chain_nonzero h C e hchain
  have horder := rim_order_of_edge_eq h (C.edge_mem i) hxy hi
  apply Finset.mem_image.mpr
  exact ⟨i, Finset.mem_univ _, Prod.ext horder.1 horder.2⟩

/-- The cycle is extracted from the computed original rim.  Completeness,
including absence of further components, is a conclusion. -/
theorem exists_rim_cycle {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (hcard : 3 ≤ (originalBlock root).card) :
    ∃ C : SimpleCycle (rim c (originalBlock root)), rim c (originalBlock root) = C.edges := by
  obtain ⟨C⟩ := exists_simpleCycle (rim_balanced h (originalBlock root))
    (rim_nonempty h root hroot hdeep hcard)
  exact ⟨C, rim_cycle_complete h root hroot hdeep hcard C⟩


end
end DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
