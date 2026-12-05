module

public import DiskCovering.N19.Lower.Classification.RawGeometry
public import DiskCovering.Geometry.CentralPatch.CentralPatchRimCycle

@[expose] public section

/-! The complete actual III rim is the supplied spanning cycle.  Deleting
a cycle vertex leaves an actual path through every other interior site.
Actual F₂ filling then makes its restricted face link connected.  The
existing two-face bound makes that link a path, so no further rim edge can
branch from any vertex. -/

namespace DiskCovering.N19.Classification.InnerTopology

open DiskCovering.N19.Model UnitDiskVoronoi RadialNormalization TwoLayerBoundaryCount
open VoronoiInteriorLink CentralPatchLink CentralPatchIncidence CentralPatchBoundary
open FiniteDirectedCycles VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section

theorem link_reachable {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I)
    {v a b : Fin (raw.B + raw.I)}
    (hv : v ∈ interiorSites raw.sites)
    (ha : a ∈ interiorSites raw.sites) (hb : b ∈ interiorSites raw.sites)
    (hva : VoronoiAdjacent raw.sites v a) (hvb : VoronoiAdjacent raw.sites v b) :
    (link raw.sites (interiorSites raw.sites) v).Reachable a b := by
  obtain ⟨p, hp, hpv⟩ := RawGeometry.avoiding_walk raw hall hv ha hb hva.1.symm hvb.1.symm
  exact reachable_of_avoiding_path (RawGeometry.normalized raw) (interiorSites raw.sites)
    Finset.Subset.rfl Finset.sdiff_subset hv ha hb hva hvb p hp hpv

theorem restrictedLink_connected {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I)
    {v : Fin (raw.B + raw.I)} (hv : v ∈ interiorSites raw.sites) :
    (restrictedLink raw.sites (interiorSites raw.sites) v).Connected := by
  obtain ⟨j, rfl⟩ := RawGeometry.cycleSiteIndex_surjective raw hall v hv
  have he := rim_endpoints (RawGeometry.normalized raw) (RawGeometry.cycle_edge_rim raw j)
  let : Nonempty (CentralPatchLink.Neighbor raw.sites (interiorSites raw.sites)
      (raw.cycleSiteIndex j)) :=
    ⟨⟨raw.cycleSiteIndex (raw.next j), he.2.2, he.2.1⟩⟩
  refine ⟨?_⟩
  intro a b
  obtain ⟨p⟩ := link_reachable raw hall (RawGeometry.cycleSiteIndex_mem raw j)
    a.property.2 b.property.2 a.property.1 b.property.1
  have hp := link_walk_support (RawGeometry.normalized raw) p a.property
  exact RootBlock.exists_walk_of_rtc _
    (RootBlock.walk_lift_rtc _
      {i | VoronoiAdjacent raw.sites (raw.cycleSiteIndex j) i ∧
        i ∈ interiorSites raw.sites} p hp)

theorem rim_successor_unique {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I)
    (j : Fin raw.k) {y : Fin (raw.B + raw.I)}
    (hy : (raw.cycleSiteIndex j, y) ∈ rim raw.sites (interiorSites raw.sites)) :
    y = raw.cycleSiteIndex (raw.next j) := by
  let c := RawGeometry.cycle raw
  let Q := interiorSites raw.sites
  let v := raw.cycleSiteIndex j
  let jp := (finRotate raw.k).symm j
  have hjp : finRotate raw.k jp = j := (finRotate raw.k).apply_symm_apply j
  have he := RawGeometry.cycle_edge_rim raw j
  have hp : (raw.cycleSiteIndex jp, v) ∈ rim raw.sites Q := by
    change (raw.cycleSiteIndex jp, raw.cycleSiteIndex j) ∈
      rim raw.sites (interiorSites raw.sites)
    simpa only [RawGeometry.next_eq_rotate raw jp, hjp] using
      (RawGeometry.cycle_edge_rim raw jp)
  have ha := rim_endpoints (RawGeometry.normalized raw) he
  have hb := rim_endpoints (RawGeometry.normalized raw) hp
  let a : CentralPatchLink.Neighbor raw.sites Q v :=
    ⟨raw.cycleSiteIndex (raw.next j), ha.2.2, ha.2.1⟩
  let b : CentralPatchLink.Neighbor raw.sites Q v :=
    ⟨raw.cycleSiteIndex jp,
      SimpleGraph.Adj.symm (G := siteGraph raw.sites) hb.2.2, hb.1⟩
  have hane : a ≠ b := by
    intro hab
    have heq := congrArg Subtype.val hab
    change raw.cycleSiteIndex (raw.next j) = raw.cycleSiteIndex jp at heq
    apply rim_no_reverse hp
    change (raw.cycleSiteIndex j, raw.cycleSiteIndex jp) ∈
      rim raw.sites (interiorSites raw.sites)
    rw [← heq]
    exact he
  have hda : (restrictedLink raw.sites Q v).degree a = 1 := by
    rw [restricted_degree_pairFaces (RawGeometry.normalized raw)]
    exact pair_card_one_of_rim (RawGeometry.normalized raw) he
  have hdb : (restrictedLink raw.sites Q v).degree b = 1 := by
    rw [restricted_degree_pairFaces (RawGeometry.normalized raw), pairFaces_swap]
    exact pair_card_one_of_rim (RawGeometry.normalized raw) hp
  have hconn := restrictedLink_connected raw hall (RawGeometry.cycleSiteIndex_mem raw j)
  obtain ⟨b', hab', hb', hother⟩ := FiniteLinkMaxDegree.endpoint_pair
    (restrictedLink raw.sites Q v) hconn
    (restricted_degree_le_two (RawGeometry.normalized raw) Q v) a hda
  have hbb : b = b' := by
    by_contra hne
    have hh := hother b hane.symm hne
    omega
  have hey := rim_endpoints (RawGeometry.normalized raw) hy
  let y' : CentralPatchLink.Neighbor raw.sites Q v := ⟨y, hey.2.2, hey.2.1⟩
  have hdy : (restrictedLink raw.sites Q v).degree y' = 1 := by
    rw [restricted_degree_pairFaces (RawGeometry.normalized raw)]
    exact pair_card_one_of_rim (RawGeometry.normalized raw) hy
  by_cases hya : y' = a
  · exact congrArg Subtype.val hya
  have hyb : y' = b' := by
    by_contra hn
    have hh := hother y' hya hn
    omega
  have hyb' : y = raw.cycleSiteIndex jp := congrArg Subtype.val (hyb.trans hbb.symm)
  exact False.elim (rim_no_reverse hp (by simpa only [hyb'] using hy))

theorem rim_complete {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I) :
    rim raw.sites (interiorSites raw.sites) = (RawGeometry.cycle raw).edges := by
  apply Finset.Subset.antisymm ?_ (RawGeometry.cycle raw).edges_subset
  rintro ⟨x, y⟩ hxy
  have hx := (rim_endpoints (RawGeometry.normalized raw) hxy).1
  obtain ⟨j, rfl⟩ := RawGeometry.cycleSiteIndex_surjective raw hall x hx
  have hy := rim_successor_unique raw hall j hxy
  apply Finset.mem_image.mpr
  refine ⟨j, Finset.mem_univ _, ?_⟩
  change (raw.cycleSiteIndex j, raw.cycleSiteIndex (finRotate raw.k j)) =
    (raw.cycleSiteIndex j, y)
  rw [← RawGeometry.next_eq_rotate raw j, hy]

private theorem step_delta {m : ℕ} (a b u v : Fin m) (hab : a ≠ b) :
    stepCoefficient a b u v =
      (if (a, b) = (u, v) then (1 : ℤ) else 0) -
      (if (a, b) = (v, u) then (1 : ℤ) else 0) := by
  by_cases h₁ : a = u ∧ b = v
  · have h₂ : ¬ (a = v ∧ b = u) := by
      intro h
      exact hab (h₁.1.trans h.2.symm)
    simp only [stepCoefficient, Prod.mk.injEq, ite_eq_left h₁, ite_eq_right h₂]
    norm_num
  · by_cases h₂ : a = v ∧ b = u
    · simp only [stepCoefficient, Prod.mk.injEq, ite_eq_right h₁, ite_eq_left h₂]
      norm_num
    · simp only [stepCoefficient, Prod.mk.injEq, ite_eq_right h₁, ite_eq_right h₂]
      norm_num

theorem cycle_coefficient {ρ : ℝ} (raw : RawCircle ρ)
    (u v : Fin (raw.B + raw.I)) :
    raw.cycleCoefficient u v =
      (if (u, v) ∈ (RawGeometry.cycle raw).edges then (1 : ℤ) else 0) -
      (if (v, u) ∈ (RawGeometry.cycle raw).edges then (1 : ℤ) else 0) := by
  let c := RawGeometry.cycle raw
  have hsum : raw.cycleCoefficient u v =
      ∑ e ∈ c.edges, ((if e = (u, v) then (1 : ℤ) else 0) -
        (if e = (v, u) then (1 : ℤ) else 0)) := by
    rw [SimpleCycle.edges, Finset.sum_image c.edge_map_injective.injOn]
    apply Finset.sum_congr rfl
    intro j hj
    change stepCoefficient (raw.cycleSiteIndex j) (raw.cycleSiteIndex (raw.next j)) u v =
      (if (raw.cycleSiteIndex j, raw.cycleSiteIndex (finRotate raw.k j)) = (u, v)
        then (1 : ℤ) else 0) -
      (if (raw.cycleSiteIndex j, raw.cycleSiteIndex (finRotate raw.k j)) = (v, u)
        then (1 : ℤ) else 0)
    rw [← RawGeometry.next_eq_rotate raw j]
    exact step_delta _ _ _ _
      (rim_endpoints (RawGeometry.normalized raw) (RawGeometry.cycle_edge_rim raw j)).2.2.1
  rw [hsum, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', c]

theorem inner_chain {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I)
    (u v : Fin (raw.B + raw.I)) :
    (∑ f ∈ innerFaces raw.faces, ccwFaceCoefficient raw.sites f u v) =
      raw.cycleCoefficient u v := by
  have hu := congrArg
    (fun s : Finset (Fin (raw.B + raw.I) × Fin (raw.B + raw.I)) => (u, v) ∈ s)
    (rim_complete raw hall)
  have hv := congrArg
    (fun s : Finset (Fin (raw.B + raw.I) × Fin (raw.B + raw.I)) => (v, u) ∈ s)
    (rim_complete raw hall)
  rw [RawGeometry.inner_coefficient, cycle_coefficient]
  simp only [hu, hv]

theorem edgeCount_canonical {ρ : ℝ} (raw : RawCircle ρ)
    {a b : Fin (raw.B + raw.I)} (hab : a ≠ b) :
    edgeCount (innerFaces raw.faces) (canonicalEdge a b) =
      (pairFaces raw.sites (interiorSites raw.sites) a b).card := by
  rw [RawGeometry.faces_eq raw, FaceTable.innerFaces_image (RawGeometry.interior_iff raw)]
  unfold edgeCount
  rw [Finset.filter_image, Finset.card_image_of_injective _ FaceTable.triple_injective]
  congr 1
  ext f
  simp only [Finset.mem_filter, pairFaces,
    FaceTable.canonicalEdge_mem_faceEdges (FaceTable.triple_ordered f) hab,
    FaceTable.triple_vertices]

theorem cycleEdge_iff {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I)
    (a b : Fin (raw.B + raw.I)) :
    canonicalEdge a b ∈ raw.cycleEdges ↔
      (a, b) ∈ rim raw.sites (interiorSites raw.sites) ∨
      (b, a) ∈ rim raw.sites (interiorSites raw.sites) := by
  have hedges : (RawGeometry.cycle raw).edges =
      Finset.univ.image (fun j : Fin raw.k =>
        (raw.cycleSiteIndex j, raw.cycleSiteIndex (raw.next j))) := by
    change Finset.univ.image (fun j : Fin raw.k =>
      (raw.cycleSiteIndex j, raw.cycleSiteIndex (finRotate raw.k j))) = _
    apply Finset.image_congr
    intro j _hj
    dsimp only
    rw [RawGeometry.next_eq_rotate raw j]
  have hmem (x y : Fin (raw.B + raw.I)) :
      (x, y) ∈ rim raw.sites (interiorSites raw.sites) ↔
        ∃ j : Fin raw.k, raw.cycleSiteIndex j = x ∧
          raw.cycleSiteIndex (raw.next j) = y := by
    have h := congrArg
      (fun s : Finset (Fin (raw.B + raw.I) × Fin (raw.B + raw.I)) => (x, y) ∈ s)
      (rim_complete raw hall)
    rw [h, hedges]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  rw [hmem a b, hmem b a]
  simp only [RawCircle.cycleEdges, Finset.mem_image, Finset.mem_univ, true_and,
    FaceTable.canonicalEdge_eq_iff]
  aesop

theorem inner_boundary_counts {ρ : ℝ} (raw : RawCircle ρ) :
    ∀ e ∈ raw.cycleEdges, edgeCount (innerFaces raw.faces) e = 1 := by
  intro e he
  obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp he
  have hrim := RawGeometry.cycle_edge_rim raw j
  rw [edgeCount_canonical raw
    (rim_endpoints (RawGeometry.normalized raw) hrim).2.2.1]
  exact pair_card_one_of_rim (RawGeometry.normalized raw) hrim

private theorem canonical_lt {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    (canonicalEdge a b).1 < (canonicalEdge a b).2 := by
  unfold canonicalEdge
  split_ifs with h
  · exact lt_of_le_of_ne h hab
  · exact lt_of_not_ge h

private theorem face_edge_lt {m : ℕ} {f : Face m} (hf : orderedFace f)
    {e : Model.Edge m} (he : e ∈ faceEdges f) : e.1 < e.2 := by
  simp only [faceEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact canonical_lt (ne_of_lt hf.1)
  · exact canonical_lt (ne_of_lt hf.2)
  · exact canonical_lt (ne_of_gt (hf.1.trans hf.2))

theorem inner_other_counts {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I) :
    ∀ e, e ∉ raw.cycleEdges → edgeCount (innerFaces raw.faces) e = 0 ∨
      edgeCount (innerFaces raw.faces) e = 2 := by
  intro e he
  by_cases hz : edgeCount (innerFaces raw.faces) e = 0
  · exact Or.inl hz
  right
  have hpos : 0 < edgeCount (innerFaces raw.faces) e := Nat.pos_of_ne_zero hz
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
  have hf' := Finset.mem_filter.mp hf
  have hface : f ∈ raw.faces := (Finset.mem_filter.mp hf'.1).1
  have hlt := face_edge_lt (raw.faces_ordered f hface) hf'.2
  have heq : canonicalEdge e.1 e.2 = e := by
    simp only [canonicalEdge, ite_eq_left hlt.le, Prod.mk.eta]
  rw [← heq, edgeCount_canonical raw (ne_of_lt hlt)]
  have hnot : ¬ ((e.1, e.2) ∈ rim raw.sites (interiorSites raw.sites) ∨
      (e.2, e.1) ∈ rim raw.sites (interiorSites raw.sites)) := by
    intro hrim
    exact he (heq ▸ (cycleEdge_iff raw hall e.1 e.2).mpr hrim)
  have hcard := pair_card_le_two (RawGeometry.normalized raw)
    (interiorSites raw.sites) (ne_of_lt hlt)
  have hne0 : (pairFaces raw.sites (interiorSites raw.sites) e.1 e.2).card ≠ 0 := by
    intro hzero
    apply hz
    rw [← heq, edgeCount_canonical raw (ne_of_lt hlt), hzero]
  have hne1 : (pairFaces raw.sites (interiorSites raw.sites) e.1 e.2).card ≠ 1 := by
    intro hone
    exact hnot ((pair_card_one_iff_rim (RawGeometry.normalized raw) (ne_of_lt hlt)).mp hone)
  omega

end
end DiskCovering.N19.Classification.InnerTopology
