module

public import DiskCovering.Geometry.CentralPatch.CentralPatchFacePropagation
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryBalanced

@[expose] public section

/-! The computed central rim is balanced, nonempty, and has precisely the
actual block-shell labels as its incident vertices. -/

namespace DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

open DiskCovering.Geometry.UnitDiskVoronoi Radial.RadialNormalization UnitDiskVoronoi.VoronoiInteriorLink UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchLink DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open UnitDiskVoronoi.VoronoiCycleFilling FiniteComplex.FiniteBoundaryIntegral FiniteComplex.FiniteDirectedCycles
open scoped Classical
noncomputable section

theorem positive_edges_balanced {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) :
    Balanced (directedEdges (positiveTriangle f)) := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid h f
  have hab : t.a ≠ t.b := ht.1.1
  have hbc : t.b ≠ t.c := ht.2.1.1
  have hca : t.c ≠ t.a := ht.2.2.1
  intro v
  change (outgoing (directedEdges t) v).card = (incoming (directedEdges t) v).card
  by_cases hva : v = t.a
  · subst v
    simp [outgoing, incoming, directedEdges, Finset.filter_insert, Finset.filter_singleton, hca,
      hab.symm]
  by_cases hvb : v = t.b
  · subst v
    simp [outgoing, incoming, directedEdges, Finset.filter_insert, Finset.filter_singleton, hab,
      hbc.symm]
  by_cases hvc : v = t.c
  · subst v
    simp [outgoing, incoming, directedEdges, Finset.filter_insert, Finset.filter_singleton, hbc,
      hca.symm]
  simp [outgoing, incoming, directedEdges, Finset.filter_insert, Finset.filter_singleton,
    Ne.symm hva, Ne.symm hvb, Ne.symm hvc]

theorem rim_balanced {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (Q : Finset (Fin n)) : Balanced (rim c Q) :=
  boundaryEdges_balanced (faces c Q) (fun f => directedEdges (positiveTriangle f))
    (fun f _ => positive_edges_balanced h f)
    (fun f _ g _ e hf hg => directed_edge_unique h f g e hf hg)

theorem rim_no_reverse {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    {a b : Fin n} (he : (a, b) ∈ rim c Q) : (b, a) ∉ rim c Q := by
  intro hrev
  exact (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hrev).1

theorem rim_no_self {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n))
    (a : Fin n) : (a, a) ∉ rim c Q := by
  intro he
  exact rim_no_reverse he he

theorem rim_inside_face {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    {a b : Fin n} (he : (a, b) ∈ rim c Q) :
    ∃ f : VoronoiFace c, f.val ⊆ Q ∧ (a, b) ∈ directedEdges (positiveTriangle f) := by
  obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
  exact ⟨f, (Finset.mem_filter.mp hf).2, hef⟩

theorem rim_endpoints {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)} {a b : Fin n}
    (he : (a, b) ∈ rim c Q) : a ∈ Q ∧ b ∈ Q ∧ VoronoiAdjacent c a b := by
  obtain ⟨f, hfQ, hef⟩ := rim_inside_face he
  obtain ⟨_, _, haf, hbf, hab, _⟩ := directed_edge_owners h f hef
  exact ⟨hfQ haf, hfQ hbf, hab, f.witness,
    f.witness_mem h.no_three_collinear _ haf,
    f.witness_mem h.no_three_collinear _ hbf⟩

theorem rim_nonempty {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (hcard : 3 ≤ (originalBlock root).card) : (rim c (originalBlock root)).Nonempty := by
  obtain ⟨a, ha, hva⟩ := original_neighbor_exists root (by omega) (origin_mem root)
  obtain ⟨f, _, _, hfQ⟩ := original_edge_has_face h root hroot hdeep hcard
    (origin_mem root) ha hva
  have hF : (faces c (originalBlock root)).Nonempty :=
    ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfQ⟩⟩
  obtain ⟨e, he⟩ := free_edge h (faces c (originalBlock root)) hF
  have hp : (faces c (originalBlock root)).filter (fun f => touch f e) =
      pairFaces c (originalBlock root) e.src e.dst := by
    ext g
    simp only [Finset.mem_filter, touch_iff, pairFaces]
  rw [hp] at he
  rcases rim_of_pair_card_one h e.src_ne_dst he with he | he
  · exact ⟨(e.src, e.dst), he⟩
  · exact ⟨(e.dst, e.src), he⟩

theorem pair_card_one_shell {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    {v a : Fin n} (hv : v ∈ originalBlock root) (ha : a ∈ originalBlock root)
    (hva : VoronoiAdjacent c v a)
    (hc : (pairFaces c (originalBlock root) v a).card = 1) : v ∈ shellSites c := by
  by_contra hvD
  let a' : DiskCovering.Geometry.CentralPatch.CentralPatchLink.Neighbor c (originalBlock root) v := ⟨a, hva, ha⟩
  have ht := deep_restricted_degree_two h root hv hvD a'
  rw [restricted_degree_pairFaces h] at ht
  change (pairFaces c (originalBlock root) v a).card = 2 at ht
  omega

theorem rim_shell_endpoints {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c) {a b : Fin n}
    (he : (a, b) ∈ rim c (originalBlock root)) :
    a ∈ originalBlock root ∩ shellSites c ∧ b ∈ originalBlock root ∩ shellSites c := by
  obtain ⟨ha, hb, hab⟩ := rim_endpoints h he
  have hc := pair_card_one_of_rim h he
  have hca : a ∈ shellSites c := pair_card_one_shell h root ha hb hab hc
  have hcb : b ∈ shellSites c := pair_card_one_shell h root hb ha
    (SimpleGraph.Adj.symm (G := siteGraph c) hab) (by rw [pairFaces_swap]; exact hc)
  exact ⟨Finset.mem_inter.mpr ⟨ha, hca⟩, Finset.mem_inter.mpr ⟨hb, hcb⟩⟩

theorem shell_incident_rim {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (hcard : 3 ≤ (originalBlock root).card)
    {v : Fin n} (hv : v ∈ originalBlock root) (hvS : v ∈ shellSites c) :
    ∃ a, (v, a) ∈ rim c (originalBlock root) ∨ (a, v) ∈ rim c (originalBlock root) := by
  obtain ⟨a, ha⟩ := shell_restricted_endpoint h root hroot hdeep hcard hv hvS
  rw [restricted_degree_pairFaces h] at ha
  exact ⟨a.val, rim_of_pair_card_one h a.property.1.1 ha⟩


end
end DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
