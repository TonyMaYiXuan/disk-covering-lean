module

public import DiskCovering.Geometry.CentralPatch.CentralPatchLink
public import DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkMaxDegree

@[expose] public section

/-!
The actual restricted links have degree at most two.  A deep vertex keeps
its entire link; a shell vertex loses a genuine outer neighbour.  Its
connected restricted link is consequently a path with exactly two ends.
-/

namespace DiskCovering.Geometry.CentralPatch.CentralPatchLink

open DiskCovering.Geometry.UnitDiskVoronoi Radial.RadialNormalization UnitDiskVoronoi.VoronoiInteriorLink UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open FiniteComplex.FiniteLinkEuler
open scoped Classical
noncomputable section

abbrev Face {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) :=
  {f : VoronoiFace c // f.val ⊆ Q}

theorem link_eq_triangleLink {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n))
    (v : Fin n) : link c Q v =
      triangleLinkGraph (fun f : Face c Q => faceTriangle f.val) v := by
  ext x y
  change (x ≠ y ∧ x ≠ v ∧ y ≠ v ∧
    ∃ f : VoronoiFace c, v ∈ f.val ∧ x ∈ f.val ∧ y ∈ f.val ∧ f.val ⊆ Q) ↔ _
  simp only [triangleLinkGraph, faceTriangle_vertices]
  constructor
  · rintro ⟨hxy, hx, hy, f, hvf, hxf, hyf, hfQ⟩
    exact ⟨hxy, hx, hy, ⟨f, hfQ⟩, hvf, hxf, hyf⟩
  · rintro ⟨hxy, hx, hy, f, hvf, hxf, hyf⟩
    exact ⟨hxy, hx, hy, f.val, hvf, hxf, hyf, f.property⟩

theorem restricted_degree_pairFaces {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (Q : Finset (Fin n)) (v : Fin n)
    (a : Neighbor c Q v) :
    (restrictedLink c Q v).degree a = (pairFaces c Q v a.val).card := by
  have hdeg : (restrictedLink c Q v).degree a = (link c Q v).degree a.val := by
    apply SimpleGraph.degree_induce_of_neighborSet_subset
    intro b hb
    exact (link_endpoints h hb).2
  rw [hdeg, link_eq_triangleLink]
  rw [triangleLink_degree (fun f : Face c Q => faceTriangle f.val)
    (siteGraph c) v a.val a.property.1.1
    (fun f => faceTriangle_valid h f.val)
    (fun f g he => Subtype.ext (faceTriangle_unique f.val g.val he))]
  let S : Finset (Face c Q) := Finset.univ.filter
    (fun f => v ∈ (faceTriangle f.val).vertices ∧ a.val ∈ (faceTriangle f.val).vertices)
  have himage : S.image Subtype.val = pairFaces c Q v a.val := by
    ext f
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, faceTriangle_vertices, mem_pairFaces]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.property, hg⟩
    · rintro ⟨hfQ, hvf, haf⟩
      exact ⟨⟨f, hfQ⟩, ⟨hvf, haf⟩, rfl⟩
  change S.card = _
  rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective]

theorem restricted_degree_le_two {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (Q : Finset (Fin n)) (v : Fin n)
    (a : Neighbor c Q v) : (restrictedLink c Q v).degree a ≤ 2 := by
  rw [restricted_degree_pairFaces h]
  exact pair_card_le_two h Q a.property.1.1

theorem original_neighbor_exists {n : ℕ} {c : Fin n → Point}
    (root : InteriorVertex c) (hcard : 2 ≤ (originalBlock root).card)
    {v : Fin n} (hv : v ∈ originalBlock root) :
    ∃ a ∈ originalBlock root, VoronoiAdjacent c v a := by
  have hex : ∃ w ∈ originalBlock root, w ≠ v := by
    by_contra! hn
    have hsub : originalBlock root ⊆ {v} := by
      intro w hw
      simpa using hn w hw
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hc
    omega
  obtain ⟨w, hw, hwv⟩ := hex
  obtain ⟨p⟩ := (DiskCovering.Geometry.CentralPatch.CentralBlockGraph.connected root).preconnected ⟨v, hv⟩ ⟨w, hw⟩
  obtain ⟨t, hvt, q, hp⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne
    (fun he => hwv (congrArg Subtype.val he).symm) p
  exact ⟨t.val, t.property, hvt⟩

theorem original_restricted_link_connected {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (hcard : 2 ≤ (originalBlock root).card)
    {v : Fin n} (hv : v ∈ originalBlock root) :
    (restrictedLink c (originalBlock root) v).Connected := by
  obtain ⟨a, ha, hva⟩ := original_neighbor_exists root hcard hv
  exact restrictedLink_connected h root hroot hdeep hv ⟨⟨a, hva, ha⟩⟩

theorem original_restricted_degree_pos {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (hcard : 3 ≤ (originalBlock root).card)
    {v : Fin n} (hv : v ∈ originalBlock root)
    (a : Neighbor c (originalBlock root) v) :
    0 < (restrictedLink c (originalBlock root) v).degree a := by
  obtain ⟨b, hb, hba, hvb⟩ := another_original_neighbor h root hroot hcard
    hv a.property.2 a.property.1
  exact FiniteComplex.FiniteLinkMaxDegree.degree_pos_of_connected _
    (original_restricted_link_connected h root hroot hdeep (by omega) hv)
    a ⟨b, hvb, hb⟩ (fun he => hba (congrArg Subtype.val he).symm)

theorem shell_restricted_endpoint {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (hcard : 3 ≤ (originalBlock root).card)
    {v : Fin n} (hv : v ∈ originalBlock root) (hvS : v ∈ shellSites c) :
    ∃ a : Neighbor c (originalBlock root) v,
      (restrictedLink c (originalBlock root) v).degree a = 1 := by
  let Q := originalBlock root
  have hvI := originalBlock_subset root hv
  obtain ⟨o, ho, hvo⟩ := (Finset.mem_filter.mp hvS).2
  obtain ⟨a, ha, hva⟩ := original_neighbor_exists root (by omega) hv
  let S : Finset (UnitDiskVoronoi.VoronoiInteriorLink.Neighbor c v) :=
    Finset.univ.filter (fun j => j.val ∈ Q)
  have haS : (⟨a, hva⟩ : UnitDiskVoronoi.VoronoiInteriorLink.Neighbor c v) ∈ S := by
    simpa [S, Q] using ha
  have hoS : (⟨o, hvo⟩ : UnitDiskVoronoi.VoronoiInteriorLink.Neighbor c v) ∉ S := by
    intro hh
    have hoQ : o ∈ Q := (Finset.mem_filter.mp hh).2
    exact (mem_interiorSites.mp (originalBlock_subset root hoQ)) ho
  obtain ⟨x, hxS, y, hyS, hxy⟩ := FiniteComplex.FiniteLinkMaxDegree.exists_cross_edge
    (activeLink c v) (activeLink_connected h (mem_interiorSites.mp hvI)) S haS hoS
  have hxQ : x.val ∈ Q := (Finset.mem_filter.mp hxS).2
  have hyQ : y.val ∉ Q := by simpa [S] using hyS
  obtain ⟨_, f, hvf, hxf, hyf⟩ := (activeLink_adj_iff x y).mp hxy
  let x' : Neighbor c Q v := ⟨x.val, x.property, hxQ⟩
  let T : Finset (VoronoiFace c) :=
    Finset.univ.filter (fun g => v ∈ g.val ∧ x.val ∈ g.val)
  have hfnot : f ∉ pairFaces c Q v x.val := by
    intro hh
    exact hyQ ((mem_pairFaces.mp hh).1 hyf)
  have hsub : insert f (pairFaces c Q v x.val) ⊆ T := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf, hxf⟩
    · have hh := mem_pairFaces.mp hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hfnot] at hc
  have hT : T.card = 2 := interior_pair_faces_card h (mem_interiorSites.mp hvI) x.property
  rw [hT] at hc
  have hp := original_restricted_degree_pos h root hroot hdeep hcard hv x'
  have hd := restricted_degree_pairFaces h Q v x'
  refine ⟨x', ?_⟩
  change (restrictedLink c Q v).degree x' = 1
  change 0 < (restrictedLink c Q v).degree x' at hp
  change (restrictedLink c Q v).degree x' = (pairFaces c Q v x.val).card at hd
  omega

theorem shell_endpoint_card_two {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (hcard : 3 ≤ (originalBlock root).card)
    {v : Fin n} (hv : v ∈ originalBlock root) (hvS : v ∈ shellSites c) :
    (Finset.univ.filter (fun a : Neighbor c (originalBlock root) v =>
      (restrictedLink c (originalBlock root) v).degree a = 1)).card = 2 :=
  FiniteComplex.FiniteLinkMaxDegree.endpoint_card_two _
    (original_restricted_link_connected h root hroot hdeep (by omega) hv)
    (restricted_degree_le_two h (originalBlock root) v)
    (shell_restricted_endpoint h root hroot hdeep hcard hv hvS)

theorem deep_face_subset {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    {v : Fin n} (hv : v ∈ originalBlock root) (hvD : v ∉ shellSites c)
    (f : VoronoiFace c) (hvf : v ∈ f.val) : f.val ⊆ originalBlock root := by
  intro j hj
  by_cases hjv : j = v
  · exact hjv.symm ▸ hv
  exact block_deep_neighbors root (deep_bypass h) hv hvD
    ⟨Ne.symm hjv, f.witness, f.witness_mem h.no_three_collinear _ hvf,
      f.witness_mem h.no_three_collinear _ hj⟩

theorem deep_restricted_degree_two {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    {v : Fin n} (hv : v ∈ originalBlock root) (hvD : v ∉ shellSites c)
    (a : Neighbor c (originalBlock root) v) :
    (restrictedLink c (originalBlock root) v).degree a = 2 := by
  rw [restricted_degree_pairFaces h]
  have he : pairFaces c (originalBlock root) v a.val = Finset.univ.filter
      (fun f : VoronoiFace c => v ∈ f.val ∧ a.val ∈ f.val) := by
    ext f
    simp only [mem_pairFaces, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun hh => hh.2
    · intro hh
      exact ⟨deep_face_subset h root hv hvD f hh.1, hh⟩
  rw [he]
  exact interior_pair_faces_card h
    (mem_interiorSites.mp (originalBlock_subset root hv)) a.property.1


end
end DiskCovering.Geometry.CentralPatch.CentralPatchLink
