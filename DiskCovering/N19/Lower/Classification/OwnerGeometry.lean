module

public import DiskCovering.N19.Lower.Classification.ExtendedPatch

@[expose] public section

/-! The actual BII fan of one boundary owner.  All its inner edges occur
on the complete spanning III rim, and its original face link is connected.
These are consequences of same-label Voronoi filling and edge incidence. -/

namespace DiskCovering.N19.Lower.Classification.OwnerGeometry

open DiskCovering.N19.Lower.Classification.Model Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.CentralPatch.CentralPatchLink Geometry.CentralPatch.CentralPatchBoundary
open Geometry.CentralPatch.CentralPatchIncidence Geometry.UnitDiskVoronoi.VoronoiCycleFilling Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open scoped Classical BigOperators
noncomputable section

theorem boundary_not_interior {ρ : ℝ} (raw : RawCircle ρ) (o : Fin raw.B) :
    boundaryIndex raw.B raw.I o ∉ interiorSites raw.sites := by
  rw [DiskCovering.N19.Lower.Classification.RawGeometry.interior_iff raw]
  change ¬ raw.B ≤ o.val
  omega

theorem support_face {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    ∃ f : VoronoiFace raw.sites,
      f.val = {boundaryIndex raw.B raw.I (raw.supportOwner j),
        raw.cycleSiteIndex j, raw.cycleSiteIndex (raw.next j)} := by
  have hf := raw.support_face j
  rw [DiskCovering.N19.Lower.Classification.RawGeometry.faces_eq raw] at hf
  obtain ⟨f, _hf, hft⟩ := Finset.mem_image.mp hf
  refine ⟨f, ?_⟩
  have he := congrArg faceVertices hft
  rw [DiskCovering.N19.Lower.Classification.FaceTable.triple_vertices, DiskCovering.N19.Lower.Classification.FaceTable.canonicalFace_vertices] at he
  exact he

theorem pair_nonempty {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I)
    {a b : Fin (raw.B + raw.I)}
    (ha : a ∈ interiorSites raw.sites) (hb : b ∈ interiorSites raw.sites)
    (hab : VoronoiAdjacent raw.sites a b) :
    (pairFaces raw.sites (interiorSites raw.sites) a b).Nonempty := by
  obtain ⟨j, rfl⟩ := DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_surjective raw hall a ha
  have he := DiskCovering.N19.Lower.Classification.RawGeometry.cycle_edge_rim raw j
  have hend := rim_endpoints (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) he
  let t : Geometry.CentralPatch.CentralPatchLink.Neighbor raw.sites (interiorSites raw.sites)
      (raw.cycleSiteIndex j) := ⟨b, hab, hb⟩
  let s : Geometry.CentralPatch.CentralPatchLink.Neighbor raw.sites (interiorSites raw.sites)
      (raw.cycleSiteIndex j) :=
    ⟨raw.cycleSiteIndex (raw.next j), hend.2.2, hend.2.1⟩
  have hpos : 0 < (restrictedLink raw.sites (interiorSites raw.sites)
      (raw.cycleSiteIndex j)).degree t := by
    by_cases hts : t = s
    · rw [hts, restricted_degree_pairFaces (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw)]
      change 0 < (pairFaces raw.sites (interiorSites raw.sites)
        (raw.cycleSiteIndex j) (raw.cycleSiteIndex (raw.next j))).card
      rw [pair_card_one_of_rim (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) he]
      decide
    · exact Geometry.FiniteComplex.FiniteLinkMaxDegree.degree_pos_of_connected _
        (DiskCovering.N19.Lower.Classification.InnerTopology.restrictedLink_connected raw hall (DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_mem raw j))
        t s hts
  rw [restricted_degree_pairFaces (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw)] at hpos
  exact Finset.card_pos.mp hpos

theorem mixed_pair_rim {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I)
    {o a b : Fin (raw.B + raw.I)} (ho : o ∉ interiorSites raw.sites)
    (ha : a ∈ interiorSites raw.sites) (hb : b ∈ interiorSites raw.sites)
    (hab : a ≠ b) (f : VoronoiFace raw.sites)
    (hof : o ∈ f.val) (haf : a ∈ f.val) (hbf : b ∈ f.val) :
    (a, b) ∈ rim raw.sites (interiorSites raw.sites) ∨
      (b, a) ∈ rim raw.sites (interiorSites raw.sites) := by
  have hadj : VoronoiAdjacent raw.sites a b := ⟨hab, f.witness,
    f.witness_mem (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw).no_three_collinear _ haf,
    f.witness_mem (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw).no_three_collinear _ hbf⟩
  have hpos := Finset.card_pos.mpr (pair_nonempty raw hall ha hb hadj)
  let e := edgeOfAdjacent hadj
  let T := Finset.univ.filter (fun g : VoronoiFace raw.sites => touch g e)
  have hT : T.card ≤ 2 := touching_faces_card_le_two (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) e
  have hfnot : f ∉ pairFaces raw.sites (interiorSites raw.sites) a b := by
    intro hh
    exact ho ((mem_pairFaces.mp hh).1 hof)
  have hsub : insert f (pairFaces raw.sites (interiorSites raw.sites) a b) ⊆ T := by
    intro g hg
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hg with rfl | hg
    · simpa [touch, e, edgeOfAdjacent, Finset.insert_subset_iff,
        Finset.singleton_subset_iff] using And.intro haf hbf
    · have hh := mem_pairFaces.mp hg
      simpa [touch, e, edgeOfAdjacent, Finset.insert_subset_iff,
        Finset.singleton_subset_iff] using hh.2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hfnot] at hc
  apply (pair_card_one_iff_rim (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) hab).mp
  omega

theorem outside_face_unique {ρ : ℝ} (raw : RawCircle ρ)
    {a b : Fin (raw.B + raw.I)}
    (he : (a, b) ∈ rim raw.sites (interiorSites raw.sites))
    (f g : VoronoiFace raw.sites)
    (hf : ¬ f.val ⊆ interiorSites raw.sites) (hg : ¬ g.val ⊆ interiorSites raw.sites)
    (haf : a ∈ f.val) (hbf : b ∈ f.val) (hag : a ∈ g.val) (hbg : b ∈ g.val) : f = g := by
  obtain ⟨t, ht, hte⟩ := rim_inside_face he
  have hab := (rim_endpoints (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) he).2.2.1
  have reverse (q : VoronoiFace raw.sites) (hq : ¬ q.val ⊆ interiorSites raw.sites)
      (haq : a ∈ q.val) (hbq : b ∈ q.val) :
      (b, a) ∈ directedEdges (positiveTriangle q) := by
    rcases (directed_or_swap_iff (siteGraph raw.sites) (positiveTriangle q)
      (positiveTriangle_valid (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) q) a b).mpr
      ⟨hab, by simpa only [positiveTriangle_vertices] using haq,
        by simpa only [positiveTriangle_vertices] using hbq⟩ with hqe | hqe
    · have heq := directed_edge_unique (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) q t (a, b) hqe hte
      exact False.elim (hq (heq.symm ▸ ht))
    · exact hqe
  exact directed_edge_unique (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw) f g (b, a)
    (reverse f hf haf hbf) (reverse g hg hag hbg)

theorem mixed_face_support {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I)
    (o : Fin raw.B) {a b : Fin (raw.B + raw.I)}
    (ha : a ∈ interiorSites raw.sites) (hb : b ∈ interiorSites raw.sites)
    (hab : a ≠ b) (f : VoronoiFace raw.sites)
    (hof : boundaryIndex raw.B raw.I o ∈ f.val) (haf : a ∈ f.val) (hbf : b ∈ f.val) :
    ∃ j : Fin raw.k, raw.supportOwner j = o ∧
      ((raw.cycleSiteIndex j = a ∧ raw.cycleSiteIndex (raw.next j) = b) ∨
        (raw.cycleSiteIndex j = b ∧ raw.cycleSiteIndex (raw.next j) = a)) := by
  have hrim := mixed_pair_rim raw hall (boundary_not_interior raw o) ha hb hab f hof haf hbf
  have hchoose (x y : Fin (raw.B + raw.I))
      (hx : x ∈ interiorSites raw.sites) (hy : y ∈ interiorSites raw.sites)
      (hxf : x ∈ f.val) (hyf : y ∈ f.val)
      (hxy : (x, y) ∈ rim raw.sites (interiorSites raw.sites)) :
      ∃ j : Fin raw.k, raw.supportOwner j = o ∧
        raw.cycleSiteIndex j = x ∧ raw.cycleSiteIndex (raw.next j) = y := by
    have hmem := hxy
    rw [DiskCovering.N19.Lower.Classification.InnerTopology.rim_complete raw hall] at hmem
    obtain ⟨j, _hj, hj⟩ := Finset.mem_image.mp hmem
    have hjx : raw.cycleSiteIndex j = x := congrArg Prod.fst hj
    have hjy : raw.cycleSiteIndex (raw.next j) = y := by
      rw [DiskCovering.N19.Lower.Classification.RawGeometry.next_eq_rotate raw j]
      exact congrArg Prod.snd hj
    obtain ⟨g, hgval⟩ := support_face raw j
    have hfg : f = g := by
      apply outside_face_unique raw hxy f g
      · exact fun hh => boundary_not_interior raw o (hh hof)
      · intro hh
        exact boundary_not_interior raw (raw.supportOwner j)
          (hh (by rw [hgval]; simp))
      · exact hxf
      · exact hyf
      · rw [hgval, hjx, hjy]; simp
      · rw [hgval, hjx, hjy]; simp
    have hm : boundaryIndex raw.B raw.I o ∈
        ({boundaryIndex raw.B raw.I (raw.supportOwner j), x, y} : Finset _) := by
      rw [← hjx, ← hjy, ← hgval, ← hfg]
      exact hof
    have hox : boundaryIndex raw.B raw.I o ≠ x :=
      fun he => boundary_not_interior raw o (he.symm ▸ hx)
    have hoy : boundaryIndex raw.B raw.I o ≠ y :=
      fun he => boundary_not_interior raw o (he.symm ▸ hy)
    simp only [Finset.mem_insert, Finset.mem_singleton, hox, hoy, or_false] at hm
    have hoEq : raw.supportOwner j = o := by
      apply Fin.ext
      exact (congrArg Fin.val hm).symm
    exact ⟨j, hoEq, hjx, hjy⟩
  rcases hrim with hrim | hrim
  · obtain ⟨j, hjo, hj⟩ := hchoose a b ha hb haf hbf hrim
    exact ⟨j, hjo, Or.inl hj⟩
  · obtain ⟨j, hjo, hj⟩ := hchoose b a hb ha hbf haf hrim
    exact ⟨j, hjo, Or.inr hj⟩

def ownerPatch {ρ : ℝ} (raw : RawCircle ρ) (o : Fin raw.B) : Finset (Fin (raw.B + raw.I)) :=
  insert (boundaryIndex raw.B raw.I o) (interiorSites raw.sites)

theorem owner_link_reachable {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I)
    (o : Fin raw.B) {a b : Fin (raw.B + raw.I)}
    (ha : a ∈ interiorSites raw.sites) (hb : b ∈ interiorSites raw.sites)
    (hva : VoronoiAdjacent raw.sites (boundaryIndex raw.B raw.I o) a)
    (hvb : VoronoiAdjacent raw.sites (boundaryIndex raw.B raw.I o) b) :
    (link raw.sites (ownerPatch raw o) (boundaryIndex raw.B raw.I o)).Reachable a b := by
  obtain ⟨p, hp⟩ := DiskCovering.N19.Lower.Classification.RawGeometry.interior_walk raw hall ha hb
  apply DiskCovering.N19.Lower.Classification.ExtendedPatch.link_reachable_of_avoiding_path (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw)
    (ownerPatch raw o) (Finset.subset_insert _ _)
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
    hva hvb p
  · intro z hz
    exact Finset.mem_insert_of_mem (hp z hz)
  · intro hv
    exact boundary_not_interior raw o (hp _ hv)

theorem owner_link_edge {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I)
    (o : Fin raw.B) {a b : Fin (raw.B + raw.I)}
    (hab : (link raw.sites (ownerPatch raw o) (boundaryIndex raw.B raw.I o)).Adj a b) :
    ∃ j : Fin raw.k, raw.supportOwner j = o ∧
      ((raw.cycleSiteIndex j = a ∧ raw.cycleSiteIndex (raw.next j) = b) ∨
        (raw.cycleSiteIndex j = b ∧ raw.cycleSiteIndex (raw.next j) = a)) := by
  obtain ⟨hne, hao, hbo, f, hof, haf, hbf, hfQ⟩ := hab
  have ha : a ∈ interiorSites raw.sites := by
    have hh := hfQ haf
    exact (Finset.mem_insert.mp hh).resolve_left hao
  have hb : b ∈ interiorSites raw.sites := by
    have hh := hfQ hbf
    exact (Finset.mem_insert.mp hh).resolve_left hbo
  exact mixed_face_support raw hall o ha hb hne f hof haf hbf

end
end DiskCovering.N19.Lower.Classification.OwnerGeometry
