module

public import DiskCovering.N12.Lower.Classification.FaceList

@[expose] public section

/-!
# From the actual diagram to the finite legal-disk predicate

Every field of `LegalDisk` is proved for the literal list `faceRows`.
The list is not assumed legal, and membership in the six topology tables
is not a premise.  The two bijections retained in the preceding files
transport the same vertices, actual faces, and their incident rods.
-/

namespace DiskCovering.N12.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi
open Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.FiniteComplex.FiniteLinkEuler

noncomputable section

private theorem connected_of_surjective_map {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (f : W → V)
    (hs : Function.Surjective f)
    (ha : ∀ x y, H.Adj x y → G.Adj (f x) (f y))
    (hc : H.Connected) : G.Connected := by
  obtain ⟨w⟩ := hc.nonempty
  let : Nonempty V := ⟨f w⟩
  refine ⟨?_⟩
  intro u v
  obtain ⟨x, rfl⟩ := hs u
  obtain ⟨y, rfl⟩ := hs v
  have hr := hc.preconnected x y
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr ⊢
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hbc hadj ih => exact ih.tail (ha b c hadj)

private theorem inter_card_two {V : Type*} [DecidableEq V]
    {s t : Finset V} (hs : s.card = 3) (ht : t.card = 3) (hne : s ≠ t)
    {a b : V} (hab : a ≠ b) (has : a ∈ s) (hat : a ∈ t)
    (hbs : b ∈ s) (hbt : b ∈ t) : (s ∩ t).card = 2 := by
  have hlo : 1 < (s ∩ t).card :=
    Finset.one_lt_card.mpr ⟨a, Finset.mem_inter.mpr ⟨has,hat⟩,
      b, Finset.mem_inter.mpr ⟨hbs,hbt⟩, hab⟩
  have hup : (s ∩ t).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans hs.le
  have hnot : (s ∩ t).card ≠ 3 := by
    intro heq
    have hs' : s ∩ t = s := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_left (by rw [hs, heq])
    have ht' : s ∩ t = t := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_right (by rw [ht, heq])
    exact hne (hs'.symm.trans ht')
  omega

namespace ActualCoverData
open Geometry.Basic (length)

variable {target arcCap : ℝ} (D : ActualCoverData target arcCap)

theorem faceRows_all_vertices (ht : target ≤ 4/11) (v : Fin (D.B+D.I)) :
    ∃ k : Fin D.faceRows.length, containsVertex D.faceRows k v.val := by
  have hm : 2 ≤ D.N := by
    have hB : 9 ≤ D.B := D.boundary_ge_nine
    have hN : D.B < D.N := D.boundary_lt_sites
    omega
  obtain ⟨f, hf⟩ := (D.diagram ht).actualLink_vertex_has_face hm
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three (D.labels v)
  refine ⟨D.faceSlot.symm f, (D.containsVertex_iff _ v).2 ?_⟩
  simpa only [Equiv.apply_symm_apply, f.linkTriangle_vertices] using hf

theorem siteAdj_iff (ht : target ≤ 4/11) (u v : Fin (D.B+D.I)) :
    siteAdj (D.B+D.I) D.faceRows u v ↔
      voronoiDualGraph D.prepared.center (D.labels u) (D.labels v) := by
  constructor
  · rintro ⟨hne, k, hu, hv⟩
    let f := D.faceSlot k
    exact ⟨D.labels.injective.ne hne, f.witness,
      f.witness_mem D.prepared.general_position.no_three _ ((D.containsVertex_iff k u).1 hu),
      f.witness_mem D.prepared.general_position.no_three _ ((D.containsVertex_iff k v).1 hv)⟩
  · intro h
    obtain ⟨f, hu, hv⟩ := (D.diagram ht).actualLink_edge_has_face
      D.prepared.general_position.no_three D.prepared.general_position.no_four
      D.prepared.general_position.no_boundary_three (D.labels u) (D.labels v) h
    refine ⟨fun heq => h.1 (congrArg D.labels heq), D.faceSlot.symm f, ?_, ?_⟩
    · apply (D.containsVertex_iff _ u).2
      simpa only [Equiv.apply_symm_apply, f.linkTriangle_vertices] using hu
    · apply (D.containsVertex_iff _ v).2
      simpa only [Equiv.apply_symm_apply, f.linkTriangle_vertices] using hv

theorem boundaryPair_iff (u v : Fin (D.B+D.I)) (hne : u ≠ v) :
    boundaryPair D.B u.val v.val ↔
      ({D.labels u,D.labels v} : Finset (Fin D.N)) ∈ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) := by
  classical
  constructor
  · rintro ⟨hu,hv,hnext⟩
    let i : Fin D.B := ⟨u.val,hu⟩
    let j : Fin D.B := ⟨v.val,hv⟩
    have hui : D.boundaryLabel i = u := Fin.ext rfl
    have hvj : D.boundaryLabel j = v := Fin.ext rfl
    have huli : D.labels u = D.owner i := by rw [← hui, D.labels_boundary]
    have hvlj : D.labels v = D.owner j := by rw [← hvj, D.labels_boundary]
    rw [huli,hvlj]
    rcases hnext with hnext | hnext
    · have hij : D.cycle.next i = j := Fin.ext hnext
      apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_univ _, by simp only [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge, hij]; rfl⟩
    · have hji : D.cycle.next j = i := Fin.ext hnext
      apply Finset.mem_image.mpr
      refine ⟨j, Finset.mem_univ _, ?_⟩
      simp only [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge, hji, owner, Finset.pair_comm]
  · intro he
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
    have hu : D.labels u ∈ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge D.cycle) i := by rw [hi]; simp
    have hv : D.labels v ∈ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge D.cycle) i := by rw [hi]; simp
    simp only [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge, Finset.mem_insert, Finset.mem_singleton] at hu hv
    have preimage (w : Fin (D.B+D.I)) (k : Fin D.B)
        (hw : D.labels w = D.cycle.owner k) : w = D.boundaryLabel k := by
      apply D.labels.injective
      exact hw.trans (D.labels_boundary k).symm
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact (hne ((preimage u i hu).trans (preimage v i hv).symm)).elim
    · rw [preimage u i hu, preimage v (D.cycle.next i) hv]
      exact ⟨i.isLt, (D.cycle.next i).isLt, Or.inl rfl⟩
    · rw [preimage u (D.cycle.next i) hu, preimage v i hv]
      exact ⟨(D.cycle.next i).isLt, i.isLt, Or.inr rfl⟩
    · exact (hne ((preimage u (D.cycle.next i) hu).trans
        (preimage v (D.cycle.next i) hv).symm)).elim

theorem pairFaceCount_eq (u v : Fin (D.B+D.I)) :
    pairFaceCount D.faceRows u.val v.val =
      (voronoiPairFaces D.prepared.center (D.labels u) (D.labels v)).card := by
  classical
  let S := Finset.univ.filter (fun k : Fin D.faceRows.length =>
    containsVertex D.faceRows k u.val ∧ containsVertex D.faceRows k v.val)
  let f : Fin D.faceRows.length → Finset (Fin D.N) := fun k => (D.faceSlot k).val
  have hinj : Function.Injective f := Subtype.val_injective.comp D.faceSlot.injective
  have himage : S.image f = voronoiPairFaces D.prepared.center (D.labels u) (D.labels v) := by
    ext s
    constructor
    · intro hs
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hs
      have hk' := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨(D.faceSlot k).prop,
        (D.containsVertex_iff k u).1 hk'.1, (D.containsVertex_iff k v).1 hk'.2⟩
    · intro hs
      have hs' := Finset.mem_filter.mp hs
      let F : D.Face := ⟨s,hs'.1⟩
      refine Finset.mem_image.mpr ⟨D.faceSlot.symm F, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, (D.containsVertex_iff _ u).2 ?_,
          (D.containsVertex_iff _ v).2 ?_⟩
        · simpa only [Equiv.apply_symm_apply] using hs'.2.1
        · simpa only [Equiv.apply_symm_apply] using hs'.2.2
      · simp only [f, Equiv.apply_symm_apply, F]
  have hc := Finset.card_image_of_injective S hinj
  rw [himage] at hc
  exact hc.symm

theorem faceRows_pair_incidence (ht : target ≤ 4/11)
    (u v : Fin (D.B+D.I)) (hne : u ≠ v) :
    pairFaceCount D.faceRows u.val v.val =
      if boundaryPair D.B u.val v.val then 1
      else if siteAdj (D.B+D.I) D.faceRows u v then 2 else 0 := by
  classical
  have hsne := D.labels.injective.ne hne
  have hB : 2 ≤ D.B := by have h : 9 ≤ D.B := D.boundary_ge_nine; omega
  by_cases hb : boundaryPair D.B u.val v.val
  · have hbound := (D.boundaryPair_iff u v hne).1 hb
    have hedge := (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges_subset D.cycle) hB hbound
    have hinc := (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.face_incidence D.cycle) D.prepared.normalizedCover
      (D.diagram ht).radius_lt_half _ hedge
    rw [D.pairFaceCount_eq]
    simpa only [hb, hbound, ite_true, voronoiPairFaces,
      Finset.insert_subset_iff, Finset.singleton_subset_iff] using hinc
  · by_cases ha : siteAdj (D.B+D.I) D.faceRows u v
    · have hedge := (pair_mem_voronoiEdges_iff D.prepared.center _ _).2
        ((D.siteAdj_iff ht u v).1 ha)
      have hbound : ({D.labels u,D.labels v} : Finset (Fin D.N)) ∉
          (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) := fun h => hb ((D.boundaryPair_iff u v hne).2 h)
      have hinc := (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.face_incidence D.cycle) D.prepared.normalizedCover
        (D.diagram ht).radius_lt_half _ hedge
      rw [D.pairFaceCount_eq]
      simpa only [hb,ha,hbound,ite_false,ite_true,voronoiPairFaces,
        Finset.insert_subset_iff,Finset.singleton_subset_iff] using hinc
    · have hzero : pairFaceCount D.faceRows u.val v.val = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro k _ hk
        exact ha ⟨hne,k,hk.1,hk.2⟩
      simpa only [hb,ha,ite_false] using hzero

/-- The face-table adjacency is the image of genuine shared-edge adjacency. -/
theorem source_face_adjacency (f g : D.Face)
    (h : (Geometry.FiniteComplex.FiniteLinkGraph.faceGraph (fun f : D.Face => fun e => e ∈ f.linkTriangle.edges)).Adj f g) :
    (faceGraph D.faceRows).Adj (D.faceSlot.symm f) (D.faceSlot.symm g) := by
  classical
  obtain ⟨hne,e,hfe,hge⟩ := h
  obtain ⟨a,b⟩ := e
  have hf := (f.linkTriangle_edge a b).1 hfe
  have hg := (g.linkTriangle_edge a b).1 hge
  have hindex : D.faceSlot.symm f ≠ D.faceSlot.symm g := D.faceSlot.symm.injective.ne hne
  have hsets : faceVertices (D.faceRows.get (D.faceSlot.symm f)) ≠
      faceVertices (D.faceRows.get (D.faceSlot.symm g)) :=
    D.faceRows_get_vertices_injective.ne hindex
  have member (F : D.Face) (x : Fin D.N) (hx : x ∈ F.val) :
      (D.labels.symm x).val ∈ faceVertices (D.faceRows.get (D.faceSlot.symm F)) := by
    apply (D.containsVertex_iff _ _).2
    simpa only [Equiv.apply_symm_apply] using hx
  refine ⟨hindex, inter_card_two (D.faceRows_get_card _) (D.faceRows_get_card _) hsets ?_
    (member f a hf.2.1) (member g a hg.2.1) (member f b hf.2.2) (member g b hg.2.2)⟩
  intro heq
  exact hf.1 (D.labels.symm.injective (Fin.ext heq))

theorem faceRows_faces_connected (ht : target ≤ 4/11) : (faceGraph D.faceRows).Connected := by
  have hsource := (D.diagram ht).actualLink_faces_connected
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three
  exact connected_of_surjective_map (faceGraph D.faceRows)
    (Geometry.FiniteComplex.FiniteLinkGraph.faceGraph (fun f : D.Face => fun e => e ∈ f.linkTriangle.edges))
    D.faceSlot.symm D.faceSlot.symm.surjective D.source_face_adjacency hsource

theorem faceRows_links_connected (ht : target ≤ 4/11) (v : Fin (D.B+D.I)) :
    (linkGraph (D.B+D.I) D.faceRows v).Connected := by
  classical
  let G := actualLinkSkeleton D.prepared.center
  let tri := fun f : D.Face => f.linkTriangle
  let a := D.labels v
  have hvalid (f : D.Face) : (tri f).Valid G :=
    f.linkTriangle_valid D.prepared.general_position.no_three
  have hm : 2 ≤ D.N := by
    have hB : 9 ≤ D.B := D.boundary_ge_nine
    have hN : D.B < D.N := D.boundary_lt_sites
    omega
  obtain ⟨F,hFa⟩ := (D.diagram ht).actualLink_vertex_has_face hm
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three a
  have hneighbor : ∃ x, G.Adj a x := by
    have hmem : a = (tri F).a ∨ a = (tri F).b ∨ a = (tri F).c := by
      simpa only [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton] using hFa
    rcases hmem with h | h | h
    · exact ⟨(tri F).b,h.symm ▸ (hvalid F).1⟩
    · exact ⟨(tri F).c,h.symm ▸ (hvalid F).2.1⟩
    · exact ⟨(tri F).a,h.symm ▸ (hvalid F).2.2⟩
  obtain ⟨x,hax⟩ := hneighbor
  have hsource : (activeLinkGraph tri G a).Connected := activeLinkGraph_connected tri G
    hvalid a ⟨x,hax⟩ ((D.diagram ht).actualLink_connected
      D.prepared.general_position.no_three D.prepared.general_position.no_four
      D.prepared.general_position.no_boundary_three a)
  let f : {x : Fin D.N // G.Adj a x} →
      {u : Fin (D.B+D.I) // siteAdj (D.B+D.I) D.faceRows v u} := fun x =>
    ⟨D.labels.symm x.val, (D.siteAdj_iff ht v _).2 (by
      have hx : voronoiDualGraph D.prepared.center (D.labels v) x.val := x.property
      simpa only [Equiv.apply_symm_apply] using hx)⟩
  have hsurj : Function.Surjective f := by
    intro u
    let x : {x : Fin D.N // G.Adj a x} :=
      ⟨D.labels u.val, (D.siteAdj_iff ht v u.val).1 u.property⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    simp [f,x]
  apply connected_of_surjective_map (linkGraph (D.B+D.I) D.faceRows v)
    (activeLinkGraph tri G a) f hsurj ?_ hsource
  intro x y hxy
  change (triangleLinkGraph tri a).Adj x.val y.val at hxy
  obtain ⟨hne,_,_,F,hvF,hxF,hyF⟩ := hxy
  rw [F.linkTriangle_vertices] at hvF hxF hyF
  refine ⟨?_,D.faceSlot.symm F,?_,?_,?_⟩
  · intro heq
    have hval := congrArg Subtype.val heq
    exact hne (D.labels.symm.injective hval)
  · apply (D.containsVertex_iff _ v).2
    simpa only [Equiv.apply_symm_apply] using hvF
  · apply (D.containsVertex_iff _ _).2
    simpa only [f,Equiv.apply_symm_apply] using hxF
  · apply (D.containsVertex_iff _ _).2
    simpa only [f,Equiv.apply_symm_apply] using hyF

/-- The actual diagram supplies every finite legal-disk field. -/
theorem faceRows_legal (ht : target ≤ 4/11) : LegalDisk D.B D.I D.faceRows := {
  boundary_ge_three := by have h : 9 ≤ D.B := D.boundary_ge_nine; omega
  sorted_faces := D.faceRows_sorted
  nodup := D.faceRows_nodup
  all_vertices := D.faceRows_all_vertices ht
  pair_incidence := D.faceRows_pair_incidence ht
  faces_connected := D.faceRows_faces_connected ht
  links_connected := D.faceRows_links_connected ht
  euler_faces := D.faceRows_euler ht
}

end ActualCoverData


end
end DiskCovering.N12.Lower.Classification
