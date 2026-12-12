module

public import DiskCovering.N30.Lower.Classification.ShortCapsLeaf
public import DiskCovering.Geometry.CentralPatch.CentralPatchRim

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open B16.Individual.PhysicalFloor
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def rimOf (S : Finset D.Face) :=
  boundaryEdges S (fun f=>directedEdges (positiveTriangle f))

theorem intersect_rim (S T : Finset D.Face) {e : Fin D.m × Fin D.m}
    (he : e∈rimOf D (S∩T)) : e∈rimOf D S ∨ e∈rimOf D T := by
  obtain ⟨hd,hn⟩ := Finset.mem_filter.mp he
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨hs,ht⟩ := Finset.mem_inter.mp hf
  by_cases hrev : e.swap∈allEdges S (fun t=>directedEdges (positiveTriangle t))
  · right
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f,ht,hef⟩,?_⟩
    intro h'
    obtain ⟨g,hg,heg⟩ := Finset.mem_biUnion.mp hrev
    obtain ⟨j,hj,hej⟩ := Finset.mem_biUnion.mp h'
    have heq := directed_edge_unique D.normalizedCover g j e.swap heg hej
    exact hn (Finset.mem_biUnion.mpr ⟨g,Finset.mem_inter.mpr ⟨hg,heq ▸ hj⟩,heg⟩)
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f,hs,hef⟩,hrev⟩)

/-- A balanced positive subfamily whose unmatched edges are supported on a proper subset
of the original outer cycle is empty. Following any one unmatched edge forces the
whole outer cycle. An empty boundary then forces total area zero. -/
theorem proper_outer_empty (S : Finset D.Face) (I : Finset (Fin D.B))
    (hI : I.card<D.B) (hE : ∀ e∈rimOf D S, ∃ t∈I, e=outerPair D t) : S=∅ := by
  let E := rimOf D S
  have bal : Balanced E := boundaryEdges_balanced S _ (fun f _=>
    DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.positive_edges_balanced D.normalizedCover f)
    (fun f _ g _ e hf hg=>directed_edge_unique D.normalizedCover f g e hf hg)
  have hnext (t : Fin D.B) (ht : outerPair D t∈E) : outerPair D (D.boundary.next t)∈E := by
    let b := D.boundary.owner (D.boundary.next t)
    have hi : (incoming E b).Nonempty := ⟨_,Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
    have ho := Finset.card_pos.mpr hi
    rw [← bal b] at ho
    obtain ⟨e,he⟩ := Finset.card_pos.mp ho
    obtain ⟨hem,hev⟩ := Finset.mem_filter.mp he
    obtain ⟨u,_,heu⟩ := hE _ hem
    rw [heu] at hev hem
    have hident : u=D.boundary.next t := D.boundary.owner_injective hev
    rwa [hident] at hem
  have hz : E=∅ := by
    by_contra hn
    obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    obtain ⟨t,_,het⟩ := hE e he
    rw [het] at he
    have orbit (k : ℕ) : outerPair D (path D t k)∈E := by
      induction k with
      | zero => exact he
      | succ k ih => rw [path_step]; exact hnext _ ih
    have sub : steps D t D.B ⊆ I := by
      intro u hu
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v,hv,hev⟩ := hE _ (orbit k)
      have eq := D.boundary.owner_injective (congrArg Prod.fst hev)
      exact eq ▸ hv
    have h := Finset.card_le_card sub
    rw [steps_card D t le_rfl] at h
    omega
  by_contra hs
  have hpos := Finset.sum_pos (fun f _=>genuine_face_pos D f) (Finset.nonempty_iff_ne_empty.mpr hs)
  have h := sum_faces_eq_boundary S (fun f=>directedEdges (positiveTriangle f)) (edgeFlux D)
    (fun f _ g _ e hf hg=>directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _=>by dsimp [edgeFlux,cross]; ring)
  change _ = ∑ e∈E,edgeFlux D e at h
  rw [hz,Finset.sum_empty] at h
  exact hpos.ne' h

theorem on_arc_without_parent {i : Fin D.B} {k : ℕ} (hk : k≤D.B)
    (P : Bridge D i (path D i k)) {a b : Fin D.m} (h : (a,b)∈capRim D P)
    (ha : a≠P.middle) (hb : b≠P.middle) : ∃ t∈steps D i k,(a,b)=outerPair D t := by
  rcases cap_rim_support D hk P h with ho | (h|h) | (h|h)
  · exact ho
  · exact (hb (congrArg Prod.snd h)).elim
  · exact (ha (congrArg Prod.fst h)).elim
  · exact (hb (congrArg Prod.snd h)).elim
  · exact (ha (congrArg Prod.fst h)).elim

private theorem leaf_ne_parent {p x q y : Fin D.m} (L : PhysicalLeaf D p x)
    (H : PhysicalLeaf D q y) : x≠q := by
  rintro rfl
  obtain ⟨u,hu,v,hv,_,_,huv,hxu,hxv⟩ := H.others
  exact huv ((L.only_neighbor u hu hxu).trans (L.only_neighbor v hv hxv).symm)

private theorem excludes_parent {p x q y : Fin D.m} (L : PhysicalLeaf D p x)
    (H : PhysicalLeaf D q y) (hxy : x≠y)
    (W : LeafWedge D p x) {k : ℕ} (P : Bridge D W.a (path D W.a k))
    (hp : P.middle=p) (hb : path D W.a k=W.b) (hP : insideSites D P={x})
    {j : Fin D.B} {l : ℕ} (Q : Bridge D j (path D j l))
    (hq : Q.middle=q) (hQ : insideSites D Q={y}) {f : D.Face}
    (hf : f∈capFaces D P) (hg : f∈capFaces D Q) : p∉f.val := by
  intro hpf
  have hx := leaf_parent_star D W L.parent_mem L.leaf_mem L.spoke.1 hb P hp
    (show x∈insideSites D P by rw [hP]; simp) hf hpf
  have hh : x∈insideSites D Q := Finset.mem_filter.mpr ⟨L.leaf_mem,
    (by rw [hq]; exact leaf_ne_parent D L H),f,hg,hx⟩
  rw [hQ,Finset.mem_singleton] at hh
  exact hxy hh

/-- Actual leaves have disjoint filled face sets even if their parent sites or owner
endpoints coincide. This uses the propagated, signed cap chains, not planarity metadata. -/
theorem leaf_face_disjoint {p x q y : Fin D.m} (L : PhysicalLeaf D p x)
    (H : PhysicalLeaf D q y) (hxy : x≠y)
    (W : LeafWedge D p x) (V : LeafWedge D q y) {k l : ℕ}
    (P : Bridge D W.a (path D W.a k)) (Q : Bridge D V.a (path D V.a l))
    (hp : P.middle=p) (hw : path D W.a k=W.b) (hP : insideSites D P={x})
    (hq : Q.middle=q) (hv : path D V.a l=V.b) (hQ : insideSites D Q={y})
    (hkl : k+l<D.B) : Disjoint (capFaces D P) (capFaces D Q) := by
  let S := capFaces D P ∩ capFaces D Q
  let I := steps D W.a k ∪ steps D V.a l
  have hI : I.card<D.B := by
    have hb := Finset.card_union_le (steps D W.a k) (steps D V.a l)
    rw [steps_card D W.a (by omega),steps_card D V.a (by omega)] at hb
    exact hb.trans_lt hkl
  apply Finset.disjoint_iff_inter_eq_empty.mpr
  apply proper_outer_empty D S I hI
  rintro ⟨a,b⟩ he
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hf
  obtain ⟨_,_,haf,hbf,_⟩ := directed_edge_owners D.normalizedCover f hef
  have hpf := excludes_parent D L H hxy W P hp hw hP Q hq hQ h₁ h₂
  have hqf := excludes_parent D H L hxy.symm V Q hq hv hQ P hp hP h₂ h₁
  rcases intersect_rim D _ _ he with ha | hb
  · obtain ⟨t,ht,ht'⟩ := on_arc_without_parent D (by omega) P ha
      (fun e => hpf ((e.trans hp) ▸ haf)) (fun e => hpf ((e.trans hp) ▸ hbf))
    exact ⟨t,Finset.mem_union_left _ ht,ht'⟩
  · obtain ⟨t,ht,ht'⟩ := on_arc_without_parent D (by omega) Q hb
      (fun e => hqf ((e.trans hq) ▸ haf)) (fun e => hqf ((e.trans hq) ▸ hbf))
    exact ⟨t,Finset.mem_union_right _ ht,ht'⟩

theorem disjoint_arc_of_faces {i j : Fin D.B} {k l : ℕ}
    (P : Bridge D i (path D i k)) (Q : Bridge D j (path D j l))
    (hk : k≤D.B) (hl : l≤D.B) (hF : Disjoint (capFaces D P) (capFaces D Q)) :
    Disjoint (steps D i k) (steps D j l) := by
  apply Finset.disjoint_left.mpr
  intro t ht ht'
  obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp (arc_on_cap D hk P ht)).1
  obtain ⟨g,hg,he'⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp (arc_on_cap D hl Q ht')).1
  have hfg := directed_edge_unique D.normalizedCover f g _ he he'
  exact Finset.disjoint_left.mp hF hf (hfg ▸ hg)

/-- In an original strict 16-owner diagram with at most thirty sites two distinct leaves
with parents in the main block cannot occur. The separator caps, their short spans, both
point counts and both disjointness statements are obtained from the physical diagram. -/
theorem no_two_physical_leaves {p x q y : Fin D.m} (L : PhysicalLeaf D p x)
    (H : PhysicalLeaf D q y) (hxy : x≠y)
    (h16 : D.B=16) (hN : D.m≤30) (hU : D.rho<upperRadius) : False := by
  have hB : 16≤D.B ∧ D.B≤18 := by omega
  obtain ⟨W,k,P,hp,hw,hk,hP⟩ := actual_leaf_cap D L hB hN hU
  obtain ⟨V,l,Q,hq,hv,hl,hQ⟩ := actual_leaf_cap D H hB hN hU
  have hF := leaf_face_disjoint D L H hxy W V P Q hp hw hP hq hv hQ (by omega)
  exact no_two_leaf_caps D P Q h16 hN hU hk hl (disjoint_arc_of_faces D P Q (by omega) (by omega) hF)
    hF (by rw [hP]; simp) (by rw [hQ]; simp)

end
end DiskCovering.N30.Lower.Classification.ShortCaps
