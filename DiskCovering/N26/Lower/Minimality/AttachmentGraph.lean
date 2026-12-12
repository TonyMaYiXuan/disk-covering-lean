module

public import DiskCovering.N26.Lower.Minimality.BlockCycle
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.AttachmentGraph
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock Classification.ActualCentral DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Combinatorics.RootBlock DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical
noncomputable section

/-- Attachment vertices cannot meet the central block at two different
original sites: after deletion at least one of the two incident edges remains. -/
theorem two_entries {n : ℕ} {c : Fin n → Point} (root : InteriorVertex c)
    (x a b : InteriorVertex c) (ha : a.val∈originalBlock root) (hb : b.val∈originalBlock root)
    (ab : a≠b) (ax : adj c a x) (bx : adj c b x) : x.val∈originalBlock root := by
  have ba := (mem_block _).mp ((mem_originalBlock root a).mp ha)
  have bb := (mem_block _).mp ((mem_originalBlock root b).mp hb)
  apply (mem_originalBlock root x).mpr
  apply (mem_block _).mpr
  refine ⟨ba.1.tail ax,?_⟩
  intro s sr sx
  by_cases sa : s=a
  · exact (bb.2 s sr (fun sb => ab (sa.symm.trans sb))).tail _ sx.symm bx
  · exact (ba.2 s sr sa).tail _ sx.symm ax

def innerNeighbors {n : ℕ} (c : Fin n → Point) (x : Fin n) :=
  neighbors c x ∩ interiorSites c

def extra {n : ℕ} {c : Fin n → Point} (root : InteriorVertex c) :=
  interiorSites c \ originalBlock root

theorem one_block_neighbor {n : ℕ} {c : Fin n → Point} (root : InteriorVertex c) {x : Fin n}
    (hx : x∈extra root) : (neighbors c x ∩ originalBlock root).card ≤ 1 := by
  obtain ⟨hxi,hxq⟩ := Finset.mem_sdiff.mp hx
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨px,pQ⟩ := Finset.mem_inter.mp hp
  obtain ⟨qx,qQ⟩ := Finset.mem_inter.mp hq
  by_contra ne
  let a : InteriorVertex c := ⟨p,originalBlock_subset root pQ⟩
  let b : InteriorVertex c := ⟨q,originalBlock_subset root qQ⟩
  let v : InteriorVertex c := ⟨x,hxi⟩
  exact hxq (two_entries root v a b pQ qQ (fun e => ne (congrArg Subtype.val e))
    (adj_symm c v a (mem_neighbors.mp px)) (adj_symm c v b (mem_neighbors.mp qx)))

theorem split {n : ℕ} {c : Fin n → Point} (root : InteriorVertex c) (x : Fin n) :
    innerNeighbors c x=(neighbors c x ∩ originalBlock root)∪(neighbors c x ∩ extra root) := by
  ext z
  simp only [innerNeighbors,extra,Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
  constructor
  · rintro ⟨h,hi⟩
    by_cases hz : z∈originalBlock root
    · exact Or.inl ⟨h,hz⟩
    · exact Or.inr ⟨h,hi,hz⟩
  · rintro (⟨h,hh⟩|⟨h,hh,_⟩)
    · exact ⟨h,originalBlock_subset root hh⟩
    · exact ⟨h,hh⟩

theorem other_neighbors {n : ℕ} {c : Fin n → Point} (root : InteriorVertex c)
    {x : Fin n} (hx : x∈extra root) :
    (neighbors c x ∩ extra root).card ≤ (extra root).card-1 := by
  have sub : neighbors c x ∩ extra root ⊆ (extra root).erase x := by
    intro z hz
    obtain ⟨e,mem⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_erase.mpr ⟨(mem_neighbors.mp e).1.symm,mem⟩
  simpa only [Finset.card_erase_of_mem hx] using Finset.card_le_card sub

theorem low_degree {n : ℕ} {c : Fin n → Point} (root : InteriorVertex c)
    {x : Fin n} (hx : x∈extra root) : (innerNeighbors c x).card ≤ (extra root).card := by
  have eq := split root x
  have ba := one_block_neighbor root hx
  have ea := other_neighbors root hx
  have pos := Finset.card_pos.mpr ⟨x,hx⟩
  rw [eq]
  exact (Finset.card_union_le _ _).trans (by omega)

private theorem distinct_roots_absorb {n : ℕ} {c : Fin n → Point} (root : InteriorVertex c)
    (x y p q : InteriorVertex c) (px : adj c p x) (qy : adj c q y) (xy : adj c x y)
    (outside : y.val∉originalBlock root) (pQ : p.val∈originalBlock root) (qQ : q.val∈originalBlock root)
    (pq : p≠q) : x.val∈originalBlock root := by
  have bp := (mem_block _).mp ((mem_originalBlock root p).mp pQ)
  have bq := (mem_block _).mp ((mem_originalBlock root q).mp qQ)
  apply (mem_originalBlock root x).mpr
  apply (mem_block _).mpr
  refine ⟨bp.1.tail px,?_⟩
  intro s sr sx
  by_cases sp : s=p
  · have sy : s≠y := fun e => outside ((congrArg Subtype.val (sp.symm.trans e)) ▸ pQ)
    exact ((bq.2 s sr (fun sq => pq (sp.symm.trans sq))).tail _ sy.symm qy).tail _ sx.symm (adj_symm _ _ _ xy)
  · exact (bp.2 s sr sp).tail _ sx.symm px

/-- If the outside has no leaf, its two sites form a triangle attached to
one and the same original site of the block. The triangle is an actual
face by the original nonredundancy of the diagram. -/
theorem leaf_or_triangle {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hR : R≤workingUpper)
    (hm : D.m=26) (hb : D.B=14) (A : Frame D.center D.rho D.boundary)
    (hn : originalBlock A.root≠interiorSites D.center) :
    (∃ x∈extra A.root,(innerNeighbors D.center x).card≤1) ∨
    ∃ x y p, extra A.root={x,y} ∧ x≠y ∧ p∈originalBlock A.root ∧
      innerNeighbors D.center x={p,y} ∧ innerNeighbors D.center y={p,x} ∧
      ∃ f : D.Face, f.val={p,x,y} := by
  by_cases leaf : ∃ x∈extra A.root,(innerNeighbors D.center x).card≤1
  · exact Or.inl leaf
  right
  let E := extra A.root
  have epos : E.Nonempty := by
    have missing := Finset.not_subset.mp (show ¬interiorSites D.center ⊆ originalBlock A.root
      from fun h => hn (Finset.Subset.antisymm (originalBlock_subset A.root) h))
    obtain ⟨x,xi,xn⟩ := missing
    exact ⟨x,Finset.mem_sdiff.mpr ⟨xi,xn⟩⟩
  have cnt := (DiskCovering.N26.Lower.Minimality.BlockCycle.attachment_counts D hR hm hb A hn).2
  have ec : E.card=2 := by
    obtain ⟨x,hx⟩ := epos
    have hi : (innerNeighbors D.center x).card ≤ E.card := low_degree A.root hx
    have more : ¬(innerNeighbors D.center x).card≤1 := fun s => leaf ⟨x,hx,s⟩
    have possible : (A.rim.size=9 ∧ E.card=1) ∨ (A.rim.size=9 ∧ E.card=2) ∨
        (A.rim.size=10 ∧ E.card=1) := cnt
    omega
  obtain ⟨x,y,xy,hE⟩ := Finset.card_eq_two.mp ec
  have classPair (a b : Fin D.m) (ab : a≠b) (Eab : E={a,b}) :
      ∃ p∈originalBlock A.root,innerNeighbors D.center a={p,b} ∧ VoronoiAdjacent D.center a p ∧
        VoronoiAdjacent D.center a b := by
    have ha : a∈E := by rw [Eab]; simp
    let T := neighbors D.center a ∩ originalBlock A.root
    let S := neighbors D.center a ∩ E
    have sizeT : T.card≤1 := one_block_neighbor A.root ha
    have sizeS : S.card≤1 := by
      have h : S.card ≤ E.card-1 := other_neighbors A.root ha
      simpa only [ec] using h
    have h2 : 2≤(innerNeighbors D.center a).card := by
      by_contra! bad
      exact leaf ⟨a,ha,by omega⟩
    have part : innerNeighbors D.center a = T∪S := split A.root a
    have small := Finset.card_union_le T S
    rw [←part] at small
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (show T.card=1 by omega)
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (show S.card=1 by omega)
    have pT : p∈T := by rw [hp]; simp
    have uS : u∈S := by rw [hu]; simp
    obtain ⟨ep,pQ⟩ := Finset.mem_inter.mp pT
    obtain ⟨eu,uE⟩ := Finset.mem_inter.mp uS
    have uab : u=a ∨ u=b := by simpa only [Eab,Finset.mem_insert,Finset.mem_singleton] using uE
    have ub := uab.resolve_left (mem_neighbors.mp eu).1.symm
    subst u
    exact ⟨p,pQ,by rw [part,hp,hu]; simp,mem_neighbors.mp ep,mem_neighbors.mp eu⟩
  obtain ⟨p,pQ,hp,ax,ax'⟩ := classPair x y xy hE
  obtain ⟨q,qQ,hq,ay,_⟩ := classPair y x xy.symm (hE.trans (by ext z; simp [or_comm]))
  have hx : x∈E := by rw [hE]; simp
  have hy : y∈E := by rw [hE]; simp
  obtain ⟨xi,xn⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨yi,yn⟩ := Finset.mem_sdiff.mp hy
  have eq : p=q := by
    by_contra ne
    let x' : InteriorVertex D.center := ⟨x,xi⟩
    let y' : InteriorVertex D.center := ⟨y,yi⟩
    let p' : InteriorVertex D.center := ⟨p,originalBlock_subset A.root pQ⟩
    let q' : InteriorVertex D.center := ⟨q,originalBlock_subset A.root qQ⟩
    exact xn (distinct_roots_absorb A.root x' y' p' q' (adj_symm _ _ _ ax) (adj_symm _ _ _ ay)
      ax' yn pQ qQ (fun hh => ne (congrArg Subtype.val hh)))
  subst q
  obtain ⟨f,ff⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
    D.prepared.private_points (adj_symm D.center ⟨x,xi⟩ ⟨p,originalBlock_subset A.root pQ⟩ ax) ax' ay
  exact ⟨x,y,p,hE,xy,pQ,hp,hq,f,ff⟩

end
end DiskCovering.N26.Lower.Minimality.AttachmentGraph
