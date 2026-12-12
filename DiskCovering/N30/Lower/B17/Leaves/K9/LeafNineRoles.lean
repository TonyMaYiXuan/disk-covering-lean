module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineEnvelope

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {p x : Fin D.m} (L : PhysicalLeaf D p x) (hb : D.B=17)

private theorem path_add (i : Fin D.B) (a b : ℕ) : path D (path D i a) b=path D i (a+b) := by
  unfold path;rw [add_comm a b,Function.iterate_add_apply]

include L hb in
theorem middle_not_parent (W : LeafWedge D p x) {q : ℕ} (C : Bridge D W.a (path D W.a q))
    (middle : C.middle=p) (last : path D W.a q=W.b) (qSize : q=2 ∨ q=3)
    (inside : insideSites D C={x}) (s : ℕ) (pos : 0<s) (lt : s<q) :
    ¬VoronoiAdjacent D.center p (D.boundary.owner (path D W.a s)) := by
  let o:=D.boundary.owner (path D W.a s)
  have pNe : o≠p:=fun h=>(Finset.mem_sdiff.mp L.parent_mem).2 (h ▸ D.boundary.owner_boundary _)
  have xNe : o≠x:=fun h=>(Finset.mem_sdiff.mp L.leaf_mem).2 (h ▸ D.boundary.owner_boundary _)
  have inj:=path_injOn D W.a (k:=q+1) (by omega)
  have notA : o≠D.boundary.owner W.a:=by
    intro e;have eq : path D W.a s=path D W.a 0:=D.boundary.owner_injective e
    exact (Nat.ne_of_gt pos) (inj (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) eq)
  have notB : o≠D.boundary.owner W.b:=by
    intro e;have eq:=(D.boundary.owner_injective e).trans last.symm
    exact (Nat.ne_of_lt lt) (inj (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) eq)
  intro adj
  obtain ⟨f,pf,of'⟩:=neighbor_has_face D.normalizedCover (Finset.mem_sdiff.mp L.parent_mem).2 (mem_neighbors.mpr adj)
  have xIn : x∈insideSites D C:=inside.symm ▸ Finset.mem_singleton_self _
  have xf:=leaf_parent_star D W L.parent_mem L.leaf_mem L.spoke.1 last C middle xIn
    (closed_arc_star D C (by omega) pos lt f of') pf
  have edge : (edgeFaces D p x).card=2:=interior_pair_faces_card D.normalizedCover
    (Finset.mem_sdiff.mp L.parent_mem).2 L.spoke
  have both : ({W.f,W.g}:Finset D.Face)⊆edgeFaces D p x:=by
    intro g hg;rcases Finset.mem_insert.mp hg with e|e
    · subst g;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [W.f_labels];simp⟩
    · have h:=Finset.mem_singleton.mp e
      subst g;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [W.g_labels];simp⟩
  have all:=Finset.eq_of_subset_of_card_le both (by rw [edge,Finset.card_pair W.fg])
  have fIn : f∈({W.f,W.g}:Finset _):=all.symm ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pf,xf⟩ : f∈edgeFaces D p x)
  change o∈f.val at of'
  rcases Finset.mem_insert.mp fIn with e|e
  · rw [e,W.f_labels] at of';simp [pNe,xNe,notA] at of'
  · rw [Finset.mem_singleton.mp e,W.g_labels] at of';simp [pNe,xNe,notB] at of'

/-- In a common oriented owner chart the two parent occurrences and the true leaf are
a prefix of length l, an actual leaf arc q, and a suffix of length r. Every parent and leaf
owner is located. Both exterior spans together have length at most one. -/
structure Roles where
  a : Fin D.B
  l : ℕ
  q : ℕ
  r : ℕ
  small : l+q+r≤3
  leafSpan : q=2 ∨ q=3
  parentAt : ∀j : Fin D.B,VoronoiAdjacent D.center p (D.boundary.owner j) ↔
    ∃s≤l+q+r,path D a s=j ∧ (s≤l ∨ l+q≤s)
  leafAt : ∀j : Fin D.B,VoronoiAdjacent D.center x (D.boundary.owner j) →
    ∃s≤q,path D a (l+s)=j
  left : VoronoiAdjacent D.center x (D.boundary.owner (path D a l))
  right : VoronoiAdjacent D.center x (D.boundary.owner (path D a (l+q)))
  bridgeFaces : ∃f g : D.Face,f≠g ∧ f.val={p,x,D.boundary.owner (path D a l)} ∧
    g.val={p,x,D.boundary.owner (path D a (l+q))}
  intermediate : ∃s,0<s ∧ s<q ∧ VoronoiAdjacent D.center x (D.boundary.owner (path D a (l+s)))

include L hb in
theorem original (hm : D.m≤30) (hu : D.rho<upperRadius) : Nonempty (Roles D (p:=p) (x:=x)) := by
  obtain ⟨a,k,kl,ku,left,right,contains⟩:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineEnvelope.both D L hb hm hu
  obtain ⟨W,q,C,mid,last,width,inside⟩:=actual_leaf_cap D L ⟨by omega,by omega⟩ hm hu
  obtain ⟨l,lk,la⟩:=contains W.a (Or.inl W.left.symm)
  obtain ⟨b,bk,bb⟩:=contains W.b (Or.inl W.right)
  have shift (s : ℕ) : path D a (l+s)=path D W.a s:=by rw [←path_add,la]
  have inject := path_injOn D a (k:=17) (by omega)
  have ends : l+q=b:=inject (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (((shift q).trans last).trans bb.symm)
  let r:=k-b
  have total : l+q+r=k:=by dsimp [r];omega
  have ends_true {f : D.Face} {j : Fin D.B} (h : f.val={p,x,D.boundary.owner j}) :
      VoronoiAdjacent D.center x (D.boundary.owner j) := by
    have ne : x≠D.boundary.owner j:=fun eq=>(Finset.mem_sdiff.mp L.leaf_mem).2 (eq ▸ D.boundary.owner_boundary _)
    exact original_pair D ne (by rw [h];simp) (by rw [h];simp)
  refine ⟨⟨a,l,q,r,by omega,width,?_,?_,
    la.symm ▸ ends_true W.f_labels,((shift q).trans last).symm ▸ ends_true W.g_labels,
    ⟨W.f,W.g,W.fg,by rw [la,W.f_labels],by rw [shift,last,W.g_labels]⟩,?_⟩⟩
  · intro j
    constructor
    · intro adj
      obtain ⟨s,sk,sj⟩:=contains j (Or.inl adj)
      refine ⟨s,by omega,sj,?_⟩
      by_contra! within
      have eq : path D W.a (s-l)=j:=by rw [←shift,Nat.add_sub_of_le (by omega)];exact sj
      exact middle_not_parent D L hb W C mid last width inside (s-l) (by omega) (by omega) (eq.symm ▸ adj)
    · rintro ⟨s,sk,rfl,side⟩
      have places : s=0 ∨ s=l ∨ s=l+q ∨ s=k := by omega
      rcases places with e|e|e|e
      · subst s;exact left
      · subst s;exact la.symm ▸ W.left.symm
      · subst s;exact ((shift q).trans last).symm ▸ W.right
      · subst s;exact right
  · intro j adj
    have xIn : x∈insideSites D C:=inside.symm ▸ Finset.mem_singleton_self _
    obtain ⟨f,xf,jf⟩:=neighbor_has_face D.normalizedCover (Finset.mem_sdiff.mp L.leaf_mem).2 (mem_neighbors.mpr adj)
    obtain ⟨s,hs,eq⟩:=Finset.mem_image.mp (owner_on_closed_arc D C (inside_star D C xIn f xf) jf)
    exact ⟨s,by have h:=Finset.mem_range.mp hs;omega,(shift s).trans eq⟩
  · obtain ⟨s,pos,lt,hit⟩:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineEnvelope.interior_owner D L W C last width inside
    exact ⟨s,pos,lt,(shift s).symm ▸ hit⟩

/-- These are the four oriented parent/leaf allocations before reflection. -/
theorem Roles.triple (V : Roles D (p:=p) (x:=x)) :
    (V.l,V.q,V.r)=(0,2,0) ∨ (V.l,V.q,V.r)=(1,2,0) ∨
      (V.l,V.q,V.r)=(0,2,1) ∨ (V.l,V.q,V.r)=(0,3,0) := by
  have size:=V.small
  have width:=V.leafSpan
  simp only [Prod.mk.injEq]
  omega

include L in
theorem Roles.leafNeighbors (V : Roles D (p:=p) (x:=x)) :
    let O:=fun i=>D.boundary.owner (path D V.a (V.l+i))
    (V.q=2 ∧ neighbors D.center x={p,O 0,O 1,O 2}) ∨
    (V.q=3 ∧ (neighbors D.center x={p,O 0,O 1,O 2,O 3} ∨
      neighbors D.center x={p,O 0,O 1,O 3} ∨ neighbors D.center x={p,O 0,O 2,O 3})) := by
  let O:=fun i=>D.boundary.owner (path D V.a (V.l+i))
  let N:=neighbors D.center x
  have xp : p∈N:=mem_neighbors.mpr L.spoke.symm
  have x0 : O 0∈N:=mem_neighbors.mpr (by simpa [O] using V.left)
  have xq : O V.q∈N:=mem_neighbors.mpr V.right
  have one (v : Fin D.m) (inN : v∈N) : v=p ∨ ∃s≤V.q,v=O s:=by
    by_cases inner:v∈D.interiorSites
    · exact Or.inl (L.only_neighbor _ inner (mem_neighbors.mp inN))
    have own : v∈unitBoundaryCells D.center:=by
      by_contra no;exact inner (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr no)
    obtain ⟨j,eq⟩:=(D.boundary.owner_range v).mp own
    obtain ⟨s,lim,found⟩:=V.leafAt j (eq.symm ▸ mem_neighbors.mp inN)
    exact Or.inr ⟨s,lim,eq.symm.trans (congrArg D.boundary.owner found.symm)⟩
  obtain ⟨t,zt,tq,yt⟩:=V.intermediate
  have xt : O t∈N:=mem_neighbors.mpr yt
  rcases V.leafSpan with q|q
  · left;refine ⟨q,?_⟩
    have oneT:t=1:=by omega
    rw [oneT] at xt;rw [q] at xq
    ext v
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro h
      rcases one v h with e|⟨s,ls,e⟩
      · tauto
      · rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;> tauto
    · rintro (rfl|rfl|rfl|rfl) <;> assumption
  · right;refine ⟨q,?_⟩;rw [q] at xq
    have allV (v : Fin D.m) (h : v∈N) : v=p ∨ v=O 0 ∨ v=O 1 ∨ v=O 2 ∨ v=O 3:=by
      rcases one v h with e|⟨s,ls,e⟩
      · tauto
      · rcases (show s=0 ∨ s=1 ∨ s=2 ∨ s=3 by omega) with rfl|rfl|rfl|rfl <;> tauto
    by_cases y1 : O 1∈N
    · by_cases y2 : O 2∈N
      · left;ext v;simp only [Finset.mem_insert,Finset.mem_singleton]
        exact ⟨allV v,by rintro (rfl|rfl|rfl|rfl|rfl) <;> assumption⟩
      · right;left;ext v;simp only [Finset.mem_insert,Finset.mem_singleton]
        constructor
        · intro h;rcases allV v h with e|e|e|rfl|e <;> tauto
        · rintro (rfl|rfl|rfl|rfl) <;> assumption
    · have y2 : O 2∈N :=by
        rcases (show t=1 ∨ t=2 by omega) with rfl|rfl <;> tauto
      right;right;ext v;simp only [Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro h;rcases allV v h with e|e|rfl|e|e <;> tauto
      · rintro (rfl|rfl|rfl|rfl) <;> assumption

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles
