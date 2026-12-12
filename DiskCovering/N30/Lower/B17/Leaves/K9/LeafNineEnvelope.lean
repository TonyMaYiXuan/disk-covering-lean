module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk
public import DiskCovering.N30.Lower.Classification.ShortCapsMaximal
meta import DiskCovering.N30.Lower.Classification.ShortCapsMaximal

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineEnvelope
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {p x : Fin D.m} (L : PhysicalLeaf D p x)
variable (hb : D.B=17) (hm : D.m≤30) (hu : D.rho<upperRadius)

include hb hm hu in
theorem center_close (inner : p∈D.interiorSites) {i j : Fin D.B}
    (a : VoronoiAdjacent D.center p (D.boundary.owner i))
    (b : VoronoiAdjacent D.center p (D.boundary.owner j)) :
    (∃k≤4,path D i k=j) ∨ (∃k≤4,path D j k=i) := by
  by_cases e : i=j
  · exact Or.inl ⟨0,by decide,e⟩
  have go (s t : Fin D.B) (k : ℕ) (h : k≤9) (eq : path D s k=t)
      (one : VoronoiAdjacent D.center p (D.boundary.owner s))
      (two : VoronoiAdjacent D.center p (D.boundary.owner t)) : k≤4 := by
    let C : Bridge D s (path D s k):=⟨p,inner,one.symm,eq.symm ▸ two⟩
    exact (actual_span_bounds D (l:=D.B-k) (by omega) (by omega) ⟨by omega,by omega⟩ hm C hu).1
  rcases shorter_order D i j e (by omega) with ⟨k,_,h,_,eq⟩|⟨k,_,h,_,eq⟩
  · exact Or.inl ⟨k,go i j k h eq a b,eq⟩
  · exact Or.inr ⟨k,go j i k h eq b a,eq⟩

include L hb hm hu in
theorem owner_close {i j : Fin D.B}
    (a : VoronoiAdjacent D.center p (D.boundary.owner i))
    (b : VoronoiAdjacent D.center p (D.boundary.owner j)) :
    (∃k≤4,path D i k=j) ∨ (∃k≤4,path D j k=i) :=
  center_close D hb hm hu L.parent_mem a b

include L in
theorem interior_owner (W : LeafWedge D p x) {k : ℕ} (C : Bridge D W.a (path D W.a k))
    (eq : path D W.a k=W.b) (_hk : k=2 ∨ k=3) (inside : insideSites D C={x}) :
    ∃t,0<t ∧ t<k ∧ VoronoiAdjacent D.center x (D.boundary.owner (path D W.a t)) := by
  have xIn : x∈insideSites D C:=inside.symm ▸ Finset.mem_singleton_self _
  by_contra! no
  have sub : neighbors D.center x⊆{p,D.boundary.owner W.a,D.boundary.owner W.b}:=by
    intro s hs
    have leg:=mem_neighbors.mp hs
    by_cases inner:s∈D.interiorSites
    · rw [L.only_neighbor s inner leg];simp
    have outer : s∈unitBoundaryCells D.center:=by
      by_contra notOwner
      exact inner (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr notOwner)
    obtain ⟨j,hj⟩:=(D.boundary.owner_range _).mp outer
    obtain ⟨f,xf,sf⟩:=neighbor_has_face D.normalizedCover (Finset.mem_sdiff.mp L.leaf_mem).2 hs
    have port:=owner_on_closed_arc D C (inside_star D C xIn f xf) (hj.symm ▸ sf)
    obtain ⟨t,ht,e⟩:=Finset.mem_image.mp port
    have hv:=Finset.mem_range.mp ht
    have js : D.boundary.owner (path D W.a t)=s:=(congrArg D.boundary.owner e).trans hj
    by_cases z:t=0
    · subst t;rw [←js];simp [path]
    by_cases endAt:t=k
    · subst t;rw [←js,eq];simp
    exact (no t (by omega) (by omega) (js.symm ▸ leg)).elim
  have count:=Finset.card_le_card sub
  have cap : ({p,D.boundary.owner W.a,D.boundary.owner W.b}:Finset _).card≤3:=by
    calc _ ≤ ({D.boundary.owner W.a,D.boundary.owner W.b}:Finset _).card+1:=Finset.card_insert_le _ _
         _ ≤ 3 :=by have t:=Finset.card_insert_le (D.boundary.owner W.a) {D.boundary.owner W.b}
                    simp only [Finset.card_singleton] at t;omega
  have degree:=interior_degree_at_least_four D.normalizedCover D.prepared.private_points x
    (Finset.mem_sdiff.mp L.leaf_mem).2
  omega

include L hb hm hu in
/-- Any parent-to-parent path enclosing this intermediate original leaf neighbour encloses
the leaf itself. A span of four is impossible even if one of the OO faces is an ear. -/
theorem occupied_three {a : Fin D.B} {k t : ℕ} (C : Bridge D a (path D a k))
    (middle : C.middle=p) (short : k≤11) (lo : 0<t) (hi : t<k)
    (leg : VoronoiAdjacent D.center x (D.boundary.owner (path D a t))) : k≤3 := by
  obtain ⟨f,xf,of'⟩:=neighbor_has_face D.normalizedCover (Finset.mem_sdiff.mp L.leaf_mem).2 (mem_neighbors.mpr leg)
  have paid:=closed_arc_star D C (by omega) lo hi f of'
  have xIn : x∈insideSites D C:=Finset.mem_filter.mpr ⟨L.leaf_mem,middle.symm ▸ L.spoke.1.symm,
    f,paid,xf⟩
  have h:=large_cap_counts D (l:=D.B-k) (by omega) short ⟨by omega,by omega⟩ hm C hu
  have positive:=Finset.card_pos.mpr ⟨x,xIn⟩
  by_contra! he
  have same : k=4:=by omega
  have zero:=h.2.1 same
  omega

private theorem add_path (i : Fin D.B) (a b : ℕ) : path D (path D i a) b=path D i (a+b) := by
  unfold path;rw [add_comm a b,Function.iterate_add_apply]

include L hb hm hu in
/-- An actual interval of at most three owner steps simultaneously contains every owner adjacent
to the parent and every owner adjacent to the pendant. Its ends are actual neighbours of the parent. -/
theorem both : ∃ (a : Fin D.B) (k : ℕ),2≤k ∧ k≤3 ∧
    VoronoiAdjacent D.center p (D.boundary.owner a) ∧
    VoronoiAdjacent D.center p (D.boundary.owner (path D a k)) ∧
    ∀j : Fin D.B,VoronoiAdjacent D.center p (D.boundary.owner j) ∨
      VoronoiAdjacent D.center x (D.boundary.owner j) → ∃s≤k,path D a s=j := by
  obtain ⟨W,q,C,_,last,width,sites⟩:=actual_leaf_cap D L ⟨by omega,by omega⟩ hm hu
  let base:=path D W.a 13
  have shift (u : ℕ) : path D base (4+u)=path D W.a u:=by
    apply Fin.ext;simp only [base,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb];omega
  have first : path D base 4=W.a:=by simpa [path] using shift 0
  let S:=(Finset.range 9).filter (fun u=>VoronoiAdjacent D.center p (D.boundary.owner (path D base u)))
  have h4 : 4∈S:=Finset.mem_filter.mpr ⟨by decide,first.symm ▸ W.left.symm⟩
  have hq : 4+q∈S:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),( (shift q).trans last).symm ▸ W.right⟩
  let lo:=S.min' ⟨4,h4⟩
  let hi:=S.max' ⟨4,h4⟩
  have lmem : lo∈S:=Finset.min'_mem _ _
  have hmem : hi∈S:=Finset.max'_mem _ _
  have le4 : lo≤4:=Finset.min'_le _ _ h4
  have geq : 4+q≤hi:=Finset.le_max' _ _ hq
  have upper:=Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  let a:=path D base lo
  have move (z : ℕ) (h : lo≤z) : path D a (z-lo)=path D base z:=by dsimp only [a]; rw [add_path, Nat.add_sub_of_le h]
  let k:=hi-lo
  have left := (Finset.mem_filter.mp lmem).2
  have right := (Finset.mem_filter.mp hmem).2
  have finish : path D a k=path D base hi:=move _ (by omega)
  let Q : Bridge D a (path D a k):=⟨p,L.parent_mem,left.symm,finish.symm ▸ right⟩
  obtain ⟨t,t0,tq,et⟩:=interior_owner D L W C last width sites
  have atT : path D a (4+t-lo)=path D W.a t:=(move _ (by omega)).trans (shift t)
  have k3:=occupied_three D L hb hm hu Q rfl (show k≤11 by dsimp [k];omega)
    (t:=4+t-lo) (by omega) (by dsimp [k];omega) (atT.symm ▸ et)
  refine ⟨a,k,by dsimp [k];omega,k3,left,finish.symm ▸ right,?_⟩
  intro j h
  suffices goal : ∃z,lo≤z ∧ z≤hi ∧ path D base z=j by
    obtain ⟨z,l,h,eq⟩:=goal;exact ⟨z-lo,by dsimp [k];omega,(move _ l).trans eq⟩
  rcases h with parent|pendant
  · have wrap (t : ℕ) (ht : t≤4) (rev : path D j t=W.a) : path D base (4-t)=j := by
      apply Fin.ext
      have orig:=congrArg Fin.val rev
      have jl:=j.isLt;have il:=W.a.isLt
      simp only [base,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb] at orig jl il ⊢
      omega
    rcases owner_close D L hb hm hu W.left.symm parent with ⟨s,sh,eq⟩|⟨s,sh,eq⟩
    · have cut : path D base (4+s)=j:=(shift s).trans eq
      have hit : 4+s∈S:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),cut.symm ▸ parent⟩
      exact ⟨_,Finset.min'_le _ _ hit,Finset.le_max' _ _ hit,cut⟩
    · have cut:=wrap s sh eq
      have hit : 4-s∈S:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),cut.symm ▸ parent⟩
      exact ⟨_,Finset.min'_le _ _ hit,Finset.le_max' _ _ hit,cut⟩
  · have xIn : x∈insideSites D C:=sites.symm ▸ Finset.mem_singleton_self _
    obtain ⟨f,xf,jf⟩:=neighbor_has_face D.normalizedCover (Finset.mem_sdiff.mp L.leaf_mem).2 (mem_neighbors.mpr pendant)
    obtain ⟨s,hs,eq⟩:=Finset.mem_image.mp (owner_on_closed_arc D C (inside_star D C xIn f xf) jf)
    have bound:=Finset.mem_range.mp hs
    exact ⟨4+s,by omega,by omega,(shift s).trans eq⟩

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineEnvelope
