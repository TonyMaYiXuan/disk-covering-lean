module

public import DiskCovering.N30.Lower.Classification.ShortCapsFifteenPrice
public import DiskCovering.N30.Lower.Classification.ShortCapsCycle

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem fifteen_consecutive {i j : Fin D.B} (h15 : D.B=15) (hU : D.rho<upperRadius)
    (e : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner j)) :
    path D i 1=j ∨ path D j 1=i := by
  rcases shorter_order D i j (fun h=>e.1 (congrArg D.boundary.owner h)) (by omega) with
    ⟨k,hk,hs,_,ends⟩|⟨k,hk,hs,_,ends⟩
  · have H := chord_span D (l:=D.B-k) (k:=k) (by omega) hU (ends.symm ▸ e)
    exact Or.inl ((show k=1 by omega) ▸ ends)
  · have H := chord_span D (l:=D.B-k) (k:=k) (by omega) hU (ends.symm ▸ e.symm)
    exact Or.inr ((show k=1 by omega) ▸ ends)

theorem mixed_span_fifteen (h15 : D.B=15) (hU : D.rho<upperRadius) : MixedSpan D := by
  intro f _ i j ha hb hab
  rcases fifteen_consecutive D h15 hU (original_pair D hab ha hb) with h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem no_owner_face_fifteen (h15 : D.B=15) (hU : D.rho<upperRadius)
    (x : InteriorVertex D.center) (f : D.Face) : ¬IsOwnerFace D f := by
  intro hO
  obtain ⟨g,⟨⟨a,b⟩,ef,eg⟩,_⟩ := owner_touch_mixed D (mixed_span_fifteen D h15 hU) x f hO
  obtain ⟨_,_,af,bf,ab,_⟩ := directed_edge_owners D.normalizedCover f ef
  obtain ⟨_,_,bg,ag,_⟩ := directed_edge_owners D.normalizedCover g eg
  have ne : f≠g := fun h=>DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f ef (h ▸ eg)
  obtain ⟨i,hi⟩ := (D.boundary.owner_range a).mp (hO af)
  obtain ⟨j,hj⟩ := (D.boundary.owner_range b).mp (hO bf)
  simp only [←hi,←hj] at af bf ag bg ab
  rcases fifteen_consecutive D h15 hU (original_pair D ab af bf) with e|e
  · rw [show path D i 1=D.boundary.next i from path_step D i 0] at e
    exact ne (common_outer_impossible D i af (e ▸ bf) ag (e ▸ bg))
  · rw [show path D j 1=D.boundary.next j from path_step D j 0] at e
    exact ne (common_outer_impossible D j bf (e ▸ af) bg (e ▸ ag))

def ownerNeighbors (x : InteriorVertex D.center) : Set (Neighbor D.center x.val) :=
  {a | a.val∈unitBoundaryCells D.center}

private theorem arc_link {x : InteriorVertex D.center} {i : Fin D.B} {k : ℕ}
    (P : Bridge D i (path D i k)) (mid : P.middle=x.val) (hk : 0<k) (hs : k≤9) (hb : D.B=15)
    (hN : D.m≤30) (hU : D.rho<upperRadius) (a b : ownerNeighbors D x)
    (ha : a.val.val=D.boundary.owner i) (hb' : b.val.val=D.boundary.owner (path D i k)) :
    ((activeLink D.center x.val).induce (ownerNeighbors D x)).Reachable a b := by
  let G := (activeLink D.center x.val).induce (ownerNeighbors D x)
  have empty := fifteen_cap_empty D P hk (by omega) hb hN hU
  have path_through (t : ℕ) (ht : t≤k) :
      ∃ u : ownerNeighbors D x,u.val.val=D.boundary.owner (path D i t) ∧ G.Reachable a u := by
    induction t with
    | zero => exact ⟨a,ha,.rfl⟩
    | succ t ih =>
      obtain ⟨u,hu,r⟩ := ih (by omega)
      have hmem : path D i t∈steps D i k := Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr (by omega),rfl⟩
      obtain ⟨f,hf,ef⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp
        (arc_on_cap D (by omega) P hmem)).1
      obtain ⟨_,_,hf₁,hf₂,neq,_⟩ := directed_edge_owners D.normalizedCover f ef
      change D.boundary.owner (path D i t)∈f.val at hf₁
      change D.boundary.owner (D.boundary.next (path D i t))∈f.val at hf₂
      change D.boundary.owner (path D i t)≠D.boundary.owner (D.boundary.next (path D i t)) at neq
      rw [←path_step] at hf₂ neq
      obtain ⟨z,hzf,hz⟩ := Finset.not_subset.mp (no_owner_face_fifteen D hb hU x f)
      have hzm : z=P.middle := by
        by_contra n
        have H : z∈insideSites D P := Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hz⟩,n,f,hf,hzf⟩
        rw [empty] at H
        exact Finset.notMem_empty _ H
      have xf : x.val∈f.val := hzm.trans mid ▸ hzf
      let j := path D i (t+1)
      have xv : x.val≠D.boundary.owner j := fun h=>(Finset.mem_sdiff.mp x.property).2
        (h ▸ D.boundary.owner_boundary j)
      let v : ownerNeighbors D x := ⟨⟨D.boundary.owner j,original_pair D xv xf hf₂⟩,D.boundary.owner_boundary j⟩
      have edge : G.Adj u v := by
        apply (activeLink_adj_iff u.val v.val).mpr
        refine ⟨fun H=>neq (hu.symm.trans (congrArg Subtype.val H)),f,xf,hu ▸ hf₁,hf₂⟩
      exact ⟨v,rfl,r.trans edge.reachable⟩
  obtain ⟨u,hu,r⟩ := path_through k le_rfl
  exact (show u=b from Subtype.ext (Subtype.ext (hu.trans hb'.symm))) ▸ r

/-- In the actual link of a nonowner, every pair of boundary neighbors is joined
through consecutive true outer faces of an empty cap. -/
theorem owner_neighbors_connected (x : InteriorVertex D.center) (h15 : D.B=15) (hN : D.m≤30)
    (hU : D.rho<upperRadius) : ((activeLink D.center x.val).induce (ownerNeighbors D x)).Preconnected := by
  intro a b
  obtain ⟨i,hi⟩ := (D.boundary.owner_range a.val.val).mp a.property
  obtain ⟨j,hj⟩ := (D.boundary.owner_range b.val.val).mp b.property
  by_cases eq : i=j
  · have ab : a=b := Subtype.ext (Subtype.ext (hi.symm.trans ((congrArg D.boundary.owner eq).trans hj)))
    exact ab ▸ SimpleGraph.Reachable.rfl
  have build (u v : ownerNeighbors D x) (s t : Fin D.B) (hs : D.boundary.owner s=u.val.val)
      (ht : D.boundary.owner t=v.val.val) (k : ℕ) (h0 : 0<k) (hk : k≤9) (endpt : path D s k=t) :
      ((activeLink D.center x.val).induce (ownerNeighbors D x)).Reachable u v := by
    have hv := (congrArg D.boundary.owner endpt).trans ht
    let P : Bridge D s (path D s k) := ⟨x.val,x.property,hs ▸ u.val.property.symm,hv ▸ v.val.property⟩
    exact arc_link D P rfl h0 hk h15 hN hU u v hs.symm hv.symm
  rcases shorter_order D i j eq (by omega) with ⟨k,h0,hk,_,e⟩|⟨k,h0,hk,_,e⟩
  · exact build a b i j hi hj k h0 hk e
  · exact (build b a j i hj hi k h0 hk e).symm

theorem fifteen_noncut (x : InteriorVertex D.center) (h15 : D.B=15) (hN : D.m≤30)
    (hU : D.rho<upperRadius) : Combinatorics.RootBlock.NonCut (adj D.center) x := by
  let U := ownerNeighbors D x
  let G := activeLink D.center x.val
  have xi := (Finset.mem_sdiff.mp x.property).2
  have hc := cycle_complement G (activeLink_connected D.normalizedCover xi)
    (activeLink_degree_two D.normalizedCover xi) U (owner_neighbors_connected D x h15 hN hU)
  apply Combinatorics.RootBlock.noncut_of_neighbor_paths (adj D.center) (fun v hv=>hv.1 rfl) (adj_symm D.center) x
  intro a b exa exb
  let Uc : Set (Neighbor D.center x.val) := Uᶜ
  let f : Uc → InteriorVertex D.center := fun z => ⟨z.val.val,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,z.property⟩⟩
  let p : Uc := ⟨⟨a.val,exa⟩,(Finset.mem_sdiff.mp a.property).2⟩
  let q : Uc := ⟨⟨b.val,exb⟩,(Finset.mem_sdiff.mp b.property).2⟩
  refine ⟨fun H=>exa.1 (congrArg Subtype.val H).symm,fun H=>exb.1 (congrArg Subtype.val H).symm,?_⟩
  apply Combinatorics.RootBlock.reachable_map ((G.induce Uc).Adj) (Combinatorics.RootBlock.edgeWithout (adj D.center) x) f
      (x:=p) (y:=q) ?_ ((SimpleGraph.reachable_iff_reflTransGen _ _).mp (hc p q))
  intro u v e
  obtain ⟨nu,nv,uv⟩ := activeLink_edge_sites D.normalizedCover (show G.Adj u.val v.val from e)
  exact ⟨fun H=>nu (congrArg Subtype.val H),fun H=>nv (congrArg Subtype.val H),uv⟩

/-- The full fifteen-owner nonowner graph is the autonomous original block. -/
theorem fifteen_block {ρ : ℝ} (M : StrictModel ρ) (h15 : M.diagram.B=15) (hN : M.diagram.m≤30) :
    originalBlock M.root=M.diagram.interiorSites := by
  apply Finset.Subset.antisymm (originalBlock_subset M.root)
  intro z hz
  let x : InteriorVertex M.diagram.center := ⟨z,hz⟩
  have hU := M.diagram.rho_lt.trans radius_lt_upperRadius
  have reach := connected_of_mixed_span M.diagram (mixed_span_fifteen M.diagram h15 hU) M.root x
  apply (mem_originalBlock M.root x).mpr
  exact (Combinatorics.RootBlock.mem_block _).mpr ⟨reach,fun s hs hx=>fifteen_noncut M.diagram s h15 hN hU
    M.root x hs.symm hx.symm reach⟩

end
end DiskCovering.N30.Lower.Classification.ShortCaps
