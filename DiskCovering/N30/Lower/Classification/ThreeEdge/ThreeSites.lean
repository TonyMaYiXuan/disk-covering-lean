module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.Seventeen

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeEdge
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.N30.Lower.Classification.ShortSeparator (path)
open DiskCovering.N30.Lower.Classification.ShortCaps (compareWeight edgeFaces edge_faces_zero nonowner_ne)
open scoped Classical BigOperators
noncomputable section

private theorem three_representatives {α : Type*} [DecidableEq α] (A B C : Finset α)
    (a2 : 2≤A.card) (b2 : 2≤B.card) (c2 : 2≤C.card) (all3 : 3≤((A∪B)∪C).card) :
    ∃ u∈A,∃ v∈B,∃ w∈C,u≠v ∧ u≠w ∧ v≠w := by
  obtain ⟨u,hu⟩:=Finset.card_pos.mp (show 0<A.card by omega)
  obtain ⟨v,hv,vu⟩:=Finset.exists_mem_ne (by omega : 1<B.card) u
  let S : Finset α:={u,v}
  have sc : S.card=2:=by simp [S,vu.symm]
  by_cases c : C⊆S
  · have eq:=Finset.eq_of_subset_of_card_le c (by omega)
    have uc : u∈C:=by rw [eq];simp [S]
    have vc : v∈C:=by rw [eq];simp [S]
    by_cases a : A⊆S
    · have no : ¬B⊆S:=by
        intro b
        have bound:=Finset.card_le_card (Finset.union_subset (Finset.union_subset a b) c)
        omega
      obtain ⟨q,hq,free⟩:=Finset.not_subset.mp no
      have side : q≠u ∧ q≠v:=by simpa [S] using free
      exact ⟨u,hu,q,hq,v,vc,side.1.symm,vu.symm,side.2⟩
    · obtain ⟨q,hq,free⟩:=Finset.not_subset.mp a
      have side : q≠u ∧ q≠v:=by simpa [S] using free
      exact ⟨q,hq,v,hv,u,uc,side.2,side.1,vu⟩
  · obtain ⟨w,hw,free⟩:=Finset.not_subset.mp c
    have side : w≠u ∧ w≠v:=by simpa [S] using free
    exact ⟨u,hu,v,hv,w,hw,vu.symm,side.1.symm,side.2.symm⟩

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- Match three genuine interior sites to three distinct exterior neighbors.
The degree-four obstruction to such a matching would give a four-clique. -/
private theorem three_rods {x y z : Fin D.m} (hx : x∈D.interiorSites) (hy : y∈D.interiorSites)
    (hz : z∈D.interiorSites) :
    let T : Finset (Fin D.m):={x,y,z}
    ∃ u∈neighbors D.center x\T,∃ v∈neighbors D.center y\T,∃ w∈neighbors D.center z\T,
      u≠v ∧ u≠w ∧ v≠w := by
  dsimp only
  let T : Finset (Fin D.m):={x,y,z}
  let N:=neighbors D.center
  let F:=fun a=>N a\T
  have peel {a b c : Fin D.m} (ord : T={a,b,c}) (ha : a∈D.interiorSites) :
      2≤(F a).card ∧ ((F a).card≤2 → VoronoiAdjacent D.center a b) := by
    have degree:=interior_degree_at_least_four D.normalizedCover D.prepared.private_points a (Finset.mem_sdiff.mp ha).2
    have sub : N a⊆insert b (insert c (F a)):=by
      intro j hj
      have ja : j≠a:=(mem_neighbors.mp hj).1.symm
      by_cases tr : j∈T
      · rw [ord] at tr; simp only [Finset.mem_insert,Finset.mem_singleton] at tr ⊢; tauto
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hj,tr⟩))
    have n:=Finset.card_le_card sub
    have i:=Finset.card_insert_le c (F a)
    have j:=Finset.card_insert_le b (insert c (F a))
    change 4≤(N a).card at degree
    refine ⟨by omega,?_⟩
    intro low
    by_contra no
    have sub' : N a⊆insert c (F a):=by
      intro t ht
      rcases Finset.mem_insert.mp (sub ht) with h|h
      · exact (no (mem_neighbors.mp (h ▸ ht))).elim
      · exact h
    have := Finset.card_le_card sub'
    omega
  have p:=peel (a:=x) (b:=y) (c:=z) rfl hx
  have q:=peel (a:=y) (b:=z) (c:=x) (by ext; simp [T]; tauto) hy
  have r:=peel (a:=z) (b:=x) (c:=y) (by ext; simp [T]; tauto) hz
  let U:=(F x∪F y)∪F z
  have fx : F x⊆U:=fun a h=>Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have fy : F y⊆U:=fun a h=>Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have fz : F z⊆U:=fun a h=>Finset.mem_union_right _ h
  apply three_representatives _ _ _ p.1 q.1 r.1
  change 3≤U.card
  by_contra! low
  have ap:=p.1
  have bp:=q.1
  have cp:=r.1
  have X:=Finset.eq_of_subset_of_card_le fx (by omega : U.card≤(F x).card)
  have Y:=Finset.eq_of_subset_of_card_le fy (by omega : U.card≤(F y).card)
  have Z:=Finset.eq_of_subset_of_card_le fz (by omega : U.card≤(F z).card)
  obtain ⟨a,ax⟩:=Finset.card_pos.mp (show 0<(F x).card by omega)
  have ex:=mem_neighbors.mp (Finset.mem_sdiff.mp ax).1
  have ey:=mem_neighbors.mp (Finset.mem_sdiff.mp (show a∈F y from Y.symm ▸ (X ▸ ax))).1
  have ez:=mem_neighbors.mp (Finset.mem_sdiff.mp (show a∈F z from Z.symm ▸ (X ▸ ax))).1
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent D.normalizedCover D.prepared.private_points
    (p.2 (by rw [X]; omega)) (r.2 (by rw [Z]; omega)).symm ex (q.2 (by rw [Y]; omega)) ey ez

private theorem separate_debits {x u y v : Fin D.m} (xu : x≠u) (xy : x≠y) (xv : x≠v)
    (uy : u≠y) (uv : u≠v) (yv : y≠v) : Disjoint (edgeFaces D x u) (edgeFaces D y v) := by
  apply Finset.disjoint_left.mpr
  intro f hf hg
  have a := (Finset.mem_filter.mp hf).2
  have b := (Finset.mem_filter.mp hg).2
  have sub : ({x,u,y,v} : Finset (Fin D.m)) ⊆ f.val := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨a.1,a.2,b⟩
  have card := Finset.card_le_card sub
  have four : ({x,u,y,v} : Finset (Fin D.m)).card=4 := by simp [xu,xy,xv,uy,uv,yv]
  rw [four,D.face_card f] at card
  omega

/-- Three distinct interior labels debit six distinct original faces in addition
to the signed boundary rank integral. -/
theorem three_inside_count {i : Fin D.B} {k : ℕ} (h0 : 0<k) (hk : k<D.B) (P : Cut D i (path D i k))
    {x y z : Fin D.m} (hx : x∈insideSites D P) (hy : y∈insideSites D P) (hz : z∈insideSites D P)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) : k+7≤(capFaces D P).card := by
  obtain ⟨ix,xp,xs,_⟩:=Finset.mem_filter.mp hx
  obtain ⟨iy,yp,ys,_⟩:=Finset.mem_filter.mp hy
  obtain ⟨iz,zp,zs,_⟩:=Finset.mem_filter.mp hz
  obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw⟩:=three_rods D ix iy iz
  have xu:=mem_neighbors.mp (Finset.mem_sdiff.mp hu).1
  have yv:=mem_neighbors.mp (Finset.mem_sdiff.mp hv).1
  have zw:=mem_neighbors.mp (Finset.mem_sdiff.mp hw).1
  have outside {a : Fin D.m} (h : a∉({x,y,z}:Finset _)) : a≠x ∧ a≠y ∧ a≠z:=by simpa using h
  obtain ⟨ux,uy,uz⟩:=outside (Finset.mem_sdiff.mp hu).2
  obtain ⟨vx,vy,vz⟩:=outside (Finset.mem_sdiff.mp hv).2
  obtain ⟨wx,wy,wz⟩:=outside (Finset.mem_sdiff.mp hw).2
  obtain ⟨b,hb,hs,hp⟩:=exists_ranks D hk P
  let r:=fun a=>if a=x then b u else if a=y then b v else if a=z then b w else b a
  have ru : r x=r u:=by simp [r,ux,uy,uz]
  have rv : r y=r v:=by simp [r,xy.symm,vx,vy,vz]
  have rw' : r z=r w:=by simp [r,xz.symm,yz.symm,wx,wy,wz]
  have dis₁:=separate_debits D xu.1 xy vx.symm uy uv yv.1
  have dis₂:=separate_debits D xu.1 xz wx.symm uz uw zw.1
  have dis₃:=separate_debits D yv.1 yz wy.symm vz vw zw.1
  have inc {a t : Fin D.m} (ha : a∈insideSites D P) : edgeFaces D a t⊆capFaces D P:=
    fun f hf=>inside_star D P ha f (Finset.mem_filter.mp hf).2.1
  have pair {a t : Fin D.m} (ha : a∈D.interiorSites) (e : VoronoiAdjacent D.center a t) :
      (edgeFaces D a t).card=2:=interior_pair_faces_card D.normalizedCover (Finset.mem_sdiff.mp ha).2 e
  have bill:=rank_budget D h0 hk P r
    (fun t ht=>by simp [r,(nonowner_ne D ix _).symm,(nonowner_ne D iy _).symm,(nonowner_ne D iz _).symm,hb t ht])
    (by simp [r,xs.symm,ys.symm,zs.symm,hs]) (by simp [r,xp.symm,yp.symm,zp.symm,hp])
    ((edgeFaces D x u∪edgeFaces D y v)∪edgeFaces D z w)
    (Finset.union_subset (Finset.union_subset (inc hx) (inc hy)) (inc hz)) (by
      intro f hf
      rcases Finset.mem_union.mp hf with a|a
      · rcases Finset.mem_union.mp a with h|h
        · exact edge_faces_zero D xu.1 r ru f h
        · exact edge_faces_zero D yv.1 r rv f h
      · exact edge_faces_zero D zw.1 r rw' f a)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dis₂,dis₃⟩),
    Finset.card_union_of_disjoint dis₁,pair ix xu,pair iy yv,pair iz zw] at bill
  omega

/-- A short three-edge cap can enclose at most two original nonowners at thirty
sites for B16, and for B17 or B18 when the outer edge faces are distinct. -/
theorem two_site_capacity {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k))
    (hm : D.m≤30) (hb : D.B=16 ∨ ((D.B=17 ∨ D.B=18) ∧ Function.Injective (DiskCovering.N30.Lower.Classification.BoundaryFacePrices.face D)))
    (hU : D.rho<upperRadius) (h0 : 0<k) (short : k+10≤D.B) : (insideSites D P).card≤2 := by
  by_contra! many
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩:=Finset.two_lt_card_iff.mp many
  have need:=three_inside_count D h0 (by omega) P hx hy hz xy xz yz
  have sizes : (outsideFaces D P).card+(capFaces D P).card=D.faces.card:=by
    rw [outsideFaces,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
    exact Fintype.card_coe _
  have all:=(diagram_faces D).2
  rcases hb with b|⟨b,inj⟩
  · have := residual_faces D P b hU h0 (by omega)
    omega
  · rcases b with b|b
    · have := seventeen_residual D P b inj hU h0 (by omega)
      omega
    · have := eighteen_residual D P b inj hU h0 (by omega)
      omega

/-- A true deep point needs at least four nonowner neighbors. With only two
interior labels, even counting both separator vertices cannot supply its star. -/
theorem deep_free {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k))
    (small : (insideSites D P).card≤2) :
    Disjoint (insideSites D P) (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center) := by
  apply Finset.disjoint_left.mpr
  intro x hx deep
  have dx:=(Finset.mem_sdiff.mp deep).1
  have dn:=(Finset.mem_sdiff.mp deep).2
  have hi:=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp dx
  have large:=interior_degree_at_least_four D.normalizedCover D.prepared.private_points x hi
  let R:=(insideSites D P).erase x
  have rc : R.card≤1:=by dsimp [R];rw [Finset.card_erase_of_mem hx];omega
  have inc : neighbors D.center x⊆insert P.p (insert P.s R):=by
    intro z h
    have adj:=mem_neighbors.mp h
    by_cases a : z=P.p
    · exact Finset.mem_insert.mpr (Or.inl a)
    by_cases b : z=P.s
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl b))
    have inz : z∈D.interiorSites:=by
      apply DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr
      intro out
      exact dn (Finset.mem_filter.mpr ⟨dx,z,out,adj⟩)
    obtain ⟨f,xf,zf⟩:=neighbor_has_face D.normalizedCover hi h
    have zcap : z∈insideSites D P:=Finset.mem_filter.mpr ⟨inz,a,b,f,inside_star D P hx f xf,zf⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨adj.1.symm,zcap⟩))
  have bound:=Finset.card_le_card inc
  have a:=Finset.card_insert_le P.p (insert P.s R)
  have b:=Finset.card_insert_le P.s R
  omega

theorem no_deep_in_short_cap {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k))
    (hm : D.m≤30) (hb : D.B=16 ∨ ((D.B=17 ∨ D.B=18) ∧ Function.Injective (DiskCovering.N30.Lower.Classification.BoundaryFacePrices.face D)))
    (hU : D.rho<upperRadius) (h0 : 0<k) (short : k+10≤D.B) :
    Disjoint (insideSites D P) (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center) :=
  deep_free D P (two_site_capacity D P hm hb hU h0 short)

end
end DiskCovering.N30.Lower.Classification.ThreeEdge
