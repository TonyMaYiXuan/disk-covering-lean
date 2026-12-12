module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.Integral

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeEdge
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.N30.Lower.Classification.ShortSeparator hiding Bridge no_jump short_span endpoint_angle
open DiskCovering.N30.Lower.Classification.ShortCaps hiding capChain capFaces cap_edge coefficients insideSites inside_star exists_ranks rank_budget
  rank_integral two_inside_count
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def insideSites {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k)) :=
  D.interiorSites.filter fun x=>x≠P.p ∧ x≠P.s ∧ ∃ f∈capFaces D P,x∈f.val

theorem cut_vertex_zero {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k)) {x : Fin D.m}
    (hx : x∈D.interiorSites) (p : x≠P.p) (s : x≠P.s) (e : Edge D.center) (xe : x∈e.val) :
    capChain D P e=0 := by
  have ne {a b : Fin D.m} {h : VoronoiAdjacent D.center a b} (xa : x≠a) (xb : x≠b) : e≠edgeOfAdjacent h:=by
    intro eq
    have hh:=eq ▸ xe
    simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton, xa, xb, or_self] at hh
  have hl : e≠edgeOfAdjacent P.left.symm:=ne p (nonowner_ne D hx _)
  have hm : e≠edgeOfAdjacent P.middle.symm:=ne s p
  have hr : e≠edgeOfAdjacent P.right.symm:=ne (nonowner_ne D hx _) s
  simp [capChain,outer_zero D hx xe,atom,hl,hm,hr]

theorem inside_star {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k)) {x : Fin D.m}
    (hx : x∈insideSites D P) (g : D.Face) (xg : x∈g.val) : g∈capFaces D P := by
  obtain ⟨int,xp,xs,f,hf,xf⟩:=Finset.mem_filter.mp hx
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro zero
  exact (Finset.mem_filter.mp hf).2 (incident_faces_zero_of_one_zero D.normalizedCover _ x
    (fun e he=>(cap_edge D P e).trans (cut_vertex_zero D P int xp xs e he)) g xg zero f xf)

theorem exists_ranks {i : Fin D.B} {k : ℕ} (hk : k<D.B) (P : Cut D i (path D i k)) :
    ∃ h : Fin D.m→ℕ,(∀ t≤k,h (D.boundary.owner (path D i t))=t) ∧ h P.s=k+1 ∧ h P.p=k+2 := by
  let site:=fun t : ℕ=>D.boundary.owner (path D i t)
  let h:=fun u : Fin D.m=>if q : ∃ j : Fin (k+1),site j.val=u then (Classical.choose q).val
    else if u=P.s then k+1 else k+2
  have inj {a b : ℕ} (ha : a≤k) (hb : b≤k) (eq : site a=site b) : a=b:=
    path_injOn D i (show k+1≤D.B by omega) (Finset.mem_range.mpr (by omega))
      (Finset.mem_range.mpr (by omega)) (D.boundary.owner_injective eq)
  have ord (t : ℕ) (ht : t≤k) : h (site t)=t:=by
    have q : ∃ j : Fin (k+1),site j.val=site t:=⟨⟨t,by omega⟩,rfl⟩
    rw [show h (site t)=_ from dite_eq_left q]
    exact inj (by have hh:=(Classical.choose q).isLt; omega) ht (Classical.choose_spec q)
  have no {u : Fin D.m} (hu : u∈D.interiorSites) : ¬∃ j : Fin (k+1),site j.val=u:=
    fun ⟨j,eq⟩=>nonowner_ne D hu _ eq.symm
  exact ⟨h,ord,by simp [h,no P.s_inside],by simp [h,no P.p_inside,P.middle.1]⟩

theorem rank_integral {i : Fin D.B} {k : ℕ} (h0 : 0<k) (hk : k<D.B) (P : Cut D i (path D i k))
    (h : Fin D.m→ℕ) (site : ∀ t≤k,h (D.boundary.owner (path D i t))=t)
    (hs : h P.s=k+1) (hp : h P.p=k+2) :
    (∑ f∈capFaces D P,∑ e∈directedEdges (positiveTriangle f),compareWeight (h e.1) (h e.2))=(k:ℝ)+1 := by
  let w:=fun e : Fin D.m × Fin D.m=>compareWeight (h e.1) (h e.2)
  have total : (∑ t∈steps D i k,w (outerPair D t))=(k:ℝ):=by
    rw [steps,Finset.sum_image (path_injOn D i hk.le)]
    calc
      _ = ∑ _t∈Finset.range k,(1:ℝ):=by
        apply Finset.sum_congr rfl
        intro t ht
        change compareWeight (h (D.boundary.owner (path D i t)))
          (h (D.boundary.owner (D.boundary.next (path D i t))))=1
        rw [←path_step,site t (Finset.mem_range.mp ht).le,site (t+1) (Finset.mem_range.mp ht)]
        simp [compareWeight]
      _ = _:=by simp
  have a : h (D.boundary.owner i)=0:=site 0 (Nat.zero_le _)
  have b:=site k le_rfl
  have p1 : w (D.boundary.owner i,P.p)=1:=by simp [w,a,hp,compareWeight]
  have p2 : w (P.p,P.s)= -1:=by simp [w,hp,hs,compareWeight]
  have p3 : w (P.s,D.boundary.owner (path D i k))= -1:=by simp [w,hs,b,compareWeight]
  have H:=cap_integral D h0 hk P w (fun _ _=>compare_antisymm _ _)
  rw [total,p1,p2,p3] at H
  linarith only [H]

theorem rank_budget {i : Fin D.B} {k : ℕ} (h0 : 0<k) (hk : k<D.B) (P : Cut D i (path D i k))
    (h : Fin D.m→ℕ) (site : ∀ t≤k,h (D.boundary.owner (path D i t))=t)
    (hs : h P.s=k+1) (hp : h P.p=k+2) (T : Finset D.Face) (sub : T⊆capFaces D P)
    (null : ∀ f∈T,(∑ e∈directedEdges (positiveTriangle f), compareWeight (h e.1) (h e.2))=0) :
    k+1+T.card≤(capFaces D P).card := by
  let w:=fun f : D.Face=>∑e∈directedEdges (positiveTriangle f),compareWeight (h e.1) (h e.2)
  have z : (∑ f∈T,w f)=0:=Finset.sum_eq_zero null
  have sum:=Finset.sum_sdiff sub (f:=w)
  have H:=rank_integral D h0 hk P h site hs hp
  change (∑ f∈capFaces D P,w f)=(k:ℝ)+1 at H
  rw [z,add_zero,H] at sum
  have hh:=Finset.sum_le_sum (s:=capFaces D P\T) (fun f _=>face_compare D f h)
  change (∑ f∈capFaces D P\T,w f)≤_ at hh
  simp only [sum,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  have hnat : k+1≤(capFaces D P\T).card:=by exact_mod_cast hh
  have card:=Finset.card_sdiff_add_card_eq_card sub
  omega

private theorem edge_faces_card {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k))
    {x u : Fin D.m} (hx : x∈insideSites D P) (h : VoronoiAdjacent D.center x u) :
    (edgeFaces D x u).card=2 :=
  interior_pair_faces_card D.normalizedCover (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 h

private theorem edge_faces_sub {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k))
    {x u : Fin D.m} (hx : x∈insideSites D P) : edgeFaces D x u ⊆ capFaces D P :=
  fun f hf => inside_star D P hx f (Finset.mem_filter.mp hf).2.1

theorem one_inside_count {i : Fin D.B} {k : ℕ} (hk₀ : 0<k) (hk : k<D.B)
    (P : Cut D i (path D i k)) {x : Fin D.m} (hx : x∈insideSites D P) :
    k+3≤(capFaces D P).card:=by
  obtain ⟨b,hb,hs,hp⟩:=exists_ranks D hk P
  obtain ⟨inner,xp,xs,_⟩:=Finset.mem_filter.mp hx
  obtain ⟨u,edge,_⟩:=choose_neighbor D inner ∅ (by simp)
  let r:=fun t=>if t=x then b u else b t
  have eq : r x = r u := by simp [r]
  have budget:=rank_budget D hk₀ hk P r
    (fun t ht=>by simp [r,(nonowner_ne D inner _).symm,hb t ht])
    (by simp [r,xs.symm,hs]) (by simp [r,xp.symm,hp]) (edgeFaces D x u)
    (edge_faces_sub D P hx) (edge_faces_zero D edge.1 r eq)
  rw [edge_faces_card D P hx edge] at budget
  omega

theorem two_inside_count {i : Fin D.B} {k : ℕ} (hk₀ : 0 < k) (hk : k<D.B)
    (P : Cut D i (path D i k)) {x y : Fin D.m}
    (hx : x∈insideSites D P) (hy : y∈insideSites D P) (hxy : x≠y) :
    k+5 ≤ (capFaces D P).card := by
  obtain ⟨b,hb,hs,hp⟩ := exists_ranks D hk P
  have h₁ := (Finset.mem_filter.mp hx).1
  have h₂ := (Finset.mem_filter.mp hy).1
  have hxp := (Finset.mem_filter.mp hx).2.1
  have hxs := (Finset.mem_filter.mp hx).2.2.1
  have hyp := (Finset.mem_filter.mp hy).2.1
  have hys := (Finset.mem_filter.mp hy).2.2.1
  obtain ⟨u,hxu,hu⟩ := choose_neighbor D h₁ {y} (by simp)
  have huy : u≠y := fun h => hu (Finset.mem_singleton.mpr h)
  obtain ⟨v,hyv,hv⟩ := choose_neighbor D h₂ {x,u} (Finset.card_le_two.trans (by decide))
  have hvx : v≠x := fun h => hv (h ▸ Finset.mem_insert_self _ _)
  have hvu : v≠u := fun h => hv (by simp [h])
  let r := fun t => if t=x then b u else if t=y then b v else b t
  have hru : r x=r u := by simp [r,hxu.1.symm,huy]
  have hrv : r y=r v := by simp [r,hxy.symm,hvx,hyv.1.symm]
  have hdis : Disjoint (edgeFaces D x u) (edgeFaces D y v) := by
    apply Finset.disjoint_left.mpr
    intro f hf hg
    have hxuf := (Finset.mem_filter.mp hf).2
    have hyvf := (Finset.mem_filter.mp hg).2
    have hsub : ({x,u,y,v} : Finset (Fin D.m)) ⊆ f.val := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨hxuf.1,hxuf.2,hyvf⟩
    have hh := Finset.card_le_card hsub
    have h4 : ({x,u,y,v} : Finset (Fin D.m)).card=4 := by
      simp [hxu.1,hxy,hvx.symm,huy,hvu.symm,hyv.1]
    rw [h4,D.face_card f] at hh
    omega
  have h := rank_budget D hk₀ hk P r
    (fun t ht => by simp [r,(nonowner_ne D h₁ _).symm,(nonowner_ne D h₂ _).symm,hb t ht])
    (by simp [r,hxs.symm,hys.symm,hs]) (by simp [r,hxp.symm,hyp.symm,hp]) (edgeFaces D x u ∪ edgeFaces D y v)
    (Finset.union_subset (edge_faces_sub D P hx) (edge_faces_sub D P hy)) (by
      intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · exact edge_faces_zero D hxu.1 r hru f hf
      · exact edge_faces_zero D hyv.1 r hrv f hf)
  rw [Finset.card_union_of_disjoint hdis,edge_faces_card D P hx hxu,edge_faces_card D P hy hyv] at h
  exact h

end
end DiskCovering.N30.Lower.Classification.ThreeEdge
