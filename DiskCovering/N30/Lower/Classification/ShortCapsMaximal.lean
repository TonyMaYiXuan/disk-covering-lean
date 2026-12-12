module

public import DiskCovering.N30.Lower.Classification.ShortCapsFifteenBlock
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- Every original face at a strictly intermediate boundary label of the short
arc is on the cap side. Propagation follows the connected actual boundary link. -/
theorem closed_arc_star {i : Fin D.B} {k t : ℕ} (P : Bridge D i (path D i k))
    (hk : k<D.B) (ht0 : 0<t) (htt : t<k) (f : D.Face)
    (hf : D.boundary.owner (path D i t)∈f.val) : f∈capFaces D P := by
  let j := path D i t
  let z := D.boundary.owner j
  have inj := path_injOn D i (k:=k+1) (by omega)
  have distinct {a b : ℕ} (ha : a≤k) (hb : b≤k) (hn : a≠b) :
      D.boundary.owner (path D i a)≠D.boundary.owner (path D i b) := fun h=>hn
    (inj (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (D.boundary.owner_injective h))
  have za : z≠D.boundary.owner i := distinct (by omega) (by omega : 0≤k) (by omega)
  have zb : z≠D.boundary.owner (path D i k) := distinct (by omega) le_rfl (by omega)
  have zm : z≠P.middle := fun h=>(Finset.mem_sdiff.mp P.inside).2 (h ▸ D.boundary.owner_boundary j)
  let marked := fun u : Neighbor D.center z => ∃g∈capFaces D P,z∈g.val ∧ u.val∈g.val
  have transfer (u : Neighbor D.center z) (f g : D.Face) (hs : f∈capFaces D P)
      (h₁ : z∈f.val) (h₂ : u.val∈f.val) (h₃ : z∈g.val) (h₄ : u.val∈g.val) : g∈capFaces D P := by
    let e := edgeOfAdjacent u.property
    have tf : touch f e := Finset.insert_subset_iff.mpr ⟨h₁,Finset.singleton_subset_iff.mpr h₂⟩
    have tg : touch g e := Finset.insert_subset_iff.mpr ⟨h₃,Finset.singleton_subset_iff.mpr h₄⟩
    have ze : z∈e.val := Finset.mem_insert_self _ _
    by_cases out : ∃v,e=outerRod D v
    · obtain ⟨v,hv⟩ := out
      rw [hv] at tf tg
      have fg := common_outer_impossible D v (tf (Finset.mem_insert_self _ _)) (tf (by simp [outerRod,edgeOfAdjacent]))
        (tg (Finset.mem_insert_self _ _)) (tg (by simp [outerRod,edgeOfAdjacent]))
      exact fg ▸ hs
    · have l : e≠edgeOfAdjacent P.left.symm := by
        intro h
        rw [h] at ze
        rcases Finset.mem_insert.mp ze with H|H
        · exact zm H
        · exact za (Finset.mem_singleton.mp H)
      have r : e≠edgeOfAdjacent P.right.symm := by
        intro h
        rw [h] at ze
        rcases Finset.mem_insert.mp ze with H|H
        · exact zb H
        · exact zm (Finset.mem_singleton.mp H)
      have a0 : arcChain D i k e=0 := by
        simp only [arcChain,Finset.sum_apply]
        exact Finset.sum_eq_zero (fun u _ => ite_eq_right (fun h=>out ⟨_,h⟩))
      have zero : edgeCoefficient (coefficients D P) e=0 := by rw [cap_edge]; simp [capChain,atom,a0,l,r]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        nonzero_across_edge D.normalizedCover _ e zero tf tg (Finset.mem_filter.mp hs).2⟩
  have er := arc_on_cap D hk.le P (Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr htt,rfl⟩ :
    j∈steps D i k)
  obtain ⟨g,hg,eg⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp er).1
  obtain ⟨_,_,hz,hy,ne,_⟩ := directed_edge_owners D.normalizedCover g eg
  let start : Neighbor D.center z := ⟨D.boundary.owner (D.boundary.next j),original_pair D ne hz hy⟩
  have hs : marked start := ⟨g,hg,hz,hy⟩
  have reaches (v : Neighbor D.center z) : marked v := by
    have h := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.activeLink_connected D.boundary D.normalizedCover D.rho_half j).preconnected start v
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact hs
    | @tail a b hp e ih =>
      obtain ⟨_,g,hzg,hag,hbg⟩ := (activeLink_adj_iff a b).mp e
      obtain ⟨f,hc,hzf,haf⟩ := ih
      exact ⟨g,transfer a f g hc hzf haf hzg hag,hzg,hbg⟩
  obtain ⟨v,hv,vz,_⟩ := face_exists_third_label f z z
  let u : Neighbor D.center z := ⟨v,original_pair D vz.symm hf hv⟩
  obtain ⟨g,hg,hzg,hvg⟩ := reaches u
  exact transfer u g f hg hzg hvg hf hv

theorem common_three {a j : Fin D.B} {p : Fin D.m} (h16 : D.B=16) (hN : D.m≤30)
    (hU : D.rho<upperRadius) (hp : p∈D.interiorSites) (ea : VoronoiAdjacent D.center p (D.boundary.owner a))
    (ej : VoronoiAdjacent D.center p (D.boundary.owner j)) : delta D a j≤3 ∨ 13≤delta D a j := by
  by_cases h : a=j
  · subst j; left; simp [delta, Fin.val_sub]
  rcases shorter_order D a j h (by omega) with ⟨k,h0,hk,_,e⟩|⟨k,h0,hk,_,e⟩
  · let P : Bridge D a (path D a k) := ⟨p,hp,ea.symm,by rwa [e]⟩
    have lim := (actual_span_bounds D (l:=D.B-k) (by omega) (by omega) ⟨by omega,by omega⟩ hN P hU).2.1 h16
    left
    have hv := congrArg Fin.val e
    have va := a.isLt
    have vj := j.isLt
    simp only [delta,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_sub,h16] at hv va vj ⊢
    omega
  · let P : Bridge D j (path D j k) := ⟨p,hp,ej.symm,by rwa [e]⟩
    have lim := (actual_span_bounds D (l:=D.B-k) (by omega) (by omega) ⟨by omega,by omega⟩ hN P hU).2.1 h16
    right
    have hv := congrArg Fin.val e
    have va := a.isLt
    have vj := j.isLt
    simp only [delta,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_sub,h16] at hv va vj ⊢
    omega

private theorem maximal_ports {i : Fin D.B} (P : Bridge D i (path D i 3)) (h16 : D.B=16)
    (hN : D.m≤30) (hU : D.rho<upperRadius) {j : Fin D.B}
    (ej : VoronoiAdjacent D.center P.middle (D.boundary.owner j)) : delta D i j≤3 := by
  have first := common_three D h16 hN hU P.inside P.left.symm ej
  have last := common_three D h16 hN hU P.inside P.right ej
  have vi := i.isLt
  have vj := j.isLt
  simp only [delta,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_sub,h16] at first last vi vj ⊢
  omega

/-- Both original cut rods of a maximal three-step cap have distinct residual
triangles. Each of those triangles has only the named endpoint among all owners. -/
theorem maximal_side_faces {i : Fin D.B} (P : Bridge D i (path D i 3)) (h16 : D.B=16)
    (hN : D.m≤30) (hU : D.rho<upperRadius) :
    ∃ f∈outsideFaces D P,∃ g∈outsideFaces D P,f≠g ∧ P.middle∈f.val ∧ P.middle∈g.val ∧
      D.boundary.owner i∈f.val ∧ D.boundary.owner (path D i 3)∈g.val ∧
      (∀ j,D.boundary.owner j∈f.val → j=i) ∧
      (∀ j,D.boundary.owner j∈g.val → j=path D i 3) := by
  obtain ⟨⟨f,hf,hp,ha⟩,⟨g,hg,hq,hb⟩⟩ := side_faces D P (by decide) (by omega)
  have ab : i≠path D i 3 := by
    intro eq
    have hinj := path_injOn D i (k:=4) (by omega)
    have equal : path D i 0=path D i 3 := eq
    have := hinj (Finset.mem_range.mpr (by decide : 0<4)) (Finset.mem_range.mpr (by decide : 3<4)) equal
    omega
  have no (t : D.Face) (ht : D.boundary.owner i∈t.val) (hu : D.boundary.owner (path D i 3)∈t.val) : False := by
    have H := chord_span D (k:=3) (l:=13) (by omega) hU (original_pair D (fun e=>ab (D.boundary.owner_injective e)) ht hu)
    omega
  have endpoints (t : D.Face) (ht : t∈outsideFaces D P) (hmt : P.middle∈t.val)
      (j : Fin D.B) (hj : D.boundary.owner j∈t.val) : j=i ∨ j=path D i 3 := by
    have ej := original_pair D (fun (e : P.middle = D.boundary.owner j) =>
      (Finset.mem_sdiff.mp P.inside).2 (show P.middle∈unitBoundaryCells D.center from e ▸ D.boundary.owner_boundary j)) hmt hj
    have lim := maximal_ports D P h16 hN hU ej
    have pth := path_delta D i j
    rcases (show delta D i j=0 ∨ delta D i j=3 ∨ 0<delta D i j ∧ delta D i j<3 by omega) with hh|hh|⟨l,u⟩
    · exact Or.inl (hh ▸ pth).symm
    · exact Or.inr (hh ▸ pth).symm
    · exact ((Finset.mem_sdiff.mp ht).2 (closed_arc_star D P (by omega) l u t (by rwa [pth]))).elim
  refine ⟨f,hf,g,hg,fun eq=>no f ha (eq ▸ hb),hp,hq,ha,hb,?_,?_⟩
  · intro j hj
    exact (endpoints f hf hp j hj).resolve_right (fun eq=>no f ha (eq ▸ hj))
  · intro j hj
    exact (endpoints g hg hq j hj).resolve_left (fun eq=>no g (eq ▸ hj) hb)

end
end DiskCovering.N30.Lower.Classification.ShortCaps
