module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.ThreeSites
public import DiskCovering.Geometry.CentralPatch.CentralPatchFacePropagation

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Cuts.CutGeometry
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ThreeEdge Classification.B17Profile.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open Classification.ShortSeparator (path)
open scoped Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

structure ShellSide where
  i : Fin D.B
  k : ℕ
  C : Classification.ThreeEdge.Cut D i (path D i k)
  left_shell : C.p∈shellSites D.center
  right_shell : C.s∈shellSites D.center
  small : (Classification.ThreeEdge.insideSites D C).card≤2
  empty_deep : Disjoint (Classification.ThreeEdge.insideSites D C) (deepSites D.center)

abbrev ShortCapacity := ∀ {i : Fin D.B} {k : ℕ} (C : Classification.ThreeEdge.Cut D i (path D i k)),
  0<k → k+10≤D.B → (Classification.ThreeEdge.insideSites D C).card≤2

variable {D} (W : ShellSide D)
def ShellSide.base := edgeOfAdjacent W.C.middle.symm
def ShellSide.contains (f : D.Face) := f∈Classification.ThreeEdge.capFaces D W.C

theorem ShellSide.excludes {f : D.Face} (hf : W.contains f) {x : Fin D.m} (xf : x∈f.val) :
    x∉deepSites D.center:=by
  intro dx
  obtain ⟨inner,ns⟩:=Finset.mem_sdiff.mp dx
  exact Finset.disjoint_left.mp W.empty_deep
    (Finset.mem_filter.mpr ⟨inner,(fun h=>ns (h.symm ▸ W.left_shell)),
      (fun h=>ns (h.symm ▸ W.right_shell)),f,hf,xf⟩) dx

variable (D)
theorem two_touch {e : Edge D.center} {f g : D.Face} (ne : f≠g) (hf : touch f e) (hg : touch g e) :
    Finset.univ.filter (fun u : D.Face=>touch u e)={f,g}:=by
  apply (Finset.eq_of_subset_of_card_le _ _).symm
  · exact Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩))
  · rw [Finset.card_pair ne];exact touching_faces_card_le_two D.normalizedCover e

variable {D}
theorem ShellSide.across (e : Edge D.center) (iq : e.val⊆Q D) (off : e≠W.base) {f g : D.Face}
    (tf : touch f e) (tg : touch g e) (hf : W.contains f) : W.contains g:=by
  have z : edgeCoefficient (Classification.ThreeEdge.coefficients D W.C) e=0:=by
    rw [Classification.ThreeEdge.cap_edge,Classification.ThreeEdge.interior_chain D W.C e iq];exact ite_eq_right off
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,nonzero_across_edge D.normalizedCover _ e z tf tg (Finset.mem_filter.mp hf).2⟩

theorem ShellSide.opposite {f g : D.Face} (ne : f≠g) (hf : touch f W.base) (hg : touch g W.base)
    (fn : ¬W.contains f) : W.contains g:=by
  have iq : W.base.val⊆Q D:=Finset.insert_subset_iff.mpr ⟨W.C.s_inside,Finset.singleton_subset_iff.mpr W.C.p_inside⟩
  have coef:=Classification.ThreeEdge.cap_edge D W.C W.base
  rw [Classification.ThreeEdge.interior_chain D W.C _ iq,edgeCoefficient_eq_filter,two_touch D ne hf hg,Finset.sum_pair ne] at coef
  have z : Classification.ThreeEdge.coefficients D W.C f=0:=by by_contra hn;exact fn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
  intro gz
  have base_eq : W.base=edgeOfAdjacent W.C.middle.symm:=rfl
  rw [z,gz,zero_add,atom,ite_eq_left base_eq] at coef
  exact zero_ne_one coef

variable (D)
theorem shell_side (upper : D.B≤18) (cap : ShortCapacity D) (hU : D.rho<upperRadius)
    {x y : Fin D.m} (sx : x∈shellSites D.center) (sy : y∈shellSites D.center)
    (xy : VoronoiAdjacent D.center x y) {f g : D.Face} (ne : f≠g)
    (cf : f.val⊆Q D) (cg : g.val⊆Q D) (tf : touch f (edgeOfAdjacent xy)) (tg : touch g (edgeOfAdjacent xy)) :
    ∃ W : ShellSide D,W.base=edgeOfAdjacent xy:=by
  have owner {z : Fin D.m} (sh : z∈shellSites D.center) : ∃i : Fin D.B,VoronoiAdjacent D.center z (O D i):=by
    obtain ⟨o,ho,adj⟩:=(Finset.mem_filter.mp sh).2
    obtain ⟨i,eq⟩:=(D.boundary.owner_range o).mp ho
    exact ⟨i,by change VoronoiAdjacent D.center z (D.boundary.owner i); exact eq.symm ▸ adj⟩
  obtain ⟨a,xa⟩:=owner sx
  obtain ⟨b,yb⟩:=owner sy
  have ab : a≠b:=by
    rintro rfl
    obtain ⟨t,eq⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover D.prepared.private_points xy yb xa.symm
    have tt : touch t (edgeOfAdjacent xy):=by change ({x,y}:Finset _)⊆t.val;rw [eq];simp
    have v : t∈Finset.univ.filter (fun u : D.Face=>touch u (edgeOfAdjacent xy)):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,tt⟩
    rw [two_touch D ne tf tg,Finset.mem_insert,Finset.mem_singleton] at v
    have ct : t.val⊆Q D:=v.elim (fun h=>h.symm ▸ cf) (fun h=>h.symm ▸ cg)
    exact out D a (ct (by rw [eq];simp))
  have left:=(Finset.mem_filter.mp sx).1
  have right:=(Finset.mem_filter.mp sy).1
  rcases Classification.ShortCaps.shorter_order D a b ab upper with ⟨k,k0,k9,kB,e⟩|⟨k,k0,k9,kB,e⟩
  · subst b
    let C : Classification.ThreeEdge.Cut D a (path D a k):=⟨⟨x,y,xa.symm,xy,yb⟩,left,right⟩
    have long:=ten_edges D (b:=D.B-k) (by omega) hU C.toChain
    exact ⟨⟨a,k,C,sx,sy,cap C k0 (by omega),deep_free D C (cap C k0 (by omega))⟩,Subtype.ext (Finset.pair_comm y x)⟩
  · subst a
    let C : Classification.ThreeEdge.Cut D b (path D b k):=⟨⟨y,x,yb.symm,xy.symm,xa⟩,right,left⟩
    have long:=ten_edges D (b:=D.B-k) (by omega) hU C.toChain
    exact ⟨⟨b,k,C,sy,sx,cap C k0 (by omega),deep_free D C (cap C k0 (by omega))⟩,rfl⟩

end
end DiskCovering.N30.Lower.B17.Cuts.CutGeometry
