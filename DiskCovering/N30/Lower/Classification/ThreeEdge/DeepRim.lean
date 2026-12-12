module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.ThreeSites
public import DiskCovering.N30.Lower.Classification.B17Profile.Path.Rim

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeEdge
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile B17Profile.Outer.SeventeenProfile
open DiskCovering.N30.Lower.Classification.ShortSeparator (path)
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root))

abbrev Priced := M.diagram.B=16 ∨ ((M.diagram.B=17 ∨ M.diagram.B=18) ∧
  Function.Injective (DiskCovering.N30.Lower.Classification.BoundaryFacePrices.face M.diagram))

/-- With no pure shell face, an interior shell chord forces a third (deep)
vertex into its original short cap. -/
theorem all_shell_edges (hn : M.diagram.m≤30) (hb : Priced M)
    (whole : originalBlock M.root=Q M.diagram) (free : shellTriangles M.diagram=∅)
    {x y : Fin M.diagram.m} (sx : x∈shellSites M.diagram.center) (sy : y∈shellSites M.diagram.center)
    (xy : VoronoiAdjacent M.diagram.center x y) :
    ∃ t : Fin P.size,({x,y}:Finset _)={P.vertex t,P.vertex (finRotate P.size t)} := by
  let D:=M.diagram
  have inx:= (Finset.mem_filter.mp sx).1
  have iny:= (Finset.mem_filter.mp sy).1
  have support (z : Fin D.m) (sh : z∈shellSites D.center) :
      ∃ a : Fin D.B,VoronoiAdjacent D.center z (O D a):=by
    obtain ⟨o,ho,hit⟩:=(Finset.mem_filter.mp sh).2
    obtain ⟨a,eq⟩:=(D.boundary.owner_range o).mp ho
    exact ⟨a,by rw [show O D a=D.boundary.owner a from rfl,eq]; exact hit⟩
  obtain ⟨a,xa⟩:=support x sx
  obtain ⟨b,yb⟩:=support y sy
  by_cases same : a=b
  · subst b
    obtain ⟨f,fe⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
      D.prepared.private_points xy yb xa.symm
    let e:=edgeOfAdjacent xy
    have incl : e.val⊆Q D:=Finset.insert_subset_iff.mpr ⟨inx,Finset.singleton_subset_iff.mpr iny⟩
    have touchF : touch f e:=by
      change ({x,y}:Finset _)⊆f.val
      rw [fe]
      exact Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _,Finset.singleton_subset_iff.mpr (by simp)⟩
    exact exposed M P whole e incl f touchF (fun sub=>out D a (sub (by rw [fe];simp)))
  by_contra! notRim
  have upper : D.B≤18:=by dsimp only [D]; rcases hb with eq|⟨eq|eq,_⟩ <;> omega
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have paid {i : Fin D.B} {k : ℕ} (C : Cut D i (path D i k)) (k0 : 0<k) (k9 : k≤9) (kB : k<D.B)
      (cx : C.p∈shellSites D.center) (cy : C.s∈shellSites D.center)
      (no : ∀ t : Fin P.size,({C.s,C.p}:Finset _)≠{P.vertex t,P.vertex (finRotate P.size t)}) : False := by
    obtain ⟨t,inside⟩:=hits_rim M P whole C no
    obtain ⟨z,dz,face⟩:=B17Profile.Path.SeventeenProfile.third M P whole free t
    have onRim : P.vertex t∈(P.insideFace t).val:=by rw [face];simp
    have faceIn:=inside_star D C inside (P.insideFace t) onRim
    have nz:= (Finset.mem_sdiff.mp dz).2
    have zIn : z∈insideSites D C:=Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp dz).1,
      fun eq=>nz (eq.symm ▸ cx),fun eq=>nz (eq.symm ▸ cy),P.insideFace t,faceIn,by rw [face];simp⟩
    have width:=ten_edges D (b:=D.B-k) (by omega) hU C.toChain
    exact Finset.disjoint_left.mp (no_deep_in_short_cap D C hn hb hU k0 (by omega)) zIn dz
  rcases DiskCovering.N30.Lower.Classification.ShortCaps.shorter_order D a b same upper with ⟨k,k0,k9,kB,eq⟩|⟨k,k0,k9,kB,eq⟩
  · subst b
    let C : Cut D a (path D a k):=⟨⟨x,y,xa.symm,xy,yb⟩,inx,iny⟩
    exact paid C k0 k9 kB sx sy (fun t=>by simpa only [C,Finset.pair_comm y x] using notRim t)
  · subst a
    let C : Cut D b (path D b k):=⟨⟨y,x,yb.symm,xy.symm,xa⟩,iny,inx⟩
    exact paid C k0 k9 kB sy sx notRim

def remainder := layer M.diagram (Q M.diagram) 3 \ Finset.univ.image P.insideFace

theorem remainder_deep (hn : M.diagram.m≤30) (hb : Priced M)
    (whole : originalBlock M.root=Q M.diagram) (free : shellTriangles M.diagram=∅)
    (f : M.diagram.Face) (left : f∈remainder M P) :
    2≤(f.val∩deepSites M.diagram.center).card := by
  let D:=M.diagram
  obtain ⟨inner,missing⟩:=Finset.mem_sdiff.mp left
  have core:=(core_iff D f).mp inner
  let deep:=deepSites D.center
  by_contra! few
  have sizes:=Finset.card_sdiff_add_card_inter f.val deep
  have cap:=f.card
  obtain ⟨x,hx,y,hy,xy⟩:=Finset.one_lt_card.mp (show 1<(f.val\deep).card by dsimp only [deep,D] at sizes ⊢; omega)
  have shell {z : Fin D.m} (inside : z∈f.val\deep) : z∈shellSites D.center:=by
    obtain ⟨hit,no⟩:=Finset.mem_sdiff.mp inside
    by_contra ns
    exact no (Finset.mem_sdiff.mpr ⟨core hit,ns⟩)
  have ax:=(Finset.mem_sdiff.mp hx).1
  have ay:=(Finset.mem_sdiff.mp hy).1
  obtain ⟨t,eq⟩:=all_shell_edges M P hn hb whole free (shell hx) (shell hy) (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f xy ax ay)
  have sub : ({P.vertex t,P.vertex (finRotate P.size t)}:Finset _)⊆f.val:=by
    rw [←eq];exact Finset.insert_subset_iff.mpr ⟨ax,Finset.singleton_subset_iff.mpr ay⟩
  exact missing (DiskCovering.N30.Lower.Classification.TwoDeepEdge.in_used D (Q:=originalBlock M.root) (originalBlock_subset M.root) P f
    (whole.symm ▸ core) t (sub (by simp)) (sub (by simp)))

/-- At two deep sites the omitted part of the true core consists of exactly
the two DDS faces on the original DD edge. -/
theorem two_deep_edge (hn : M.diagram.m≤30) (hb : Priced M) (S : DiskCovering.N30.Lower.Classification.OriginalShape.Shape M P)
    (whole : originalBlock M.root=Q M.diagram) (free : shellTriangles M.diagram=∅)
    {x y : Fin M.diagram.m} (xy : x≠y) (deep : deepSites M.diagram.center={x,y}) :
    VoronoiAdjacent M.diagram.center x y ∧ (remainder M P).card=2 ∧
      remainder M P=Finset.univ.filter (fun f : M.diagram.Face=>x∈f.val ∧ y∈f.val) := by
  let D:=M.diagram
  let core:=layer D (Q D) 3
  let rimFaces:=Finset.univ.image P.insideFace
  have sub : rimFaces⊆core:=by
    intro f hf;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact (core_iff D _).mpr (fun _ hx=>by change _∈Q M.diagram; rw [←whole]; exact P.inside_subset i hx)
  have cnt:=Finset.card_sdiff_add_card_eq_card sub
  have rim : rimFaces.card=P.size:=by
    dsimp only [rimFaces]
    rw [Finset.card_image_of_injective _ (B17Profile.Path.SeventeenProfile.inside_injective M P whole free),Finset.card_univ,Fintype.card_fin]
  have c : core.card+P.size+2=2*(originalBlock M.root).card:=by
    dsimp only [core];rw [core_card,←whole];exact S.faces
  have n:=S.partition
  rw [deep,Finset.card_pair xy] at n
  have two : (remainder M P).card=2:=by change (core\rimFaces).card=2;omega
  let e:=Finset.univ.filter (fun f : D.Face=>x∈f.val ∧ y∈f.val)
  have meets : remainder M P⊆e:=by
    intro f hf
    have many:=remainder_deep M P hn hb whole free f hf
    rw [deep] at many
    have bound := Finset.inter_subset_right (s₁:=f.val) (s₂:=({x,y}:Finset _))
    have all:=Finset.eq_of_subset_of_card_le bound (by rwa [Finset.card_pair xy])
    have both : ({x,y}:Finset _)⊆f.val:=all ▸ Finset.inter_subset_left
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,both (by simp),both (by simp)⟩
  obtain ⟨f,hf⟩:=Finset.card_pos.mp (show 0<(remainder M P).card by omega)
  have marks:=(Finset.mem_filter.mp (meets hf)).2
  have edge:=DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f xy marks.1 marks.2
  have dx : x∈deepSites D.center:=by rw [deep];simp
  have ec : e.card=2:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card D.normalizedCover
    (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1) edge
  exact ⟨edge,two,Finset.eq_of_subset_of_card_le meets (by dsimp only [D] at ec; rw [two]; exact ec.le)⟩

end
end DiskCovering.N30.Lower.Classification.ThreeEdge
