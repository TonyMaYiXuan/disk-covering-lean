module

public import DiskCovering.N30.Lower.Classification.B16Profile.OnePathCharges
public import DiskCovering.N30.Lower.Classification.B16Profile.OnePairing

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.Path.SeventeenProfile B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem path_faces (W : Word M P) (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) {x y z : Fin M.diagram.m}
    (Z : deepSites M.diagram.center={x,y,z}) (xz : x≠z)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (no : ¬VoronoiAdjacent M.diagram.center x z) (f : M.diagram.Face) (hf : f∈residue M P W) :
    (f.val∩deepSites M.diagram.center).card=2 := by
  let D:=M.diagram
  have dx : x∈deepSites D.center:=by rw [Z]; simp
  have dy : y∈deepSites D.center:=by rw [Z]; simp
  have dz : z∈deepSites D.center:=by rw [Z]; simp
  have partition:=(DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.path M P W hn hb whole hk dx dy dz xy yz xz no).1
  rw [partition,Finset.mem_union] at hf
  have upper : (f.val∩deepSites D.center).card≤2:=by
    have sub : f.val∩deepSites D.center⊆deepSites D.center:=Finset.inter_subset_right
    have dc : (deepSites D.center).card=3:=by rw [Z]; simp [xy.1,xz,yz.1]
    by_contra! many
    have eq:=Finset.eq_of_subset_of_card_le sub (by omega)
    have all:=Finset.inter_eq_right.mp eq
    exact no (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f xz (all dx) (all dz))
  have lower (a b : Fin D.m) (ne : a≠b) (da : a∈deepSites D.center) (db : b∈deepSites D.center)
      (hit : f∈DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.pair D a b) : 2≤(f.val∩deepSites D.center).card:=by
    obtain ⟨af,bf⟩:=(Finset.mem_filter.mp hit).2
    have s : ({a,b}:Finset _)⊆f.val∩deepSites D.center:=Finset.insert_subset (Finset.mem_inter.mpr ⟨af,da⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨bf,db⟩))
    simpa [ne] using Finset.card_le_card s
  exact Nat.le_antisymm upper (hf.elim (lower x y xy.1 dx dy) (lower y z yz.1 dy dz))

/-- All terms use the original fourteen central and ten collar faces. Pair the
eight ordinary edges, then the incoming edge at the ear. The crossing DSS and
the outgoing collar face are charged separately. -/
theorem impossible (hn : M.diagram.m=29) (hb : M.diagram.B=16) (whole : originalBlock M.root=Q M.diagram)
    (hk : P.size=10) (one : (shellTriangles M.diagram).card=1) {x y z : Fin M.diagram.m}
    (Z : deepSites M.diagram.center={x,y,z}) (xz : x≠z)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (no : ¬VoronoiAdjacent M.diagram.center x z) : False := by
  let D:=M.diagram
  obtain ⟨W⟩:=exists_word M P hn hb whole hk
  obtain ⟨U⟩:=one_pairing M P W hn hb whole hk one
  let A:=(Finset.univ : Finset (Index M P)).erase U.base
  let V:=A.image Subtype.val
  let c:=central D
  let b:=fun i : Fin P.size=>outer D (P.outsideFace i)
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have cb (i : Index M P) : ((W.inner i).val∩deepSites D.center).card=1:=by
    rw [inner_deep M P W i,Finset.card_singleton]
  have gc (i : Fin P.size) : P.outsideFace i∈layer D (Q D) 2:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change ((P.outsideFace i).val∩Q D).card=2
    rw [←whole]
    exact (two_iff_rim M P whole _).mpr ⟨i,rfl⟩
  have Aprice (i : Index M P) (hi : i∈A) : c (W.inner i)+b i.val≤2.535:=by
    have reg:=U.ordinary i (Finset.mem_erase.mp hi).1
    rw [reg]
    exact ordinary M P whole i.val (by rw [←reg]; exact cb i)
  have ap:=Finset.sum_le_sum Aprice
  rw [Finset.sum_add_distrib,Finset.sum_const,U.paired_count] at ap
  have ep:=ear M P whole U.base.val (by rw [U.ear]; simp)
  have sp:=inner_one D hU _ (cb U.base)
  have cp:=collar D hU _ (gc U.tip)
  have leftI:=Finset.sum_erase_add (Finset.univ : Finset (Index M P)) (fun i=>c (W.inner i)) (Finset.mem_univ U.base)
  have bt : U.base.val≠U.tip:=fun e=>U.base.property
    ((congrArg (U.base.val∈·) U.tip_set).mpr (by rw [e]; simp))
  have leftO:=Finset.sum_sdiff (f:=b) (Finset.subset_univ V)
  change (∑ i∈Finset.univ\V,b i)+(∑ i∈V,b i)=∑ i,b i at leftO
  rw [U.outer_remainder,Finset.sum_pair bt] at leftO
  dsimp only [V] at leftO
  rw [Finset.sum_image (Subtype.val_injective.injOn)] at leftO
  have collarSet : layer D (Q D) 2=Finset.univ.image P.outsideFace:=by
    ext f
    simp only [layer,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    rw [←whole]
    exact (two_iff_rim M P whole f).trans (by simp [eq_comm])
  have csum : (∑ f∈layer D (Q D) 2,outer D f)=∑ i,b i:=by
    rw [collarSet,Finset.sum_image (rim_faces_injective M P).injOn]
  have residuePrice:=Finset.sum_le_sum (s:=residue M P W)
    (fun f hf=>inner_two D hU f (path_faces M P W hn hb whole hk Z xz xy yz no f hf))
  rw [Finset.sum_const,four M P W hn hb whole hk] at residuePrice
  have used:=Finset.sum_sdiff (f:=c) (used_subset M P W)
  change (∑ f∈residue M P W,c f)+(∑ f∈(shellTriangles D∪fans M P W),c f)=(∑ f∈layer D (Q D) 3,c f) at used
  rw [Finset.sum_union (separated M P W),U.ear,Finset.sum_singleton,fans,
    Finset.sum_image (inner_injective M P W hk).injOn] at used
  change (∑ f∈residue M P W,c f)+(c (P.insideFace U.base.val)+(∑ i,c (W.inner i)))=
    (∑ f∈layer D (Q D) 3,c f) at used
  have dc : (deepSites D.center).card=3:=by rw [Z]; simp [xy.1,xz,yz.1]
  apply overspent M P hn hb whole dc
  rw [csum]
  change c (P.insideFace U.base.val)+b U.base.val≤1.946 at ep
  change c (W.inner U.base)≤2.003 at sp
  change b U.tip≤0.687 at cp
  change (∑ i∈A,c (W.inner i))+c (W.inner U.base)=∑ i,c (W.inner i) at leftI
  norm_num only [nsmul_eq_mul,Nat.cast_ofNat] at ap residuePrice
  change (∑ f∈layer D (Q D) 3,c f)+(∑ i,b i)≤_
  linarith only [ap,ep,sp,cp,leftI,leftO,used,residuePrice]

/-- In the one-ear case the original three deep sites form a triangle. -/
theorem triangle_forced (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (one : (shellTriangles M.diagram).card=1) {x y z : Fin M.diagram.m} (G : ThreeGraph M x y z) :
    edgeCount M.diagram x y z=3 := by
  obtain ⟨P,_,whole,hk,_,_,_⟩:=ten_three M hn hb
  have links:=G.links
  obtain ⟨xy,xz,yz⟩:=G.distinct
  by_cases a : VoronoiAdjacent M.diagram.center x y <;> by_cases b : VoronoiAdjacent M.diagram.center x z <;>
    by_cases c : VoronoiAdjacent M.diagram.center y z <;>
    simp only [edgeCount,a,b,c,↓reduceIte] at links ⊢
  · exfalso; exact impossible M P hn hb whole hk one
      (show deepSites M.diagram.center={y,x,z} by rw [G.deep]; ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
      yz a.symm b c
  · exfalso; exact impossible M P hn hb whole hk one G.deep xz a c b
  · omega
  · exfalso; exact impossible M P hn hb whole hk one
      (show deepSites M.diagram.center={x,z,y} by rw [G.deep]; ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
      xy b c.symm a
  · omega
  · omega
  · omega

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath
