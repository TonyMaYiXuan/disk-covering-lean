module

public import DiskCovering.N30.Lower.B18.TwoEarsPairs

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B18.OriginalEars
open B16.StarFaceGeometry B16.StarAngleSupport DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def bothDeep (x y : Fin D.m) : Finset D.Face:=Finset.univ.filter (fun f=>x∈f.val ∧ y∈f.val)

theorem pure_iff {f : D.Face} (hf : f∈layer D (Q D) 3) :
    f∈shellTriangles D ↔ f.val∩deepSites D.center=∅ :=by
  constructor
  · intro pure
    exact Finset.eq_empty_iff_forall_notMem.mpr (fun v h=>(Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2
      ((Finset.mem_filter.mp pure).2 (Finset.mem_inter.mp h).1))
  · intro void
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro v hv
    by_contra out
    have d:=Finset.mem_sdiff.mpr ⟨(core_iff D f).mp hf hv,out⟩
    exact Finset.notMem_empty v (void ▸ Finset.mem_inter.mpr ⟨hv,d⟩)

theorem both_iff {x y : Fin D.m} (xy : x≠y) (deep : deepSites D.center={x,y}) (f : D.Face) :
    f∈bothDeep D x y ↔ (f.val∩deepSites D.center).card=2 :=by
  have count : (deepSites D.center).card=2:=by rw [deep,Finset.card_pair xy]
  constructor
  · intro h
    obtain ⟨a,b⟩:=(Finset.mem_filter.mp h).2
    have incl : deepSites D.center⊆f.val:=by
      rw [deep,Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨a,b⟩
    rw [Finset.inter_eq_right.mpr incl,count]
  · intro h
    have eq:=Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁:=f.val) (s₂:=deepSites D.center)) (by rw [count,h])
    have incl:=Finset.inter_eq_right.mp eq
    rw [deep,Finset.insert_subset_iff,Finset.singleton_subset_iff] at incl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,incl⟩

theorem both_card {x y : Fin D.m} (xy : x≠y) (deep : deepSites D.center={x,y}) :
    (bothDeep D x y).card=if VoronoiAdjacent D.center x y then 2 else 0 :=by
  classical
  by_cases yes : VoronoiAdjacent D.center x y
  · rw [ite_eq_left yes]
    have dx : x∈deepSites D.center:=by rw [deep];simp
    exact interior_pair_faces_card D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1) yes
  · rw [ite_eq_right yes]
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_iff_forall_notMem.mpr (fun f h=>yes (Classification.NineShellEars.face_adjacent D f xy
      (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp h).2.2))

private theorem supports {a : ℝ} (h : a∈Set.Icc 0 Real.pi) :
    faceSupport a≤1.2995 ∧ faceSupport a+(1/2)*a≤1.874 ∧ faceSupport a-(1/2)*a≤0.8224 := by
  exact ⟨by linarith only [(ten_supports h).1],
    by linarith only [B16.StarAngleSupport.single h],
    by linarith only [half_support h]⟩

def collarDue (f : D.Face) := area f upperRadius-(1/2)*sector D (Finset.univ\Q D) f

private theorem fee (hU : D.rho<upperRadius) {x y : Fin D.m} (xy : x≠y) (deep : deepSites D.center={x,y})
    (f : D.Face) (hf : f∈layer D (Q D) 3) :
    deepBill D f≤1.874-(if f∈shellTriangles D then 0.5745 else 0)+
      (if f∈bothDeep D x y then Real.pi/2+0.8224-1.874 else 0):=by
  let Z:=deepSites D.center
  have zc : Z.card=2:=by dsimp only [Z]; rw [deep, Finset.card_pair xy]
  have bound : (f.val∩Z).card≤2:=zc ▸ Finset.card_le_card (Finset.inter_subset_right (s₁:=f.val) (s₂:=Z))
  by_cases pure : f∈shellTriangles D
  · have void:=(pure_iff D hf).mp pure
    have missed : f∉bothDeep D x y:=by
      intro h
      have bad:=(both_iff D xy deep f).mp h
      rw [void,Finset.card_empty] at bad
      omega
    rw [deepBill,sector_on,void,Finset.sum_empty,mul_zero,add_zero,ite_eq_left pure,ite_eq_right missed]
    have scaled : area f upperRadius≤area f D.rho:=div_le_div_of_nonneg_left (abs_nonneg _)
      (by have h:=Classification.OwnerAreaBudget.positive_radius D;positivity)
      (by linarith only [pow_le_pow_left₀ D.radius_nonneg hU.le 2])
    have bound:=face_bound D.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f (f.labels_mem 0)
    linarith only [scaled,bound,(supports (angle_domain (f.labels_mem 0))).1]
  · by_cases hit : f∈bothDeep D x y
    · have price:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.two_deep_at D (1/2) 0.8224 (by norm_num) (fun _ h=>(supports h).2.2)
        hU f ((both_iff D xy deep f).mp hit)
      rw [ite_eq_right pure,ite_eq_left hit]
      dsimp only [deepBill]
      linarith only [price]
    · have one : (f.val∩Z).card=1:=by
        have a : (f.val∩Z).card≠0:=fun e=>pure ((pure_iff D hf).mpr (Finset.card_eq_zero.mp e))
        have b : (f.val∩Z).card≠2:=fun e=>hit ((both_iff D xy deep f).mpr e)
        omega
      rw [ite_eq_right pure,ite_eq_right hit,sub_zero,add_zero]
      exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.one_deep_at D (1/2) 1.874 (fun _ h=>(supports h).2.1) hU f one

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem paired_account (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=10)
    {x y : Fin M.diagram.m} (xy : x≠y) (deep : deepSites M.diagram.center={x,y}) :
    let D:=M.diagram
    (∑ f∈layer D (Q D) 3,deepBill D f)+(∑ f∈layer D (Q D) 2,collarDue D f)≤
      12*1.874+10*0.8224-0.5745*(shellTriangles D).card+
      (Real.pi/2+0.8224-1.874)*(bothDeep D x y).card-0.0974*(directEdges M P).card:=by
  let D:=M.diagram
  let F:=layer D (Q D) 3
  let G:=layer D (Q D) 2
  let V:=directEdges M P
  let I:=V.image P.insideFace
  let O:=V.image P.outsideFace
  let A:=shellTriangles D
  let J:=bothDeep D x y
  let Z:=deepSites D.center
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have hpos : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have inf : I⊆F:=by
    intro f hf;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact (core_iff D _).mpr (by change _⊆Q M.diagram; rw [←whole]; exact P.inside_subset i)
  have out : O⊆G:=by
    have eq:=Classification.B17Profile.Path.SeventeenProfile.outer_image M P whole
    have eq' : Finset.image P.outsideFace Finset.univ=layer D (Q D) 2:=eq.trans (congrArg (fun S=>layer M.diagram S 2) whole)
    rw [show G=Finset.univ.image P.outsideFace from eq'.symm]
    intro f hf; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have inner : Set.InjOn P.insideFace V:=direct_inj M P whole
  have ic : I.card=V.card:=Finset.card_image_of_injOn inner
  have oc : O.card=V.card:=Finset.card_image_of_injective _ (rim_faces_injective M P)
  have fc : F.card=12:=ten_faces M P hm hb whole size
  have gc : G.card=10:=by dsimp only [G,D];rw [←whole];dsimp only [layer];convert (two_count M P whole).trans size
  have arc : A⊆F\I:=by
    intro f hf
    refine Finset.mem_sdiff.mpr ⟨(core_iff D f).mpr ((Finset.mem_filter.mp hf).2.trans (fun _ h=>(Finset.mem_filter.mp h).1)),?_⟩
    intro hit;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hit
    exact (Finset.mem_filter.mp hi).2 hf
  have dx : x∈Z:=by dsimp only [Z]; rw [deep];simp
  have double : J⊆F\I:=by
    intro f hf
    refine Finset.mem_sdiff.mpr ⟨at_deep D dx (Finset.mem_filter.mp hf).2.1,?_⟩
    intro hit;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hit
    have one:=(Classification.B17Profile.Ten.SeventeenProfile.nonpure_incidence M P whole (Finset.mem_filter.mp hi).2).1
    have two:=(both_iff D xy deep _).mp hf
    dsimp only [D] at two
    omega
  have line (i : Fin P.size) (hi : i∈V) : deepBill D (P.insideFace i)+collarDue D (P.outsideFace i)≤2.599:=
    Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.paired_at M P whole i Z
      (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem i)).2)
      (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem _)).2)
      (Classification.B17Profile.Ten.SeventeenProfile.nonpure_incidence M P whole (Finset.mem_filter.mp hi).2).1 (fun _=>equal_pair)
  have pairs:=Finset.sum_le_sum line
  rw [Finset.sum_add_distrib,Finset.sum_const,←Finset.sum_image inner,
    ←Finset.sum_image (rim_faces_injective M P).injOn] at pairs
  change (∑ f∈I,deepBill D f)+(∑ f∈O,collarDue D f)≤_ at pairs
  have left:=Finset.sum_le_sum (s:=F\I) (fun f hf=>fee D hU xy deep f (Finset.mem_sdiff.mp hf).1)
  change (∑ f∈F\I,deepBill D f)≤∑ f∈F\I,(1.874-(if f∈A then 0.5745 else 0)+
    (if f∈J then Real.pi/2+0.8224-1.874 else 0)) at left
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_mem,Finset.inter_eq_right.mpr arc,
    Finset.inter_eq_right.mpr double,Finset.sum_const,nsmul_eq_mul] at left
  have right:=Finset.sum_le_sum (s:=G\O) (fun f hf=>two_face D (1/2) 0.8224 (fun _ h=>(supports h).2.2)
    hpos hU.le (Finset.mem_sdiff.mp hf).1)
  change (∑ f∈G\O,collarDue D f)≤∑ _∈G\O,(0.8224:ℝ) at right
  rw [Finset.sum_const,nsmul_eq_mul] at right
  have counts (X Y : Finset D.Face) (h : Y⊆X) : ((X\Y).card:ℝ)+Y.card=X.card:=by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card h
  have ci:=counts F I inf
  have co:=counts G O out
  rw [fc,ic] at ci
  rw [gc,oc] at co
  norm_num at ci co
  have sd1:=Finset.sum_sdiff (f:=deepBill D) inf
  have sd2:=Finset.sum_sdiff (f:=collarDue D) out
  dsimp only [F,G,V,A,J,D] at pairs left right sd1 sd2 ci co ⊢
  rw [nsmul_eq_mul] at pairs
  linarith only [pairs,left,right,ci,co,sd1,sd2]

end
end DiskCovering.N30.Lower.B18.TwoEars
