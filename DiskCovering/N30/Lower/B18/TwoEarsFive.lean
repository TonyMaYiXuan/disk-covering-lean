module

public import DiskCovering.N30.Lower.B18.TwoEarsFivePrice

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B18.OriginalEars
open B16.StarFaceGeometry B16.StarAngleSupport DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

private theorem subscribed (whole : originalBlock M.root=Q M.diagram) (size : P.size=10)
    {x y : Fin M.diagram.m} (xy : x≠y) (deep : deepSites M.diagram.center={x,y})
    (adj : VoronoiAdjacent M.diagram.center x y) (u : (shellTriangles M.diagram).card=2)
    (seven : (neighbors M.diagram.center y).card=7) :
    ∃ i : Fin P.size,x∈(P.insideFace i).val ∧ y∉(P.insideFace i).val:=by
  let D:=M.diagram
  let X:=B16.StarFaceGeometry.star D.center x
  let Y:=B16.StarFaceGeometry.star D.center y
  let V:=directEdges M P
  let I:=V.image P.insideFace
  have jc:=both_card D xy deep
  rw [ite_eq_left adj] at jc
  have dy : y∈deepSites D.center:=by rw [deep];simp
  have yc : Y.card=7:=(star_card D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dy).1)).trans seven
  have joint : Y∩X=bothDeep D x y:=by ext f;simp [X,Y,bothDeep,and_comm]
  have rest:=Finset.card_sdiff_add_card_inter Y X
  rw [joint,jc,yc] at rest
  have ic : I.card=V.card:=Finset.card_image_of_injOn (direct_inj M P whole)
  have cnt:=direct_count M P size
  rw [u] at cnt
  by_contra no
  have subset : I⊆Y\X:=by
    intro f hf;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hf
    let g:=P.insideFace i
    have one : (g.val∩deepSites D.center).card=1:=(Classification.B17Profile.Ten.SeventeenProfile.nonpure_incidence M P whole (Finset.mem_filter.mp hi).2).1
    have miss : ¬(x∈g.val ∧ y∈g.val):=by
      intro h
      have t:=(both_iff D xy deep g).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      omega
    have nx : x∉g.val:=fun h=>no ⟨i,h,fun v=>miss ⟨h,v⟩⟩
    have non:=Finset.card_pos.mp (show 0<(g.val∩deepSites D.center).card by omega)
    obtain ⟨z,hz⟩:=non
    obtain ⟨mem,d⟩:=Finset.mem_inter.mp hz
    rw [deep,Finset.mem_insert,Finset.mem_singleton] at d
    have hy : y∈g.val:=by rcases d with rfl|rfl;exact (nx mem).elim;exact mem
    exact Finset.mem_sdiff.mpr ⟨(mem_star _ _).mpr hy,fun h=>nx ((mem_star _ _).mp h)⟩
  have bad:=Finset.card_le_card subset
  change 10≤V.card+2*2 at cnt
  omega

theorem no_five_seven (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=10)
    {x y : Fin M.diagram.m} (xy : x≠y) (deep : deepSites M.diagram.center={x,y})
    (u : (shellTriangles M.diagram).card=2) (five : (neighbors M.diagram.center x).card=5)
    (seven : (neighbors M.diagram.center y).card=7) : False:=by
  let D:=M.diagram
  let X:=B16.StarFaceGeometry.star D.center x
  let Y:=B16.StarFaceGeometry.star D.center y
  let J:=bothDeep D x y
  let F:=layer D (Q D) 3
  let G:=layer D (Q D) 2
  let c:=weightedFace D x y
  let b:=baseFace D x y
  let d:=collarDue D
  have adj:=(ten_shape M P hm hb two whole size xy deep).1
  obtain ⟨i,hit,away⟩:=subscribed M P whole size xy deep adj u seven
  let f:=P.insideFace i
  let g:=P.outsideFace i
  have dx : x∈deepSites D.center:=by rw [deep];simp
  have dy : y∈deepSites D.center:=by rw [deep];simp
  have zc : (deepSites D.center).card=2:=by rw [deep,Finset.card_pair xy]
  have xc : X.card=5:=(star_card D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1)).trans five
  have yc : Y.card=7:=(star_card D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dy).1)).trans seven
  have jc : J.card=2:=(both_card D xy deep).trans (ite_eq_left adj)
  have xf : X⊆F:=fun t h=>at_deep D dx ((mem_star _ _).mp h)
  have yf : Y⊆F:=fun t h=>at_deep D dy ((mem_star _ _).mp h)
  have jf : J⊆F:=fun t h=>at_deep D dx (Finset.mem_filter.mp h).2.1
  have fc : F.card=12:=ten_faces M P hm hb whole size
  have gc : G.card=10:=by dsimp only [G,D,layer];rw [←whole];convert (two_count M P whole).trans size
  have fm : f∈F:=xf ((mem_star _ _).mpr hit)
  have gm : g∈G:=by
    have out:=Classification.B17Profile.Path.SeventeenProfile.outer_image M P whole
    dsimp only [G,D]
    rw [←whole,←out]
    exact Finset.mem_image_of_mem P.outsideFace (Finset.mem_univ i)
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have paid:=marked_pair M P whole i dx hit away
  change c f+d g≤2.695 at paid
  have base : (∑ t∈F,b t)=12*1.2995+5*0.676+7*(-0.0828)+2*0.0195:=by
    change (∑ t∈F,(1.2995+(if t∈X then 0.676 else 0)+(if t∈Y then -0.0828 else 0)+
      (if t∈J then 0.0195 else 0)))=_
    simp only [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.inter_eq_right.mpr xf,
      Finset.inter_eq_right.mpr yf,Finset.inter_eq_right.mpr jf,Finset.sum_const,nsmul_eq_mul,
      fc,xc,yc,jc,Nat.cast_ofNat]
  have unit : b f=1.9755:=by norm_num [b,baseFace,bothDeep,f,hit,away]
  have fees:=Finset.sum_le_sum (s:=F.erase f) (fun t _=>base_price D hU.le x y t)
  change (∑ t∈F.erase f,c t)≤∑ t∈F.erase f,b t at fees
  have outside:=Finset.sum_le_sum (s:=G.erase g) (fun t ht=>two_face D (1/2) 0.8224
    (fun _ hx=>by linarith only [half_support hx]) ur hU.le (Finset.mem_erase.mp ht).2)
  change (∑ t∈G.erase g,d t)≤∑ _∈G.erase g,(0.8224:ℝ) at outside
  rw [Finset.sum_const,Finset.card_erase_of_mem gm,gc] at outside
  norm_num [nsmul_eq_mul] at outside
  have limit : (∑ t∈F,c t)+(∑ t∈G,d t)≤26.5545:=by
    linarith only [fees,outside,base,unit,paid,Finset.sum_erase_add F b fm,Finset.sum_erase_add F c fm,
      Finset.sum_erase_add G d gm]
  have budget:=boundary_floor M P hm hb two whole zc
  change 20.28+3*Real.pi≤(∑ t∈F,deepBill D t)+(∑ t∈G,d t) at budget
  have angles (v : Fin D.m) (hv : v∈deepSites D.center) : (∑ t∈F,angleAt v t)=2*Real.pi:=
    all_angles D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp hv).1)
      (fun t ht=>at_deep D hv ((mem_star _ _).mp ht))
  have gap (t : D.Face) : deepBill D t=area t upperRadius+(1/2)*(angleAt x t+angleAt y t):=by
    rw [deepBill,sector,deep,Finset.sum_pair xy]
  simp only [c,weightedFace,Finset.sum_add_distrib,←Finset.mul_sum,angles x dx,angles y dy] at limit
  simp only [gap,Finset.sum_add_distrib,←Finset.mul_sum,angles x dx,angles y dy] at budget
  linarith only [budget,limit,Real.pi_gt_d6]

/-- The only actual shell and degree profiles of the ten-shell, two-ear core,
with the two deep sites given in either order. -/
theorem ten_normal_form (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=10)
    {x y : Fin M.diagram.m} (xy : x≠y) (deep : deepSites M.diagram.center={x,y}) :
    VoronoiAdjacent M.diagram.center x y ∧
    (((shellTriangles M.diagram).card=1 ∧
       (((neighbors M.diagram.center x).card=6 ∧ (neighbors M.diagram.center y).card=7) ∨
        ((neighbors M.diagram.center x).card=7 ∧ (neighbors M.diagram.center y).card=6))) ∨
     ((shellTriangles M.diagram).card=2 ∧ (neighbors M.diagram.center x).card=6 ∧ (neighbors M.diagram.center y).card=6)):=by
  obtain ⟨adj,lo,hi,sum⟩:=ten_shape M P hm hb two whole size xy deep
  have dx : x∈deepSites M.diagram.center:=by rw [deep];simp
  have dy : y∈deepSites M.diagram.center:=by rw [deep];simp
  obtain ⟨xl,xu⟩:=deep_degrees M P hm hb two whole size dx
  obtain ⟨yl,yu⟩:=deep_degrees M P hm hb two whole size dy
  have out:=no_five_seven M P hm hb two whole size xy deep
  have symmDeep : deepSites M.diagram.center={y,x}:=deep.trans (Finset.pair_comm _ _)
  have back:=no_five_seven M P hm hb two whole size xy.symm symmDeep
  refine ⟨adj,?_⟩
  by_cases one : (shellTriangles M.diagram).card=1
  · exact Or.inl ⟨one,by omega⟩
  · have count : (shellTriangles M.diagram).card=2:=by omega
    have noX : (neighbors M.diagram.center x).card≠5:=fun hx=>out count hx (by omega)
    have noY : (neighbors M.diagram.center y).card≠5:=fun hy=>back count hy (by omega)
    exact Or.inr ⟨count,by omega,by omega⟩

end
end DiskCovering.N30.Lower.B18.TwoEars
