module

public import DiskCovering.N30.Lower.B18.TwoEarsCoreAccount

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ShortCaps
open DiskCovering.N30.Lower.B18.OriginalEars B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

include P in
theorem boundary_floor (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (zc : (deepSites M.diagram.center).card=2) :
    let D:=M.diagram
    20.28+3*Real.pi≤(∑ f∈layer D (Q D) 3,deepBill D f)+(∑ f∈layer D (Q D) 2,collarDue D f):=by
  let D:=M.diagram
  let F:=layer D (Q D) 3
  let G:=layer D (Q D) 2
  let S:=layer D (Q D) 1
  let O:=layer D (Q D) 0
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have soo:=Finset.sum_le_sum (s:=S) (fun f hf=>one_face D (1/2) ur hU.le hf)
  change (∑ f∈S,(area f upperRadius+(1/2)*sector D (Q D) f))≤∑ f∈S,H D f at soo
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at soo
  have low:=complete_boundary D M.root hb two hU (independent_only M hm hb).1
  change 20.28+(∑ f∈S,H D f)+(∑ f∈O,area f upperRadius)≤_ at low
  have turn:=flux M P whole
  dsimp only at turn
  rw [whole] at turn
  change (∑ f∈S,sector D (Q D) f)-(∑ f∈G,sector D (Finset.univ\Q D) f)=2*Real.pi at turn
  have land:=layers D (fun f=>area f upperRadius)
  change (∑ f∈O,area f upperRadius)+(∑ f∈S,area f upperRadius)+(∑ f∈G,area f upperRadius)+
    (∑ f∈F,area f upperRadius)=_ at land
  have full:=Classification.B17Profile.Path.SeventeenProfile.full_deep_angles D
  change (∑ f∈F,sector D (deepSites D.center) f)=((deepSites D.center).card:ℝ)*(2*Real.pi) at full
  rw [zc] at full
  change 20.28+3*Real.pi≤(∑ f∈F,deepBill D f)+(∑ f∈G,collarDue D f)
  simp only [deepBill,collarDue,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  norm_num at full
  linarith only [turn,land,low,soo,full]

theorem ten_degree_census (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=10)
    {x y : Fin M.diagram.m} (xy : x≠y) (deep : deepSites M.diagram.center={x,y})
    :
    (neighbors M.diagram.center x).card+(neighbors M.diagram.center y).card+(shellTriangles M.diagram).card=12+(if VoronoiAdjacent M.diagram.center x y then 2 else 0):=by
  let D:=M.diagram
  let A:=shellTriangles D
  let F:=layer D (Q D) 3
  let X:=B16.StarFaceGeometry.star D.center x
  let Y:=B16.StarFaceGeometry.star D.center y
  have dx : x∈deepSites D.center:=by rw [deep];simp
  have dy : y∈deepSites D.center:=by rw [deep];simp
  have xc : X.card=(neighbors D.center x).card:=star_card D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1)
  have yc : Y.card=(neighbors D.center y).card:=star_card D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dy).1)
  have joint : X∩Y=bothDeep D x y:=by ext f;simp [X,Y,bothDeep]
  have sub : A⊆F:=fun f hf=>(core_iff D f).mpr ((Finset.mem_filter.mp hf).2.trans (fun _ h=>(Finset.mem_filter.mp h).1))
  have union : X∪Y=F\A:=by
    ext f
    constructor
    · intro v
      have hit : ∃z∈deepSites D.center,z∈f.val:=by
        rcases Finset.mem_union.mp v with first|second
        · exact ⟨x,dx,(mem_star _ _).mp first⟩
        · exact ⟨y,dy,(mem_star _ _).mp second⟩
      obtain ⟨z,zd,zf⟩:=hit
      exact Finset.mem_sdiff.mpr ⟨at_deep D zd zf,fun h=>(Finset.mem_sdiff.mp zd).2 ((Finset.mem_filter.mp h).2 zf)⟩
    · intro v
      obtain ⟨inf,np⟩:=Finset.mem_sdiff.mp v
      have non : (f.val∩deepSites D.center).Nonempty:=Finset.nonempty_iff_ne_empty.mpr (fun e=>np ((pure_iff D inf).mpr e))
      obtain ⟨z,zf,zd⟩:=show ∃z,z∈f.val ∧ z∈deepSites D.center from
        non.elim (fun z hz=>⟨z,Finset.mem_inter.mp hz⟩)
      rw [deep,Finset.mem_insert,Finset.mem_singleton] at zd
      rcases zd with rfl|rfl
      · exact Finset.mem_union_left _ ((mem_star _ _).mpr zf)
      · exact Finset.mem_union_right _ ((mem_star _ _).mpr zf)
  have jc:=both_card D xy deep
  have split:=Finset.card_union_add_card_inter X Y
  rw [joint,jc,union,xc,yc] at split
  have parts:=Finset.card_sdiff_add_card_eq_card sub
  rw [show F.card=12 from ten_faces M P hm hb whole size] at parts
  change (neighbors D.center x).card+(neighbors D.center y).card+A.card=12+(if VoronoiAdjacent D.center x y then 2 else 0)
  omega

private theorem degree_sum (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=10)
    {x y : Fin M.diagram.m} (xy : x≠y) (deep : deepSites M.diagram.center={x,y})
    (adj : VoronoiAdjacent M.diagram.center x y) :
    (neighbors M.diagram.center x).card+(neighbors M.diagram.center y).card+(shellTriangles M.diagram).card=14:= by
  simpa only [ite_eq_left adj] using ten_degree_census M P hm hb whole size xy deep

/-- A two-ear ten-shell competitor has an actual deep edge and one or two
original SSS faces. The two original neighbor degrees are counted on this same core. -/
theorem ten_shape (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=10)
    {x y : Fin M.diagram.m} (xy : x≠y) (deep : deepSites M.diagram.center={x,y}) :
    VoronoiAdjacent M.diagram.center x y ∧ 1≤(shellTriangles M.diagram).card ∧
    (shellTriangles M.diagram).card≤2 ∧
    (neighbors M.diagram.center x).card+(neighbors M.diagram.center y).card+(shellTriangles M.diagram).card=14:=by
  let D:=M.diagram
  let u:=(shellTriangles D).card
  let v:=(directEdges M P).card
  have present : 1≤u:=Finset.card_pos.mpr (shell_nonempty M P hm hb two whole size xy deep)
  have rim : (10:ℝ)≤v+2*(u:ℝ):=by exact_mod_cast direct_count M P size
  have u1 : (1:ℝ)≤u:=by exact_mod_cast present
  have cap:=paired_account M P hm hb whole size xy deep
  have demand:=boundary_floor M P hm hb two whole (by rw [deep,Finset.card_pair xy])
  have paid:=le_trans demand cap
  change 20.28+3*Real.pi≤12*1.874+10*0.8224-0.5745*(u:ℝ)+
    (Real.pi/2+0.8224-1.874)*(bothDeep D x y).card-0.0974*(v:ℝ) at paid
  have jc:=both_card D xy deep
  have adjacent : VoronoiAdjacent D.center x y:=by
    by_contra no
    rw [ite_eq_right no] at jc
    rw [jc,Nat.cast_zero,mul_zero] at paid
    linarith only [paid,rim,u1,Real.pi_gt_d6]
  have upper : u≤2:=by
    by_contra! large
    have high : (3:ℝ)≤u:=by exact_mod_cast (show 3≤u by omega)
    rw [ite_eq_left adjacent] at jc
    rw [jc,Nat.cast_ofNat] at paid
    linarith only [paid,rim,high,Real.pi_gt_d6]
  exact ⟨adjacent,present,upper,degree_sum M P hm hb whole size xy deep adjacent⟩

end
end DiskCovering.N30.Lower.B18.TwoEars
