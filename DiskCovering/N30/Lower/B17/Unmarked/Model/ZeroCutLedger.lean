module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCutPhysical
public import DiskCovering.N30.Lower.B18.Caps.Quad.Ledger
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineArea
public import DiskCovering.N30.Lower.B17.Rings.FourStep.FourStepExit

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutLedger
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ShortCaps Classification.BoundaryFacePrices
open Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi B16.StarFaceGeometry
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open B18.Caps.Quad.B18Actual.QuadLedger
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} (D : RadialStrictVoronoiCover n Root.radius)

def due (i : Fin D.B) := 19.99*edgeTurn D i-wedge D i
def fee (i : Fin D.B) := DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners.credit ((Mothers.DoubleEarPrice.radius D i)^2)

private theorem near {i : Fin D.B} {m : Nat} (W : Classification.ThreeEdge.Cut D i (path D i m)) (lo : 6≤m) (hi : m≤8)
    (hb : D.B=17) (f g j : D.Face) (aF : O D i∈f.val) (pF : W.p∈f.val)
    (pG : W.p∈g.val) (sG : W.s∈g.val) (sJ : W.s∈j.val) (bJ : O D (path D i m)∈j.val) :
    (∑s∈steps D i m,due D s)+(∑t∈Classification.ThreeEdge.capFaces D W,area t upperRadius)+
    (area f upperRadius+area g upperRadius+area j upperRadius)+fee D i+fee D (path D i m)≤37.8754:=by
  let hU:=D.rho_lt.trans radius_lt_upperRadius
  have flow:=Classification.ThreeEdge.cap_integral D (by omega : 0<m) (by omega : m<D.B) W
    (fun e : Fin D.m × Fin D.m=>B18.Caps.Quad.B18Actual.QuadLedger.norm D e.1 e.2)
    (by intro a b;dsimp [B18.Caps.Quad.B18Actual.QuadLedger.norm,cross];ring)
  change (∑t∈Classification.ThreeEdge.capFaces D W,∑e∈directedEdges (positiveTriangle t),norm D e.1 e.2)=
    (∑s∈steps D i m,wedge D s)-norm D (O D i) W.p-norm D W.p W.s-norm D W.s (O D (path D i m)) at flow
  simp_rw [face_norm D] at flow
  have angle : (∑s∈steps D i m,edgeTurn D s)=DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i m):=by
    rw [steps,Finset.sum_image (path_injOn D i (by omega))]
    simpa only [edgeTurn,point,path_step] using Classification.ThreeEdge.turn_sum D W.toChain hU (by omega)
  let a:=D.center (O D i);let b:=D.center (O D (path D i m))
  let cut:=Classification.ThreeEdge.cutArea a (D.center W.p) (D.center W.s) b
  have tel : (cross a b+2*cut)/(2*upperRadius^2)=
      B18.Caps.Quad.B18Actual.QuadLedger.norm D (O D i) W.p+B18.Caps.Quad.B18Actual.QuadLedger.norm D W.p W.s+B18.Caps.Quad.B18Actual.QuadLedger.norm D W.s (O D (path D i m)):=by
    dsimp [cut,B18.Caps.Quad.B18Actual.QuadLedger.norm,Classification.ThreeEdge.cutArea,a,b];ring
  have sign : -(cut/upperRadius^2)≤|cut|/upperRadius^2:=by
    rw [←neg_div];exact div_le_div_of_nonneg_right (neg_le_abs cut) (sq_nonneg _)
  have pay:=DiskCovering.N30.Lower.B17.Unmarked.ZeroCutPhysical.three D i m (by omega) hi W.toChain f g j aF pF pG sG sJ bJ
  change |cut|/upperRadius^2+(area f upperRadius+area g upperRadius+area j upperRadius)+
    19.99*DiskCovering.Geometry.Basic.SignedAngle.value a b-cross a b/(2*upperRadius^2)+fee D i+fee D (path D i m)≤37.8754 at pay
  have eq : (cross a b+2*cut)/(2*upperRadius^2)=cross a b/(2*upperRadius^2)+cut/upperRadius^2:=by ring
  rw [eq] at tel
  change (∑s∈steps D i m,edgeTurn D s)=DiskCovering.Geometry.Basic.SignedAngle.value a b at angle
  simp only [due,Finset.sum_sub_distrib,←Finset.mul_sum,angle]
  linarith only [flow,pay,sign,tel]

theorem excluded_local {i : Fin D.B} {m : ℕ} (W : Classification.ThreeEdge.Cut D i (path D i m)) (lo : 6≤m) (hi : m≤8)
    (hm : D.m=30) (hb : D.B=17) (outside : ∀v∉steps D i m,face D v∈layer D (Q D) 1)
    (f g j : D.Face) (aF : O D i∈f.val) (pF : W.p∈f.val) (pG : W.p∈g.val)
    (sG : W.s∈g.val) (sJ : W.s∈j.val) (bJ : O D (path D i m)∈j.val)
    (fg : f≠g) (fj : f≠j) (gj : g≠j)
    (off : Disjoint ({f,g,j}:Finset _) (Classification.ThreeEdge.capFaces D W))
    (inner : ∀u∈({f,g,j}:Finset _),u∉layer D (Q D) 1)
    (inside : (Classification.ThreeEdge.insideSites D W).Nonempty) : False:=by
  let arc:=steps D i m
  let rest:=(Finset.univ : Finset (Fin D.B))\arc
  let cap:=Classification.ThreeEdge.capFaces D W
  let opp:Finset D.Face:={f,g,j}
  let outs:=rest.image (face D)
  let all:=cap∪opp∪outs
  let rem:=(Finset.univ : Finset D.Face)\all
  let hU:=D.rho_lt.trans radius_lt_upperRadius
  have isSingle (s : Fin D.B) (sm:s∈rest) : face D s∈layer D (Q D) 1:=
    outside s (Finset.mem_sdiff.mp sm).2
  have tf:Set.InjOn (face D) (rest:Set (Fin D.B)):=by
    intro a ha b _ eq
    exact unique_boundary D (isSingle a ha) rfl eq.symm
  have er:Disjoint (cap∪opp) outs:=by
    apply Finset.disjoint_left.mpr
    intro u hh ht
    obtain ⟨s,sm,rfl⟩:=Finset.mem_image.mp ht
    rcases Finset.mem_union.mp hh with inCap|inOpp
    · exact (Finset.mem_sdiff.mp sm).2 ((Classification.ThreeEdge.boundary_face_side D W (by omega) s).mp inCap)
    · exact inner _ inOpp (isSingle s sm)
  have fc:opp.card=3:=by simp [opp,fg,fj,gj]
  have fa:(Finset.univ : Finset D.Face).card=41:=by
    have h:=(diagram_faces D).2
    rw [Finset.card_univ,Fintype.card_coe]
    change D.faces.card=41
    omega
  have sc : rest.card+m=17:=by
    have h:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ arc)
    simpa only [rest,arc,steps_card D i (show m≤D.B by omega),Finset.card_univ,Fintype.card_fin,hb] using h
  have rc:rem.card≤18:=by
    obtain ⟨v,vm⟩:=inside
    have lower:=Classification.ThreeEdge.one_inside_count D (by omega) (by omega) W vm
    have whole:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ all)
    change rem.card+(cap∪opp∪outs).card=(Finset.univ : Finset D.Face).card at whole
    rw [fa,Finset.card_union_of_disjoint er,Finset.card_union_of_disjoint off.symm,fc,
      show outs.card=rest.card from Finset.card_image_of_injOn tf] at whole
    change m+3≤cap.card at lower
    dsimp only [cap] at lower
    omega
  let pre:=path D i 16
  let post:=path D i m
  have inj:=path_injOn D i (show 17≤D.B by omega)
  have inc (v:Nat) (l:m≤v) (h:v<17) : path D i v∈rest:=by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    rintro old
    obtain ⟨n,mem,eq⟩:=Finset.mem_image.mp old
    have n0:=Finset.mem_range.mp mem
    have same:=inj (Finset.mem_range.mpr (by omega : n<17)) (Finset.mem_range.mpr h) eq
    omega
  have last:pre∈rest:=inc 16 (by omega) (by decide)
  have next:post∈rest:=inc m (by omega) (by omega)
  have diff:pre≠post:=fun h=>by have same:=inj (Finset.mem_range.mpr (by decide : 16<17)) (Finset.mem_range.mpr (by omega)) h;omega
  have endpoint:N D pre=i:=by
    change D.boundary.next (path D i 16)=i
    rw [←path_step]
    apply Fin.ext
    rw [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,show (16+1:ℕ)=D.B by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
  let twice:Finset (Fin D.B):={pre,post}
  have sub:twice⊆rest:=Finset.insert_subset last (Finset.singleton_subset_iff.mpr next)
  let ordinary:=rest\twice
  have num:ordinary.card+2=rest.card:=by
    simpa only [ordinary,twice,Finset.card_pair diff] using Finset.card_sdiff_add_card_eq_card sub
  let line (s : Fin D.B):=due D s+area (face D s) upperRadius
  have remote:∀s∈ordinary,line s≤6.1506:=by
    intro s _
    have own:=DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners.owner D s
    have A:=Rings.FourStep.boundary_face D s
    change 19.99*edgeTurn D s-edgeCross D s/(2*upperRadius^2)+area (face D s) upperRadius≤_
    linarith only [own,A]
  have ends (s v : Fin D.B) (adj : v=s ∨ v=N D s) : line s≤4.4202+fee D v:=by
    have own:=DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners.flank D s v adj
    have A:=Rings.FourStep.boundary_face D s
    change 19.99*edgeTurn D s-edgeCross D s/(2*upperRadius^2)+area (face D s) upperRadius≤4.4202+_
    dsimp only [line,fee]
    linarith only [own,A]
  have e1:=ends pre i (Or.inr endpoint.symm)
  have e2:=ends post post (Or.inl rfl)
  have ordinarySum:=Finset.sum_le_sum remote
  simp only [Finset.sum_const,nsmul_eq_mul] at ordinarySum
  have rejoin:=Finset.sum_sdiff sub (f:=line)
  change (∑s∈ordinary,line s)+(∑s∈({pre,post}:Finset _),line s)=∑s∈rest,line s at rejoin
  rw [Finset.sum_pair diff] at rejoin
  have far:(∑s∈rest,due D s)+(∑t∈outs,area t upperRadius)≤
      ordinary.card*6.1506+2*4.4202+fee D i+fee D post:=by
    rw [show (∑t∈outs,area t upperRadius)=∑s∈rest,area (face D s) upperRadius from Finset.sum_image tf]
    simp only [line,Finset.sum_add_distrib] at rejoin ordinarySum
    dsimp only [line] at e1 e2
    linarith only [rejoin,ordinarySum,e1,e2]
  have c:=near D W lo hi hb f g j aF pF pG sG sJ bJ
  have restPaid:=Finset.sum_le_sum (s:=rem) (fun t _=>(unused D hU t).trans Leaves.K9.LeafNineArea.maximum_upper)
  simp only [Finset.sum_const,nsmul_eq_mul] at restPaid
  have parea:=Finset.sum_sdiff (Finset.subset_univ all) (f:=fun t:D.Face=>area t upperRadius)
  change (∑f∈rem,area f upperRadius)+(∑f∈cap∪opp∪outs,area f upperRadius)=_ at parea
  rw [Finset.sum_union er,Finset.sum_union off.symm] at parea
  simp only [Finset.sum_insert (show f∉({g,j}:Finset _) by simp [fg,fj]),Finset.sum_pair gj] at parea
  have pedge:=Finset.sum_sdiff (Finset.subset_univ arc) (f:=due D)
  have total:(∑s,due D s)+(∑t:D.Face,area t upperRadius)=19.99*(2*Real.pi):=by
    simp only [due,Finset.sum_sub_distrib,←Finset.mul_sum,full_turns,flux D];ring
  change (∑s∈rest,due D s)+(∑s∈arc,due D s)=∑s,due D s at pedge
  have i9:ordinary.card≤9:=by omega
  have u1:(rem.card:ℝ)≤18:=by exact_mod_cast rc
  have u2:(ordinary.card:ℝ)≤9:=by exact_mod_cast i9
  norm_num [Leaves.K9.LeafNineTariff.maximum] at restPaid
  change (∑s∈arc,due D s)+(∑t∈cap,area t upperRadius)+_+fee D i+fee D post≤_ at c
  linarith only [parea,pedge,c,far,restPaid,total,u1,u2,Real.pi_gt_d6]

theorem excluded {i : Fin D.B} {m : ℕ} (W : Classification.ThreeEdge.Cut D i (path D i m)) (lo : 6≤m) (hi : m≤8)
    (hm : D.m=30) (hb : D.B=17) (no : ears D=0)
    (f g j : D.Face) (aF : O D i∈f.val) (pF : W.p∈f.val) (pG : W.p∈g.val)
    (sG : W.s∈g.val) (sJ : W.s∈j.val) (bJ : O D (path D i m)∈j.val)
    (fg : f≠g) (fj : f≠j) (gj : g≠j)
    (off : Disjoint ({f,g,j}:Finset _) (Classification.ThreeEdge.capFaces D W))
    (inner : ∀u∈({f,g,j}:Finset _),u∉layer D (Q D) 1)
    (inside : (Classification.ThreeEdge.insideSites D W).Nonempty) : False:=by
  have span:=Classification.B17Profile.SeventeenProfile.TipPrice.singles_of_no_ear D hm.le hb no (D.rho_lt.trans radius_lt_upperRadius)
  exact excluded_local D W lo hi hm hb (fun s _=>span ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s))
    f g j aF pF pG sG sJ bJ fg fj gj off inner inside

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutLedger
