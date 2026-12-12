module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.ObtuseLedger
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.ManyExit
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.EarNames

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Obtuse
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length_sq sqNorm)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan Classification.B16Profile.SixteenProfile.LabelBalance Classification.B16Profile.SixteenProfile.Rim Classification.ShortCaps
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem core_of_nonacute (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9) (t : M.diagram.Face)
    (center : t.val=deepSites M.diagram.center) (i : Fin P.size)
    (mark : Real.pi/2≤sector M.diagram (deepSites M.diagram.center) (P.insideFace i)) :
    let D:=M.diagram
    (∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,collarDue D f)≤23.632:=by
  let D:=M.diagram;let w:Fin D.m→ℝ:=fun _=>1/2
  let K:=Finset.univ.filter (fun j : Fin P.size=>Real.pi/2≤sector D (deepSites D.center) (P.insideFace j))
  have one : 1≤K.card:=Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mark⟩⟩
  have oneR : (1:ℝ)≤K.card:=by exact_mod_cast one
  have count : (deepSites M.diagram.center).card=3:=center ▸ t.card
  have bill:=weighted_count M P hm hb whole hk t center
  change totalDue M w≤9*2.599-(2.599-2.35)*(K.card:ℝ)+3*1.210+2*Real.pi at bill
  rw [totalDue,Classification.B16Profile.SixteenProfile.LabelBalance.total] at bill
  simp only [w,Finset.sum_const,nsmul_eq_mul,count,Nat.cast_ofNat] at bill
  linarith only [bill,oneR,Real.pi_gt_d6]

def CutDebit {span : Classification.ShortCaps.MixedSpan M.diagram} (A : TwoCuts M.diagram span) : Prop:=
  let D:=M.diagram
  ∃ z : Fin D.B,Touch D A z ∧ DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D z≤3.708 ∧
    0.36≤edgeTurn D A.i+edgeTurn D (N D A.i) ∧ 0.36≤edgeTurn D A.j+edgeTurn D (N D A.j) ∧
    ∃ i : Fin P.size,spokes M P z={i} ∧ P.support i=O D z ∧
      TwoEars.Fan.Single.floorBill≤(∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,TwoEars.Fan.Single.outer M f)+
        0.08*angleAt (O D z) (P.outsideFace i)-TwoEars.Fan.Single.legBill M P z i

theorem cut_debit (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9) (t : M.diagram.Face)
    (center : t.val=deepSites M.diagram.center) (i : Fin P.size)
    (mark : Real.pi/2≤sector M.diagram (deepSites M.diagram.center) (P.insideFace i))
    {span : Classification.ShortCaps.MixedSpan M.diagram} (A : TwoCuts M.diagram span) : CutDebit M P A:=by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have cap:=core_of_nonacute M P hm hb whole hk t center i mark
  have outer:=DiskCovering.N30.Lower.B18.TwoEars.Endpoints.account D (Path.NinePath.Rebate.value D) 9.6 2.361 3.26 (fun _=>le_max_left _ _)
    (Path.NinePath.Rebate.ordinary D hU) (fun f j link=>Path.NinePath.Rebate.ear D hU f.property link) A hb
  let w:Fin D.m→ℝ:=fun _=>1/2
  have due:=need_of M P whole w _ outer
  have count : (deepSites M.diagram.center).card=3:=center ▸ t.card
  rw [totalDue,Classification.B16Profile.SixteenProfile.LabelBalance.total] at due
  simp only [w,Finset.sum_const,nsmul_eq_mul,count,Nat.cast_ofNat] at due
  have must : 0.127≤∑j∈DiskCovering.N30.Lower.B18.TwoEars.Endpoints.common D A.i A.j,Path.NinePath.Rebate.value D j:=by linarith only [cap,due,Real.pi_gt_d6]
  obtain ⟨z,touch,single,_⟩:=double_shared M hm hb two A
  rw [single,Finset.sum_singleton] at must
  change 0.127≤max 0 (0.168*(3.807^2-(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)^2*sqNorm (D.center (O D z)))) at must
  have positive:= (le_max_iff.mp must).resolve_left (by norm_num)
  have small : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D z≤3.708:=by
    have eq : (DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D z)^2=(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)^2*sqNorm (D.center (O D z)):=by
      rw [DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius,div_pow,length_sq,show (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)=1/upperRadius by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadius,upperRadiusQ]];ring
    rw [←eq] at positive
    by_contra! high
    have big:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3.708) high.le 2
    linarith only [big,positive]
  obtain ⟨v,on,us⟩:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Many.sole M P hm hb two whole hk t center A
  have belong : v∈DiskCovering.N30.Lower.B18.TwoEars.Endpoints.common D A.i A.j:=by
    rcases on with ⟨h,rfl⟩|⟨h,rfl⟩ <;> simp [D,DiskCovering.N30.Lower.B18.TwoEars.Endpoints.common,DiskCovering.N30.Lower.B18.TwoEars.Endpoints.ends,h]
  rw [single,Finset.mem_singleton] at belong
  subst v
  let W:=fun k : Fin D.B=>edgeTurn D k+edgeTurn D (N D k)
  have ordered (T : TwoCuts D span) (h : N D (N D T.i)=T.j) (s : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D T.j≤3.708)
      (only : (spokes M P T.j).card=1) :
      0.36≤W T.i ∧ 0.36≤W T.j ∧ ∃ e : Fin P.size,spokes M P T.j={e} ∧ P.support e=O D T.j ∧
      TwoEars.Fan.Single.floorBill≤(∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,TwoEars.Fan.Single.outer M f)+
        0.08*angleAt (O D T.j) (P.outsideFace e)-TwoEars.Fan.Single.legBill M P T.j e:=by
    have ceiling:=(DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan.Zero.ordered_budget M P hb whole T h).trans cap
    have first : 0.36≤W T.i:=by
      linarith only [ceiling,broad D hU T.y T.second (N D (N D T.j)) (Or.inr rfl),
        narrow D hU T.x T.first T.i,Real.pi_gt_d6]
    have second : 0.36≤W T.j:=by
      linarith only [ceiling,broad D hU T.x T.first T.i (Or.inl rfl),
        narrow D hU T.y T.second (N D (N D T.j)),Real.pi_gt_d6]
    obtain ⟨e,eq,owner,cuts,_⟩:=single_patch M P whole T T.j (Or.inl ⟨h,rfl⟩) only
    have prices:=cuts.imp (fun m=>m.2.2) (fun m=>m.2.2)
    exact ⟨first,second,e,eq,owner,TwoEars.Fan.Single.boundary_at M P hb whole T h (by linarith only [s]) ⟨first,second⟩ e eq prices⟩
  refine ⟨z,touch,small,?_⟩
  rcases touch with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact ordered A h small us
  · obtain ⟨r,l,charge⟩:=ordered (DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.swap D A) h small us
    exact ⟨l,r,charge⟩

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Obtuse
