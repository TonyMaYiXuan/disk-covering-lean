module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroJointLimit
public import DiskCovering.N30.Lower.B17.DeepGeometry.DeepEarCeiling
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroJointLimit

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedJointLimit
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ShortCaps Classification.ShortSeparator
open B18.OriginalEars B18.TwoEars Classification.BoundaryFacePrices DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry Unmarked.ZeroJointLimit
open scoped BigOperators
noncomputable section

def cut : ShortRate:=⟨⟨10.87,2.40938,0⟩,1.25,2.3824,3.75018⟩
private theorem cut_checked : cut.Accept:=by
  exact ⟨by norm_num [cut],by norm_num [cut],by norm_num [cut],by native_decide,by native_decide,by native_decide⟩
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
theorem one (hm : M.diagram.m≤30) (hb : M.diagram.B=17) (oneEar : ears M.diagram=1) :
    boundaryBill M.diagram (10.87*(2*Real.pi)-15*2.40938-3.75018):=by
  let D:=M.diagram;let hU:=D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨A⟩:=Mothers.OneEar.exists_cut D (mixed_span_seventeen D hb hm hU) M.root oneEar
  have each (j : Fin D.B) : 10.87*edgeTurn D j-2.40938≤edgeCross D j/(2*upperRadius^2)-chordCapacity 0 (Classification.B17Profile.Switch.SeventeenProfile.chord D j):=by
    have pay:=Classification.B17Profile.Switch.SeventeenProfile.affine_at_check true cut.ordinary cut_checked.angle cut_checked.slope cut_checked.switch
      (Classification.B17Profile.Switch.SeventeenProfile.physical D j hU).some
    simpa only [cut,Rat.cast_ofScientific,Rat.cast_zero,edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord,O,N] using pay
  have side (f : Subscribers D) (j : Fin D.B) (ear : Ear D f.val j) :
      10.87*(edgeTurn D j+edgeTurn D (N D j))-3.75018≤
        cross (D.center (O D j)) (D.center (O D (N D (N D j))))/(2*upperRadius^2)-dueAt D 0 f.val:=by
    simpa only [cut,Rat.cast_ofScientific,Rat.cast_zero,dueAt,edgeTurn,Classification.OwnerTriangle.g,Classification.OwnerTriangle.p] using ear_bill D cut_checked hU f.property ear
  have bill:=Mothers.OneEar.account D 0 (by norm_num) (fun _=>0) 10.87 2.40938 2.40938 3.75018 each
    (fun j _ _=>by simpa only [add_zero] using each j) (fun f j e=>by simpa only [sub_zero] using side f j e) A hb
  unfold boundaryBill
  linarith only [bill]

theorem actual (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
    (S : Classification.OriginalShape.Shape M P) (ear : ears M.diagram=1) :
    (∑f∈Unmarked.ZeroTaxPhysical.paidCollar M P,B16.TwoFiveStars.tax M.diagram.rho f)<2.77:=by
  have upper:=headroom M P hm hb whole S _ (one M hm.le hb ear)
  have less:=Unmarked.ZeroAreas.increase M.diagram _ _ (paidCollar_subset_jointSet M P whole)
  linarith only [upper,less,Real.pi_gt_d6]

theorem eligible {k : Nat} [NeZero k] (hk : P.size=k) (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q M.diagram) (S : Classification.OriginalShape.Shape M P) (ear : ears M.diagram=1)
    (p : Rings.RingMesh.Motion k) {fs : Unmarked.ZeroTaxAtlas.Cells} {inside : Fin 13→Fin M.diagram.m}
    (N : Unmarked.ZeroTaxPhysical.Network M P hk p fs inside) (atlas : Unmarked.ZeroTaxAtlas.TrueAtlas k fs) (limit : k≤13) :
    DiskCovering.N30.Lower.B17.BareCollar.joint (Unmarked.ZeroTaxAtlas.find k fs)<277/100:=by
  have tax:=(Unmarked.ZeroTaxPhysical.pay M P hk p N atlas limit).2
  have bound:=actual M P hm hb whole S ear
  exact_mod_cast (show (DiskCovering.N30.Lower.B17.BareCollar.joint (Unmarked.ZeroTaxAtlas.find k fs):ℝ)<((277/100:ℚ):ℝ) by norm_num; linarith only [tax,bound])

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedJointLimit
