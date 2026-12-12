module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.ManyCore
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.EmptyExit
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Shared
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.EarNames

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Many
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_vsub_swap vsub)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.BoundaryFacePrices DiskCovering.Geometry.Basic.VectorAngle DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan.Zero DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

private theorem ordered (hm : M.diagram.m=30) (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    (hk : P.size=9) (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center)
    {span : MixedSpan M.diagram} (A : TwoCuts M.diagram span)
    (touch : N M.diagram (N M.diagram A.i)=A.j) (small : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius M.diagram A.j≤3.805)
    : (spokes M P A.j).card≤1:=by
  let D:=M.diagram
  let C:=O D A.j
  let v:=Many.credit D
  let box:=fun f : D.Face=>area f upperRadius
  let so:=fun f : D.Face=>box f+(1/2)*sector D (Q D) f
  let p:=fun i=>D.center (O D i)
  let Z:=fun i=>cross (p i) (p (N D (N D i)))/(2*upperRadius^2)
  let T:=fun i=>edgeTurn D i+edgeTurn D (N D i)
  let leg:=fun i=>(length (vsub (p (N D (N D i))) (p i))/upperRadius)^2
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have cap:=triangle_ceiling M P hm hb whole hk t center
  have old:=(DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan.Zero.ordered_budget M P hb whole A touch).trans cap
  have left : 0.285≤T A.i:=by
    dsimp only [T]
    linarith only [old,broad D hU A.y A.second (N D (N D A.j)) (Or.inr rfl),narrow D hU A.x A.first A.i,Real.pi_gt_d6]
  have right : 0.285≤T A.j:=by
    dsimp only [T]
    linarith only [old,broad D hU A.x A.first A.i (Or.inl rfl),narrow D hU A.y A.second (N D (N D A.j)),Real.pi_gt_d6]
  have arc (f : Subscribers D) (i : Fin D.B) (ear : Ear D f.val i) :
      T i≤0.5654 ∧ T i=angle (p i) (p (N D (N D i))) ∧ 0<cross (p i) (p (N D (N D i))) ∧
        length (vsub (p i) (p (N D (N D i))))≤2*upperRadius:=
    ⟨(DiskCovering.N30.Lower.B18.OriginalEars.ear_geometry D hU f.property ear).t1,Classification.OwnerTriangle.double_angle D i hU,positive_cut D hU ear,
      (Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
        (D.witness_rods f.val ear.endpoints.1) (D.witness_rods f.val ear.endpoints.2)).trans (by linarith only [hU])⟩
  obtain ⟨wL,aL,detL,lenL⟩:=arc A.x A.i A.first
  obtain ⟨wR,aR,detR,lenR⟩:=arc A.y A.j A.second
  rw [touch] at aL detL lenL
  have swapped : cross (p A.j) (p A.i)= -cross (p A.i) (p A.j):=by dsimp [cross];ring
  have rayL:=Many.ray D hU A.j A.i (T A.i) (aL.trans (angle_symm _ _))
    (by change cross (p A.j) (p A.i)≠0;rw [swapped];exact neg_ne_zero.mpr detL.ne') ⟨left,wL⟩ small lenL
  have rayR:=Many.ray D hU A.j (N D (N D A.j)) (T A.j) aR detR.ne' ⟨right,wR⟩ small
    (by rw [length_vsub_swap];exact lenR)
  have xcost : (-2.593)+9.6*T A.i≤Z A.i+(-0.96)*eta D A.j A.i+0.107*leg A.i+v A.i:=by
    dsimp only [Z,leg];rw [touch,length_vsub_swap (p A.j) (p A.i)]
    change (-2.593)+9.6*T A.i≤|cross (p A.j) (p A.i)|/(2*upperRadius^2)+_+_+_ at rayL
    rw [swapped,abs_neg,abs_of_pos detL] at rayL
    exact rayL
  have ycost : (-2.593)+9.6*T A.j≤Z A.j+(-0.96)*eta D A.j (N D (N D A.j))+0.107*leg A.j+v (N D (N D A.j)):=by
    change (-2.593)+9.6*T A.j≤|cross (p A.j) (p (N D (N D A.j)))|/(2*upperRadius^2)+_+_+_ at rayR
    simpa only [abs_of_pos detR] using rayR
  have cutL : so A.x.val+(-0.96)*angleAt C A.x.val+0.107*leg A.i≤1.579:=by
    obtain ⟨l,r⟩:=A.first.endpoints
    rw [touch] at r
    have ne : O D A.j≠O D A.i:=by rw [←touch];exact A.first.distinct.symm
    have pay:=Many.original D hU (f:=A.x) ne r l
    change _+_+_+0.107*(length (vsub (p A.i) (p A.j))/upperRadius)^2≤_ at pay
    dsimp only [leg];rw [touch,length_vsub_swap (p A.j) (p A.i)]
    exact pay
  have cutR : so A.y.val+(-0.96)*angleAt C A.y.val+0.107*leg A.j≤1.579:=
    Many.original D hU (f:=A.y) A.second.distinct A.second.endpoints.1 A.second.endpoints.2
  have ang:=TwoEars.Fan.Double.split M P whole A A.j (Or.inl ⟨touch,rfl⟩)
  dsimp only at ang
  rw [A.original,corner_turn D hU A.first A.second touch A.distinct] at ang
  have paid:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan.Zero.ordered_account M P v 9.6 2.361 (fun _=>le_max_left _ _) (fun j=>by linarith only [Many.ordinary D hU j]) hb whole A touch
  change (9.6+1/2)*(2*Real.pi)-14*2.361+(v A.i+Z A.i-9.6*T A.i-so A.x.val)+
    (v (N D (N D A.j))+Z A.j-9.6*T A.j-so A.y.val)≤_ at paid
  have budget:=core_bound M P hm hb whole hk t center A.j
  by_contra! many
  have atLeast : (2:ℝ)≤(spokes M P A.j).card:=by exact_mod_cast (show 2≤(spokes M P A.j).card by omega)
  linarith only [atLeast,paid,budget,xcost,ycost,cutL,cutR,ang,Real.pi_gt_d6]

/-- The two cuts have the same original owner and its SSO support fan has exactly one face. -/
theorem sole (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9) (t : M.diagram.Face)
    (center : t.val=deepSites M.diagram.center) {span : MixedSpan M.diagram} (A : TwoCuts M.diagram span) :
    ∃z : Fin M.diagram.B,Touch M.diagram A z ∧ (spokes M P z).card=1:=by
  let D:=M.diagram
  obtain ⟨z,touch,single,small⟩:=double_shared M hm hb two A
  obtain ⟨u,on,atLeast⟩:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Empty.nonempty M P hm hb two whole hk t center A
  have same : u∈DiskCovering.N30.Lower.B18.TwoEars.Endpoints.common D A.i A.j:=by
    rcases on with ⟨h,rfl⟩|⟨h,rfl⟩ <;> simp [D,DiskCovering.N30.Lower.B18.TwoEars.Endpoints.common,DiskCovering.N30.Lower.B18.TwoEars.Endpoints.ends,h]
  rw [single,Finset.mem_singleton] at same
  subst u
  have r : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D z≤3.805:=by
    simp only [DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius,show (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)=1/upperRadius by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadius,upperRadiusQ]] at small ⊢
    rw [one_div] at small; rw [div_eq_mul_inv, mul_comm]; exact small
  refine ⟨z,touch,le_antisymm ?_ atLeast⟩
  rcases touch with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact ordered M P hm hb whole hk t center A h r
  · exact ordered M P hm hb whole hk t center (swap D A) h r

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Many
