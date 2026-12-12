module

public import DiskCovering.N30.Lower.B18.TwoEarsZeroStar

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Zero
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_vsub_swap vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.BoundaryFacePrices DiskCovering.Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

variable {n : ℕ} {R : ℝ}

def surplus (D : RadialStrictVoronoiCover n R) (f : Subscribers D) (i j : Fin D.B) :=
  DiskCovering.N30.Lower.B18.TwoEars.Endpoints.value D j+cross (D.center (O D i)) (D.center (O D (N D (N D i))))/(2*upperRadius^2)-
    9.5*(edgeTurn D i+edgeTurn D (N D i))-(area f.val upperRadius+(1/2)*sector D (Q D) f.val)

def surplusAt (D : RadialStrictVoronoiCover n R) (v : Fin D.B→ℝ) (m : ℝ) (f : Subscribers D) (i j : Fin D.B) :=
  v j+cross (D.center (O D i)) (D.center (O D (N D (N D i))))/(2*upperRadius^2)-
    m*(edgeTurn D i+edgeTurn D (N D i))-(area f.val upperRadius+(1/2)*sector D (Q D) f.val)

include P in
/-- The fourteen ordinary edges leave exactly the two original cut-face charges. -/
theorem ordered_account (v : Fin M.diagram.B→ℝ) (m b : ℝ) (nonneg : ∀k,0≤v k)
    (regular : ∀ j : Fin M.diagram.B,m*edgeTurn M.diagram j-b+(v j+v (N M.diagram j))≤
      edgeCross M.diagram j/(2*upperRadius^2)-chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord M.diagram j))
    (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    {span : MixedSpan M.diagram} (A : TwoCuts M.diagram span) (touch : N M.diagram (N M.diagram A.i)=A.j) :
    let D:=M.diagram
    (m+1/2)*(2*Real.pi)-14*b+surplusAt D v m A.x A.i A.i+surplusAt D v m A.y A.j (N D (N D A.j)) ≤
      (∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,collarDue D f):=by
  let D:=M.diagram
  let E:=(Finset.univ : Finset (Fin D.B))\slots D A.i A.j
  let F:=layer D (Q D) 0
  let S:=layer D (Q D) 1
  let G:=layer D (Q D) 2
  let I:=layer D (Q D) 3
  let box:=fun f : D.Face=>area f upperRadius
  let so:=fun f : D.Face=>box f+(1/2)*sector D (Q D) f
  let K:=fun j=>chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D j)
  let p:=fun i=>D.center (O D i)
  let V:=fun i=>edgeCross D i/(2*upperRadius^2)
  let Z:=fun i=>cross (p i) (p (N D (N D i)))/(2*upperRadius^2)
  let T:=fun i=>edgeTurn D i+edgeTurn D (N D i)
  let U:=(Finset.univ : Finset (Subscribers D))\{A.x,A.y}
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have rest:=Finset.sum_le_sum (s:=U) (fun f _=>one_face D (1/2) ur hU.le f.property)
  change (∑f∈U,so f.val)≤∑f∈U,H D f.val at rest
  have keys:=regular_chords D A
  change (∑f∈U,H D f.val)≤∑j∈E,K j at keys
  have every:=Finset.sum_sdiff (Finset.subset_univ ({A.x,A.y}:Finset (Subscribers D))) (f:=fun f=>so f.val)
  change (∑f∈U,so f.val)+_= _ at every
  rw [Finset.sum_pair A.diff,←Finset.sum_subtype S (fun _=>Iff.rfl) so] at every
  have dis:=Classification.B17Profile.Outer.SeventeenProfile.disjoint_edges D span A.diff
  rw [A.lx,A.ly] at dis
  have ne (j : Fin D.B) : j≠N D j:=fun e=>(boundary_labels D j).2.2 (congrArg (O D) e)
  have ec : E.card=14:=by
    dsimp only [E,D] at dis ⊢
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),slots,
      Finset.card_union_of_disjoint dis,Finset.card_pair (ne A.i),Finset.card_pair (ne A.j),Finset.card_univ,Fintype.card_fin,hb]
  have allSum (k : Fin D.B→ℝ) :
      (∑t∈E,k t)+((k A.i+k (N D A.i))+(k A.j+k (N D A.j)))=∑t,k t:=by
    dsimp only [D] at dis
    have hs := Finset.sum_sdiff (Finset.subset_univ (slots D A.i A.j)) (f:=k)
    dsimp only [E,D] at hs ⊢
    rw [slots,Finset.sum_union dis,Finset.sum_pair (ne A.i),Finset.sum_pair (ne A.j)] at hs
    exact hs
  have normal:=Finset.sum_le_sum (s:=E) (fun j _=>regular j)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    Finset.sum_const,ec,nsmul_eq_mul] at normal
  have ends:=two_ordinary_ends_at D v nonneg hb A touch
  change v A.i+v (N D (N D A.j))≤∑j∈E,(v j+v (N D j)) at ends
  have turns:=allSum (edgeTurn D)
  rw [full_turns] at turns
  change (∑t∈E,edgeTurn D t)+(T A.i+T A.j)=2*Real.pi at turns
  have allV : (∑t,V t)=∑f : D.Face,box f:=by
    change (∑t,edgeCross D t/(2*upperRadius^2))=_
    rw [Classification.B17Profile.Outer.SeventeenProfile.total,←Finset.sum_div]
    simp only [edgeCross,Classification.OwnerAreaBudget.flux]
  have earsArea (f : Subscribers D) (j : Fin D.B) (link : Ear D f.val j) :
      box (face D j)=V j+V (N D j)-Z j:=by
    dsimp only [V,Z,p,edgeCross,box]
    rw [←add_div,←sub_div]
    exact (eq_div_iff (by positivity : 2*upperRadius^2≠0)).mpr (by simpa only [mul_comm] using ear_identity D link)
  have pure : (∑f∈F,box f)=box (face D A.i)+box (face D A.j):=by dsimp only [F]; rw [A.original, Finset.sum_pair A.distinct]
  have land:=layers D box
  change (∑f∈F,box f)+(∑f∈S,box f)+(∑f∈G,box f)+(∑f∈I,box f)=∑f,box f at land
  have ann:=flux M P whole
  dsimp only at ann
  rw [whole] at ann
  change (∑f∈S,sector D (Q D) f)-(∑f∈G,sector D (Finset.univ\Q D) f)=2*Real.pi at ann
  change (m+1/2)*(2*Real.pi)-14*b+(v A.i+Z A.i-m*T A.i-so A.x.val)+
    (v (N D (N D A.j))+Z A.j-m*T A.j-so A.y.val)≤
    (∑f∈I,box f)+(∑f∈G,collarDue D f)
  simp only [collarDue,Finset.sum_sub_distrib,←Finset.mul_sum]
  have totalSO : (∑f∈S,so f)≤(∑j∈E,K j)+so A.x.val+so A.y.val:=by linarith only [rest,keys,every]
  simp only [so,Finset.sum_add_distrib,←Finset.mul_sum] at totalSO ⊢
  linarith only [ends,normal,congrArg (fun t : ℝ=>m*t) turns,allV,allSum V,earsArea A.x A.i A.first,earsArea A.y A.j A.second,
    pure,land,ann,totalSO]

include P in
theorem ordered_budget (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    {span : MixedSpan M.diagram} (A : TwoCuts M.diagram span) (touch : N M.diagram (N M.diagram A.i)=A.j) :
    let D:=M.diagram
    20*Real.pi-14*2.3245+surplus D A.x A.i A.i+surplus D A.y A.j (N D (N D A.j)) ≤
      (∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,collarDue D f):=by
  have paid:=ordered_account M P (DiskCovering.N30.Lower.B18.TwoEars.Endpoints.value M.diagram) 9.5 2.3245
    (fun _=>DiskCovering.N30.Lower.B18.TwoEars.Endpoints.nonneg DiskCovering.N30.Lower.B18.TwoEars.Endpoints.thresholds _) (fun j=>by linarith only [DiskCovering.N30.Lower.B18.TwoEars.Endpoints.ordinary M.diagram (M.diagram.rho_lt.trans radius_lt_upperRadius) j]) hb whole A touch
  dsimp only [surplusAt,surplus] at paid ⊢
  linarith only [paid]

private theorem ordered (hm : M.diagram.m=30) (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    (size : P.size=10) (u : (shellTriangles M.diagram).card≤2) {span : MixedSpan M.diagram} (A : TwoCuts M.diagram span)
    (touch : N M.diagram (N M.diagram A.i)=A.j) (small : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius M.diagram A.j≤3.76)
    (empty : (spokes M P A.j).card=0) : False:=by
  let D:=M.diagram
  let C:=O D A.j
  let v:=DiskCovering.N30.Lower.B18.TwoEars.Endpoints.value D
  let box:=fun f : D.Face=>area f upperRadius
  let so:=fun f : D.Face=>box f+(1/2)*sector D (Q D) f
  let p:=fun i=>D.center (O D i)
  let Z:=fun i=>cross (p i) (p (N D (N D i)))/(2*upperRadius^2)
  let T:=fun i=>edgeTurn D i+edgeTurn D (N D i)
  let leg:=fun i=>(length (vsub (p (N D (N D i))) (p i))/upperRadius)^2
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have widths:=width_floor D hm hb hU A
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
  have rayL:=ray D hU A.j A.i (T A.i) (aL.trans (angle_symm _ _))
    (by change cross (p A.j) (p A.i)≠0;rw [swapped];exact neg_ne_zero.mpr detL.ne') ⟨widths.1,wL⟩ small lenL
  have rayR:=ray D hU A.j (N D (N D A.j)) (T A.j) aR detR.ne' ⟨widths.2,wR⟩ small
    (by rw [length_vsub_swap];exact lenR)
  have xcost : 1.19+9.5*T A.i≤Z A.i+1.25*eta D A.j A.i+leg A.i/3+v A.i:=by
    dsimp only [Z,leg];rw [touch,length_vsub_swap (p A.j) (p A.i)]
    change 1.19+9.5*T A.i≤|cross (p A.j) (p A.i)|/(2*upperRadius^2)+_+_+_ at rayL
    rw [swapped,abs_neg,abs_of_pos detL] at rayL
    exact rayL
  have ycost : 1.19+9.5*T A.j≤Z A.j+1.25*eta D A.j (N D (N D A.j))+leg A.j/3+v (N D (N D A.j)):=by
    change 1.19+9.5*T A.j≤|cross (p A.j) (p (N D (N D A.j)))|/(2*upperRadius^2)+_+_+_ at rayR
    simpa only [abs_of_pos detR] using rayR
  have cutL : so A.x.val+1.25*angleAt C A.x.val+leg A.i/3≤4.49:=by
    obtain ⟨l,r⟩:=A.first.endpoints
    rw [touch] at r
    have ne : O D A.j≠O D A.i:=by rw [←touch];exact A.first.distinct.symm
    have pay:=original D hU (f:=A.x) ne r l
    change _+_+_+(length (vsub (p A.i) (p A.j))/upperRadius)^2/3≤_ at pay
    dsimp only [leg];rw [touch,length_vsub_swap (p A.j) (p A.i)]
    exact pay
  have cutR : so A.y.val+1.25*angleAt C A.y.val+leg A.j/3≤4.49:=
    original D hU (f:=A.y) A.second.distinct A.second.endpoints.1 A.second.endpoints.2
  have ang:=split_angle M P whole A A.j (Or.inl ⟨touch,rfl⟩) empty
  rw [A.original,corner_turn D hU A.first A.second touch A.distinct] at ang
  have paid:=ordered_budget M P hb whole A touch
  have cap:=core_limit M P hm hb whole size u
  change 20*Real.pi-14*2.3245+(v A.i+Z A.i-9.5*T A.i-so A.x.val)+
    (v (N D (N D A.j))+Z A.j-9.5*T A.j-so A.y.val)≤_ at paid
  linarith only [paid,cap,xcost,ycost,cutL,cutR,ang,Real.pi_gt_d6]

theorem has_shell (hm : M.diagram.m=30) (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    (size : P.size=10) (u : (shellTriangles M.diagram).card≤2) {span : MixedSpan M.diagram}
    (A : TwoCuts M.diagram span) (z : Fin M.diagram.B) (touch : Touch M.diagram A z)
    (small : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*length (M.diagram.center (O M.diagram z))≤3.76) : 1≤(spokes M P z).card:=by
  have eq : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius M.diagram z=(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*length (M.diagram.center (O M.diagram z)):=by
    rw [DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius,show (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)=1/upperRadius by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadius,upperRadiusQ]];ring
  rw [←eq] at small
  by_contra! no
  have empty : (spokes M P z).card=0:=by omega
  rcases touch with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact ordered M P hm hb whole size u A h small empty
  · exact ordered M P hm hb whole size u (swap M.diagram A) h small empty

end
end DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Zero

namespace DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross sqNorm sqNorm_nonneg)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry B16.StarAngleSupport DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.BoundaryFacePrices DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Zero
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem credit_limit (j : Fin D.B) : DiskCovering.N30.Lower.B18.TwoEars.Endpoints.value D j≤0.242:=by
  let s:=(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)^2*sqNorm (D.center (O D j))
  have h : 0≤s:=mul_nonneg (sq_nonneg _) (sqNorm_nonneg _)
  have a:=DiskCovering.N30.Lower.B18.TwoEars.Endpoints.antitone DiskCovering.N30.Lower.B18.TwoEars.Endpoints.thresholds h
  have v : DiskCovering.N30.Lower.B18.TwoEars.Endpoints.credit DiskCovering.N30.Lower.B18.TwoEars.Endpoints.thresholds (0:ℝ)=0.242:=by norm_num [DiskCovering.N30.Lower.B18.TwoEars.Endpoints.credit,DiskCovering.N30.Lower.B18.TwoEars.Endpoints.thresholds,Rat.cast_ofScientific]
  dsimp only [DiskCovering.N30.Lower.B18.TwoEars.Endpoints.value]
  linarith only [a,v]

theorem broad (hU : D.rho<upperRadius) (f : Subscribers D) {i : Fin D.B} (link : Ear D f.val i) (j : Fin D.B)
    (side : j=i ∨ j=N D (N D i)) : -3.522≤surplus D f i j:=by
  have one:=one_face D (1/2) (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le f.property
  have cut:=DiskCovering.N30.Lower.B18.TwoEars.Endpoints.ear D hU f.property link
  dsimp only [surplus]
  rcases side with rfl|rfl
  · linarith only [one,cut,credit_limit D (N D (N D j))]
  · linarith only [one,cut,credit_limit D i]

theorem narrow (hU : D.rho<upperRadius) (f : Subscribers D) {i : Fin D.B} (link : Ear D f.val i) (j : Fin D.B) :
    -1.874-3.42*(edgeTurn D i+edgeTurn D (N D i))≤surplus D f i j:=by
  let t:=edgeTurn D i+edgeTurn D (N D i)
  let V:=cross (D.center (O D i)) (D.center (O D (N D (N D i))))
  obtain ⟨t0,_,lo⟩:=Classification.OwnerTriangle.chord D i hU f.val link.endpoints.1 link.endpoints.2
  change (Classification.OwnerTriangle.chordRate:ℝ)*t≤V at lo
  have scale : 6.08*(2*upperRadius^2)≤(Classification.OwnerTriangle.chordRate:ℝ):=by
    norm_num [upperRadius,upperRadiusQ,Classification.OwnerTriangle.chordRate,Classification.OwnerTriangle.width]
  have c : 6.08*t≤V/(2*upperRadius^2):=by
    apply (le_div_iff₀ (by norm_num [upperRadius,upperRadiusQ] : 0<2*upperRadius^2)).mpr
    calc _=(6.08*(2*upperRadius^2))*t:=by ring
         _≤_ :=(mul_le_mul_of_nonneg_right scale t0).trans lo
  obtain ⟨s,eq⟩:=Finset.card_eq_one.mp (Finset.mem_filter.mp f.property).2
  have hit : s∈f.val.val∩Q D:=by rw [eq];simp
  have sec : sector D (Q D) f.val=angleAt s f.val:=by rw [sector_on,eq,Finset.sum_singleton]
  have bill:=single (angle_domain (Finset.mem_inter.mp hit).1)
  have actual:=Classification.B17Profile.Marked.SeventeenProfile.scaled_face D hU.le f.val (Finset.mem_inter.mp hit).1
  dsimp only [surplus,DiskCovering.N30.Lower.B18.TwoEars.Endpoints.value];rw [sec]
  linarith only [bill,actual,c,DiskCovering.N30.Lower.B18.TwoEars.Endpoints.nonneg DiskCovering.N30.Lower.B18.TwoEars.Endpoints.thresholds ((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)^2*sqNorm (D.center (O D j)))]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem strong_widths (hm : M.diagram.m=30) (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    (size : P.size=10) (u : (shellTriangles M.diagram).card≤2) {span : MixedSpan M.diagram}
    (A : TwoCuts M.diagram span) (touch : N M.diagram (N M.diagram A.i)=A.j) :
    let D:=M.diagram
    0.36≤edgeTurn D A.i+edgeTurn D (N D A.i) ∧ 0.36≤edgeTurn D A.j+edgeTurn D (N D A.j):=by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have enough:=(ordered_budget M P hb whole A touch).trans (core_limit M P hm hb whole size u)
  constructor
  · linarith only [enough,broad D hU A.y A.second (N D (N D A.j)) (Or.inr rfl),narrow D hU A.x A.first A.i,Real.pi_gt_d6]
  · linarith only [enough,broad D hU A.x A.first A.i (Or.inl rfl),narrow D hU A.y A.second (N D (N D A.j)),Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan
