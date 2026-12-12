module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Local
public import DiskCovering.N30.Lower.Classification.EighteenFan.Rim
public import DiskCovering.N30.Lower.Classification.EighteenFan.Path

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.B16Profile.SixteenProfile Classification.B16Profile.SixteenProfile.LabelBalance Classification.B16Profile.SixteenProfile.LabelLedger Classification.B16Profile.SixteenProfile.Rim
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

def totalDue (w : Fin M.diagram.m→ℝ):=
  (∑f∈layer M.diagram (Q M.diagram) 3,core M.diagram w f)+
  (∑f∈layer M.diagram (Q M.diagram) 2,collarDue M.diagram f)

include P in
theorem need_of
    (whole : originalBlock M.root=Q M.diagram) (w : Fin M.diagram.m→ℝ) (x : ℝ)
    (account : x+(∑f∈layer M.diagram (Q M.diagram) 1,H M.diagram f)+
      (∑f∈layer M.diagram (Q M.diagram) 0,area f upperRadius)≤∑f : M.diagram.Face,area f upperRadius) :
    x+Real.pi+(∑v∈deepSites M.diagram.center,w v)*(2*Real.pi)≤totalDue M w:=by
  let D:=M.diagram
  let F:=layer D (Q D) 3;let G:=layer D (Q D) 2;let S:=layer D (Q D) 1;let O₀:=layer D (Q D) 0
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have soo:=Finset.sum_le_sum (s:=S) (fun f hf=>one_face D (1/2) ur hU.le hf)
  change (∑ f∈S,(area f upperRadius+(1/2)*sector D (Q D) f))≤∑ f∈S,H D f at soo
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at soo
  have low:=account
  change x+(∑ f∈S,H D f)+(∑ f∈O₀,area f upperRadius)≤_ at low
  have turn:=flux M P whole
  dsimp only at turn;rw [whole] at turn
  change (∑ f∈S,sector D (Q D) f)-(∑ f∈G,sector D (Finset.univ\Q D) f)=2*Real.pi at turn
  have land:=Classification.B17Profile.Outer.SeventeenProfile.layers D (fun f=>area f upperRadius)
  change (∑ f∈O₀,area f upperRadius)+(∑ f∈S,area f upperRadius)+(∑ f∈G,area f upperRadius)+
    (∑ f∈F,area f upperRadius)=_ at land
  rw [totalDue,Classification.B16Profile.SixteenProfile.LabelBalance.total]
  simp only [collarDue,Finset.sum_sub_distrib,←Finset.mul_sum]
  linarith only [turn,land,low,soo]

include P in
theorem need (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (w : Fin M.diagram.m→ℝ) :
    20.28+Real.pi+(∑v∈deepSites M.diagram.center,w v)*(2*Real.pi)≤totalDue M w:=need_of M P whole w 20.28
  (complete_boundary M.diagram M.root hb two (M.diagram.rho_lt.trans radius_lt_upperRadius) (DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1)

theorem original_sum (hk : P.size=9) (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    (R : Classification.EighteenFan.OriginalRim M P hk) (c d : M.diagram.Face→ℝ) :
    (∑f∈layer M.diagram (Q M.diagram) 3,c f)+(∑f∈layer M.diagram (Q M.diagram) 2,d f)=(∑j : Index M P,(c (R.W.inner j)+d (P.outsideFace j.val)))+
      ∑f∈residue M P R.W,c f:=by
  let D:=M.diagram
  let W:=R.W
  let F:=layer D (Q D) 3
  let I:=fans M P W
  let G:=layer D (Q D) 2
  have free:=Classification.EighteenEar.no_shell_face M P hk hb.le whole
  have sub : I⊆F:=by simpa only [free,Finset.empty_union] using used_subset M P W
  have left : (∑j,c (W.inner j))=∑f∈I,c f:=(Finset.sum_image (Classification.EighteenFan.faithful R whole free).injOn).symm
  have right : (∑j : Index M P,d (P.outsideFace j.val))=∑f∈G,d f:=by
    have go : Finset.univ.image P.outsideFace=layer M.diagram (Q M.diagram) 2:=
      (Classification.B17Profile.Path.SeventeenProfile.outer_image M P whole).trans (by rw [whole])
    have image : Finset.univ.image (Subtype.val : Index M P→Fin P.size)=Finset.univ:=by
      ext j;simp only [Finset.mem_image,Finset.mem_univ,true_and,iff_true]
      exact ⟨⟨j,by rw [R.no_tip];simp⟩,rfl⟩
    have eq : (∑j : Index M P,d (P.outsideFace j.val))=∑j : Fin P.size,d (P.outsideFace j):=by
      conv_rhs => rw [←image,Finset.sum_image Subtype.val_injective.injOn]
    rw [eq,show G=Finset.univ.image P.outsideFace from go.symm,Finset.sum_image (rim_faces_injective M P).injOn]
  have rest : residue M P W=F\I:=by
    simp only [residue,free,Finset.empty_union,F,I]
    rfl
  rw [rest,Finset.sum_add_distrib]
  change (∑f∈F,c f)+(∑f∈G,d f)=(∑j,c (W.inner j))+(∑j : Index M P,d (P.outsideFace j.val))+∑f∈F\I,c f
  rw [left,right]
  linarith only [Finset.sum_sdiff (f:=c) sub]

theorem raw_sum (hk : P.size=9) (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    (R : Classification.EighteenFan.OriginalRim M P hk) (w : Fin M.diagram.m→ℝ) :
    totalDue M w=(∑j : Index M P,(core M.diagram w (R.W.inner j)+collarDue M.diagram (P.outsideFace j.val)))+
      ∑f∈residue M P R.W,core M.diagram w f:=original_sum M P hk hb whole R (core M.diagram w) (collarDue M.diagram)

theorem price (hk : P.size=9) (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    (R : Classification.EighteenFan.OriginalRim M P hk) (w A : Fin M.diagram.m→ℝ)
    (joint : ∀v∈deepSites M.diagram.center,PairPaid (w v) (A v)) :
    totalDue M w≤(∑i,A (R.W.apex i))+(∑f∈residue M P R.W,core M.diagram w f):=by
  let D:=M.diagram;let W:=R.W;let c:=core D w;let d:=collarDue D
  have each (j : Index M P) : c (W.inner j)+d (P.outsideFace j.val)≤A (W.apex j):=by
    have reg:=R.inner j
    have cnt : ((P.insideFace j.val).val∩deepSites D.center).card=1:=by rw [←reg,inner_deep M P W j,Finset.card_singleton]
    have off (i : Fin P.size) : P.vertex i∉deepSites D.center:=
      fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem i)).2
    rw [show c (W.inner j)=_ from single_value M P W w j,reg]
    exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.paired_at M P whole j.val _ (p:=1/2) (q:=w (W.apex j)) (off _) (off _) cnt (by have jp:=joint _ (W.depth j);unfold PairPaid at jp;norm_num only at jp ⊢;exact jp)
  have pay:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>each j)
  rw [raw_sum M P hk hb whole R w]
  exact add_le_add pay le_rfl

theorem path_price (hm : M.diagram.m=30) (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    (hk : P.size=9) {x y z : Fin M.diagram.m} (Z : deepSites M.diagram.center={x,y,z}) (xz : x≠z)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (no : ¬VoronoiAdjacent M.diagram.center x z) (w A : Fin M.diagram.m→ℝ) (dxy dyz : ℝ)
    (joint : ∀v∈deepSites M.diagram.center,PairPaid (w v) (A v))
    (billXY : Double M.diagram w x y dxy) (billYZ : Double M.diagram w y z dyz) :
    totalDue M w≤(((neighbors M.diagram.center x).card-2:ℕ):ℝ)*A x+
      (((neighbors M.diagram.center y).card-4:ℕ):ℝ)*A y+(((neighbors M.diagram.center z).card-2:ℕ):ℝ)*A z+2*dxy+2*dyz:=by
  let D:=M.diagram
  have dx : x∈deepSites M.diagram.center:=by rw [Z];simp
  have dy : y∈deepSites M.diagram.center:=by rw [Z];simp
  have dz : z∈deepSites M.diagram.center:=by rw [Z];simp
  have free:=Classification.EighteenEar.no_shell_face M P hk hb.le whole
  obtain ⟨R⟩:=Classification.EighteenFan.original M P hk whole free
  let W:=R.W
  have total : M.diagram.B+(originalBlock M.root).card=M.diagram.m:=by
    have t:=owner_partition M.diagram
    rw [show interiorSites M.diagram.center=originalBlock M.root from whole.symm] at t
    exact t
  have count : (originalBlock M.root).card=12:=by omega
  have four : (residue M P W).card=4:=by rw [Classification.EighteenFan.residue_eq R free];exact Classification.EighteenEar.residual_four M P hk hb.le whole count
  obtain ⟨part,dis,ca,cb⟩:=path_of_four M P W four dx dy dz xy yz xz no
  have paid:=price M P hk hb whole R w A joint
  have fx : (fiber M P W x).card+2=(neighbors M.diagram.center x).card:=(Classification.EighteenFan.path_charge M P hk hb hm whole dx dy dz xy yz xz no R).2
  have fz : (fiber M P W z).card+2=(neighbors M.diagram.center z).card:=(Classification.EighteenFan.path_charge M P hk hb hm whole dz dy dx yz.symm xy.symm xz.symm (fun h=>no h.symm) R).2
  have fy:=incidence_of_injective M P W (Classification.EighteenFan.faithful R whole free) dy
  have center : (residue M P W).filter (fun f=>y∈f.val)=residue M P W:=by
    apply Finset.filter_eq_self.mpr;intro f h
    rw [part] at h
    exact (Finset.mem_union.mp h).elim (fun a=>(Finset.mem_filter.mp a).2.2) (fun b=>(Finset.mem_filter.mp b).2.1)
  rw [center,four] at fy
  have cx : (fiber M P W x).card=(neighbors M.diagram.center x).card-2:=by omega
  have cy : (fiber M P W y).card=(neighbors M.diagram.center y).card-4:=by omega
  have cz : (fiber M P W z).card=(neighbors M.diagram.center z).card-2:=by omega
  rw [group_sum M P W A Z xy.1 xz yz.1,cx,cy,cz,part,Finset.sum_union dis] at paid
  have other : deepSites D.center={y,z,x}:=by rw [Z];ext a;simp [or_left_comm,or_comm]
  have first (f : D.Face) (hf : f∈Classification.B16Profile.SixteenProfile.Rim.pair D x y) : core D w f≤dxy:=by
    obtain ⟨xf,yf⟩:=(Finset.mem_filter.mp hf).2
    rw [two_value D w Z xy.1 xz yz.1 (fun zf=>no (Classification.NineShellEars.face_adjacent D f xz xf zf))]
    exact billXY f xf yf
  have second (f : D.Face) (hf : f∈Classification.B16Profile.SixteenProfile.Rim.pair D y z) : core D w f≤dyz:=by
    obtain ⟨yf,zf⟩:=(Finset.mem_filter.mp hf).2
    rw [two_value D w other yz.1 xy.1.symm xz.symm (fun xf=>no (Classification.NineShellEars.face_adjacent D f xz xf zf))]
    exact billYZ f yf zf
  have lhs:=Finset.sum_le_sum first
  have rhs:=Finset.sum_le_sum second
  rw [Finset.sum_const,ca,nsmul_eq_mul,Nat.cast_ofNat] at lhs
  rw [Finset.sum_const,cb,nsmul_eq_mul,Nat.cast_ofNat] at rhs
  linarith only [paid,lhs,rhs]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
