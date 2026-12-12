module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.MarkedAngles

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Obtuse
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length_vsub_swap)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan Classification.B16Profile.SixteenProfile.LabelBalance Classification.B16Profile.SixteenProfile.LabelDispatch Classification.B16Profile.SixteenProfile.LabelLedger Classification.B16Profile.SixteenProfile.Rim
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem all_acute (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9) (t : M.diagram.Face)
    (center : t.val=deepSites M.diagram.center) (i : Fin P.size) :
    sector M.diagram (deepSites M.diagram.center) (P.insideFace i)<Real.pi/2:=by
  let D:=M.diagram;let Z:=deepSites D.center
  by_contra! high
  let span:=(DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1
  obtain ⟨A⟩:=two_cuts D span M.root two
  obtain ⟨o,touch,_,_,_,j,one,owner,need⟩:=cut_debit M P hm hb two whole hk t center i high A
  obtain ⟨u,ut,ui,_⟩:=at_cut M P hm hb two whole hk t center i high A
  obtain ⟨h,_,only,_⟩:=double_shared M hm hb two A
  have unique (a : Fin D.B) (atBoth : Touch D A a) : a=h:=by
    have mem : a∈DiskCovering.N30.Lower.B18.TwoEars.Endpoints.common D A.i A.j:=by
      rcases atBoth with ⟨eq,rfl⟩|⟨eq,rfl⟩ <;> simp [DiskCovering.N30.Lower.B18.TwoEars.Endpoints.common,DiskCovering.N30.Lower.B18.TwoEars.Endpoints.ends,eq]
    simpa only [D,only,Finset.mem_singleton] using mem
  have uo : u=o:=(unique u ut).trans (unique o touch).symm
  subst u
  have ji : j=i:=Finset.singleton_inj.mp (one.symm.trans ui)
  subst j
  have free:=Classification.EighteenEar.no_shell_face M P hk hb.le whole
  obtain ⟨R⟩:=Classification.EighteenFan.original M P hk whole free
  let W:=R.W;let k:Index M P:=⟨i,by rw [R.no_tip];simp⟩;let x:=W.apex k
  have xt : x∈t.val:=center.symm ▸ W.depth k
  obtain ⟨y,z,yz,others⟩:=Finset.card_eq_two.mp (show (t.val.erase x).card=2 by rw [Finset.card_erase_of_mem xt,t.card])
  obtain ⟨yx,yt⟩:=Finset.mem_erase.mp (show y∈t.val.erase x by rw [others];simp)
  obtain ⟨zx,zt⟩:=Finset.mem_erase.mp (show z∈t.val.erase x by rw [others];simp)
  have xy:=yx.symm;have xz:=zx.symm
  have labels:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.face_vertices_of_three D.normalizedCover t xy xz yz xt yt zt
  have deep:=center.symm.trans labels
  obtain ⟨K⟩:=Classification.B17Profile.Marked.SeventeenProfile.patch D xy xz yz deep t labels
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  let w:=fun v : Fin D.m=>if v=x then (-0.071:ℝ) else 0.262
  let fee:=fun v : Fin D.m=>if v=x then (2.005:ℝ) else 2.3266
  let F:=core D w
  have form (f : D.Face) : F f=area f upperRadius-0.071*angleAt x f+0.262*angleAt y f+0.262*angleAt z f:=by
    dsimp only [F,core,w]
    rw [show deepSites D.center={x,y,z} from deep,Finset.sum_insert (by simp [xy,xz]),Finset.sum_pair yz]
    simp [yx,zx,sub_eq_add_neg,add_assoc]
  have central:=three_square D hU K.t (x:=x) (y:=y) (z:=z)
    (by rw [K.central];simp) (by rw [K.central];simp) (by rw [K.central];simp) xy xz yz
  have l:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Unequal.side_at D 0.262 (-0.071) 0.06175 1.7032 (by norm_num) (by norm_num)
    triangle_checks.2.1 hU K.l yx K.left.2.1 K.left.1
  have m:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Unequal.side_at D 0.262 (-0.071) 0.06175 1.7032 (by norm_num) (by norm_num)
    triangle_checks.2.1 hU K.m zx K.middle.2.1 K.middle.1
  have r:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Unequal.side_at D 0.262 0.262 0.0165 1.9058 (by norm_num) (by norm_num)
    triangle_checks.2.2 hU K.r yz K.right.1 K.right.2.1
  have sx : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D x y=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D y x:=by unfold DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq;rw [length_vsub_swap]
  rw [sx] at l
  norm_num only [Rat.cast_neg,Rat.cast_ofScientific] at l m r
  have cap : F K.t+F K.l+F K.m+F K.r≤1.3605+2*1.7032+1.9058:=by
    simp only [form,show angleAt z K.l=0 by simp [angleAt,K.left.2.2],
      show angleAt y K.m=0 by simp [angleAt,K.middle.2.2],show angleAt x K.r=0 by simp [angleAt,K.right.2.2]]
    linarith only [central,l,m,r]
  have sites:=owner_partition D; change D.B+(Q M.diagram).card=D.m at sites; rw [←whole] at sites
  have counts:=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count D.normalizedCover M.root M.deep
    (show Z⊆originalBlock M.root by rw [whole];exact Finset.sdiff_subset) (by dsimp only [D] at sites; omega) P
  have fc : (layer D (Q D) 3).card=13:=by
    rw [core_card]
    change (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (Q M.diagram)).card = 13
    rw [←whole]; dsimp only [D] at sites; omega
  obtain ⟨rest,tl,tm,tr,lm,lr,mr⟩:=Classification.B17Profile.Marked.SeventeenProfile.outside_rim M P xy xz yz deep K whole free fc hk
  have rset : residue M P W={K.t,K.l,K.m,K.r}:=by rw [Classification.EighteenFan.residue_eq R free];exact rest
  let V:=fun j : Index M P=>F (W.inner j)+TwoEars.Fan.Single.outer M (P.outsideFace j.val)
  let A' :=fun j : Index M P=>fee (W.apex j)
  have all:=original_sum M P hk hb whole R F (TwoEars.Fan.Single.outer M)
  change _=(∑j,V j)+∑f∈residue M P W,F f at all
  rw [rset,Finset.sum_insert (by simp [tl,tm,tr]),Finset.sum_insert (by simp [lm,lr]),Finset.sum_pair mr] at all
  have cnt (j : Index M P) : ((P.insideFace j.val).val∩Z).card=1:=by rw [←R.inner j,inner_deep M P W j,Finset.card_singleton]
  have no (j : Fin P.size) : P.vertex j∉Z:=fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem j)).2
  have value (j : Index M P) : V j=area (P.insideFace j.val) upperRadius+w (W.apex j)*
      sector D Z (P.insideFace j.val)+TwoEars.Fan.Single.outer M (P.outsideFace j.val):=by
    dsimp only [V,F];rw [single_value M P W w j,R.inner j]
  have pair (j : Index M P) : V j≤A' j:=by
    rw [value]
    apply Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.paired_at M P whole j.val Z (p:=0.528) (q:=w (W.apex j)) (no _) (no _) (cnt j)
    by_cases jx : W.apex j=x
    · simpa only [A',w,fee,ite_eq_left jx] using (fun (d : ℝ) (lo : 0≤d) (hi : d≤1)=>near_pair lo hi)
    · simpa only [A',w,fee,ite_eq_right jx] using (fun (d : ℝ) (lo : 0≤d) (hi : d≤1)=>far_pair lo hi)
  have special : V k+0.08*angleAt (O D o) (P.outsideFace i)-TwoEars.Fan.Single.legBill M P o i≤0.6788:=by
    have wk : w (W.apex k)= -0.071:=ite_eq_left rfl
    rw [value,wk]
    have a:=middle_mark M P i o owner (cnt k) high
    change area (P.insideFace i) upperRadius+(-0.071)*sector D Z (P.insideFace i)+TwoEars.Fan.Single.outer M (P.outsideFace i)+_ - _≤_
    linarith only [a]
  have regular:=Finset.sum_le_sum (s:=Finset.univ.erase k) (fun j _=>pair j)
  have fcnt (v : Fin D.m) (h : v∈t.val) : (fiber M P W v).card=3:=by
    have a:=Classification.EighteenFan.triangle_charge M P hk hb hm whole t center v h R
    have b:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Unequal.six M P hm hb two whole hk t center v h
    dsimp only [W]; omega
  have grouped:=group_sum M P W fee deep xy xz yz
  rw [fcnt x xt,fcnt y yt,fcnt z zt] at grouped
  simp only [fee,ite_eq_left rfl,ite_eq_right yx,ite_eq_right zx,Nat.cast_ofNat] at grouped
  have base : A' k=2.005:=by simp only [A',fee,x,ite_eq_left rfl]
  have terms:=Finset.sum_erase_add Finset.univ V (Finset.mem_univ k)
  have costs:=Finset.sum_erase_add Finset.univ A' (Finset.mem_univ k)
  change (∑j,A' j)=_ at grouped
  rw [base,grouped] at costs
  change (∑f∈layer D (Q D) 3,core D w f)+_= _ at all
  rw [Classification.B16Profile.SixteenProfile.LabelBalance.total] at all
  have total : (∑v∈Z,w v)= -0.071+0.262+0.262:=by
    dsimp only [Z,w]
    rw [show deepSites D.center={x,y,z} from deep,Finset.sum_insert (by simp [xy,xz]),Finset.sum_pair yz]
    simp [yx,zx]; ring
  change (∑f∈layer D (Q D) 3,area f upperRadius)+(∑v∈Z,w v)*(2*Real.pi)+_= _ at all
  rw [total] at all
  dsimp only [TwoEars.Fan.Single.floorBill] at need
  linarith only [all,cap,special,regular,terms,costs,need,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Obtuse
