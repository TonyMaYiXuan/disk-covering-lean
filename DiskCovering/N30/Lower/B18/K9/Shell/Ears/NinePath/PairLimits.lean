module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Shared
public import DiskCovering.N30.Lower.B18.K9.Path.Neighbor
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Shared
meta import DiskCovering.N30.Lower.B18.K9.Path.Neighbor

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry B16.StarAngleSupport DiskCovering.N30.Lower.B18.TwoEars Classification.B16Profile.SixteenProfile.LabelBalance Classification.B16Profile.SixteenProfile.Rim
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- After the other eight actual pairs and the four central faces have paid,
each given original SS edge must carry this much weighted face area. -/
theorem pair_floor (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9)
    (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center) (i : Fin P.size) :
    2.189≤DiskCovering.N30.Lower.B18.OriginalEars.deepBill M.diagram (P.insideFace i)+collarDue M.diagram (P.outsideFace i):=by
  let D:=M.diagram
  have count : (deepSites M.diagram.center).card=3:=center ▸ t.card
  obtain ⟨x,y,z,xy,xz,yz,deep⟩:=Finset.card_eq_three.mp count
  have four:=DiskCovering.N30.Lower.B18.OriginalEars.residual_bills M P hm hb whole hk xy xz yz deep t center
  have free:=Classification.EighteenEar.no_shell_face M P hk hb.le whole
  obtain ⟨R⟩:=Classification.EighteenFan.original M P hk whole free
  let w:Fin D.m→ℝ:=fun _=>1/2
  have eq (f : M.diagram.Face) : core M.diagram w f=DiskCovering.N30.Lower.B18.OriginalEars.deepBill M.diagram f:=by simp only [w,core,DiskCovering.N30.Lower.B18.OriginalEars.deepBill,sector,Finset.mul_sum]
  let pair:=fun j : Index M P=>DiskCovering.N30.Lower.B18.OriginalEars.deepBill D (P.insideFace j.val)+collarDue D (P.outsideFace j.val)
  have raw:=raw_sum M P hk hb whole R w
  simp only [eq,R.inner,Classification.EighteenFan.residue_eq R free] at raw
  change totalDue M w=(∑j,pair j)+_ at raw
  have lower:=need_of M P whole w 20.328 (Path.NinePath.Neighbor.boundary D (D.rho_lt.trans radius_lt_upperRadius)
    M.root hb two (DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1)
  simp only [w,Finset.sum_const,nsmul_eq_mul,count,Nat.cast_ofNat] at lower
  have each (j : Index M P) : pair j≤2.599:=by
    have paid:=Classification.B17Profile.Path.SeventeenProfile.rim_price_at M P (1/2) 2.599 (fun _=>DiskCovering.N30.Lower.B18.OriginalEars.equal_pair) whole free j.val
    have hsec : ∀ f : M.diagram.Face, sector M.diagram (Finset.univ \ originalBlock M.root) f =
        sector M.diagram (Finset.univ \ Q M.diagram) f := fun f => by rw [whole]
    dsimp only [pair, DiskCovering.N30.Lower.B18.OriginalEars.deepBill, collarDue]
    dsimp only at paid
    linarith only [paid, hsec (P.outsideFace j.val)]
  let u:Index M P:=⟨i,by rw [R.no_tip];simp⟩
  let K:=(Finset.univ : Finset (Index M P)).erase u
  have card : K.card=8:=by
    dsimp only [K]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    change Fintype.card {j : Fin P.size // j∉Classification.B16Profile.SixteenProfile.Shell.tips M P}-1=8
    rw [Fintype.card_subtype_compl (fun j=>j∈Classification.B16Profile.SixteenProfile.Shell.tips M P),R.no_tip,Fintype.card_coe,Finset.card_empty,
      Fintype.card_fin,Nat.sub_zero,hk]
  have rest:=Finset.sum_le_sum (s:=K) (fun j _=>each j)
  rw [Finset.sum_const,card,nsmul_eq_mul,Nat.cast_ofNat] at rest
  have part:=Finset.sum_erase_add Finset.univ pair (Finset.mem_univ u)
  change (∑j∈K,pair j)+pair u=∑j,pair j at part
  change 2.189≤pair u
  linarith only [lower,raw,four,rest,part,Real.pi_gt_d6]

theorem two_pair_floor (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9)
    (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center) (i j : Fin P.size) (different : i≠j) :
    4.788≤(DiskCovering.N30.Lower.B18.OriginalEars.deepBill M.diagram (P.insideFace i)+collarDue M.diagram (P.outsideFace i))+
      (DiskCovering.N30.Lower.B18.OriginalEars.deepBill M.diagram (P.insideFace j)+collarDue M.diagram (P.outsideFace j)):=by
  let D:=M.diagram
  have count : (deepSites M.diagram.center).card=3:=center ▸ t.card
  obtain ⟨x,y,z,xy,xz,yz,deep⟩:=Finset.card_eq_three.mp count
  have four:=DiskCovering.N30.Lower.B18.OriginalEars.residual_bills M P hm hb whole hk xy xz yz deep t center
  have free:=Classification.EighteenEar.no_shell_face M P hk hb.le whole
  obtain ⟨R⟩:=Classification.EighteenFan.original M P hk whole free
  let w:Fin D.m→ℝ:=fun _=>1/2
  have eq (f : M.diagram.Face) : core M.diagram w f=DiskCovering.N30.Lower.B18.OriginalEars.deepBill M.diagram f:=by simp only [w,core,DiskCovering.N30.Lower.B18.OriginalEars.deepBill,sector,Finset.mul_sum]
  let pair:=fun j : Index M P=>DiskCovering.N30.Lower.B18.OriginalEars.deepBill D (P.insideFace j.val)+collarDue D (P.outsideFace j.val)
  have raw:=raw_sum M P hk hb whole R w
  simp only [eq,R.inner,Classification.EighteenFan.residue_eq R free] at raw
  change totalDue M w=(∑j,pair j)+_ at raw
  have lower:=need_of M P whole w 20.328 (Path.NinePath.Neighbor.boundary D (D.rho_lt.trans radius_lt_upperRadius)
    M.root hb two (DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1)
  simp only [w,Finset.sum_const,nsmul_eq_mul,count,Nat.cast_ofNat] at lower
  have each (j : Index M P) : pair j≤2.599:=by
    have paid:=Classification.B17Profile.Path.SeventeenProfile.rim_price_at M P (1/2) 2.599 (fun _=>DiskCovering.N30.Lower.B18.OriginalEars.equal_pair) whole free j.val
    have hsec : ∀ f : M.diagram.Face, sector M.diagram (Finset.univ \ originalBlock M.root) f =
        sector M.diagram (Finset.univ \ Q M.diagram) f := fun f => by rw [whole]
    dsimp only [pair, DiskCovering.N30.Lower.B18.OriginalEars.deepBill, collarDue]
    dsimp only at paid
    linarith only [paid, hsec (P.outsideFace j.val)]
  let u:Index M P:=⟨i,by rw [R.no_tip];simp⟩
  let v:Index M P:=⟨j,by rw [R.no_tip];simp⟩
  have uv : u≠v:=fun h=>different (congrArg Subtype.val h)
  let I:Finset (Index M P):={u,v}
  have card : (Finset.univ\I).card=7:=by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I)]; dsimp only [I]; rw [Finset.card_pair uv, Finset.card_univ]
    change Fintype.card {j : Fin P.size // j∉Classification.B16Profile.SixteenProfile.Shell.tips M P}-2=7
    rw [Fintype.card_subtype_compl (fun j=>j∈Classification.B16Profile.SixteenProfile.Shell.tips M P),R.no_tip,Fintype.card_coe,Finset.card_empty,
      Fintype.card_fin,Nat.sub_zero,hk]
  have rest:=Finset.sum_le_sum (s:=Finset.univ\I) (fun j _=>each j)
  rw [Finset.sum_const,card,nsmul_eq_mul,Nat.cast_ofNat] at rest
  have part:=Finset.sum_sdiff (Finset.subset_univ I) (f:=pair)
  rw [show (∑j∈I,pair j)=pair u+pair v from Finset.sum_pair uv] at part
  change 4.788≤pair u+pair v
  linarith only [lower,raw,four,rest,part,Real.pi_gt_d6]

theorem owner_acute (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9)
    (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center) (i : Fin P.size) :
    angleAt (P.support i) (P.outsideFace i)<Real.pi/2:=by
  let D:=M.diagram
  let f:=P.insideFace i;let g:=P.outsideFace i;let C:=P.support i
  have low:=pair_floor M P hm hb two whole hk t center i
  have free:=Classification.EighteenEar.no_shell_face M P hk hb.le whole
  obtain ⟨R⟩:=Classification.EighteenFan.original M P hk whole free
  let j:Index M P:=⟨i,by rw [R.no_tip];simp⟩
  have cnt : (f.val∩deepSites D.center).card=1:=by
    change ((P.insideFace j.val).val∩deepSites D.center).card=1
    rw [←R.inner j,inner_deep M P R.W j,Finset.card_singleton]
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have first:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.one_deep_at D (1/2) 1.874
    (fun _ hx=>Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=1/2) (C:=1.874) (by norm_num) (by norm_num) (by native_decide) hx) hU f cnt
  have mem : C∈g.val:=by rw [show g=P.outsideFace i from rfl,P.outside_vertices];simp [C]
  have angle:=angle_domain mem
  have shape:=Classification.B17Profile.Marked.SeventeenProfile.scaled_face D hU.le g mem
  have inside (v : Fin P.size) : P.vertex v∈Q D:=originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem v)).1
  have extC : C∉Q D:=fun h=>mem_interiorSites.mp h (P.support_outer i)
  have cut : g.val∩(Finset.univ\Q D)={C}:=by
    ext v
    simp only [g,P.outside_vertices,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_sdiff,Finset.mem_univ,true_and,C]
    constructor
    · rintro ⟨h,off⟩
      exact (h.resolve_left (fun e=>off (e ▸ inside i))).resolve_left (fun e=>off (e ▸ inside _))
    · rintro rfl;exact ⟨Or.inr (Or.inr rfl),extC⟩
  change 2.189≤DiskCovering.N30.Lower.B18.OriginalEars.deepBill D f+collarDue D g at low
  rw [DiskCovering.N30.Lower.B18.OriginalEars.deepBill,collarDue,sector_on D (Finset.univ\Q D) g,cut,Finset.sum_singleton] at low
  by_contra! obtuse
  have non:=Real.cos_nonpos_of_pi_div_two_le_of_le obtuse (by linarith only [angle.2,Real.pi_pos])
  have sn:=Real.sin_nonneg_of_nonneg_of_le_pi angle.1 angle.2
  have prod:=mul_nonpos_of_nonneg_of_nonpos sn non
  dsimp only [faceSupport] at shape
  linarith only [first,shape,prod,Real.sin_le_one (angleAt C g),low,obtuse,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
