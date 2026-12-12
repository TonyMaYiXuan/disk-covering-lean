module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.NonacuteBoundary
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.FaceAreas
public import DiskCovering.N30.Lower.Classification.B16Profile.LabelArc
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.NonacuteBoundary
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.FaceAreas
meta import DiskCovering.N30.Lower.Classification.B16Profile.LabelArc

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Obtuse
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan Classification.B16Profile.SixteenProfile.LabelBalance Classification.B16Profile.SixteenProfile.Rim
open scoped BigOperators
noncomputable section

private theorem supplemental {a : ℝ} (zero : 0≤a) (high : a≤Real.pi/2) :
    2*Real.sin a+0.25*Real.pi-0.778*a≤1.905:=by
  have s:=Classification.B16Profile.SixteenProfile.LabelPrices.recurse 0.114 1.4775 18 (l:=0) (r:=1.571) (a:=a) (by native_decide)
    (by norm_num;exact ⟨zero,by linarith only [high,Real.pi_lt_d6]⟩)
  norm_num only [Rat.cast_ofScientific] at s
  linarith only [s,Real.pi_lt_d6]

private theorem normal {d : ℝ} (lo : 0≤d) (hi : d≤1) :
    chordCapacity 0.25 d+chordCapacity (-0.528) d≤2.315:=by
  apply Classification.B16Profile.SixteenProfile.OnePath.joint_at (p:=0.528) (by norm_num) lo hi
  · intro a domain
    exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.139) (C:=1.1575) (by norm_num) (by norm_num) (by native_decide) domain
  · intro a ha h
    linarith only [supplemental ha h]

private theorem high_pair {d : ℝ} (lo : 0≤d) (hi : d≤1) :
    max (d^2+0.25*(Real.pi/2)) (d*(1-Real.sqrt (1-d^2))+0.25*(Real.pi-Real.arcsin d))+
      chordCapacity (-0.528) d≤1.905:=by
  let a:=Real.arcsin d;let c:=Real.sqrt (1-d^2)
  have a0 : 0≤a:=Real.arcsin_nonneg.mpr lo
  have ap : a≤Real.pi/2:=Real.arcsin_le_pi_div_two _
  have first:=DiskCovering.N30.Lower.B18.OriginalEars.chord_support ⟨0,1,-0.528,1.5122⟩ (by decide) (by native_decide) lo hi
  norm_num at first
  have sec:=supplemental a0 ap
  rw [show Real.sin a=d from Real.sin_arcsin (by linarith only [lo]) hi] at sec
  rw [←max_add_add_right]
  apply max_le
  · linarith only [first,Real.pi_lt_d6]
  · change d*(1-c)+0.25*(Real.pi-a)+max (d*(1+c)+(-0.528)*a) (d*(1-c)+(-0.528)*(Real.pi-a))≤1.905
    rw [max_eq_left (by linarith only [ap,mul_nonneg lo (Real.sqrt_nonneg (1-d^2))] :
        d*(1-c)+(-0.528)*(Real.pi-a)≤d*(1+c)+(-0.528)*a)]
    linarith only [sec]

private theorem dds {d : ℝ} (lo : 0≤d) (hi : d≤1) :
    chordCapacity (-0.25) d+0.578*d^2≤1.481:=by
  have h:=DiskCovering.N30.Lower.B18.OriginalEars.chord_support ⟨0,0.578,-0.25,1.481⟩ (by norm_num) (by native_decide) lo hi
  norm_num at h;linarith only [h]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

private theorem marked_charge (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9) (t : M.diagram.Face)
    (center : t.val=deepSites M.diagram.center) (z : Fin M.diagram.B) (i : Fin P.size)
    (owner : P.support i=O M.diagram z) (count : ((P.insideFace i).val∩deepSites M.diagram.center).card=1) :
    let D:=M.diagram;let f:=P.insideFace i;let g:=P.outsideFace i
    area f upperRadius+0.25*sector D (deepSites D.center) f+TwoEars.Fan.Single.outer M g+
      0.08*angleAt (O D z) g-TwoEars.Fan.Single.legBill M P z i≤1.574-0.0893:=by
  let D:=M.diagram;let C:=O D z;let a:=P.vertex i;let b:=P.vertex (finRotate P.size i)
  let f:=P.insideFace i;let g:=P.outsideFace i
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have ab : a≠b:=P.consecutive_ne D.normalizedCover i
  have nb (j : Fin P.size) : C≠P.vertex j:=fun e=>out D z (by rw [show O D z = P.vertex j from e]; exact originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem j)).1)
  have val : g.val={a,b,C}:=by rw [show g=P.outsideFace i from rfl,P.outside_vertices,owner]
  have geom:=TwoEars.Fan.Single.middle_cases D hU g (c:=C) (a:=a) (b:=b) (by rw [val];simp) (by rw [val];simp)
    (by rw [val];simp) (nb i) (nb _) ab
  have big:=(face_bounds M P hm hb two whole hk t center i).2.1
  rw [owner] at big
  have bill:=geom.resolve_right (fun h=>by linarith only [h.2.2,big])
  have side:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.one_deep_at D 0.25 1.574
    (fun _ h=>Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=0.25) (C:=1.574) (by norm_num) (by norm_num) (by native_decide) h) hU f count
  dsimp only [TwoEars.Fan.Single.outer,TwoEars.Fan.Single.legBill]
  rw [TwoEars.Fan.Single.outer_corner M P i z owner]
  linarith only [side,bill]

/-- For two original ears, the shared receiver and the exceptional deep
angle must be incident to the same original shell edge. -/
theorem at_cut (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9) (t : M.diagram.Face)
    (center : t.val=deepSites M.diagram.center) (v : Fin P.size)
    (mark : Real.pi/2≤sector M.diagram (deepSites M.diagram.center) (P.insideFace v))
    {span : Classification.ShortCaps.MixedSpan M.diagram} (A : TwoCuts M.diagram span) :
    ∃z : Fin M.diagram.B,Touch M.diagram A z ∧ spokes M P z={v} ∧ P.support v=O M.diagram z:=by
  let D:=M.diagram;let Z:=deepSites D.center
  let c:=fun f : D.Face=>area f upperRadius+0.25*sector D Z f
  let d:=TwoEars.Fan.Single.outer M
  let V:=fun j : Fin P.size=>c (P.insideFace j)+d (P.outsideFace j)
  obtain ⟨z,touch,_,_,_,i,one,owner,need⟩:=cut_debit M P hm hb two whole hk t center v mark A
  refine ⟨z,touch,?_⟩
  by_cases same : i=v
  · subst v;exact ⟨one,owner⟩
  exfalso
  have count : Z.card=3:=by dsimp only [Z, D]; rw [←center]; exact t.card
  obtain ⟨x,y,s,xy,xs,ys,deep⟩:=Finset.card_eq_three.mp count
  have four:=DiskCovering.N30.Lower.B18.OriginalEars.residual_bills_at M P 0.25 1.481 (fun _=>dds) hm hb whole hk xy xs ys deep t center
  have free:=Classification.EighteenEar.no_shell_face M P hk hb.le whole
  obtain ⟨R⟩:=Classification.EighteenFan.original M P hk whole free
  have raw:=original_sum M P hk hb whole R c d
  simp only [R.inner,Classification.EighteenFan.residue_eq R free] at raw
  have image : Finset.univ.image (Subtype.val : Index M P→Fin P.size)=Finset.univ:=by
    ext j;simp only [Finset.mem_image,Finset.mem_univ,true_and,iff_true]
    exact ⟨⟨j,by rw [R.no_tip];simp⟩,rfl⟩
  have sums : (∑j : Index M P,V j.val)=∑j,V j:=by
    conv_rhs => rw [←image,Finset.sum_image Subtype.val_injective.injOn]
  change _=(∑j : Index M P,V j.val)+_ at raw
  rw [sums] at raw
  have no (j : Fin P.size) : P.vertex j∉Z:=fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem j)).2
  have cnt (j : Fin P.size) : ((P.insideFace j).val∩Z).card=1:=by
    let k:Index M P:=⟨j,by rw [R.no_tip];simp⟩
    change ((P.insideFace k.val).val∩Z).card=1
    rw [←R.inner k,inner_deep M P R.W k,Finset.card_singleton]
  have any (j : Fin P.size) : V j≤2.315:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.paired_at M P whole j Z
    (p:=0.528) (q:=0.25) (no _) (no _) (cnt j) (fun _=>normal)
  have bad : V v≤1.905:=original_at M P 0.25 0.528 1.905 (fun _=>high_pair)
    whole v Z (no _) (no _) (cnt v) mark
  have bill:=marked_charge M P hm hb two whole hk t center z i owner (cnt i)
  let E:Finset (Fin P.size):={i,v}
  have nc : (Finset.univ\E).card=7:=by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ, Fintype.card_fin]
    have hE : E.card = 2 := Finset.card_pair same
    omega
  have rest:=Finset.sum_le_sum (s:=Finset.univ\E) (fun j _=>any j)
  rw [Finset.sum_const,nc,nsmul_eq_mul,Nat.cast_ofNat] at rest
  have split:=Finset.sum_sdiff (f:=V) (Finset.subset_univ E)
  rw [show (∑j∈E,V j)=V i+V v from Finset.sum_pair same] at split
  have angle:=Classification.B17Profile.Path.SeventeenProfile.full_deep_angles D
  change (∑f∈layer D (Q D) 3,sector D Z f)=(Z.card:ℝ)*(2*Real.pi) at angle
  rw [count,Nat.cast_ofNat] at angle
  dsimp only [c] at raw
  rw [Finset.sum_add_distrib,←Finset.mul_sum,angle] at raw
  change V i+0.08*angleAt (O D z) (P.outsideFace i)-TwoEars.Fan.Single.legBill M P z i≤1.574-0.0893 at bill
  dsimp only [TwoEars.Fan.Single.floorBill] at need
  linarith only [raw,four,split,rest,bad,bill,need,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Obtuse
