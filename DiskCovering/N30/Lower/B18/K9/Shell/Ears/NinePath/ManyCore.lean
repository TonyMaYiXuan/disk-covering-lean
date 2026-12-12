module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.ManyRay
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Shared
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.ManyRay
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Shared

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Many
open Root (upperRadius)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile Classification.B16Profile.SixteenProfile.Rim
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry B16.StarAngleSupport DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan Classification.B16Profile.SixteenProfile.LabelBalance
open scoped BigOperators
noncomputable section

theorem spoke_check : check (-0.48) 0.84 18 0 3.142=true:=by native_decide

private theorem pair_bound {d : ℝ} (lo : 0≤d) (hi : d≤1) :
    chordCapacity (1/2) d+chordCapacity (-1.46) d≤1.68:=by
  apply Classification.B16Profile.SixteenProfile.OnePath.joint_at (p:=1.46) (by norm_num) lo hi
  · intro a h
    have t:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.48) (C:=0.84) (s:=-0.48) (cap:=0.84)
      (by norm_num) (by norm_num) spoke_check h
    linarith only [t]
  · intro a l h
    linarith only [Real.sin_le l,h,Real.pi_lt_d6]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem core_bound (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9)
    (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center) (z : Fin M.diagram.B) :
    let D:=M.diagram
    (∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,collarDue D f)-
      0.96*(∑f∈layer D (Q D) 2,angleAt (O D z) f) ≤
      9*2.599-(2.599-1.68)*((spokes M P z).card:ℝ)+3*1.210-Real.pi:=by
  let D:=M.diagram;let C:=O D z
  let K:=spokes M P z
  let w:Fin D.m→ℝ:=fun _=>1/2
  let dam:=fun f : D.Face=>angleAt C f
  let A:=fun i : Fin P.size=>DiskCovering.N30.Lower.B18.OriginalEars.deepBill D (P.insideFace i)+collarDue D (P.outsideFace i)
  let V:=fun i : Fin P.size=>A i-0.96*dam (P.outsideFace i)
  have count : (deepSites M.diagram.center).card=3:=center ▸ t.card
  obtain ⟨x,y,z',xy,xz,yz,deep⟩:=Finset.card_eq_three.mp count
  have four:=DiskCovering.N30.Lower.B18.OriginalEars.residual_bills M P hm hb whole hk xy xz yz deep t center
  have free:=Classification.EighteenEar.no_shell_face M P hk hb.le whole
  obtain ⟨R⟩:=Classification.EighteenFan.original M P hk whole free
  have eq (f : M.diagram.Face) : core M.diagram w f=DiskCovering.N30.Lower.B18.OriginalEars.deepBill M.diagram f:=by simp only [w,core,DiskCovering.N30.Lower.B18.OriginalEars.deepBill,sector,Finset.mul_sum]
  have raw:=raw_sum M P hk hb whole R w
  simp only [eq,R.inner,Classification.EighteenFan.residue_eq R free] at raw
  have image : Finset.univ.image (Subtype.val : Index M P→Fin P.size)=Finset.univ:=by
    ext j;simp only [Finset.mem_image,Finset.mem_univ,true_and,iff_true]
    exact ⟨⟨j,by rw [R.no_tip];simp⟩,rfl⟩
  have sums : (∑j : Index M P,A j.val)=∑j,A j:=by
    conv_rhs => rw [←image,Finset.sum_image Subtype.val_injective.injOn]
  change totalDue M w=(∑j : Index M P,A j.val)+_ at raw
  rw [sums,totalDue,Classification.B16Profile.SixteenProfile.LabelBalance.total] at raw
  simp only [w,Finset.sum_const,nsmul_eq_mul,count,Nat.cast_ofNat] at raw
  have all (i : Fin P.size) : V i≤2.599:=by
    have p:=Classification.B17Profile.Path.SeventeenProfile.rim_price_at M P (1/2) 2.599 (fun _=>DiskCovering.N30.Lower.B18.OriginalEars.equal_pair) whole free i
    have hsec : ∀ f : M.diagram.Face, sector M.diagram (Finset.univ \ originalBlock M.root) f =
        sector M.diagram (Finset.univ \ Q M.diagram) f := fun f => by rw [whole]
    dsimp only at p
    dsimp only [V,A,DiskCovering.N30.Lower.B18.OriginalEars.deepBill,collarDue,dam]
    linarith only [p,hsec (P.outsideFace i),lower_angle D C (P.outsideFace i)]
  have marked (i : Fin P.size) (hit : i∈K) : V i≤1.68:=by
    let O₁:=Finset.univ\Q D
    have cl : P.support i=C:=(Finset.mem_filter.mp hit).2
    have no (k : Fin P.size) : P.vertex k∉O₁:=fun h=>(Finset.mem_sdiff.mp h).2 (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem k)).1)
    have co : C∈O₁:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,out D z⟩
    have only : (P.outsideFace i).val∩O₁={C}:=by
      rw [P.outside_vertices,cl]
      ext u
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨e,m⟩;exact (e.resolve_left (fun h=>no _ (h ▸ m))).resolve_left (fun h=>no _ (h ▸ m))
      · rintro rfl;exact ⟨Or.inr (Or.inr rfl),co⟩
    have eq : sector D O₁ (P.outsideFace i)=angleAt C (P.outsideFace i):=by rw [sector_on,only,Finset.sum_singleton]
    let j:Index M P:=⟨i,by rw [R.no_tip];simp⟩
    have cnt : ((P.insideFace j.val).val∩deepSites D.center).card=1:=by
      rw [←R.inner j,Classification.B16Profile.SixteenProfile.Rim.inner_deep M P R.W j,Finset.card_singleton]
    have pay:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.paired_at M P whole i (deepSites D.center) (p:=1.46) (q:=1/2)
      (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem i)).2)
      (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem _)).2) cnt (fun _=>pair_bound)
    change (DiskCovering.N30.Lower.B18.OriginalEars.deepBill D (P.insideFace i))+
      (area (P.outsideFace i) upperRadius-1.46*sector D O₁ (P.outsideFace i))≤1.68 at pay
    rw [eq] at pay
    change DiskCovering.N30.Lower.B18.OriginalEars.deepBill D (P.insideFace i)+(area (P.outsideFace i) upperRadius-
      (1/2)*sector D O₁ (P.outsideFace i))-0.96*angleAt C (P.outsideFace i)≤1.68
    rw [eq]
    linarith only [pay]
  have a:=Finset.sum_le_sum (s:=Finset.univ\K) (fun i _=>all i)
  have b:=Finset.sum_le_sum (s:=K) marked
  simp only [Finset.sum_const,nsmul_eq_mul] at a b
  have c : (((Finset.univ\K).card:ℕ):ℝ)+(K.card:ℝ)=9:=by
    have h : (Finset.univ\K).card + K.card = 9 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact h1.trans hk
    exact_mod_cast h
  have both:=Finset.sum_sdiff (f:=V) (Finset.subset_univ K)
  have full : (∑j,V j)=(∑j,A j)-0.96*(∑f∈layer D (Q D) 2,dam f):=by
    have link : Finset.image P.outsideFace Finset.univ = layer D (Q D) 2 :=
      (Classification.B17Profile.Path.SeventeenProfile.outer_image M P whole).trans (by rw [whole])
    rw [link.symm,Finset.sum_image (rim_faces_injective M P).injOn]
    simp only [V,Finset.sum_sub_distrib,←Finset.mul_sum]
  linarith only [a,b,c,both,full,four,raw]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Many
