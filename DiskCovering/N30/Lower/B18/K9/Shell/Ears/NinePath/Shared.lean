module

public import DiskCovering.N30.Lower.B18.K9.Path.CutRebate
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Triangle

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length length_sq sqNorm)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars Classification.B16Profile.SixteenProfile.LabelBalance Classification.B16Profile.SixteenProfile.Rim
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem central_face (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9) {x y z : Fin M.diagram.m}
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (deep : deepSites M.diagram.center={x,y,z}) :
    ∃ t : M.diagram.Face,t.val=deepSites M.diagram.center:=by
  let D:=M.diagram
  rcases Classification.EighteenEar.graph M P hm hb hk whole xy xz yz deep with ⟨p,_⟩|⟨_,_,t⟩
  · exfalso
    have X : deepSites D.center={y,x,z}:=by rw [deep];ext v;simp [or_left_comm]
    have Z : deepSites D.center={x,z,y}:=by rw [deep];ext v;simp [or_comm]
    by_cases first : VoronoiAdjacent D.center x y <;> by_cases last : VoronoiAdjacent D.center y z <;>
      by_cases diag : VoronoiAdjacent D.center x z
    all_goals first | exact no_path M P hm hb two whole hk deep xz first last diag
                    | exact no_path M P hm hb two whole hk X yz first.symm diag last
                    | exact no_path M P hm hb two whole hk Z xy diag last.symm first
                    | simp [edgeCount,D,first,last,diag] at p
  · exact t

theorem triangle_ceiling (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9) (t : M.diagram.Face)
    (center : t.val=deepSites M.diagram.center) :
    let D:=M.diagram
    (∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,collarDue D f)≤9*2.599+3*1.210-Real.pi:=by
  let D:=M.diagram
  have count : (deepSites M.diagram.center).card=3:=center ▸ t.card
  obtain ⟨x,y,z,xy,xz,yz,deep⟩:=Finset.card_eq_three.mp count
  have four:=DiskCovering.N30.Lower.B18.OriginalEars.residual_bills M P hm hb whole hk xy xz yz deep t center
  have free:=Classification.EighteenEar.no_shell_face M P hk hb.le whole
  obtain ⟨R⟩:=Classification.EighteenFan.original M P hk whole free
  let w:Fin D.m→ℝ:=fun _=>1/2
  have upper:=price M P hk hb whole R w (fun _=>2.599) (fun _ _ _ h0 h1=>by
    change chordCapacity (1/2) _+chordCapacity (-0.5) _≤2.599
    have h:=DiskCovering.N30.Lower.B18.OriginalEars.equal_pair h0 h1;norm_num at h ⊢;exact h)
  have nc : Fintype.card (Index M P)=9:=by
    change Fintype.card {j : Fin P.size // j∉Classification.B16Profile.SixteenProfile.Shell.tips M P}=9
    rw [Fintype.card_subtype_compl (fun j=>j∈Classification.B16Profile.SixteenProfile.Shell.tips M P),R.no_tip,Fintype.card_coe,Finset.card_empty,
      Fintype.card_fin,Nat.sub_zero,hk]
  have eq (f : M.diagram.Face) : core M.diagram w f=DiskCovering.N30.Lower.B18.OriginalEars.deepBill M.diagram f:=by simp only [w,core,DiskCovering.N30.Lower.B18.OriginalEars.deepBill,sector,Finset.mul_sum]
  simp only [eq,Classification.EighteenFan.residue_eq R free,Finset.sum_const,Finset.card_univ,nc,nsmul_eq_mul,Nat.cast_ofNat] at upper
  rw [totalDue,Classification.B16Profile.SixteenProfile.LabelBalance.total] at upper
  simp only [w,Finset.sum_const,nsmul_eq_mul,count,Nat.cast_ofNat] at upper
  linarith only [four,upper]

private theorem corner_sum (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9) {x y z : Fin M.diagram.m}
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (deep : deepSites M.diagram.center={x,y,z})
    {span : Classification.ShortCaps.MixedSpan M.diagram} (A : TwoCuts M.diagram span) :
    0.003≤∑j∈DiskCovering.N30.Lower.B18.TwoEars.Endpoints.common M.diagram A.i A.j,Path.NinePath.Rebate.value M.diagram j:=by
  let D:=M.diagram
  obtain ⟨t,center⟩:=central_face M P hm hb two whole hk xy xz yz deep
  have four:=DiskCovering.N30.Lower.B18.OriginalEars.residual_bills M P hm hb whole hk xy xz yz deep t center
  have free:=Classification.EighteenEar.no_shell_face M P hk hb.le whole
  obtain ⟨R⟩:=Classification.EighteenFan.original M P hk whole free
  let w:Fin D.m→ℝ:=fun _=>1/2
  have upper:=price M P hk hb whole R w (fun _=>2.599) (fun _ _ _ h0 h1=>by
    change chordCapacity (1/2) _+chordCapacity (-0.5) _≤2.599
    have h:=DiskCovering.N30.Lower.B18.OriginalEars.equal_pair h0 h1;norm_num at h ⊢;exact h)
  have nc : Fintype.card (Index M P)=9:=by
    change Fintype.card {j : Fin P.size // j∉Classification.B16Profile.SixteenProfile.Shell.tips M P}=9
    rw [Fintype.card_subtype_compl (fun j=>j∈Classification.B16Profile.SixteenProfile.Shell.tips M P),R.no_tip,Fintype.card_coe,Finset.card_empty,
      Fintype.card_fin,Nat.sub_zero,hk]
  have eq (f : M.diagram.Face) : core M.diagram w f=DiskCovering.N30.Lower.B18.OriginalEars.deepBill M.diagram f:=by simp only [w,core,DiskCovering.N30.Lower.B18.OriginalEars.deepBill,sector,Finset.mul_sum]
  simp only [eq,Classification.EighteenFan.residue_eq R free,Finset.sum_const,Finset.card_univ,nc,nsmul_eq_mul,Nat.cast_ofNat] at upper
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have bounds:=DiskCovering.N30.Lower.B18.TwoEars.Endpoints.account D (Path.NinePath.Rebate.value D) 9.6 2.361 3.26 (fun _=>le_max_left _ _)
    (Path.NinePath.Rebate.ordinary D hU) (fun f j link=>Path.NinePath.Rebate.ear D hU f.property link) A hb
  have lower:=need_of M P whole w _ bounds
  have count : (deepSites M.diagram.center).card=3:=Finset.card_eq_three.mpr ⟨x,y,z,xy,xz,yz,deep⟩
  simp only [w,Finset.sum_const,nsmul_eq_mul,count,Nat.cast_ofNat] at lower
  linarith only [lower,four,upper,Real.pi_gt_d6]

/-- In the entire B18 two-ear case the original ear cuts touch at a common
owner. Its distance from the disk center is at most 3.805 upper radii. -/
theorem double_shared (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    {span : Classification.ShortCaps.MixedSpan M.diagram} (A : TwoCuts M.diagram span) :
    let D:=M.diagram
    ∃ j : Fin D.B,((N D (N D A.i)=A.j ∧ j=A.j) ∨ (N D (N D A.j)=A.i ∧ j=A.i)) ∧
      DiskCovering.N30.Lower.B18.TwoEars.Endpoints.common D A.i A.j={j} ∧ (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*length (D.center (O D j))≤3.805:=by
  let D:=M.diagram
  obtain ⟨P,_,whole,⟨hk,count⟩|⟨hk,count⟩⟩:=DiskCovering.N30.Lower.B18.OneDeep.physical M hm hb
  · obtain ⟨x,y,z,xy,xz,yz,deep⟩:=Finset.card_eq_three.mp count
    have must:=corner_sum M P hm hb two whole hk xy xz yz deep A
    have radius (j : Fin D.B) (bill : 0.003≤Path.NinePath.Rebate.value D j) : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*length (D.center (O D j))≤3.805:=by
      have pos : 0<(0.003:ℝ):=by norm_num
      change 0.003≤max 0 (0.168*(3.807^2-(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)^2*sqNorm (D.center (O D j)))) at bill
      have non:=le_max_iff.mp bill
      have fee:=non.resolve_left pos.not_ge
      by_contra! hi
      have sq:=pow_le_pow_left₀ (by norm_num : 0≤(3.805:ℝ)) hi.le 2
      rw [mul_pow,length_sq] at sq
      linarith only [fee,sq]
    rcases DiskCovering.N30.Lower.B18.TwoEars.Endpoints.intersections D A hb with empty|⟨touch,single⟩|⟨touch,single⟩
    · rw [empty,Finset.sum_empty] at must;norm_num at must
    · rw [single,Finset.sum_singleton] at must
      exact ⟨A.j,Or.inl ⟨touch,rfl⟩,single,radius _ must⟩
    · rw [single,Finset.sum_singleton] at must
      exact ⟨A.i,Or.inr ⟨touch,rfl⟩,single,radius _ must⟩
  · obtain ⟨x,y,xy,deep⟩:=Finset.card_eq_two.mp count
    have one:=TwoEars.Fan.Single.ten_at_most_one M P hm hb whole hk xy deep
    omega

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
