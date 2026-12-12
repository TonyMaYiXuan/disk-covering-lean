module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.ObtusePrice

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Obtuse
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg vsub)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan Classification.B16Profile.SixteenProfile.LabelBalance Classification.B16Profile.SixteenProfile.Rim
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem original_at (q p cap : ℝ)
    (jointBound : ∀d : ℝ,0≤d → d≤1 → max (d^2+q*(Real.pi/2))
      (d*(1-Real.sqrt (1-d^2))+q*(Real.pi-Real.arcsin d))+chordCapacity (-p) d≤cap)
    (whole : originalBlock M.root=Q M.diagram) (i : Fin P.size)
    (Z : Finset (Fin M.diagram.m)) (aout : P.vertex i∉Z) (bout : P.vertex (finRotate P.size i)∉Z)
    (count : ((P.insideFace i).val∩Z).card=1) (high : Real.pi/2≤sector M.diagram Z (P.insideFace i)) :
    area (P.insideFace i) upperRadius+q*sector M.diagram Z (P.insideFace i)+
      (area (P.outsideFace i) upperRadius-p*sector M.diagram (Finset.univ\Q M.diagram) (P.outsideFace i))≤cap:=by
  let D:=M.diagram
  let a:=P.vertex i
  let b:=P.vertex (finRotate P.size i)
  let f:=P.insideFace i
  let g:=P.outsideFace i
  let O:=Finset.univ\Q D
  have aq : a∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem i)).1
  have bq : b∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem (finRotate P.size i))).1
  have ao : a∉O:=fun h=>(Finset.mem_sdiff.mp h).2 aq
  have bo : b∉O:=fun h=>(Finset.mem_sdiff.mp h).2 bq
  have oo : P.support i∈O:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h=>mem_interiorSites.mp h (P.support_outer i)⟩
  have oc : g.val∩O={P.support i}:=by
    rw [P.outside_vertices i]; ext p
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h,d⟩
      exact (h.resolve_left (fun e=>ao (by dsimp only [a]; rw [← e]; exact d))).resolve_left
        (fun e=>bo (by dsimp only [b]; rw [← e]; exact d))
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl),oo⟩
  have gc : (g.val∩O).card=1:=by rw [oc,Finset.card_singleton]
  have u : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have s:=nonacute_one_face D q u hU.le (Q:=Z) (f:=f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,count⟩) high
  have t:=one_face D (-p) u hU.le (Q:=O) (f:=g) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gc⟩)
  have ab:=P.consecutive_ne D.normalizedCover i
  obtain ⟨af,bf⟩:=Classification.B16Profile.SixteenProfile.Shell.rim_inside M P i
  have ag : a∈g.val:=by rw [P.outside_vertices]; simp [a]
  have bg : b∈g.val:=by rw [P.outside_vertices]; simp [b]
  dsimp only at s
  rw [chord_of_pair D count ab af bf aout bout] at s
  rw [chord_of_pair D gc ab ag bg ao bo] at t
  have rod:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods f bf) (D.witness_rods f af)
  change length (vsub (D.center b) (D.center a))≤2*D.rho at rod
  let d:=length (vsub (D.center b) (D.center a))/(2*upperRadius)
  have bounds:=jointBound d (div_nonneg (length_nonneg _) (mul_nonneg zero_le_two u.le))
    ((div_le_one (by positivity)).mpr (by linarith only [hU,rod]))
  change area f upperRadius+q*sector D Z f+(area g upperRadius-p*sector D O g)≤cap
  linarith only [s,t,bounds]

private theorem original (whole : originalBlock M.root=Q M.diagram) (i : Fin P.size)
    (Z : Finset (Fin M.diagram.m)) (aout : P.vertex i∉Z) (bout : P.vertex (finRotate P.size i)∉Z)
    (count : ((P.insideFace i).val∩Z).card=1) (high : Real.pi/2≤sector M.diagram Z (P.insideFace i)) :
    area (P.insideFace i) upperRadius+(1/2)*sector M.diagram Z (P.insideFace i)+
      (area (P.outsideFace i) upperRadius-(1/2)*sector M.diagram (Finset.univ\Q M.diagram) (P.outsideFace i))≤2.35:=by
  apply original_at M P (1/2) (1/2) 2.35 (fun d lo hi=>?_) whole i Z aout bout count high
  have H:=joint lo hi
  have a : (1/2:ℝ)*(Real.pi/2)=Real.pi/4:=by ring
  have b : (1/2:ℝ)*(Real.pi-Real.arcsin d)=(Real.pi-Real.arcsin d)/2:=by ring
  simpa only [a,b] using H

/-- The drop in the actual core ledger is additive over the distinct
original shell edges at which the deep opposite angle is nonacute. -/
theorem weighted_count (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9)
    (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center) :
    let K:=Finset.univ.filter (fun i : Fin P.size=>Real.pi/2≤sector M.diagram (deepSites M.diagram.center) (P.insideFace i))
    totalDue M (fun _=>1/2)≤9*2.599-(2.599-2.35)*(K.card:ℝ)+3*1.210+2*Real.pi:=by
  let D:=M.diagram
  let K:=Finset.univ.filter (fun i : Fin P.size=>Real.pi/2≤sector D (deepSites D.center) (P.insideFace i))
  let w:Fin D.m→ℝ:=fun _=>1/2
  let A:=fun i : Fin P.size=>DiskCovering.N30.Lower.B18.OriginalEars.deepBill D (P.insideFace i)+collarDue D (P.outsideFace i)
  have count : (deepSites M.diagram.center).card=3:=center ▸ t.card
  obtain ⟨x,y,z,xy,xz,yz,deep⟩:=Finset.card_eq_three.mp count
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
  rw [sums] at raw
  have all (i : Fin P.size) : A i≤2.599:=by
    have p:=Classification.B17Profile.Path.SeventeenProfile.rim_price_at M P (1/2) 2.599 (fun _=>DiskCovering.N30.Lower.B18.OriginalEars.equal_pair) whole free i
    have hsec : ∀ f : M.diagram.Face, sector M.diagram (Finset.univ \ originalBlock M.root) f =
        sector M.diagram (Finset.univ \ Q M.diagram) f := fun f => by rw [whole]
    dsimp only at p
    dsimp only [A,DiskCovering.N30.Lower.B18.OriginalEars.deepBill,collarDue]
    linarith only [p,hsec (P.outsideFace i)]
  have marked (i : Fin P.size) (hit : i∈K) : A i≤2.35:=by
    let j:Index M P:=⟨i,by rw [R.no_tip];simp⟩
    have cnt : ((P.insideFace j.val).val∩deepSites D.center).card=1:=by
      rw [←R.inner j,inner_deep M P R.W j,Finset.card_singleton]
    exact original M P whole i (deepSites D.center)
      (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem i)).2)
      (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem _)).2) cnt (Finset.mem_filter.mp hit).2
  have a:=Finset.sum_le_sum (s:=Finset.univ\K) (fun i _=>all i)
  have b:=Finset.sum_le_sum (s:=K) marked
  simp only [Finset.sum_const,nsmul_eq_mul] at a b
  have c : (((Finset.univ\K).card:ℕ):ℝ)+(K.card:ℝ)=9:=by
    have h : (Finset.univ\K).card + K.card = 9 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact h1.trans hk
    exact_mod_cast h
  have both:=Finset.sum_sdiff (f:=A) (Finset.subset_univ K)
  change totalDue M w≤9*2.599-(2.599-2.35)*(K.card:ℝ)+3*1.210+2*Real.pi
  linarith only [raw,four,a,b,c,both]

/-- Each rim edge is marked by its original DSS face's unique deep corner. -/
theorem at_most_one (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9)
    (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center) :
    (Finset.univ.filter (fun i : Fin P.size=>Real.pi/2≤sector M.diagram (deepSites M.diagram.center) (P.insideFace i))).card≤1:=by
  let D:=M.diagram
  let w:Fin D.m→ℝ:=fun _=>1/2
  let K:=Finset.univ.filter (fun i : Fin P.size=>Real.pi/2≤sector D (deepSites D.center) (P.insideFace i))
  have count : (deepSites M.diagram.center).card=3:=center ▸ t.card
  have cap:=weighted_count M P hm hb whole hk t center
  change totalDue M w≤9*2.599-(2.599-2.35)*(K.card:ℝ)+3*1.210+2*Real.pi at cap
  have low:=need_of M P whole w 20.328 (Path.NinePath.Neighbor.boundary D (D.rho_lt.trans radius_lt_upperRadius)
    M.root hb two (DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1)
  simp only [w,Finset.sum_const,nsmul_eq_mul,count,Nat.cast_ofNat] at low
  change K.card≤1
  by_contra! many
  have twoOrMore : (2:ℝ)≤K.card:=by exact_mod_cast (show 2≤K.card by omega)
  linarith only [cap,low,twoOrMore,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Obtuse
