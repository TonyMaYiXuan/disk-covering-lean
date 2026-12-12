module

public import DiskCovering.N30.Lower.B18.OriginalEarsFour
public import DiskCovering.N30.Lower.B18.OneDeep.Physical
meta import DiskCovering.N30.Lower.B18.OriginalEarsFour
meta import DiskCovering.N30.Lower.B18.OneDeep.Physical

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OriginalEars
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi B16.StarFaceGeometry Classification.BoundaryFacePrices
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

def halfRate : ShortRate := ⟨⟨9.12,2.1755,1/2⟩,0.725,2.559,3.471⟩

private theorem half_accepted : halfRate.Accept:=by
  exact ⟨by norm_num [halfRate],by norm_num [halfRate],by norm_num [halfRate],by native_decide,by native_decide,by native_decide⟩

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem no_three_nine (hm : M.diagram.m=30) (hb : M.diagram.B=18) (three : ears M.diagram=3)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=9) {x y z : Fin M.diagram.m}
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (deep : deepSites M.diagram.center={x,y,z}) : False:=by
  let D:=M.diagram
  let Z:=deepSites D.center
  let F:=layer D (Q D) 3
  let I:=Finset.univ.image P.insideFace
  let G:=layer D (Q D) 2
  let S:=layer D (Q D) 1
  let O:=layer D (Q D) 0
  let c:=deepBill D
  let d:=fun f : D.Face=>area f upperRadius-(1/2)*sector D (Finset.univ\Q D) f
  obtain ⟨_,_,_,t,center⟩:=three_nine_six M hm hb three P whole size xy xz yz deep
  have four:=residual_bills M P hm hb whole size xy xz yz deep t center
  change (∑ f∈F\I,c f)≤3*1.210+2*Real.pi at four
  have free:=Classification.EighteenEar.no_shell_face M P size hb.le whole
  have sub : I⊆F:=by
    intro f hf
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact (core_iff D _).mpr fun x hx=>by
      have h : x∈Q M.diagram:=by rw [←whole]; exact P.inside_subset i hx
      exact h
  have each (i : Fin P.size) : c (P.insideFace i)+d (P.outsideFace i)≤2.599:=by
    have pair:=Classification.B17Profile.Path.SeventeenProfile.rim_price_at M P (1/2) 2.599 (fun _=>equal_pair) whole free i
    dsimp only at pair
    dsimp only [c,deepBill,d]
    rw [←whole]
    exact pair
  have pairs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at pairs
  conv_rhs at pairs => rw [size,nsmul_eq_mul]
  have inside : (∑ i,c (P.insideFace i))=∑ f∈I,c f:=(Finset.sum_image (Classification.B17Profile.Path.SeventeenProfile.inside_injective M P whole free).injOn).symm
  have outside : (∑ i,d (P.outsideFace i))=∑ f∈G,d f:=by
    have go:=Classification.B17Profile.Path.SeventeenProfile.outer_image M P whole
    have go' : G=Finset.univ.image P.outsideFace:=by
      dsimp only [G]
      rw [←whole]
      exact go.symm
    rw [go',Finset.sum_image (rim_faces_injective M P).injOn]
  rw [inside,outside] at pairs
  have split:=Finset.sum_sdiff (f:=c) sub
  have block : (∑ f∈F,c f)+(∑ f∈G,d f)≤9*2.599+3*1.210+2*Real.pi:=by
    norm_num [nsmul_eq_mul] at pairs
    linarith only [four,pairs,split]
  have deepCount : Z.card=3:=by
    dsimp only [Z]
    rw [deep,Finset.card_insert_of_notMem (by simp [xy,xz]),Finset.card_pair yz]
  have full:=Classification.B17Profile.Path.SeventeenProfile.full_deep_angles D
  change (∑ f∈F,sector D Z f)=(Z.card:ℝ)*(2*Real.pi) at full
  rw [deepCount] at full
  have turn:=flux M P whole
  dsimp only at turn
  rw [whole] at turn
  change (∑ f∈S,sector D (Q D) f)-(∑ f∈G,sector D (Finset.univ\Q D) f)=2*Real.pi at turn
  have realEstate:=layers D (fun f=>area f upperRadius)
  rw [total] at realEstate
  change (∑ f∈O,area f upperRadius)+(∑ f∈S,area f upperRadius)+(∑ f∈G,area f upperRadius)+
    (∑ f∈F,area f upperRadius)=_ at realEstate
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have low:=short_account D half_accepted (independent_only M hm hb).1 M.root hU
  have single (f : D.Face) (hf : f∈S) :
      area f upperRadius+(1/2)*sector D (Q D) f≤due D halfRate f:=by
    simpa [due,halfRate] using one_face D (1/2) ur hU.le hf
  have soo:=Finset.sum_le_sum (s:=S) single
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at soo
  change (∑ f∈S,due D halfRate f)+(∑ g∈O,fixedAt D halfRate g)≤∑ j,reserveAt D halfRate j at low
  change O.card=3 at three
  have hbD : D.B=18:=hb
  simp only [reserveAt,Finset.sum_sub_distrib,fixedAt,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,
    full_turns,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,three,hbD,Nat.cast_ofNat] at low
  have eq : (∑ j,edgeCross D j)=Classification.OwnerAreaBudget.flux D:=rfl
  rw [eq] at low
  simp only [c,deepBill,d,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at block
  norm_num [halfRate] at low soo
  dsimp only [Z] at full
  norm_num at full
  linarith only [block,turn,full,low,realEstate,soo,Real.pi_gt_d6]

/-- At most two original OOO triangles occur in a strict thirty-disk cover with eighteen owners. -/
theorem at_most_two (hm : M.diagram.m=30) (hb : M.diagram.B=18) : ears M.diagram≤2 := by
  obtain ⟨P,_,whole,h⟩:=DiskCovering.N30.Lower.B18.OneDeep.physical M hm hb
  rcases h with ⟨size,count⟩|⟨size,_⟩
  · obtain ⟨x,y,z,xy,xz,yz,deep⟩:=Finset.card_eq_three.mp count
    have top:=at_most_three M.diagram M.root hm.le hb (M.diagram.rho_lt.trans radius_lt_upperRadius)
    by_contra! high
    exact no_three_nine M P hm hb (by omega) whole size xy xz yz deep
  · exact no_three_ten M hm hb P whole size

end
end DiskCovering.N30.Lower.B18.OriginalEars
