module

public import DiskCovering.N30.Lower.B17.Ears.Caps.EarCapSettle

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.Caps.EarCapPartition
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator
open Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open B16.StarFaceGeometry B18.Caps.Quad.B18Actual.QuadLedger
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N30.Lower.B17.Ears.Caps.EarCapLedger DiskCovering.N30.Lower.B17.Ears.Caps.EarCapTariff DiskCovering.N30.Lower.B17.Ears.Caps.EarCapSettle DiskCovering.N30.Lower.B17.Ears.Caps.EarCapRing Cuts.CutPrices
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D"=>M.diagram

def order (hb:M.diagram.B=17) (o:Fin M.diagram.B):Ix≃Fin M.diagram.B:=(Equiv.addLeft (o.cast hb)).trans (finCongr hb.symm)

theorem position (hb:M.diagram.B=17) (o:Fin M.diagram.B) (k:Nat):path D o k=order M hb o (k:Ix):=by
  apply Fin.ext
  simp only [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,order,Equiv.trans_apply,Equiv.coe_addLeft,
    finCongr_apply,Fin.val_cast,Fin.val_add,Fin.val_natCast,hb,Nat.add_mod_mod]

theorem next (hb:M.diagram.B=17) (o:Fin M.diagram.B) (j:Ix):N D (order M hb o j)=order M hb o (j+1):=by
  have start:=position M hb o j.val
  have end_:=position M hb o (j.val+1)
  simp only [Fin.cast_val_eq_self] at start
  simpa only [path_step,start,Nat.cast_add,Fin.cast_val_eq_self,Nat.cast_one] using end_

def inside (m:Fin 9):Finset Ix:=Finset.univ.filter (fun j:Ix=>j.val<m.val)
lemma to_arc (hb:M.diagram.B=17) (o:Fin M.diagram.B) (m:Fin 9):
    (inside m).image (order M hb o)=steps D o m.val:=by
  ext z
  constructor
  · rintro h
    obtain ⟨j,ok,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨j.val,Finset.mem_range.mpr (Finset.mem_filter.mp ok).2,
      by simpa only [Fin.cast_val_eq_self] using position M hb o j.val⟩
  · rintro h
    obtain ⟨k,ok,rfl⟩:=Finset.mem_image.mp h
    have km:=Finset.mem_range.mp ok
    have small:k<17:=by have:=m.isLt;omega
    exact Finset.mem_image.mpr ⟨(k:Ix),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      simpa only [Fin.val_natCast,Nat.mod_eq_of_lt small] using km⟩,(position M hb o k).symm⟩

private theorem low_rank (u:Fin M.diagram.B):((assigned D u).val∩Q D).card≤1:=by
  by_cases e:starts D u
  · rw [assigned,dite_eq_left e,(Finset.mem_filter.mp (tag D u e).x.property).2]
  · rw [assigned,dite_eq_right e]
    by_cases pure:IsOwnerFace D (face D u)
    · rw [(Finset.mem_filter.mp ((pure_iff D _).mp pure)).2];decide
    · exact le_of_eq (Finset.mem_filter.mp (B18.Caps.Quad.B18Actual.QuadOuter.mixed_edge D pure)).2

/-- After the cap, its three opposite faces and each complementary boundary
step have been paid, at most 22 minus twice the shell width original faces remain. -/
theorem total (hm:M.diagram.m=30) (hb:M.diagram.B=17) (mix:MixedSpan D) (g:Layout) (p:Page) (good:valid g p)
    {o:Fin M.diagram.B} (W:Classification.ThreeEdge.Cut D o (path D o g.m.val)) (f h j:M.diagram.Face)
    (distinct:f≠h ∧ f≠j ∧ h≠j) (off:Disjoint ({f,h,j}:Finset _) (Classification.ThreeEdge.capFaces D W))
    (hi:∀t∈({f,h,j}:Finset _),2≤(t.val∩Q D).card) (card:g.m.val+2*g.hat.val≤(Classification.ThreeEdge.capFaces D W).card+1)
    (paid:(∑i:Ix,(charge D ((p.turn:ℚ)/100) (order M hb o i)+
      (if i∈inside g.m then 0 else area (assigned D (order M hb o i)) upperRadius)))+
      ((∑t∈Classification.ThreeEdge.capFaces D W,area t upperRadius)+(area f upperRadius+area h upperRadius+area j upperRadius))≤
      ∑i:Ix,(ceiling g p i:ℝ)):False:=by
  let cap:=Classification.ThreeEdge.capFaces D W
  let opp:Finset M.diagram.Face:={f,h,j}
  let rest:=(Finset.univ:Finset (Fin M.diagram.B))\steps D o g.m.val
  let outs:=rest.image (assigned D)
  let all:=cap∪opp∪outs
  let rem:=(Finset.univ:Finset M.diagram.Face)\all
  have mB:g.m.val≤M.diagram.B:=by have:=g.m.isLt;omega
  have dis:Disjoint (cap∪opp) outs:=by
    apply Finset.disjoint_left.mpr
    intro t hf ho
    obtain ⟨s,away,rfl⟩:=Finset.mem_image.mp ho
    rcases Finset.mem_union.mp hf with a|b
    · exact (Finset.mem_sdiff.mp (Cuts.CutPrices.outside D W mB (Finset.mem_sdiff.mp away).2)).2 a
    · have high:=hi _ b
      have low:=low_rank M s
      omega
  have fc:opp.card=3:=by simp [opp,distinct.1,distinct.2.1,distinct.2.2]
  have fa:(Finset.univ:Finset M.diagram.Face).card=41:=by
    have h:=(diagram_faces D).2
    rw [Finset.card_univ,Fintype.card_coe]
    change M.diagram.faces.card = 41
    omega
  have inj:Function.Injective (assigned D):=Cuts.CutPrices.injective D mix M.root
  have sc:rest.card+g.m.val=17:=by
    simpa only [rest,steps_card D o mB,Finset.card_univ,Fintype.card_fin,hb] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (steps D o g.m.val))
  have rc:rem.card+2*g.hat.val≤22:=by
    have H:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ all)
    change rem.card+(cap∪opp∪outs).card=(Finset.univ:Finset M.diagram.Face).card at H
    rw [fa,Finset.card_union_of_disjoint dis,Finset.card_union_of_disjoint off.symm,fc,
      show outs.card=rest.card from Finset.card_image_of_injective rest inj] at H
    omega
  have mem (s:Ix):order M hb o s∈steps D o g.m.val ↔ s∈inside g.m:=by
    rw [←to_arc M hb o g.m]
    constructor
    · intro h
      obtain ⟨u,mem,eq⟩:=Finset.mem_image.mp h
      exact (order M hb o).injective eq ▸ mem
    · exact Finset.mem_image_of_mem _
  have outsideEq:(∑s:Ix,if s∈inside g.m then 0 else area (assigned D (order M hb o s)) upperRadius)=
      ∑f∈outs,area f upperRadius:=by
    rw [show (∑f∈outs,area f upperRadius)=∑s∈rest,area (assigned D s) upperRadius from Finset.sum_image inj.injOn]
    rw [show rest=Finset.univ.filter (fun s:Fin M.diagram.B=>s∉steps D o g.m.val) by ext;simp [rest]]
    rw [Finset.sum_filter,←(order M hb o).sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    by_cases k:i∈inside g.m <;> simp [mem,k]
  have groupArea:=Finset.sum_sdiff (Finset.subset_univ all) (f:=fun t:M.diagram.Face=>area t upperRadius)
  change (∑t∈rem,area t upperRadius)+(∑t∈cap∪opp∪outs,area t upperRadius)=_ at groupArea
  rw [Finset.sum_union dis,Finset.sum_union off.symm] at groupArea
  simp only [Finset.sum_insert (show f∉({h,j}:Finset _) by simp [distinct.1,distinct.2.1]),
    Finset.sum_pair distinct.2.2] at groupArea
  let t:ℚ:=(p.turn:ℚ)/100
  have complete:(∑s:Fin M.diagram.B,charge D t s)+(∑f:M.diagram.Face,area f upperRadius)=(t:ℝ)*(2*Real.pi):=by
    simp only [charge,Finset.sum_sub_distrib,←Finset.mul_sum,full_turns,flux D];ring
  have spare:=Finset.sum_le_sum (s:=rem)
    (fun f _=>(unused D (M.diagram.rho_lt.trans radius_lt_upperRadius) f).trans Leaves.K9.LeafNineArea.maximum_upper)
  simp only [Finset.sum_const,nsmul_eq_mul] at spare
  have roof:=good.2.2.2.2
  have price:(∑i:Ix,(ceiling g p i:ℝ))+(22-2*(g.hat.val:ℝ))*(12990381057/10^10)<2*(3141592/10^6)*(t:ℝ):=by
    have hq := (Rat.cast_lt (K:=ℝ)).mpr roof
    simpa only [t,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_sum,Rat.cast_sub,Rat.cast_natCast,
      Rat.cast_intCast,Rat.cast_ofNat,Rat.cast_pow] using hq
  have positive:(0:ℝ)<t:=by exact_mod_cast (show (0:ℚ)<t by dsimp [t];exact div_pos (by exact_mod_cast good.2.1) (by decide))
  have budget:(rem.card:ℝ)+2*(g.hat.val:ℝ)≤22:=by exact_mod_cast rc
  rw [Finset.sum_add_distrib,outsideEq,(order M hb o).sum_comp] at paid
  change (∑s,charge D t s)+_+((∑z∈cap,area z upperRadius)+_)≤_ at paid
  have turn:=mul_lt_mul_of_pos_right Real.pi_gt_d6 positive
  norm_num [Leaves.K9.LeafNineTariff.maximum] at spare
  linarith only [complete,groupArea,spare,paid,price,budget,turn]

end
end DiskCovering.N30.Lower.B17.Ears.Caps.EarCapPartition
