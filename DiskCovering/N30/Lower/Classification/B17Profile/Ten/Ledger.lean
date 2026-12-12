module

public import DiskCovering.N30.Lower.Classification.B17Profile.Ten.Matching
public import DiskCovering.N30.Lower.Classification.B17Profile.Ten.Bills

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (at_deep core_card core_iff layer physical rim_faces_injective shellTriangles ten_shell_geometry two_count two_iff_rim)
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16Profile.SixteenProfile.Shell DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile.ChordPrices
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- The actual partition consists of six DSS and two SSS rim subscriptions,
two left-over boundary faces, two left-over DSS and both sides of the deep edge. -/
theorem paired_ledger (hn : M.diagram.m=29) (hb : M.diagram.B=17) (size : P.size=10)
    (dp : ∀ i,((P.insideFace i).val∩deepSites M.diagram.center).card=1 →
      centralBill M.diagram (P.insideFace i)+collarBill M.diagram (P.outsideFace i)≤2.278)
    (ep : ∀ i,P.insideFace i∈shellTriangles M.diagram →
      centralBill M.diagram (P.insideFace i)+collarBill M.diagram (P.outsideFace i)≤2.052)
    (co : ∀ f∈layer M.diagram (interiorSites M.diagram.center) 2,collarBill M.diagram f≤0.780)
    (si : ∀ f : M.diagram.Face,(f.val∩deepSites M.diagram.center).card=1 → centralBill M.diagram f≤1.5555)
    (du : ∀ f : M.diagram.Face,(f.val∩deepSites M.diagram.center).card=2 →
      centralBill M.diagram f≤0.234*Real.pi+1.065) : InnerBudget M.diagram := by
  let D:=M.diagram
  let Q:=interiorSites D.center
  let Z:=deepSites D.center
  let F:=layer D Q 3
  let G:=layer D Q 2
  let c:=centralBill D
  let d:=collarBill D
  let A:=plain M P
  let T:=tips M P
  let V:=matched M P
  let I:=V.image P.insideFace
  let O:=V.image P.outsideFace
  have H:=two_tips M P hn hb size
  obtain ⟨hall,_,W,_,fc,_,_,_⟩:=physical M hn hb
  have sizes:=W.size_eq_shell_card.trans P.size_eq_shell_card.symm
  have fcnt : F.card=12:=by dsimp only [F,Q]; rw [core_card,←hall]; dsimp only [D]; omega
  have gcnt : G.card=10:=by dsimp only [G,Q,D]; rw [←hall]; unfold layer; rw [two_count M P hall,size]
  have dis : Disjoint A T:=plain_disjoint M P
  have ta : T.card=2:=H.count
  have aa : A.card=6:=plain_card M P H size
  have va : V.card=8:=by
    change (A∪T).card=8
    rw [Finset.card_union_of_disjoint dis,ta,aa]
  have vi : Set.InjOn P.insideFace V:=matched_inj M P H hall size
  have ic : I.card=8:=by dsimp only [I]; rw [Finset.card_image_of_injOn vi, va]
  have oc : O.card=8:=by dsimp only [O]; rw [Finset.card_image_of_injective _ (rim_faces_injective M P), va]
  have ins : I⊆F:=by
    intro f hf; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact (core_iff D _).mpr (hall ▸ P.inside_subset i)
  have outs : O⊆G:=by
    intro f hf; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change ((P.outsideFace i).val∩interiorSites D.center).card=2
    rw [←hall]
    exact (two_iff_rim M P hall _).mpr ⟨i,rfl⟩
  have restOuter : (G\O).card=2:=by rw [Finset.card_sdiff_of_subset outs,gcnt,oc]
  have inT : shellTriangles D⊆I:=by
    rw [←H.shell_faces]
    intro f hf; obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hf
    exact Finset.mem_image_of_mem _ (Finset.mem_union_right A hi)
  obtain ⟨x,y,xy,deep,adj,_,_⟩:=ten_shell_geometry M hn hb P size
  have dx : x∈Z:=by dsimp only [Z]; rw [deep]; simp
  let J : Finset D.Face:=Finset.univ.filter (fun f=>x∈f.val ∧ y∈f.val)
  have jc : J.card=2:=interior_pair_faces_card D.normalizedCover
    (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1) adj
  have js : J⊆F:=by
    intro f hf; exact at_deep D dx (Finset.mem_filter.mp hf).2.1
  have zcard : Z.card=2:=by dsimp only [Z]; rw [deep, Finset.card_pair xy]
  have both (f : D.Face) : f∈J ↔ (f.val∩Z).card=2:=by
    constructor
    · intro h; obtain ⟨l,r⟩:=(Finset.mem_filter.mp h).2
      have sub : Z⊆f.val:=by dsimp only [Z]; rw [deep, Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨l,r⟩
      rw [Finset.inter_eq_right.mpr sub,zcard]
    · intro ct
      have eq : f.val∩Z=Z:=Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [zcard,ct])
      have sub:=Finset.inter_eq_right.mp eq
      dsimp only [Z] at sub; rw [deep, Finset.insert_subset_iff, Finset.singleton_subset_iff] at sub
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub⟩
  have ij : Disjoint I J:=by
    apply Finset.disjoint_left.mpr
    intro f hf hj
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hf
    rcases Finset.mem_union.mp hi with ai|ti
    · have a:=(plain_incidence M P H hall size ai).1
      have b:=(both _).mp hj
      change ((P.insideFace i).val∩deepSites D.center).card=2 at b
      dsimp only [D] at b
      omega
    · have shell : P.insideFace i∈shellTriangles D:=by rw [←H.shell_faces]; exact Finset.mem_image_of_mem _ ti
      exact (Finset.mem_sdiff.mp dx).2 ((Finset.mem_filter.mp shell).2 (Finset.mem_filter.mp hj).2.1)
  have ijSub : I∪J⊆F:=Finset.union_subset ins js
  let R:=F\(I∪J)
  have rc : R.card=2:=by
    dsimp only [R]; rw [Finset.card_sdiff_of_subset ijSub, Finset.card_union_of_disjoint ij, fcnt, ic, jc]
  have isolated (f : D.Face) (hf : f∈R) : (f.val∩Z).card=1:=by
    obtain ⟨core,avoid⟩:=Finset.mem_sdiff.mp hf
    have cap : (f.val∩Z).card≤2:=(Finset.card_le_card Finset.inter_subset_right).trans zcard.le
    have neq : (f.val∩Z).card≠2:=fun h=>avoid (Finset.mem_union_right _ ((both f).mpr h))
    have pos : (f.val∩Z).Nonempty:=by
      by_contra empty
      apply avoid
      apply Finset.mem_union_left
      apply inT
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro z zf
      by_contra ns
      exact empty ⟨z,Finset.mem_inter.mpr ⟨zf,Finset.mem_sdiff.mpr ⟨(core_iff D f).mp core zf,ns⟩⟩⟩
    have pc:=Finset.card_pos.mpr pos
    omega
  let bill:=fun i : Fin P.size=>c (P.insideFace i)+d (P.outsideFace i)
  have payA:=Finset.sum_le_sum (s:=A) (fun i hi=>dp i (plain_incidence M P H hall size hi).1)
  have payT:=Finset.sum_le_sum (s:=T) (fun i hi=>ep i (H.shell_faces ▸ Finset.mem_image_of_mem P.insideFace hi))
  change (∑ i∈A,bill i)≤_ at payA
  change (∑ i∈T,bill i)≤_ at payT
  rw [Finset.sum_const,aa] at payA
  rw [Finset.sum_const,ta] at payT
  have split : (∑ i∈V,bill i)=(∑ i∈A,bill i)+(∑ i∈T,bill i):=Finset.sum_union dis
  have pairs : (∑ i∈V,bill i)=(∑ f∈I,c f)+(∑ f∈O,d f):=by
    dsimp only [I, O]; rw [Finset.sum_image vi, Finset.sum_image (rim_faces_injective M P).injOn]
    exact Finset.sum_add_distrib
  have leftO:=Finset.sum_le_sum (s:=G\O) (fun f hf=>co f (Finset.mem_sdiff.mp hf).1)
  have leftR:=Finset.sum_le_sum (s:=R) (fun f hf=>si f (isolated f hf))
  have leftJ:=Finset.sum_le_sum (s:=J) (fun f hf=>du f ((both f).mp hf))
  change (∑ f∈G\O,d f)≤_ at leftO
  change (∑ f∈R,c f)≤_ at leftR
  change (∑ f∈J,c f)≤_ at leftJ
  rw [Finset.sum_const,restOuter] at leftO
  rw [Finset.sum_const,rc] at leftR
  rw [Finset.sum_const,jc] at leftJ
  have outerSum:=Finset.sum_sdiff (f:=d) outs
  have innerSum:=Finset.sum_sdiff (f:=c) ijSub
  rw [Finset.sum_union ij] at innerSum
  change (∑ f∈R,c f)+((∑ f∈I,c f)+(∑ f∈J,c f))=(∑ f∈F,c f) at innerSum
  change (∑ f∈F,c f)+(∑ f∈G,d f)≤_
  norm_num [nsmul_eq_mul] at leftO leftR leftJ payA payT
  linarith only [leftO,leftR,leftJ,payA,payT,split,pairs,outerSum,innerSum]

theorem impossible (hn : M.diagram.m=29) (hb : M.diagram.B=17) (size : P.size=10) : False := by
  let D:=M.diagram
  have hall:=(physical M hn hb).1
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  exact overspent M P hn hb size (paired_ledger M P hn hb size
    (one_pair M P hall) (pure_pair M P hall) (ChordPrices.collar D hU) (one_deep D hU) (two_deep D hU))

end
end DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile
