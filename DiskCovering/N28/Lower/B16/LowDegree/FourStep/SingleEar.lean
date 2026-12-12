module

public import DiskCovering.N28.Lower.B16.LowDegree.FourStep.Actual
public import DiskCovering.N28.Lower.Classification.EarFanLedger
public import DiskCovering.N28.Lower.B16.LowDegree.FourStep.Visit

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.FourStep
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral DiskCovering.N28.Lower.Classification.OwnerJensen
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open OwnerCaps.RadialChain DiskCovering.N28.Lower.Classification.EarFanLedger Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Geometry.Radial.BoundaryCenterWinding Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d}

theorem no_five (hn : NormalizedCover d upperRadius) (h16 : C.count=16) (a : Fin C.count) (x : Fin 28)
    (left : sqDist (node a 0) (point (d x))≤4)
    (right : sqDist (node a 5) (point (d x))≤4) : False := by
  have small:=short hn a (by decide : 5≤6) x left right
  have rest : ∑ j∈Finset.range 11,delta C (visit a (5+j))≤11*DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap :=
    (Finset.sum_le_sum (fun j _ => (gap hn _).2)).trans_eq (by simp)
  have full:=turn_all16 hn h16 a
  change turn a (5+11)=_ at full
  rw [turn,Finset.sum_range_add] at full
  change turn a 5+_=2*Real.pi at full
  unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap at rest
  linarith only [small,rest,full,Real.pi_gt_d2]

variable (A : Frame d σ C) {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d}

theorem skips_five (T : DiskCovering.N28.Lower.Classification.OuterEar.Reading A Q E) (i : Fin A.rim.size) (h : 5≤T.advances i) :
    ∃ j k : Fin (A.advance i+1),T.ownerPrefix i k.val=T.ownerPrefix i j.val+5 := by
  by_cases cut : i=T.cut.1
  · subst i
    let c:=T.cut.2.val
    have hi:c<A.advance T.cut.1:=T.cut.2.isLt
    have hn:4≤A.advance T.cut.1 := by simpa [DiskCovering.N28.Lower.Classification.OuterEar.Reading.advances] using h
    by_cases tiny:c<4
    · refine ⟨0,⟨4,by omega⟩,?_⟩
      simp only [DiskCovering.N28.Lower.Classification.OuterEar.Reading.ownerPrefix,Fin.val_zero,true_and]
      change 4+(if c<4 then 1 else 0)=0+(if c<0 then 1 else 0)+5
      simp [tiny]
    by_cases exact' : c=4
    · refine ⟨⟨1,by omega⟩,⟨5,by omega⟩,?_⟩
      simp [DiskCovering.N28.Lower.Classification.OuterEar.Reading.ownerPrefix,show T.cut.2.val=4 from exact']
    · refine ⟨0,⟨5,by omega⟩,?_⟩
      simp [DiskCovering.N28.Lower.Classification.OuterEar.Reading.ownerPrefix,show ¬T.cut.2.val<5 by change ¬c<5; omega]
  · have hn : 5≤A.advance i := by simpa [DiskCovering.N28.Lower.Classification.OuterEar.Reading.advances,cut] using h
    exact ⟨0,⟨5,by omega⟩,by simp [DiskCovering.N28.Lower.Classification.OuterEar.Reading.ownerPrefix,cut]⟩

/-- Five raw steps always contain a five-edge arc with retained endpoints,
even if the unique ear deletes a middle owner of the first such arc.
Both endpoints are original neighbors of the same site. -/
theorem at_most_four (hn : NormalizedCover d upperRadius) (h16 : C.count=16)
    (T : DiskCovering.N28.Lower.Classification.OuterEar.Reading A Q E) (i : Fin A.rim.size) : T.advances i≤4 := by
  by_contra! large
  obtain ⟨j,k,eq⟩:=skips_five A T i large
  let a:=A.ownerAt Q i j
  have loc : A.ownerAt Q i k=visit a 5 := by
    rw [T.owner_at,eq,Nat.add_comm _ 5,Function.iterate_add_apply]
    exact congrArg (C.next^[5]) (T.owner_at i j).symm
  apply no_five hn h16 a (A.rim.vertex i) (close A hn Q i j)
  change sqDist (point (d (C.owner (visit a 5)))) (point (d (A.rim.vertex i)))≤4
  rw [←loc]
  exact close A hn Q i k

/-- Return from the cut word to the four distinct original faces. The all-owner face
exactly restores the short skipped interval whenever the seam lies in this fan. -/
theorem at_most_three_with_ear (hn : NormalizedCover d upperRadius) (h16 : C.count=16)
    (T : DiskCovering.N28.Lower.Classification.OuterEar.Reading A Q E) (i : Fin A.rim.size) : T.advances i≤3 := by
  have upper:=at_most_four A hn h16 T i
  by_contra! large
  have span:T.advances i=4:=by omega
  let a:=base A i
  let s:=point (d (A.rim.vertex i))
  let F:=selected A T i
  let e:=rotate h16 a
  let p:=fun i=>point (d (C.owner (e i)))
  let cost:=fun i=>ownerCost C (e i)
  have start : A.ownerAt Q i 0=a:=A.ownerAt_first Q i
  have last : A.ownerAt Q i (Fin.last (A.advance i))=visit a 4:=by
    rw [A.ownerAt_last,T.support_advance,span]
    rfl
  have first : sqDist (p 0) s≤4:=by simpa only [p,e,rotate_zero,←start] using close A hn Q i 0
  have right : sqDist (p 4) s≤4:=by
    have k:=close A hn Q i (Fin.last (A.advance i))
    rw [last,show visit a 4=e 4 from visit_eq h16 a 4] at k
    exact k
  have bad:=cut_cost hn h16 a s first right
  have card : (voronoiFaces d).card=38:=by
    have h:=face_count C hn (show upperRadius<1/2 by norm_num [upperRadius,upperRadiusQ]); omega
  have four : F.card=4:=(selection A T i).1.trans span
  have cap:=excess hn (⟨Subtype.val,Subtype.val_injective⟩ : (↥F) ↪ VoronoiFace d)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,card,four,
    nsmul_eq_mul,Function.Embedding.coeFn_mk,Finset.sum_coe_sort] at cap
  have faces:=polygon_sum_original A T i
  rw [span] at faces
  have nod (j : Fin 16) : node a j.val=p j := congrArg (fun i=>point (d (C.owner i))) (visit_eq h16 a j)
  have a0 : node a 0=p 0:=nod 0; have a1 : node a 1=p 1:=nod 1;have a2 : node a 2=p 2:=nod 2
  have a3 : node a 3=p 3:=nod 3; have a4 : node a 4=p 4:=nod 4
  have cost' (j : Fin 16) : cost j=cross (p j) (p (j+1))/2:=by
    change cross _ (point (d (C.owner (C.next (e j)))))/2=_
    rw [rotated_next]
  have eq : (∑ f∈F,value f)=head4 cost-cross (p 0) (p 4)/2+faceArea (p 0) (p 4) s := by
    rw [faces]
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,triangles]
    norm_num only [Nat.reduceAdd]
    rw [a0,a1,a2,a3,a4]
    simp only [head4,cost',faceArea]
    dsimp [s,cross]
    ring
  have full : (∑ j,cost j)=∑ f : VoronoiFace d,value f:=(e.sum_comp (ownerCost C)).trans (Minimality.TwoSideCapacity.total C hn)
  rw [split16] at full
  change 34*Minimality.OwnerEdgeTax.A+1<out cost+cross (p 0) (p 4)/2-faceArea (p 0) (p 4) s at bad
  push_cast at cap
  linarith only [full,bad,eq,cap]

end
end DiskCovering.N28.Lower.B16.LowDegree.FourStep
