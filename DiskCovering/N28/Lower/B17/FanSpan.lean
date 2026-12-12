module

public import DiskCovering.N28.Lower.B16.OwnerCaps.RadialChain
public import DiskCovering.N28.Lower.Classification.SingleEarReading
public import DiskCovering.N28.Lower.B16.LowDegree.Exterior.Original

@[expose] public section

namespace DiskCovering.N28.Lower.B17.FanSpan
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open Classification.ActualCentral B16.Classification.ActualCentral Classification.OwnerJensen
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open B16.OwnerCaps.Radial Geometry.Radial.BoundaryCenterWinding Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open scoped BigOperators Classical

noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d}

export B16.OwnerCaps.RadialChain (visit turn visit_succ turn_succ gap phase short)
def shift {n : Nat} [NeZero n] (a : Fin n) : Equiv.Perm (Fin n) := Equiv.addLeft a

def rotate (h17 : C.count=17) (a : Fin C.count) : Fin 17 ≃ Fin C.count :=
  (FanSpan.shift (Fin.cast h17 a)).trans (finCongr h17.symm)

theorem rotate_next (h17 : C.count=17) (a : Fin C.count) (i : Fin 17) :
    C.next (rotate h17 a i)=rotate h17 a (i+1) := by
  apply Fin.ext
  change ((Fin.cast h17 a+i).val+1)%C.count=(Fin.cast h17 a+(i+1)).val
  have modulus := congrArg (fun n => ((Fin.cast h17 a+i).val+1)%n) h17
  rw [modulus,←add_assoc]
  rfl

theorem visit_rotate (h17 : C.count=17) (a : Fin C.count) (i : Fin 17) : visit a i.val=rotate h17 a i := by
  induction i using Fin.induction with
  | zero => apply Fin.ext; simp [visit,rotate,FanSpan.shift,finCongr]
  | succ i ih =>
    rw [Fin.val_succ,visit_succ,show i.val=i.castSucc.val from rfl,ih,rotate_next]
    congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.succ.isLt

theorem turn_all (hn : NormalizedCover d upperRadius) (h17 : C.count=17) (a : Fin C.count) :
    turn a 17=2*Real.pi := by
  unfold turn
  rw [←Fin.sum_univ_eq_sum_range]
  simp_rw [visit_rotate h17 a]
  rw [(rotate h17 a).sum_comp]
  simp only [delta,←Finset.mul_sum]
  change 2 * Real.pi * (∑ j, Geometry.Basic.SignedAngle.turn (d (C.owner j)) (d (C.owner (C.next j)))) = _
  rw [boundary_centers_turn_one C hn (by norm_num [upperRadius,upperRadiusQ]),mul_one]

theorem no_six (hn : NormalizedCover d upperRadius) (h17 : C.count=17) (a : Fin C.count) (x : Fin 28)
    (left : sqDist (point (d (C.owner a))) (point (d x))≤4)
    (right : sqDist (point (d (C.owner (visit a 6)))) (point (d x))≤4) : False := by
  have small:=short hn a (by decide : 6≤6) x left right
  have rest : ∑ j∈Finset.range 11,delta C (visit a (6+j))≤11*DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap :=
    (Finset.sum_le_sum (fun j _ => (gap hn _).2)).trans_eq (by simp)
  have full:=turn_all hn h17 a
  change turn a (6+11)=_ at full
  rw [turn,Finset.sum_range_add] at full
  change turn a 6+_=2*Real.pi at full
  unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap at rest
  linarith only [small,rest,full,Real.pi_gt_d2]

variable {σ : ℝ} (A : Frame d σ C) {hQ : originalBlock A.root=interiorSites d} {E : OwnerFace d}

theorem close (hn : NormalizedCover d upperRadius) (hQ : originalBlock A.root=interiorSites d)
    (i : Fin A.rim.size) (j : Fin (A.advance i+1)) :
    sqDist (point (d (C.owner (A.ownerAt hQ i j)))) (point (d (A.rim.vertex i)))≤4 := by
  let P:=A.star i
  let k : Fin (P.length-1):=⟨j.val+1,by
    have hi:=j.isLt; have h:=A.star_three i; dsimp [P]; unfold Classification.ActualCentral.Frame.advance at hi; omega⟩
  have h:=P.face_vertices k
  rw [A.ownerAt_eq]
  apply Minimality.TwoSideCapacity.scaled_side (f:=P.face k) hn
  · rw [h]; simp [Classification.ActualCentral.Frame.slot,k,P]
  · rw [h]; simp

theorem skips_six (T : Classification.OuterEar.Reading A hQ E) (i : Fin A.rim.size) (h : 6≤T.advances i) :
    ∃ j k : Fin (A.advance i+1),T.ownerPrefix i k.val=T.ownerPrefix i j.val+6 := by
  by_cases cut : i=T.cut.1
  · subst i
    let c:=T.cut.2.val
    have hi:c<A.advance T.cut.1:=T.cut.2.isLt
    have hn:5≤A.advance T.cut.1 := by simpa [Classification.OuterEar.Reading.advances] using h
    by_cases tiny:c<5
    · refine ⟨0,⟨5,by omega⟩,?_⟩
      simp only [Classification.OuterEar.Reading.ownerPrefix,Fin.val_zero,true_and]
      change 5+(if c<5 then 1 else 0)=0+(if c<0 then 1 else 0)+6
      simp [tiny]
    by_cases exact' : c=5
    · refine ⟨⟨1,by omega⟩,⟨6,by omega⟩,?_⟩
      have cutIndex : T.cut.2.val = 5 := exact'
      dsimp [Classification.OuterEar.Reading.ownerPrefix]
      simp [cutIndex]
    · refine ⟨0,⟨6,by omega⟩,?_⟩
      have cutIndex : ¬T.cut.2.val<6 := by change ¬c<6; omega
      dsimp [Classification.OuterEar.Reading.ownerPrefix]
      simp [cutIndex]
  · have hn : 6≤A.advance i := by simpa [Classification.OuterEar.Reading.advances,cut] using h
    exact ⟨0,⟨6,by omega⟩,by simp [Classification.OuterEar.Reading.ownerPrefix,cut]⟩

/-- Six raw steps always contain a six-edge arc with retained endpoints,
even if the unique ear deletes the sixth owner of the first such arc.
Both endpoints are original neighbors of the same site. -/
theorem at_most_five (hn : NormalizedCover d upperRadius) (h17 : C.count=17)
    (T : Classification.OuterEar.Reading A hQ E) (i : Fin A.rim.size) : T.advances i≤5 := by
  by_contra! large
  obtain ⟨j,k,eq⟩:=skips_six A T i large
  let a:=A.ownerAt hQ i j
  have loc : A.ownerAt hQ i k=visit a 6 := by
    rw [T.owner_at,eq,Nat.add_comm _ 6,Function.iterate_add_apply]
    exact congrArg (C.next^[6]) (T.owner_at i j).symm
  apply no_six hn h17 a (A.rim.vertex i) (close A hn hQ i j)
  simpa only [←loc] using close A hn hQ i k

end
end DiskCovering.N28.Lower.B17.FanSpan
