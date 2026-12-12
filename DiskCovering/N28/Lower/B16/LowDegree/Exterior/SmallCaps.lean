module

public import DiskCovering.N28.Lower.B16.OwnerCaps.Price
public import DiskCovering.N28.Lower.B15.CapFaces

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.Exterior
open Root (upperRadius)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open OwnerCaps.Radial.Grid OwnerCaps.Radial DiskCovering.N28.Lower.Classification.OwnerJensen
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax OwnerCaps.RadialChain DiskCovering.N28.Lower.B16.LowDegree.FourStep
open Geometry.Radial.BoundaryCenterWinding DiskCovering.N28.Lower.B16.OwnerCaps
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}

def outside (a : Fin C.count) (m : Nat) (x : Fin 28) :=
  fee (visit a m) (16-m)+edge a m-faceArea (point (d (C.owner (visit a m)))) (point (d x)) (point (d (C.owner a)))

theorem short_side (hn : NormalizedCover d upperRadius) (h16 : C.count=16) {a b : Fin C.count}
    (ab : a≠b) {x : Fin 28} (ha : VoronoiAdjacent d (C.owner a) x) (hb : VoronoiAdjacent d (C.owner b) x) :
    ∃ m,1≤m ∧ m≤4 ∧ (visit a m=b ∨ visit b m=a) := by
  let j:=(rotate h16 a).symm b
  let u:=j.val
  have uv : u<16:=j.isLt
  have hit : visit a u=b:=(visit_eq h16 a j).trans ((rotate h16 a).apply_symm_apply _)
  have ret : visit b (16-u)=a:=by rw [←hit,visits,Nat.add_sub_of_le uv.le,DiskCovering.N28.Lower.B16.OwnerCaps.back h16]
  by_cases left : u≤4
  · refine ⟨u,?_,left,Or.inl hit⟩
    by_contra! h
    rw [show u=0 by omega] at hit
    exact ab hit
  by_cases right : 16-u≤4
  · exact ⟨16-u,by omega,right,Or.inr ret⟩
  have gap11 (v : Fin C.count) (m : Nat) (sz : m≤11) : turn v m≤11*DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap := by
    have h : turn v m≤m*DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap:=(Finset.sum_le_sum (fun k _=>(gap hn (visit v k)).2)).trans_eq (by simp)
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (by unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap;positivity))
  have α:=gap11 a u (by omega)
  have β:=gap11 b (16-u) (by omega)
  have full:=(splits a u (16-u)).2
  rw [Nat.add_sub_of_le uv.le,hit,turn_all16 hn h16] at full
  obtain ⟨w,at'⟩:=phase hn a
  have p:=at' 0
  simp only [visit,Function.iterate_zero_apply,turn,Finset.range_zero,Finset.sum_empty,add_zero] at p
  have q:=at' u
  rw [hit] at q
  have span : turn a u∈Set.Icc (5/4:ℝ) (2*Real.pi-5/4):=by
    unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap at α β
    constructor <;> linarith only [α,β,full,Real.pi_gt_d6]
  have far:=Geometry.Wheel.PolarChordDistance.sqDist_gt_of_radial_sum p q (eta:=turn a u) (congrArg Real.cos (by ring))
    (r:=2) (by norm_num) (H:=343/100) (by norm_num) (by linarith only [posrad hn a,posrad hn b])
    (angleMin:=5/4) (by norm_num) (by linarith only [Real.pi_gt_three]) span
    (by have sn:=Real.sin_ge_sub_cube (show (0:ℝ)≤5/8 by norm_num); norm_num at sn ⊢;linarith only [sn])
  have cap:=(lens (Minimality.ThreeChain.scaled_adjacent hn ha) (Minimality.ThreeChain.scaled_adjacent hn hb)).1
  linarith only [cap,far]

theorem outside_three (hn : NormalizedCover d upperRadius) (h16 : C.count=16) (a : Fin C.count)
    (x : Fin 28) (m : Nat) (lo : 1≤m) (hi : m≤3)
    (h : VoronoiAdjacent d (C.owner a) x) (h' : VoronoiAdjacent d (C.owner (visit a m)) x) :
    30*Minimality.OwnerEdgeTax.A<outside a m x := by
  let b:=visit a m
  have p:=Minimality.ThreeChain.scaled_adjacent hn h;have q:=Minimality.ThreeChain.scaled_adjacent hn h'
  have cut : faceArea (point (d (C.owner b))) (point (d x)) (point (d (C.owner a)))≤2:=by
    simpa using B15.CapFaces.two_piece 0 p (by rw [sqDist_swap];exact q)
  have init (i : Fin C.count) : (r 0:ℝ)≤rad C i:=
    (show (r 0:ℝ)≤r (radiusCell hn i) by exact_mod_cast (unanchored _).2).trans (cell_for C hn i).choose_spec.1
  have size : turn a m≤(shortLimit m:ℝ):=by
    unfold shortLimit;push_cast
    refine le_min (short hn a (by omega) x p q) ?_
    have bound : turn a m≤m*DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap:=(Finset.sum_le_sum (fun k _=>(gap hn (visit a k)).2)).trans_eq (by simp)
    exact bound.trans (mul_le_mul_of_nonneg_left (by unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap;linarith only [Real.pi_lt_d6]) (by positivity))
  have s:=segment hn b (16-m) 3 (by change 16-m≤15;omega)
  rw [(unanchored _).1,(unanchored _).1] at s
  change (lb 3 (16-m):ℝ)≤(0:ℚ)+fee b (16-m)-11*turn b (16-m)+(0:ℚ) at s
  obtain ⟨u,at'⟩:=phase hn a
  have start:=at' 0
  simp only [visit,Function.iterate_zero_apply,turn,Finset.range_zero,Finset.sum_empty,add_zero] at start
  have eq:=congrArg (·/2) (pair_polar start (at' m)).1
  change edge a m=rad C a*rad C b*Real.sin (turn a m)/2 at eq
  have low : 0≤turn a m:=Finset.sum_nonneg (fun j _=>(gap hn _).1)
  have val:=DiskCovering.N28.Lower.B16.OwnerCaps.term 11 (shortLimit m) (init a) (init b) low size (show turn a m≤Real.pi by linarith only [short hn a (by omega) x p q,Real.pi_gt_three])
  rw [←eq] at val
  have full:=(splits a m (16-m)).2
  rw [Nat.add_sub_of_le (by omega),turn_all16 hn h16] at full
  have floor : 30*(upperA:ℝ)<(lb 3 (16-m):ℝ)+(energy 0 0 (shortLimit m) 11:ℝ)+22*(3141592/10^6)-2:=by
    have h := (Rat.cast_lt (K := ℝ)).2 (final_cap m lo hi)
    push_cast at h
    exact h
  norm_num only [Rat.cast_zero,Rat.cast_ofNat] at s val
  change 30*Minimality.OwnerEdgeTax.A<fee b (16-m)+edge a m-faceArea _ _ _
  change 2*Real.pi=turn a m+turn b (16-m) at full
  linarith only [floor,cut,s,val,full,Real.pi_gt_d6,OwnerCaps.Radial.A_hi]

theorem outside_four (hn : NormalizedCover d upperRadius) (h16 : C.count=16) (a : Fin C.count)
    (x : Fin 28) (h : VoronoiAdjacent d (C.owner a) x) (h' : VoronoiAdjacent d (C.owner (visit a 4)) x) :
    34*Minimality.OwnerEdgeTax.A<outside a 4 x := by
  let e:=rotate h16 a
  have z : e 0=a:=rotate_zero h16 a
  have four : e 4=visit a 4 :=(visit_eq h16 a 4).symm
  have cut:=cut_cost hn h16 a (point (d x)) (by rw [rotate_zero];exact Minimality.ThreeChain.scaled_adjacent hn h)
    (by rw [←visit_eq h16 a (4:Fin 16)];exact Minimality.ThreeChain.scaled_adjacent hn h')
  have whole : (∑i,ownerCost C (e i))=fee a 16 := by
    rw [fee,←Fin.sum_univ_eq_sum_range];simp only [visit_eq h16 a,e]
  have init : head4 (fun i=>ownerCost C (e i))=fee a 4 := by
    simp only [fee,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,head4]
    rw [show visit a 0=e 0 from visit_eq h16 a 0,show visit a 1=e 1 from visit_eq h16 a 1,
      show visit a 2=e 2 from visit_eq h16 a 2,show visit a 3=e 3 from visit_eq h16 a 3]
  have all := (split16 (fun i=>ownerCost C (e i))).symm.trans whole
  rw [init] at all
  have split := (splits a 4 12).1
  have p (v w y : Point) : faceArea v w y=faceArea w y v:=by unfold faceArea;ring
  dsimp only at cut
  rw [rotate_zero,←visit_eq h16 a (4:Fin 16),p] at cut
  change 34*Minimality.OwnerEdgeTax.A<fee (visit a 4) 12+edge a 4-_
  dsimp only [e] at all
  have index : ((4 : Fin 16) : Nat) = 4 := rfl
  rw [index] at cut
  have split : fee a 16 = fee a 4 + fee (visit a 4) 12 := split
  have costs : out (fun i => ownerCost C (rotate h16 a i)) = fee (visit a 4) 12 :=
    add_left_cancel (all.trans split)
  rw [costs] at cut
  unfold edge
  linarith only [cut]

end
end DiskCovering.N28.Lower.B16.LowDegree.Exterior
