module

public import DiskCovering.N28.Lower.B16.OwnerCaps.Price
public import DiskCovering.N28.Lower.Classification.OwnerEarPairs

@[expose] public section

namespace DiskCovering.N28.Lower.B16.OwnerCaps
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral DiskCovering.N28.Lower.Classification.OwnerEarPairs DiskCovering.N28.Lower.B16.OwnerCaps.RadialChain
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax DiskCovering.N28.Lower.B16.OwnerCaps.Radial
open LowDegree.FourStep
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}

theorem near (hn : NormalizedCover d upperRadius) (h16 : C.count=16) (f : VoronoiFace d)
    (a b : Fin C.count) (ne : a≠b) (ha : C.owner a∈f.val) (hb : C.owner b∈f.val) : Near C a b := by
  let j:=(rotate h16 a).symm b
  let u:=j.val
  have uv : u<16:=j.isLt
  have hit : visit a u=b:=(visit_eq h16 a j).trans ((rotate h16 a).apply_symm_apply _)
  have close : sqDist (point (d (C.owner a))) (point (d (C.owner b)))≤4:=Minimality.TwoSideCapacity.scaled_side hn ha hb
  have ret : visit b (16-u)=a:=by rw [←hit,visits,Nat.add_sub_of_le uv.le,back h16]
  have small (p q : Fin C.count) (w : Nat) (hw : w≤2) (hp : visit p w=q) (neq : p≠q) :
      q=C.next p ∨ q=C.next (C.next p) := by
    interval_cases w
    · exact (neq hp).elim
    · exact Or.inl hp.symm
    · exact Or.inr hp.symm
  by_cases left:u≤2
  · exact (small a b u left hit ne).elim Or.inl (fun h=>Or.inr (Or.inr (Or.inl h)))
  by_cases right:16-u≤2
  · exact (small b a (16-u) right ret ne.symm).elim (fun h=>Or.inr (Or.inl h)) (fun h=>Or.inr (Or.inr (Or.inr h)))
  by_cases l:u=3
  · rw [l] at hit
    exact (three hn h16 a (by rwa [hit])).elim
  by_cases r:16-u=3
  · rw [r] at ret
    exact (three hn h16 b (by rwa [ret,sqDist_swap])).elim
  have gap12 (x : Fin C.count) (n : Nat) (sz : n≤12) : turn x n≤12*DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap := by
    have h : turn x n≤n*DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap:=(Finset.sum_le_sum (fun j _=>(gap hn (visit x j)).2)).trans_eq (by simp)
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (by unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap;positivity))
  have α:=gap12 a u (by omega)
  have β:=gap12 b (16-u) (by omega)
  have full:=(splits a u (16-u)).2
  rw [Nat.add_sub_of_le uv.le,hit,turn_all16 hn h16] at full
  obtain ⟨w,at'⟩:=phase hn a
  have p:=at' 0
  simp only [visit,Function.iterate_zero_apply,turn,Finset.range_zero,Finset.sum_empty,add_zero] at p
  have q:=at' u;rw [hit] at q
  have span : 3/5≤turn a u ∧ turn a u≤2*Real.pi-3/5:=by
    unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap at α β
    constructor <;> linarith only [α,β,full,Real.pi_gt_d2]
  have far:=Geometry.Wheel.PolarChordDistance.sqDist_gt_of_radial_sum p q (eta:=turn a u) (congrArg Real.cos (by ring))
    (r:=1) (by norm_num) (H:=343/100) (by norm_num) (by linarith only [posrad hn a,posrad hn b])
    (angleMin:=3/5) (by norm_num) (by linarith only [Real.pi_gt_three]) span
    (by have sn:=Real.sin_ge_sub_cube (show 0≤(3/5:ℝ)/2 by norm_num);linarith only [sn])
  linarith only [far,close]

private theorem refund (f : OwnerFace d) (a : Fin C.count) (real : Consecutive C f a) :
    value f.val=fee a 2-edge a 2 := by
  change Minimality.TwoSideCapacity.Corner f.val _ _ _ at real
  simp only [value,real.area,fee,edge,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    zero_add,visit,Function.iterate_succ_apply',Function.iterate_zero_apply,ownerCost,scale_cross]
  dsimp [cross];ring

theorem at_most_one (hn : NormalizedCover d upperRadius) (h16 : C.count=16) :
    Fintype.card (OwnerFace d)≤1 := by
  by_contra! mult
  have cuts (f : OwnerFace d) : ∃a,Consecutive C f a:=consecutive hn (by norm_num [upperRadius,upperRadiusQ])
    (Or.inl h16) f (near hn h16 f.val)
  obtain ⟨a,t,f,g,fg,lo,hi,F,G⟩:=pair hn (by omega) cuts
  let j:=t-2
  have stop : 2+j=t:=by dsimp [j];omega
  have lim : j≤12:=by dsimp [j];omega
  let c:=visit a (2+j)
  have atC : c=C.next^[t] a:=by simp only [c,stop,visit]
  rw [←atC] at G
  have bound (x : OwnerFace d) (u : Fin C.count) (K : Consecutive C x u) :
      sqDist (point (d (C.owner u))) (point (d (C.owner (visit u 2))))≤4 := by
    apply Minimality.TwoSideCapacity.scaled_side (f:=x.val) hn
    · rw [K.vertices];simp
    · change C.owner (C.next (C.next u))∈x.val.val;rw [K.vertices];simp
  have bad:=two_price hn h16 a j lim (bound f a F) (bound g c G)
  let b:=visit a 2;let e:=visit c 2
  change 36*Minimality.OwnerEdgeTax.A<edge a 2+fee b j+edge c 2+fee e (12-j) at bad
  have s1:=(splits a 2 j).1;have s2:=(splits a (2+j) 2).1
  have s3:=(splits a (2+j+2) (12-j)).1
  rw [show 2+j+2+(12-j)=16 by omega,show visit a (2+j+2)=e from (visits a (2+j) 2).symm] at s3
  let faces:Fin 2 ↪ VoronoiFace d:=⟨![f.val,g.val],by
    intro i k h;fin_cases i <;> fin_cases k <;> first | rfl | exact (Subtype.val_injective.ne fg h).elim | exact (Subtype.val_injective.ne fg h.symm).elim⟩
  have cap:=excess hn faces
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,face_count16 hn h16,Fintype.card_fin,nsmul_eq_mul] at cap
  rw [Fin.sum_univ_two,←total_fee hn h16 a] at cap
  change fee a 16-38*Minimality.OwnerEdgeTax.A≤value f.val+value g.val-2*Minimality.OwnerEdgeTax.A at cap
  rw [refund f a F,refund g c G] at cap
  dsimp only [b,c,e] at *
  linarith only [bad,s1,s2,s3,cap]

end
end DiskCovering.N28.Lower.B16.OwnerCaps
