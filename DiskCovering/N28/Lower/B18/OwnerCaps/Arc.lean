module

public import DiskCovering.N28.Lower.B18.OneEar.AllFans
public import DiskCovering.N28.Lower.Minimality.CapEuler

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OwnerCaps
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax B16.OwnerCaps.RadialChain Classification.EarFanLedger
open Geometry.Radial.BoundaryCenterWinding Classification.OwnerJensen
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}

theorem all_turn (hn : NormalizedCover d upperRadius) (h18 : C.count=18) (a : Fin C.count) :
    turn a 18=2*Real.pi :=by
  unfold turn
  rw [←Fin.sum_univ_eq_sum_range]
  simp_rw [OneEar.Subfan.visit_eq h18 a]
  rw [(DiskCovering.N28.Lower.B18.FourFan.rotate h18 a).sum_comp]
  simp only [delta, ← Finset.mul_sum]
  have winding : (∑ i, edgeTurn C i) = 1 :=
    boundary_centers_turn_one C hn (by norm_num [upperRadius, upperRadiusQ])
  rw [winding, mul_one]

theorem split_turn (a : Fin C.count) (m n : Nat) :
    turn a (m+n)=turn a m+turn (visit a m) n :=by
  unfold turn; rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [visit]
  rw [Nat.add_comm m i,Function.iterate_add_apply]

theorem return_to_start (h18 : C.count=18) (a : Fin C.count) : visit a 18=a :=by
  have e : visit a 17 = DiskCovering.N28.Lower.B18.FourFan.rotate h18 a (17 : Fin 18) :=
    OneEar.Subfan.visit_eq h18 a (17 : Fin 18)
  rw [show visit a 18=C.next (visit a 17) from visit_succ a 17,e,DiskCovering.N28.Lower.B18.FourFan.rotated_next]
  exact DiskCovering.N28.Lower.B18.FourFan.rotate_zero h18 a

theorem to_endpoint (h18 : C.count=18) (a b : Fin C.count) :
    ∃ n<18,visit a n=b :=by
  let j:=(DiskCovering.N28.Lower.B18.FourFan.rotate h18 a).symm b
  exact ⟨j.val,j.isLt,(OneEar.Subfan.visit_eq h18 a j).trans (Equiv.apply_symm_apply _ _)⟩

theorem short_turn (hn : NormalizedCover d upperRadius) {a : Fin C.count} {n : Nat}
    (pi : turn a n≤Real.pi) (adj : VoronoiAdjacent d (C.owner a) (C.owner (visit a n))) :
    turn a n≤3/5 :=by
  have near:=Minimality.ThreeChain.scaled_adjacent hn adj
  obtain ⟨u,eq⟩:=B16.OwnerCaps.RadialChain.phase hn a
  have l:=eq 0
  simp only [visit,Function.iterate_zero_apply,turn,Finset.range_zero,Finset.sum_empty,add_zero] at l
  by_contra! large
  have far:=Geometry.Wheel.PolarChordDistance.sqDist_gt_of_radial_sum l (eq n) (eta:=turn a n) (congrArg Real.cos (by ring)) (r:=1)
    (by norm_num) (H:=343/100) (by norm_num) (by linarith only [B16.OwnerCaps.Radial.posrad hn a,B16.OwnerCaps.Radial.posrad hn (visit a n)])
    (angleMin:=3/5) (by norm_num) (by linarith [Real.pi_gt_three]) ⟨large.le,by linarith [pi,Real.pi_gt_three]⟩
    (by have sn:=Real.sin_ge_sub_cube (show (0:ℝ)≤3/10 by norm_num); norm_num at sn ⊢; linarith only [sn])
  linarith only [far,near]

/-- Choose the smaller angular arc in the actual increasing owner cycle.
The complementary footprint estimate bounds its number of edges. -/
theorem choose (hn : NormalizedCover d upperRadius) (h18 : C.count=18) {a b : Fin C.count}
    (adj : VoronoiAdjacent d (C.owner a) (C.owner b)) :
    (∃ n,0<n ∧ n≤5 ∧ visit a n=b ∧ turn a n≤3/5) ∨
    (∃ n,0<n ∧ n≤5 ∧ visit b n=a ∧ turn b n≤3/5) :=by
  obtain ⟨n,len,at'⟩:=to_endpoint h18 a b
  have pos : 0<n:=by
    by_contra! none
    have eq:n=0:=by omega
    subst n
    exact adj.1 (congrArg C.owner at')
  let k:=18-n
  have sum:n+k=18:=by dsimp [k]; omega
  have back:visit b k=a :=by
    rw [←at']; unfold visit
    rw [←Function.iterate_add_apply,Nat.add_comm k n,sum]
    exact return_to_start h18 a
  have full:=all_turn hn h18 a
  rw [←sum,split_turn,at'] at full
  have bound (x : Fin C.count) (m : Nat) : turn x m≤m*DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap :=
    (Finset.sum_le_sum (s:=Finset.range m) (fun j _=>(gap hn (visit x j)).2)).trans_eq (by simp)
  have few {j : Nat} (cost : 2*Real.pi-3/5≤j*DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap) : 13≤j :=by
    by_contra! low
    have z:(j:ℝ)≤12:=by exact_mod_cast (show j≤12 by omega)
    have p:0≤DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap:=by unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap; positivity
    have c:=mul_le_mul_of_nonneg_right z p
    unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap at cost c
    linarith only [c,cost,Real.pi_gt_three]
  by_cases small:turn a n≤Real.pi
  · have x:=short_turn hn small (at'.symm ▸ adj)
    have k13:=few (j:=k) (by linarith only [full,x,bound b k])
    exact Or.inl ⟨n,pos,by omega,at',x⟩
  · have x:=short_turn hn (show turn b k≤Real.pi by linarith only [full,le_of_not_ge small]) (back.symm ▸ adj.symm)
    have n13:=few (j:=n) (by linarith only [full,x,bound a n])
    exact Or.inr ⟨k,by omega,by omega,back,x⟩

theorem cut_price (hn : NormalizedCover d upperRadius) (a : Fin C.count) (n : Nat)
    (small : turn a n≤3/5) :
    (389/50:ℝ)*turn a n-7/5≤cross (node a 0) (node a n)/2 :=by
  let x:=turn a n
  obtain ⟨u,eq⟩:=B16.OwnerCaps.RadialChain.phase hn a
  have l:=eq 0
  simp only [visit,Function.iterate_zero_apply,turn,Finset.range_zero,Finset.sum_empty,add_zero] at l
  have cross':=(B16.OwnerCaps.Radial.pair_polar l (eq n)).1
  have x0:0≤x:=Finset.sum_nonneg (fun i _=>(gap hn _).1)
  have pos :=Real.sin_nonneg_of_mem_Icc ⟨x0,by linarith only [small,Real.pi_gt_three]⟩
  have prod:=mul_le_mul (B16.OwnerCaps.Radial.posrad hn a) (B16.OwnerCaps.Radial.posrad hn (visit a n)) (by norm_num) (by linarith only [B16.OwnerCaps.Radial.posrad hn a])
  have g:=mul_le_mul_of_nonneg_right prod pos
  have cube : x^3≤(3/5)^2*x :=by
    have q:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x0 small 2) x0
    linarith only [q]
  change cross (node a 0) (node a n)=_*Real.sin x at cross'
  linarith only [cross',g,Real.sin_ge_sub_cube x0,cube,small]
end
end DiskCovering.N28.Lower.B18.OwnerCaps
