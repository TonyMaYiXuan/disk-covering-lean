module

public import DiskCovering.N28.Lower.Energy.AnchorGaps
public import DiskCovering.N28.Lower.B16.OwnerCaps.RadialGeometry

@[expose] public section

namespace DiskCovering.N28.Lower.B16.OwnerCaps.RadialChain
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length vsmul)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral DiskCovering.N28.Lower.Classification.OwnerJensen
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open DiskCovering.N28.Lower.B16.OwnerCaps.Radial Geometry.Radial.BoundaryCenterWinding Geometry.Wheel.PolarChordDistance Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open scoped BigOperators Classical

noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d}

def visit (a : Fin C.count) (j : Nat) := C.next^[j] a
def turn (a : Fin C.count) (k : Nat) := ∑i∈Finset.range k,delta C (visit a i)

theorem visit_succ (a : Fin C.count) (n : Nat) : visit a (n+1)=C.next (visit a n) := Function.iterate_succ_apply' _ _ _
theorem turn_succ (a : Fin C.count) (n : Nat) : turn a (n+1)=turn a n+delta C (visit a n) := Finset.sum_range_succ _ _

theorem gap (hn : NormalizedCover d upperRadius) (i : Fin C.count) :
    0≤delta C i ∧ delta C i≤DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap := by
  have h:=edge_domain C hn (by norm_num [upperRadius,upperRadiusQ]) (by norm_num [upperRadius,upperRadiusQ]) i
  have hi:edgeTurn C i≤Real.arcsin upperRadius/Real.pi:=h.2
  have g:= (le_div_iff₀ Real.pi_pos).mp hi
  have cap:=DiskCovering.N28.Lower.Energy.Area.AnchorGaps.footprint_le_gapCap
  change 2*Real.arcsin upperRadius≤_ at cap
  change 0≤2*Real.pi*edgeTurn C i ∧ 2*Real.pi*edgeTurn C i≤_
  exact ⟨mul_nonneg (by positivity) h.1,by linarith only [g,cap]⟩

theorem phase (hn : NormalizedCover d upperRadius) (a : Fin C.count) :
    ∃ u : ℝ, ∀ j,point (d (C.owner (visit a j)))=
      polarPoint (rad C (visit a j)) (u+turn a j) := by
  have pos (i) := (owner_bounds C hn (by norm_num [upperRadius,upperRadiusQ])
    (by norm_num [upperRadius,upperRadiusQ]) i).1
  let p (n):=d (C.owner (visit a n))
  obtain ⟨u,_,hu⟩:=Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (pos a)
  have at_phase (n : ℕ) : p n=polarPoint (length (p n)) (u+turn a n) := by
    induction n with
    | zero => simpa [p,visit,turn] using hu
    | succ n ih =>
      have h:=Geometry.Basic.SignedAngle.second_endpoint_phase (q:=p (n+1)) (pos (visit a n)) ih
      have hv : Geometry.Basic.SignedAngle.value (p n) (p (n+1))=delta C (visit a n) := by
        simp only [p,visit_succ]
        dsimp [delta,edgeTurn,Geometry.Basic.SignedAngle.turn]; field_simp [Real.pi_ne_zero]
      change p (n+1) = polarPoint (length (p (n+1)))
        ((u + turn a n) + Geometry.Basic.SignedAngle.value (p n) (p (n+1))) at h
      rw [hv] at h
      simpa only [turn_succ,add_assoc] using h
  refine ⟨u,?_⟩
  intro j
  change vsmul upperRadius⁻¹ (p j)=_
  conv_lhs => rw [at_phase j]
  unfold rad; dsimp [polarPoint,vsmul,p]; apply Prod.ext <;> ring

theorem short (hn : NormalizedCover d upperRadius) (a : Fin C.count) {n : Nat} (ns : n≤6) (x : Fin 28)
    (left : sqDist (point (d (C.owner a))) (point (d x))≤4)
    (right : sqDist (point (d (C.owner (visit a n)))) (point (d x))≤4) : turn a n≤5/4 := by
  have bound : turn a n≤n*DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap := by
    unfold turn
    exact (Finset.sum_le_sum (fun i _ => (gap hn (visit a i)).2)).trans_eq (by simp)
  have cap : DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap<1/2 := by unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap; linarith only [Real.pi_lt_d2]
  have nn:(0:ℝ)≤n := by positivity
  have n6:(n:ℝ)≤6 := by exact_mod_cast ns
  have mid:turn a n≤Real.pi := by linarith only [bound,mul_le_mul_of_nonneg_left cap.le nn,n6,Real.pi_gt_three]
  obtain ⟨u,at'⟩:=phase hn a
  have p0:=at' 0
  simp only [visit,Function.iterate_zero_apply,turn,Finset.range_zero,Finset.sum_empty,add_zero] at p0
  have p1:=at' n
  by_contra! h
  have far:=Geometry.Wheel.PolarChordDistance.sqDist_gt_of_radial_sum p0 p1 (eta:=turn a n) (congrArg Real.cos (by ring)) (r:=2)
    (by norm_num) (H:=343/100) (by norm_num) (by linarith only [posrad hn a,posrad hn (visit a n)]) (angleMin:=5/4)
    (by norm_num) (by linarith [Real.pi_gt_three]) ⟨h.le,by linarith only [mid,Real.pi_gt_three]⟩
    (by have sn:=Real.sin_ge_sub_cube (show (0:ℝ)≤5/8 by norm_num); norm_num at sn ⊢; linarith only [sn])
  have upper:=(lens left right).1
  linarith only [far,upper]

end
end DiskCovering.N28.Lower.B16.OwnerCaps.RadialChain
