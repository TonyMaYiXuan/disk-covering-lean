module

public import DiskCovering.N24.Lower.B15.Rings.Angles
public import DiskCovering.N24.Lower.B15.Rings.Phase.Network

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Phase.PhaseDomain
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.Rings.Phase.PhaseAffine DiskCovering.Exact.Interval.AffineBound DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

def entry (x : Axis → ℝ) (k : ℕ) : ℝ := if h : k<14 then x ⟨k,h⟩ else 0
def gap (x : Axis → ℝ) (k : ℕ) : ℝ :=
  entry x k-(if k=0 then 0 else entry x (k-1))+(if k=14 then 1 else 0)

private theorem basis_sum (x : Axis → ℝ) (k : ℕ) :
    (∑ i,(basis k i:ℝ)*x i)=entry x k := by
  by_cases h : k<14
  · simp [basis,entry,h,apply_ite,ite_mul]
  · simp [basis,entry,h]

private theorem gap_sum (x : Axis → ℝ) (k : ℕ) :
    DiskCovering.Exact.Interval.AffineBound.dot (fun i => (gapTerm k i:ℝ)) x = gap x k-(if k=14 then 1 else 0) := by
  by_cases h : k=0
  · simp [h,gapTerm,gap,DiskCovering.Exact.Interval.AffineBound.dot,basis_sum]
  · simp only [gapTerm,h,ite_false,Rat.cast_sub,DiskCovering.Exact.Interval.AffineBound.dot,sub_mul,Finset.sum_sub_distrib,
      basis_sum,gap,add_sub_cancel_right]

def Projected (c : Cell) (x : Axis → ℝ) : Prop :=
  ∀ k : Plane, let a:=channel c k
    (a.lower:ℝ)≤DiskCovering.Exact.Interval.AffineBound.dot (fun i => (a.direction.getD i.val 0:ℝ)) x ∧
      DiskCovering.Exact.Interval.AffineBound.dot (fun i => (a.direction.getD i.val 0:ℝ)) x≤a.upper

private theorem neg_dot (x : Axis → ℝ) (g : Axis → ℚ) :
    DiskCovering.Exact.Interval.AffineBound.dot (fun i => ((-g i:ℚ):ℝ)) x = -DiskCovering.Exact.Interval.AffineBound.dot (fun i => (g i:ℝ)) x := by
  simp [DiskCovering.Exact.Interval.AffineBound.dot,neg_mul,Finset.sum_neg_distrib]

theorem system_of_gaps (c : Cell) (x : Axis → ℝ)
    (hbox : ∀ i, x i∈Set.Icc (0:ℝ) 1)
    (hg : ∀ k : Fin 15, gap x k.val ∈Set.Icc (0:ℝ) (9861/125000))
    (hp : Projected c x) : (sys c).Holds x := by
  refine ⟨fun i => by simpa [sys,DiskCovering.Exact.Interval.Contains] using hbox i,?_⟩
  intro j
  by_cases h : j.val<30
  · let k : Fin 15 := ⟨j.val/2,by omega⟩
    have H := hg k
    have G := gap_sum x k.val
    by_cases even : j.val%2=0
    · simp only [sys,h,ite_true,even,one_mul,Rat.cast_neg]
      change -((if k.val=14 then 1 else 0:ℚ):ℝ)≤_
      rw [G]
      split_ifs at * <;> norm_num at * <;> linarith [H.1]
    · simp only [sys,h,ite_true,even,ite_false,neg_one_mul,neg_dot]
      rw [G]
      by_cases last : k.val=14 <;> simp [k] at last <;>
        simp [k,last] at H ⊢ <;> linarith [H.2]
  · let k : Plane := ⟨(j.val-30)/2,by have := j.isLt; omega⟩
    obtain ⟨lo,hi⟩ := hp k
    by_cases even : j.val%2=0
    · simpa only [sys,h,ite_false,even,ite_true,one_mul] using lo
    · have upper := neg_le_neg hi
      rw [←neg_dot] at upper
      simpa only [sys, h, ite_false, even, neg_one_mul, Rat.cast_neg] using upper

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {hb : D.B=15} {fs : List ℕ}
variable (P : Placed D hb fs)

def x (i : Axis) := DiskCovering.N24.Lower.B15.Rings.angle P (i.val+1)-DiskCovering.N24.Lower.B15.Rings.angle P 0

theorem coord_box (i : Axis) : x P i∈Set.Icc (0:ℝ) 1 :=
  turn_range P 0 i.succ (by change 0 < i.val + 1; omega)

theorem original_gap (k : Fin 15) : gap (x P) k.val=DiskCovering.N24.Lower.B15.Rings.angle P (k.val+1)-DiskCovering.N24.Lower.B15.Rings.angle P k.val := by
  fin_cases k <;> norm_num [gap,entry,x,complete_turn]
  ring

theorem physical_system (c : Cell) (hu : D.rho≤comparisonRadius)
    (hp : Projected c (x P)) : (sys c).Holds (x P) := by
  apply system_of_gaps c _ (coord_box P) _ hp
  intro k
  rw [original_gap]
  convert angle_bounds P hu k.val using 1
  norm_num

end
end DiskCovering.N24.Lower.B15.Rings.Phase.PhaseDomain
