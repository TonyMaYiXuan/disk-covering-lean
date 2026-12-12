module

public import DiskCovering.N24.Lower.B16.OriginalWindows
public import DiskCovering.N24.Lower.B16.PhaseNetwork

@[expose] public section

namespace DiskCovering.N24.Lower.B16.PhaseDomain
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B16.PhaseAffine DiskCovering.Exact.Interval.AffineBound DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

def entry (x : Axis → ℝ) (k : ℕ) : ℝ := if h : k<15 then x ⟨k,h⟩ else 0
def gap (x : Axis → ℝ) (k : ℕ) : ℝ :=
  entry x k-(if k=0 then 0 else entry x (k-1))+(if k=15 then 1 else 0)

private theorem basis_sum (x : Axis → ℝ) (k : ℕ) :
    (∑ i,(basis k i:ℝ)*x i)=entry x k := by
  by_cases h : k<15
  · simp [basis,entry,h,apply_ite,ite_mul]
  · simp [basis,entry,h]

private theorem gap_sum (x : Axis → ℝ) (k : ℕ) :
    DiskCovering.Exact.Interval.AffineBound.dot (fun i => (gapTerm k i:ℝ)) x = gap x k-(if k=15 then 1 else 0) := by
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
    (hg : ∀ k : Fin 16, gap x k.val ∈Set.Icc (0:ℝ) (9861/125000))
    (hp : Projected c x) : (sys c).Holds x := by
  refine ⟨fun i => by simpa [sys,DiskCovering.Exact.Interval.Contains] using hbox i,?_⟩
  intro j
  by_cases h : j.val<32
  · let k : Fin 16 := ⟨j.val/2,by omega⟩
    have H := hg k
    have G := gap_sum x k.val
    by_cases even : j.val%2=0
    · simp only [sys,h,ite_true,even,one_mul,Rat.cast_neg]
      change -((if k.val=15 then 1 else 0:ℚ):ℝ)≤_
      rw [G]
      split_ifs at * <;> norm_num at * <;> linarith [H.1]
    · simp only [sys,h,ite_true,even,ite_false,neg_one_mul]
      rw [neg_dot, G]
      by_cases last : k.val=15 <;> simp [k] at last <;>
        simp [k,last] at H ⊢ <;> linarith [H.2]
  · let k : Plane := ⟨(j.val-32)/2,by have := j.isLt; omega⟩
    obtain ⟨lo,hi⟩ := hp k
    by_cases even : j.val%2=0
    · simpa only [sys,h,ite_false,even,ite_true,one_mul] using lo
    · simp only [sys,h,ite_false,even,neg_one_mul,Rat.cast_neg]
      simpa only [DiskCovering.Exact.Interval.AffineBound.dot, neg_mul, Finset.sum_neg_distrib] using neg_le_neg hi

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)

def x (i : Axis) := DiskCovering.N24.Lower.B16.PathExclusion.switchTurn D hb i.succ-DiskCovering.N24.Lower.B16.PathExclusion.switchTurn D hb 0

theorem coord_box (i : Axis) : x D hb i∈Set.Icc (0:ℝ) 1 :=
  DiskCovering.N24.Lower.B16.PathExclusion.switch_order D hb 0 i.succ (by apply Fin.lt_def.mpr; change 0 < i.val + 1; omega)

theorem original_gap (k : Fin 16) :
    gap (x D hb) k.val = (Energy.Analytic.RadialStrictVoronoiCover.arc D) (DiskCovering.N24.Lower.B16.PathExclusion.port D hb (finRotate 16 k)) := by
  have hnext : (k.val+1)%16=(finRotate 16 k).val := by fin_cases k <;> decide
  rw [←DiskCovering.N24.Lower.B16.PathExclusion.adjacent_switch_arc D hb k (finRotate 16 k) hnext]
  have hn (k : Fin 16) : finRotate 16 k = ⟨(k.val + 1) % 16, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val k)
  rw [hn]
  fin_cases k <;> norm_num [gap, entry, x]

theorem physical_system (c : Cell) (hu : D.rho≤comparisonRadius)
    (hp : Projected c (x D hb)) : (sys c).Holds (x D hb) := by
  apply system_of_gaps c _ (coord_box D hb) _ hp
  intro k
  rw [original_gap]
  exact ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le,DiskCovering.N24.Lower.B16.PathExclusion.original_gap_cap D hu _⟩

theorem empty_original (c : Cell) (ok : check c=true) (empty : c.empty=true)
    (hu : D.rho≤comparisonRadius) (hproj : Projected c (x D hb)) : False := by
  have h := DiskCovering.N24.Lower.B16.PhaseAffine.sound c ok (physical_system D hb c hu hproj)
    (E:=(comparisonQ:ℝ)^2) (by intro h; simp [h] at empty)
  exact lt_irrefl _ h

theorem refutes_original (c : Cell) (net : DiskCovering.N24.Lower.B16.PhaseNetwork.Net) (hc : check c=true)
    (hn : DiskCovering.N24.Lower.B16.PhaseNetwork.check net=true) (hu : D.rho≤comparisonRadius)
    (hp : Projected c (x D hb)) (z : DiskCovering.N24.Lower.B16.PhaseNetwork.V → Point)
    (ha : ∀ i,z (DiskCovering.N24.Lower.B16.PhaseNetwork.port i)=Energy.Graph.BoundaryResponse.circlePoint (DiskCovering.N24.Lower.B16.PathExclusion.switchTurn D hb i))
    (hr : ∀ i : Fin net.rods.size,sqDist (z (DiskCovering.N24.Lower.B16.PhaseNetwork.points net i).1)
        (z (DiskCovering.N24.Lower.B16.PhaseNetwork.points net i).2)≤D.rho^2)
    (ht : c.empty=false → support c (x D hb)≤DiskCovering.N24.Lower.B16.PhaseNetwork.boundaryEnergy net (DiskCovering.N24.Lower.B16.PathExclusion.switchTurn D hb)) :
    False := by
  have a := DiskCovering.N24.Lower.B16.PhaseAffine.sound c hc (physical_system D hb c hu hp) ht
  have b := DiskCovering.N24.Lower.B16.PhaseNetwork.sound net hn (sq_nonneg D.rho) _ z ha hr
  have hρ : D.rho^2≤(comparisonQ:ℝ)^2 := (sq_le_sq₀ D.radius_nonneg (by norm_num [comparisonQ])).mpr hu
  exact (not_lt_of_ge (b.trans hρ)) a

end
end DiskCovering.N24.Lower.B16.PhaseDomain
