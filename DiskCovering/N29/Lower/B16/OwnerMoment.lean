module

public import DiskCovering.N29.Lower.B16.OwnerMomentData
public import DiskCovering.N29.Lower.Classification.OwnerFootprint
public import DiskCovering.N29.Lower.Classification.RadialGrid

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenMoment
open DiskCovering.N29.Lower.Classification (CappedMinimum positiveOwners)
open Geometry.Basic (length_sq sqNorm)
open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.Classification.EightPrice
open scoped BigOperators Classical
noncomputable section
theorem local_upper {v : ℝ} (lo : (q:ℝ)-1≤v) (hi : v≤(q:ℝ)) :
    beta (q:ℝ) v≤(intercept:ℝ)+(slope:ℝ)*v^2 := by
  obtain ⟨k,hk,L,H⟩ := DiskCovering.N29.Lower.Classification.RadialGrid.exists_cell 1023 (z:=1024*(v-((q:ℝ)-1)))
    (by linarith only [lo]) (by norm_num; linarith only [hi])
  let j : Fin 1024 := ⟨k,by omega⟩
  have inside : Contains (cell j) v := by
    constructor <;> dsimp only [cell,j] <;> push_cast <;> linarith only [L,H]
  obtain ⟨valid,fee⟩ := Bool.and_eq_true_iff.mp (all_cells j)
  have a := (angleRow (cell j) q).sound valid inside
  have price : ((angleRow (cell j) q).upper:ℝ)-(slope:ℝ)*((cell j).lo:ℝ)^2≤ intercept := by
    exact_mod_cast of_decide_eq_true fee
  have pos : (0:ℝ)≤(cell j).lo := by norm_num [cell,q]; positivity
  have sq := pow_le_pow_left₀ pos inside.1 2
  norm_num [slope] at price ⊢
  linarith only [a,price,sq]

/-- All genuine outer footprints of the same competitor pay their
individual squared-norm bounds on the original 1024-cell radius mesh. -/
theorem actual {n : ℕ} {r : ℝ} {d : Fin n→Point}
    (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=16) :
    248/(q:ℝ)^2 ≤ ∑ i∈positiveOwners d,sqNorm (d i) := by
  have q0 : (0:ℝ)≤q := by norm_num [q]
  have qr : (q:ℝ)*r≤1 := (mul_le_mul_of_nonneg_left hu q0).trans (by norm_num [q,Root.cap])
  have pi := target_sum_at (R:=q) (by norm_num [q]) M qr
  have each (i) (h : i∈positiveOwners d) : footprintAt q d i≤
      (intercept:ℝ)+((slope:ℝ)*(q:ℝ)^2)*sqNorm (d i) := by
    obtain ⟨l,u⟩ := owner_domain_at q0 M qr h
    have fee := local_upper l u
    simpa only [footprintAt,radialAt,mul_pow,length_sq,mul_assoc] using fee
  have all := Finset.sum_le_sum (s:=positiveOwners d) each
  rw [Finset.sum_add_distrib,Finset.sum_const,←Finset.mul_sum,hb] at all
  have gap := pi.trans all
  norm_num [intercept,slope,q] at gap ⊢
  linarith only [gap,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.B16.Classification.SixteenMoment
