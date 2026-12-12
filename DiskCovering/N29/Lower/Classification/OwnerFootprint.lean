module

public import DiskCovering.N29.Lower.Classification.PositiveOwnerCount

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (length length_sq sqNorm unitDisk_iff)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open scoped Classical BigOperators
noncomputable section

namespace TenInnerRadial

def beta (R t : ℝ) := Geometry.Circle.CircleDiskCapacity.width R 1 t * Real.pi

end TenInnerRadial

namespace EightPrice
open DiskCovering.N29.Lower.Classification.TenInnerRadial

def radialAt {n : ℕ} (R : ℚ) (d : Fin n→Point) (i : Fin n) := (R:ℝ)*length (d i)
def footprintAt {n : ℕ} (R : ℚ) (d : Fin n→Point) (i : Fin n) := beta R (radialAt R d i)

theorem owner_domain_at {R : ℚ} (hq : 0≤(R:ℝ)) {n : ℕ} {d : Fin n → Point} {r : ℝ}
    (M : CappedMinimum 29 n r d) (hqr : (R:ℝ)*r ≤ 1)
    {i : Fin n} (hi : i ∈ positiveOwners d) : (R:ℝ)-1 ≤ radialAt R d i ∧ radialAt R d i ≤ R := by
  have hf := DiskCovering.N29.Lower.Classification.NineDisk.far M.covering.1 i (positive_subset_touch M hi)
  have h := mul_le_mul_of_nonneg_left hf hq
  have hl : length (d i) ≤ 1 := by nlinarith [length_sq (d i),(unitDisk_iff _).mp (M.inside i)]
  exact ⟨by dsimp [radialAt]; linarith only [h,hqr],by simpa [radialAt] using mul_le_mul_of_nonneg_left hl hq⟩

theorem target_sum_at {R : ℚ} (hq : 1<(R:ℝ)) {n : ℕ} {d : Fin n → Point} {r : ℝ} (M : CappedMinimum 29 n r d)
    (hqr : (R:ℝ)*r ≤ 1) :
    Real.pi ≤ ∑ i ∈ positiveOwners d,footprintAt R d i := by
  let O := positiveOwners d
  have pos : 0 < (R:ℝ) := lt_trans zero_lt_one hq
  have hr : r ≤ 1/(R:ℝ) := (le_div_iff₀ pos).mpr (by simpa only [mul_comm] using hqr)
  have hp (i : O) : 0 < length (d i.val) := by
    have h := DiskCovering.N29.Lower.Classification.NineDisk.far M.covering.1 i.val (positive_subset_touch M i.property)
    have upper : 1/(R:ℝ)<1 := (div_lt_one pos).mpr hq
    linarith only [h,hr,upper]
  have hw := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths (fun i : O => d i.val) 1 (1/(R:ℝ))
    zero_lt_one hp (by
      intro p h
      have hu : sqNorm p=1 := by simpa using h
      obtain ⟨i,hi,hh⟩ := positive_owner_at_boundary M ⟨p,hu⟩
      exact ⟨⟨i,hi⟩,(cell_distance_le M.covering ⟨(unitDisk_iff _).mpr hu.le,hh⟩).trans
        (pow_le_pow_left₀ M.covering.1 hr 2)⟩)
  have he (i : O) : Geometry.Circle.CircleDiskCapacity.width 1 (1/(R:ℝ)) (length (d i.val)) =
      footprintAt R d i.val/Real.pi := by
    unfold footprintAt beta radialAt
    rw [mul_div_cancel_right₀ _ Real.pi_ne_zero]
    unfold Geometry.Circle.CircleDiskCapacity.width
    congr 2
    field_simp [pos.ne',(hp i).ne']
  simp only [he,← Finset.sum_div] at hw
  rw [← Finset.sum_coe_sort]
  simpa only [one_mul] using (le_div_iff₀ Real.pi_pos).mp hw

end EightPrice
end
end DiskCovering.N29.Lower.Classification
