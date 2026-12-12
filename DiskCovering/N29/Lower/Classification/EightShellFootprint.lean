module

public import DiskCovering.N29.Lower.Classification.OwnerFootprint
public import DiskCovering.N29.Lower.Classification.EightShellParameters
public import DiskCovering.N29.Lower.Classification.ShellPriceData

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.EightPrice
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators
noncomputable section

def radial {n : ℕ} (d : Fin n → Point) (i : Fin n) := (q:ℝ)*length (d i)
def footprint {n : ℕ} (d : Fin n → Point) (i : Fin n) := beta q (radial d i)

theorem owner_domain {n : ℕ} {d : Fin n → Point} {r : ℝ}
    (M : CappedMinimum 29 n r d) (hqr : (q:ℝ)*r ≤ 1)
    {i : Fin n} (hi : i ∈ positiveOwners d) : (q:ℝ)-1 ≤ radial d i ∧ radial d i ≤ q :=
  owner_domain_at (R:=q) (by norm_num [q]) M hqr hi

theorem target_sum {n : ℕ} {d : Fin n → Point} {r : ℝ} (M : CappedMinimum 29 n r d)
    (hqr : (q:ℝ)*r ≤ 1) :
    Real.pi ≤ ∑ i ∈ positiveOwners d,footprint d i :=
  target_sum_at (R:=q) (by norm_num [q]) M hqr

theorem other_cap {n : ℕ} {d : Fin n → Point} {r : ℝ} (M : CappedMinimum 29 n r d)
    (hqr : (q:ℝ)*r ≤ 1) {i : Fin n} (hi : i ∈ positiveOwners d) :
    footprint d i ≤ (2236/10000:ℝ) := by
  have hv := owner_domain M hqr hi
  have dom : (((DiskCovering.N29.Lower.Classification.ShellPrice.q-1:ℚ):ℝ) ≤ radial d i ∧ radial d i ≤ (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)) := by
    simpa [q,DiskCovering.N29.Lower.Classification.ShellPrice.q] using hv
  have hb := (DiskCovering.N29.Lower.Classification.ShellPrice.tree18.sound 8 (by norm_num) 0 (by omega) dom DiskCovering.N29.Lower.Classification.ShellPrice.checked18).1
  convert hb using 1
  · unfold footprint beta Geometry.Circle.CircleDiskCapacity.width DiskCovering.N29.Lower.Classification.ShellPrice.beta
    rw [div_mul_cancel₀ _ Real.pi_ne_zero]
    congr 1
    unfold q DiskCovering.N29.Lower.Classification.ShellPrice.q
    ring
  · norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.angleCap]

end
end DiskCovering.N29.Lower.Classification.EightPrice
