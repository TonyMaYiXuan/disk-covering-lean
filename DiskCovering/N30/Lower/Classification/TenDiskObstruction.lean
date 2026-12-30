module

public import DiskCovering.Proof.Obstruction.TenDiskObstruction
public import DiskCovering.Geometry.Basic.Rotation
public import DiskCovering.N30.Lower.Classification.CentralBlock
public import DiskCovering.Geometry.Circle.CircleIntersection

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TenDiskObstruction
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (Rotation sqNorm sqNorm_eq_zero_iff sqNorm_nonneg)
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchBarrier

theorem alignment (p : Point) : ∃ q : Rotation, ∃ u : ℝ, 0 ≤ u ∧ q.apply p = (u,0) := by
  by_cases h : 0 < sqNorm p
  · exact ⟨Geometry.Basic.Rotation.align p h, Real.sqrt (sqNorm p), Real.sqrt_nonneg _, Geometry.Basic.Rotation.align_axis p h⟩
  · have hp := (sqNorm_eq_zero_iff p).mp (le_antisymm (le_of_not_gt h) (sqNorm_nonneg _))
    subst p
    exact ⟨⟨1,0,by norm_num⟩,0,le_rfl,by norm_num [Geometry.Basic.Rotation.apply]⟩

theorem eleven_le_block {n : ℕ} [NeZero n] {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hU : r < upperRadius) (A : CutData c) : 11 ≤ A.block.card := by
  have hquarter : r < 1/4 := hU.trans (by norm_num [upperRadius,upperRadiusQ])
  have hgate : upperRadius < (50/229 : ℝ) := by norm_num [upperRadius,upperRadiusQ]
  have hr : r / (1 - 2*r) ≤ 50/129 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-2*r)).mpr
    linarith
  by_contra! hsmall
  exact Proof.Obstruction.TenDiskObstruction.not_covers_at_most (by omega : A.block.card ≤ 10) hr
    (block_rescaled_cover hc hquarter A)

end DiskCovering.N30.Lower.Classification.TenDiskObstruction
