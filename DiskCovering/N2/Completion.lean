module

public import DiskCovering.N2.Configuration
import DiskCovering.Proof.Optimality
import DiskCovering.Geometry.Basic.Projection

@[expose] public section

namespace DiskCovering.N2.Completion

theorem actual_cover : covers 2 centers radius := by
  refine ⟨by norm_num [radius], fun p hp => ⟨0, ?_⟩⟩
  simpa [radius, centers, inUnitDisk] using hp

private theorem exists_unit_orthogonal (a : Point) :
    ∃ p : Point, sqNorm p = 1 ∧ dot a p = 0 := by
  by_cases ha : a = (0, 0)
  · exact ⟨(1, 0), by norm_num [sqNorm], by simp [ha, dot]⟩
  let q : Point := (-a.2, a.1)
  have hn : sqNorm q = sqNorm a := by simp [q, sqNorm, add_comm]
  have hd : dot a q = 0 := by
    dsimp [q, dot]
    ring
  have hl : length a ≠ 0 := by
    intro he
    have hs := length_sq a
    rw [he] at hs
    exact ha ((sqNorm_eq_zero_iff a).mp (by simpa using hs.symm))
  refine ⟨vsmul (length a)⁻¹ q, ?_, by simp [dot_scale_right, hd]⟩
  rw [sqNorm_scale, hn, ← length_sq a, ← mul_pow, inv_mul_cancel₀ hl]
  norm_num

/-- Of the two unit points perpendicular to the first center, at least one
has nonpositive dot product with the second center. -/
private theorem exists_unit_nonpos_dots (a b : Point) :
    ∃ p : Point, sqNorm p = 1 ∧ dot a p ≤ 0 ∧ dot b p ≤ 0 := by
  obtain ⟨p, hn, ha⟩ := exists_unit_orthogonal a
  by_cases hb : dot b p ≤ 0
  · exact ⟨p, hn, ha.le, hb⟩
  refine ⟨vsmul (-1) p, ?_, ?_, ?_⟩
  · norm_num [sqNorm_scale, hn]
  · simp [dot_scale_right, ha]
  · simpa [dot_scale_right] using (le_of_lt (lt_of_not_ge hb) : 0 ≤ dot b p)

private theorem no_strict_cover : NoStrictCover 2 radius := by
  intro c r hc hr
  obtain ⟨p, hn, h0, h1⟩ := exists_unit_nonpos_dots (c 0) (c 1)
  have hp : inUnitDisk p := (unitDisk_iff p).2 hn.le
  obtain ⟨i, hi⟩ := hc.2 p hp
  have hd : dot (c i) p ≤ 0 := by fin_cases i <;> assumption
  have hr' : r < 1 := hr
  have hrs : r ^ 2 < 1 := by
    simpa using (sq_lt_sq₀ hc.1 (by norm_num : (0 : ℝ) ≤ 1)).2 hr'
  rw [sqDist_eq, hn, dot_comm] at hi
  linarith [sqNorm_nonneg (c i)]

theorem optimality : optimalRadius 2 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover actual_cover no_strict_cover

end DiskCovering.N2.Completion

namespace DiskCovering.N2

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 2 centers radius :=
  Completion.actual_cover

/-- The minimum radius for covering the unit disk by two congruent disks. -/
public theorem optimalRadius_2 : optimalRadius 2 = radius :=
  Completion.optimality

end DiskCovering.N2
