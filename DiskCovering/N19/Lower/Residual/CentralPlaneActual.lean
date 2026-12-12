module

public import DiskCovering.N19.Lower.Residual.CentralData
public import DiskCovering.N19.Lower.Residual.CentralLocal

@[expose] public section

/-! Actual full scalar-domain outlet for the central family.  The t
substitution is constructed here, including the endpoint r=s=9/5.
Every point is sent through the checked closed-box partition. -/
namespace DiskCovering.N19.Lower.Residual.Hexagon.CentralPlaneActual

open DiskCovering.N19.Lower.Residual.Hexagon.BoxPartition DiskCovering.N19.Lower.Residual.Hexagon.CentralRangeChecker DiskCovering.N19.Lower.Residual.Hexagon.CentralRangeGeometry
open DiskCovering.N19.Lower.Residual.Hexagon.CapacityProfile DiskCovering.N19.Lower.Residual.Hexagon.CentralPairGeometry

theorem radius_substitution {r s : ℝ} (hrs : r ≤ s) (hs : s ≤ 9 / 5) :
    ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ s = r + (9 / 5 - r) * t := by
  by_cases hr : r = 9 / 5
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [mul_zero, add_zero]
    linarith
  have hd : 0 < 9 / 5 - r := by
    have hru := hrs.trans hs
    have hstrict := lt_of_le_of_ne hru hr
    linarith
  refine ⟨(s - r) / (9 / 5 - r), ⟨div_nonneg (sub_nonneg.mpr hrs) hd.le, ?_⟩, ?_⟩
  · exact (div_le_one hd).mpr (by linarith)
  · rw [mul_div_cancel₀ (s - r) hd.ne']
    ring

/-- The same local H theorem used by the original central proof, with
all real points of its physical domain covered by actual finite input. -/
theorem local_bound : DiskCovering.N19.Lower.Residual.Hexagon.CentralLocal.LocalBound := by
  intro r s d hrl hrs hsu hd0 hdu hhh0 hhh1 hmm hQ hc
  obtain ⟨t, ht, hst⟩ := radius_substitution hrs hsu
  let x : Fin 3 → ℝ := ![r, t, d]
  have hsx : secondRadius x = s := by
    simpa only [secondRadius, x, Matrix.cons_val_zero, Matrix.cons_val_one] using hst.symm
  have hhx : halfSquared x = DiskCovering.N19.Lower.Residual.Hexagon.CentralLocal.hh r s d := by
    simp [halfSquared, halfChordSquared, hsx, x, DiskCovering.N19.Lower.Residual.Hexagon.CentralLocal.hh]
  have hmx : midSquared x = DiskCovering.N19.Lower.Residual.Hexagon.CentralLocal.mm r s d := by
    simp [midSquared, midpointSquared, hsx, x, DiskCovering.N19.Lower.Residual.Hexagon.CentralLocal.mm]
  have hqx : realQ x = sourceQ (Real.sqrt (DiskCovering.N19.Lower.Residual.Hexagon.CentralLocal.mm r s d))
      (Real.sqrt (DiskCovering.N19.Lower.Residual.Hexagon.CentralLocal.hh r s d)) := by rw [realQ, hmx, hhx]
  have hx : DiskCovering.N19.Lower.Residual.Hexagon.CentralData.root.Contains x := by
    intro i
    fin_cases i
    · change ((121 / 200 : ℚ) : ℝ) ≤ r ∧ r ≤ ((9 / 5 : ℚ) : ℝ)
      norm_num
      exact ⟨hrl, hrs.trans hsu⟩
    · change ((0 : ℚ) : ℝ) ≤ t ∧ t ≤ ((1 : ℚ) : ℝ)
      simpa using ht
    · change ((0 : ℚ) : ℝ) ≤ d ∧ d ≤ ((857142857143 / 1000000000000 : ℚ) : ℝ)
      norm_num
      exact ⟨hd0, hdu.trans (by norm_num)⟩
  have hdomain : Domain x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [hhx] using (show DiskCovering.N19.Lower.Residual.Hexagon.CentralLocal.hh r s d ∈ Set.Icc (0 : ℝ) 1 from ⟨hhh0, hhh1⟩)
    · simpa only [hmx] using hmm
    · simpa only [hqx] using hQ
    · simpa [x] using hc
  have h := DiskCovering.N19.Lower.Residual.Hexagon.CentralData.actual_bound hx hdomain
  unfold DiskCovering.N19.Lower.Residual.Hexagon.CentralRangeChecker.residual at h
  rw [hsx, hhx, hqx] at h
  simp [x] at h
  linarith

end DiskCovering.N19.Lower.Residual.Hexagon.CentralPlaneActual
