module

public import DiskCovering.N28.Root.Certificate
public import DiskCovering.N28.Root.ComparisonRadius

@[expose] public section

namespace DiskCovering.N28.Root

/-- Tight rational lower bracket for `exactRadius` from the root box. -/
def rootLowerQ : ℚ := 22572499119034885346441871014491062142834728083314889053537 / 10^59

/-- Tight rational upper bracket for `exactRadius` from the root box. -/
def rootUpperQ : ℚ := 22572499119034885346441871014491062142834728083314889053538 / 10^59

noncomputable section

abbrev exactRadius : ℝ := exactRoot 28

theorem radius_bracket : (rootLowerQ : ℝ) < exactRadius ∧ exactRadius < (rootUpperQ : ℝ) := by
  have h := exactRoot_isRoot.1 28
  have hlo : rootLowerQ < (inputBox 28).lo := by decide +kernel
  have hhi : (inputBox 28).hi < rootUpperQ := by decide +kernel
  exact ⟨(Rat.cast_lt.mpr hlo).trans_le h.1, h.2.trans_lt (Rat.cast_lt.mpr hhi)⟩

theorem radius_lt_upperRadius : exactRadius < upperRadius :=
  radius_bracket.2.trans (Rat.cast_lt.mpr (by decide +kernel : rootUpperQ < upperRadiusQ))

theorem radius_pos : 0 < exactRadius := by
  have h := radius_bracket.1
  have hlo : (0 : ℝ) < (rootLowerQ : ℝ) := by norm_num [rootLowerQ]
  exact hlo.trans h

theorem multiplier_pos (k : Fin 23) : 0 < exactRoot (muIndex k) := by
  have h : ∀ j : Fin 23, 0 < (inputBox (muIndex j)).lo := by decide +kernel
  have hl : (0 : ℝ) < ((inputBox (muIndex k)).lo : ℝ) := by exact_mod_cast h k
  exact hl.trans_le (exactRoot_isRoot.1 (muIndex k)).1

end

end DiskCovering.N28.Root
