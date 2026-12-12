module

public import DiskCovering.N19.Lower.Residual.CentralRangeBounds
public import DiskCovering.N19.Lower.Residual.CentralPairGeometry

@[expose] public section

/-! Real source identities for the exact central arithmetic programs.
The square-root clamps are harmless on the physical domain, and the
dependency-resistant chord lower bound is proved algebraically. -/
namespace DiskCovering.N19.Lower.Residual.Hexagon.CentralRangeGeometry

open DiskCovering.N19.Lower.Residual.Hexagon.CentralPrograms DiskCovering.N19.Lower.Residual.Hexagon.CentralPairGeometry DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram Exact.Interval
noncomputable section

def halfChordSquared (r s c : ℝ) : ℝ := (r ^ 2 + s ^ 2 - 2 * r * s * c) / 4
def midpointSquared (r s c : ℝ) : ℝ := (r ^ 2 + s ^ 2 + 2 * r * s * c) / 4

theorem raw_half_identity (r s c : ℝ) : g12 r s c = halfChordSquared r s c := by
  norm_num [g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, halfChordSquared]
  ring

theorem raw_midpoint_identity (r s c : ℝ) : g14 r s c = midpointSquared r s c := by
  norm_num [g14, g13, g9, g8, g7, g6, g5, g4, g3, g2, midpointSquared]
  ring_nf
  simp

theorem weak_chord_lower (r s c : ℝ) : g18 r s c ≤ g12 r s c := by
  rw [raw_half_identity]
  norm_num [g18, g17, g16, g15, g7, g2, g1, halfChordSquared]
  nlinarith [sq_nonneg (r - s)]

theorem half_identity {r s c : ℝ}
    (hh : halfChordSquared r s c ∈ Set.Icc (0 : ℝ) 1) :
    g21 r s c = halfChordSquared r s c := by
  have hw : g18 r s c ≤ halfChordSquared r s c := by
    simpa only [raw_half_identity] using weak_chord_lower r s c
  simp only [g21, g20, g19, g1, g0, Rat.cast_one, Rat.cast_zero,
    raw_half_identity, max_eq_left hw, max_eq_right hh.1, min_eq_right hh.2]

theorem midpoint_identity {r s c : ℝ} (hm : 0 ≤ midpointSquared r s c) :
    g22 r s c = midpointSquared r s c := by
  simp only [g22, g0, Rat.cast_zero, raw_midpoint_identity, max_eq_right hm]

theorem half_length_identity {r s c : ℝ}
    (hh : halfChordSquared r s c ∈ Set.Icc (0 : ℝ) 1) :
    g23 r s c = Real.sqrt (halfChordSquared r s c) := by rw [g23, half_identity hh]

theorem midpoint_length_identity {r s c : ℝ} (hm : 0 ≤ midpointSquared r s c) :
    g24 r s c = Real.sqrt (midpointSquared r s c) := by rw [g24, midpoint_identity hm]

theorem source_identity {r s c : ℝ}
    (hh : halfChordSquared r s c ∈ Set.Icc (0 : ℝ) 1)
    (hm : 0 ≤ midpointSquared r s c) :
    g45 r s c = sourceQ (Real.sqrt (midpointSquared r s c))
      (Real.sqrt (halfChordSquared r s c)) := by
  simp only [g45, g44, g43, g42, g41, g40, g39, g38, g37,
    g36, g35, g34, g33, g32, g31, g30, g29, g28, g27, g26, g25,
    half_identity hh, midpoint_identity hm,
    half_length_identity hh, midpoint_length_identity hm,
    g2, g1, g0, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, sqrt_clamp]
  simp only [sourceQ, sigma, Real.sq_sqrt hm, Real.sq_sqrt hh.1,
    sub_eq_add_neg]
  ring

theorem point_source_identity (m h : ℝ) : q25 m h = sourceQ m h := by
  simp only [q25, q24, q23, q22, q21, q20, q19, q18, q17, q16,
    q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3,
    q2, q1, q0, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat,
    sqrt_clamp, sourceQ, sigma, sub_eq_add_neg]
  ring

theorem empty_env : EnvContains [] [] := by
  intro i
  simp [readBound, readReal, pointBounds, Contains]

theorem all_geometry_contains {rB sB cB : Bounds} {r s c : ℝ}
    (hc : DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram.check geometry [rB, sB, cB] = true)
    (hr : Contains rB r) (hs : Contains sB s) (hcos : Contains cB c) :
    EnvContains (geometryBounds rB sB cB) (runReal geometry [r, s, c]) :=
  DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram.sound geometry hc (((empty_env.cons hcos).cons hs).cons hr)

theorem Q_contains {rB sB cB : Bounds} {r s c : ℝ}
    (hc : DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram.check geometry [rB, sB, cB] = true)
    (hr : Contains rB r) (hs : Contains sB s) (hcos : Contains cB c)
    (hh : halfChordSquared r s c ∈ Set.Icc (0 : ℝ) 1)
    (hm : 0 ≤ midpointSquared r s c) :
    Contains (Qbounds rB sB cB)
      (sourceQ (Real.sqrt (midpointSquared r s c)) (Real.sqrt (halfChordSquared r s c))) := by
  have h := all_geometry_contains hc hr hs hcos geometry_Q_index
  rw [geometry_Q_binding, source_identity hh hm] at h
  exact h

theorem h_contains {rB sB cB : Bounds} {r s c : ℝ}
    (hc : DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram.check geometry [rB, sB, cB] = true)
    (hr : Contains rB r) (hs : Contains sB s) (hcos : Contains cB c)
    (hh : halfChordSquared r s c ∈ Set.Icc (0 : ℝ) 1) :
    Contains (hBounds rB sB cB) (Real.sqrt (halfChordSquared r s c)) := by
  have h := all_geometry_contains hc hr hs hcos geometry_h_index
  rw [geometry_h_binding, half_length_identity hh] at h
  exact h

theorem m_contains {rB sB cB : Bounds} {r s c : ℝ}
    (hc : DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram.check geometry [rB, sB, cB] = true)
    (hr : Contains rB r) (hs : Contains sB s) (hcos : Contains cB c)
    (hm : 0 ≤ midpointSquared r s c) :
    Contains (mBounds rB sB cB) (Real.sqrt (midpointSquared r s c)) := by
  have h := all_geometry_contains hc hr hs hcos geometry_m_index
  rw [geometry_m_binding, midpoint_length_identity hm] at h
  exact h

theorem hh_contains {rB sB cB : Bounds} {r s c : ℝ}
    (hc : DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram.check geometry [rB, sB, cB] = true)
    (hr : Contains rB r) (hs : Contains sB s) (hcos : Contains cB c) :
    Contains (hhBounds rB sB cB) (halfChordSquared r s c) := by
  have h := all_geometry_contains hc hr hs hcos geometry_hhRaw_index
  rw [geometry_hhRaw_binding, raw_half_identity] at h
  exact h

theorem pointQ_contains (m h : ℚ)
    (hc : DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram.check pointQ [pointBounds m, pointBounds h] = true) :
    Contains (pointQbounds m h) (sourceQ (m : ℝ) (h : ℝ)) := by
  have he := (empty_env.cons (pointBounds_contains h)).cons (pointBounds_contains m)
  have hs := DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram.sound pointQ hc he pointQ_Q_index
  rw [pointQ_Q_binding, point_source_identity] at hs
  exact hs

/-- Exact monotone enclosure for the source substitution s=r+(9/5-r)t. -/
theorem second_radius_bounds {rl ru tl tu r t : ℝ}
    (hr : rl ≤ r ∧ r ≤ ru) (ht : tl ≤ t ∧ t ≤ tu)
    (hru : ru ≤ 9 / 5) (_ht0 : 0 ≤ tl) (htu : tu ≤ 1) :
    rl + (9 / 5 - rl) * tl ≤ r + (9 / 5 - r) * t ∧
      r + (9 / 5 - r) * t ≤ ru + (9 / 5 - ru) * tu := by
  have hl₁ := mul_nonneg (sub_nonneg.mpr hr.1) (show 0 ≤ 1 - t by linarith)
  have hl₂ := mul_nonneg (sub_nonneg.mpr ht.1) (show 0 ≤ 9 / 5 - rl by linarith)
  have hu₁ := mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr htu)
  have hu₂ := mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 9 / 5 - r by linarith)
  constructor <;> nlinarith

end
end DiskCovering.N19.Lower.Residual.Hexagon.CentralRangeGeometry
