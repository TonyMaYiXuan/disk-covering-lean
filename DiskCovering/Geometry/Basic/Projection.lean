module

public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

namespace DiskCovering.Geometry.Basic

noncomputable def radialProjection (c : Point) : Point :=
  if 1 < length c then vsmul (1/length c) c else c

theorem sqNorm_scale (a : ℝ) (p : Point) : sqNorm (vsmul a p) = a^2*sqNorm p := by
  unfold sqNorm vsmul
  ring

theorem dot_scale_right (a : ℝ) (p q : Point) : dot p (vsmul a q) = a*dot p q := by
  unfold dot vsmul
  ring

theorem radialProjection_inUnitDisk (c : Point) : inUnitDisk (radialProjection c) := by
  rw [unitDisk_iff]
  unfold radialProjection
  split_ifs with hc
  · rw [sqNorm_scale, ← length_sq c]
    have hpos : 0 < length c := by linarith
    have he : (1/length c)^2*length c^2 = (1 : ℝ) := by field_simp [ne_of_gt hpos]
    rw [he]
  · have hl := length_sq c
    have hnn := length_nonneg c
    have hc' : length c ≤ 1 := le_of_not_gt hc
    nlinarith

/-- Radial projection onto the closed unit disk cannot increase squared
distance to any point of that disk. This is for the Euclidean metric used in
`covers`, rather than the default product norm on `ℝ × ℝ`. -/
theorem radialProjection_distance_le (c p : Point) (hp : inUnitDisk p) :
    sqDist p (radialProjection c) ≤ sqDist p c := by
  unfold radialProjection
  split_ifs with hc
  · have hpos : 0 < length c := by linarith
    have hpn : length p ≤ 1 := length_le_of_sq_le (by norm_num)
      (by simpa using (unitDisk_iff p).mp hp)
    have hd : dot p c ≤ length c := by
      have h := dot_le_length_mul p c
      have hm := mul_le_mul_of_nonneg_right hpn (length_nonneg c)
      linarith
    rw [sqDist_eq, sqDist_eq, sqNorm_scale, dot_scale_right, ← length_sq c]
    have hone : (1/length c)^2*length c^2 = (1 : ℝ) := by field_simp [ne_of_gt hpos]
    rw [hone]
    have hm := mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ length c-1)
    have hsq := mul_nonneg (length_nonneg c) (sq_nonneg (length c-1))
    have he : length c *
        ((sqNorm p+1-2*(1/length c)*dot p c)-(sqNorm p+length c^2-2*dot p c)) =
        -length c*(length c-1)^2+2*(dot p c-length c)*(length c-1) := by
      field_simp [ne_of_gt hpos]
      ring
    have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd)
      (by linarith : 0 ≤ length c-1)
    by_contra! hh
    have hg := mul_pos hpos (sub_pos.mpr hh)
    nlinarith
  · rfl

theorem covers_radialProjection {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : covers n c r) : covers n (fun i => radialProjection (c i)) r := by
  refine ⟨h.1, ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := h.2 p hp
  exact ⟨i, (radialProjection_distance_le (c i) p hp).trans hi⟩

end DiskCovering.Geometry.Basic
