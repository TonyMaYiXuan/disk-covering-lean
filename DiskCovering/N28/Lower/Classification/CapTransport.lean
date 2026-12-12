module

public import DiskCovering.Geometry.Radial.RadialNormalization
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive
public import DiskCovering.Proof.StrictCompetitor
public import DiskCovering.N28.Root.ComparisonRadius

@[expose] public section

/-! Recover the original strict-radius comparison from classification at the
rational comparison radius. The same moved labels supply the classification
and the candidate center bounds. -/

namespace DiskCovering.N28.Lower.Classification.CapTransport
open Root (upperRadius upperRadiusQ)
open Geometry.Radial (length_vsmul_nonneg)
open DiskCovering.Proof (NoStrictCover)
open Geometry.Basic (covers_radialProjection covers_stable_under_center_moves exists_finite_general_position_perturbation length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle radialProjection radialProjection_inUnitDisk sqNorm unitDisk_iff vsmul vsub)

open Geometry.Radial.RadialNormalization
noncomputable section

private def wall : ℝ := Real.sqrt (1 - upperRadius ^ 2)

private theorem upper_range : 0 < upperRadius ∧ upperRadius < 1 := by
  norm_num [upperRadius, upperRadiusQ]

private theorem wall_sq : wall ^ 2 = 1 - upperRadius ^ 2 := by
  apply Real.sq_sqrt
  norm_num [upperRadius, upperRadiusQ]

private theorem wall_margin : 97/100 < wall := by
  apply Real.lt_sqrt_of_sq_lt
  norm_num [upperRadius, upperRadiusQ]

private theorem wall_pos : 0 < wall := by linarith [wall_margin]

private theorem wall_le_one : wall ≤ 1 := by nlinarith [wall_sq, sq_nonneg upperRadius]

private def clip (c : Point) : Point :=
  if wall < length c then vsmul (wall / length c) c else c

private theorem clip_length (c : Point) : length (clip c) = min wall (length c) := by
  by_cases h : wall < length c
  · have hc := wall_pos.trans h
    rw [clip, ite_eq_left h, length_vsmul_nonneg _ _ (div_nonneg wall_pos.le hc.le),
      min_eq_left h.le, div_mul_cancel₀ _ hc.ne']
  · rw [clip, ite_eq_right h, min_eq_right (le_of_not_gt h)]

/-- The defect term is nonpositive on the entire target disk. The factor on
the original strict squared-radius margin is at least the fixed wall radius
after projecting the old centers to the unit disk. -/
private theorem clip_distance {c x : Point} {r : ℝ} (hc : length c ≤ 1)
    (hx : inUnitDisk x) (hr : 0 ≤ r) (hsmall : r < upperRadius)
    (hd : sqDist x c ≤ r^2) :
    sqDist x (clip c) ≤ upperRadius^2 - wall * (upperRadius^2 - r^2) := by
  have hgap : 0 ≤ upperRadius^2 - r^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmall.le) (add_nonneg upper_range.1.le hr)]
  by_cases h : wall < length c
  · let a := wall / length c
    have hcpos := wall_pos.trans h
    have ha0 : 0 ≤ a := div_nonneg wall_pos.le hcpos.le
    have ha1 : a ≤ 1 := (div_le_iff₀ hcpos).mpr (by linarith)
    have ha : wall ≤ a := (le_div_iff₀ hcpos).mpr
      (by simpa using mul_le_mul_of_nonneg_left hc wall_pos.le)
    have hal : a * length c = wall := div_mul_cancel₀ _ hcpos.ne'
    have hares : 0 ≤ a * sqNorm c + upperRadius^2 - 1 := by
      rw [← length_sq c]
      have hprod := mul_nonneg wall_pos.le (sub_nonneg.mpr h.le)
      nlinarith [congrArg (fun y : ℝ => y * length c) hal, wall_sq]
    have hpoly :
        sqDist x (vsmul a c) - upperRadius^2 =
          a*(sqDist x c - upperRadius^2) + (1-a)*(sqNorm x-1) +
          (a-1)*(a*sqNorm c + upperRadius^2-1) := by
      dsimp [sqDist, vsmul, sqNorm]
      ring
    rw [clip, ite_eq_left h]
    change sqDist x (vsmul a c) ≤ _
    nlinarith only [hpoly, mul_le_mul_of_nonneg_left hd ha0,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha1)
        (sub_nonpos.mpr ((unitDisk_iff x).mp hx)),
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha1) hares,
      mul_le_mul_of_nonneg_right ha hgap]
  · rw [clip, ite_eq_right h]
    nlinarith only [hd, mul_le_mul_of_nonneg_right wall_le_one hgap]

private theorem clipped_cover {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hsmall : r < upperRadius) (hunit : ∀ i, length (c i) ≤ 1) :
    ∃ s < upperRadius, covers n (fun i => clip (c i)) s := by
  let q := upperRadius^2 - wall * (upperRadius^2 - r^2)
  have hgap : 0 < upperRadius^2 - r^2 := by
    nlinarith [mul_pos (sub_pos.mpr hsmall) (show 0 < upperRadius+r by
      linarith [hc.1, upper_range.1])]
  have hq : 0 ≤ q := by
    dsimp [q]
    nlinarith [mul_le_mul_of_nonneg_right wall_le_one hgap.le, sq_nonneg r]
  refine ⟨Real.sqrt q, (Real.sqrt_lt' upper_range.1).mpr ?_, Real.sqrt_nonneg _, ?_⟩
  · dsimp [q]
    linarith [mul_pos wall_pos hgap]
  · intro x hx
    obtain ⟨i, hi⟩ := hc.2 x hx
    exact ⟨i, (Real.sq_sqrt hq).symm ▸ clip_distance (hunit i) hx hc.1 hsmall hi⟩

/-- Perturb a cover already in the closed wall. Both the requested ceiling
and a distance of 1/200 from each original label are respected. -/
private theorem perturb_inside {n : ℕ} {c : Fin n → Point} {s T : ℝ}
    (hcov : covers n c s) (hs : s < T) (ht : T ≤ upperRadius)
    (hwall : ∀ i, length (c i) ≤ wall) :
    ∃ d σ, σ < T ∧ covers n d σ ∧ NormalizedCover d upperRadius ∧
      ∀ i, length (vsub (c i) (d i)) < 1/200 := by
  let e := min ((T-s)/4) (1/1000)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have heT : e ≤ (T-s)/4 := min_le_left _ _
  have he1 : e ≤ 1/1000 := min_le_right _ _
  let inner := fun i => vsmul (1-e) (c i)
  have hinner (i) : length (inner i) ≤ (1-e)*wall := by
    rw [show inner i = vsmul (1-e) (c i) from rfl,
      length_vsmul_nonneg _ _ (by linarith)]
    exact mul_le_mul_of_nonneg_left (hwall i) (by linarith)
  have hmove (i) : length (vsub (c i) (inner i)) ≤ e := by
    have heq : vsub (c i) (inner i) = vsmul e (c i) := by
      ext <;> dsimp [inner, vsub, vsmul] <;> ring
    rw [heq, length_vsmul_nonneg _ _ he.le]
    simpa using mul_le_mul_of_nonneg_left ((hwall i).trans wall_le_one) he.le
  have hiUnit (i) : inUnitDisk (inner i) := by
    apply (unitDisk_iff _).mpr
    have hlen : length (inner i) ≤ 1 := by
      nlinarith [hinner i, mul_nonneg he.le wall_pos.le, wall_le_one]
    nlinarith [length_sq (inner i), length_nonneg (inner i)]
  let δ := e * wall / 2
  have hδ : 0 < δ := div_pos (mul_pos he wall_pos) (by norm_num)
  have hδe : δ ≤ e := by
    dsimp [δ]
    nlinarith [mul_le_mul_of_nonneg_left wall_le_one he.le]
  obtain ⟨d, _, hd, hinj, h3, h4, hb⟩ :=
    exists_finite_general_position_perturbation inner hiUnit δ hδ
  have htotal (i) : length (vsub (c i) (d i)) ≤ 2*e := by
    have h := length_vsub_triangle (c i) (inner i) (d i)
    linarith [hd i, hmove i]
  have hnew : covers n d (s+2*e) :=
    covers_stable_under_center_moves hcov (by linarith) htotal le_rfl
  have hσ : s+2*e < T := by linarith
  refine ⟨d, s+2*e, hσ, hnew, ⟨covers_mono_radius hnew (hσ.le.trans ht),
    ?_, hinj, h3, h4, hb⟩, fun i => lt_of_le_of_lt (htotal i) (by linarith)⟩
  intro i
  have htri : length (d i) ≤ length (inner i) + length (vsub (inner i) (d i)) := by
    simpa [length, vsub, sqNorm] using length_vsub_triangle (0,0) (inner i) (d i)
  have hdwall : length (d i) < wall := by
    have h := hd i
    dsimp [δ] at h
    nlinarith [hinner i, mul_pos he wall_pos]
  nlinarith [length_sq (d i), wall_sq, mul_pos (sub_pos.mpr hdwall)
    (show 0 < wall + length (d i) by linarith [wall_pos, length_nonneg (d i)])]

/-- Discharge the original lower bound from the two implications furnished
by classification of the *same* normalized covering and its necessary rods.
No perturbation is required to keep the pre-truncation contact graph. -/
theorem noStrictCover_of_classification {n : ℕ} {R : ℝ} (hR : R ≤ upperRadius)
    (classify : ∀ (d : Fin n → Point) (σ : ℝ), σ < upperRadius → covers n d σ →
      NormalizedCover d upperRadius → R ≤ σ ∧ ∀ i, length (d i) < 24/25) :
    NoStrictCover n R := by
  intro original r hcov hr
  let c := fun i => radialProjection (original i)
  have hc : covers n c r := covers_radialProjection hcov
  have hunit (i) : length (c i) ≤ 1 := by
    exact length_le_of_sq_le (by norm_num)
      (by simpa using (unitDisk_iff (c i)).mp (radialProjection_inUnitDisk _))
  by_cases inside : ∀ i, length (c i) ≤ wall
  · obtain ⟨d, σ, hσ, hcover, hnormal, _⟩ := perturb_inside hc hr hR inside
    exact (not_le_of_gt hσ) ((classify d σ (hσ.trans_le hR) hcover hnormal).1)
  · push Not at inside
    obtain ⟨i, houter⟩ := inside
    obtain ⟨s, hs, hclip⟩ := clipped_cover hc (hr.trans_le hR) hunit
    have hw (j) : length (clip (c j)) ≤ wall := by
      rw [clip_length]
      exact min_le_left _ _
    obtain ⟨d, σ, hσ, hcover, hnormal, hmove⟩ := perturb_inside hclip hs le_rfl hw
    have hsmall := (classify d σ hσ hcover hnormal).2 i
    have hlen : length (clip (c i)) = wall := by rw [clip_length, min_eq_left houter.le]
    have hdist := length_vsub_triangle (0,0) (d i) (clip (c i))
    have htri : length (clip (c i)) ≤ length (d i) + length (vsub (clip (c i)) (d i)) := by
      rw [length_vsub_swap (clip (c i)) (d i)]
      simpa [length, vsub, sqNorm] using hdist
    linarith [hmove i, wall_margin]

end
end DiskCovering.N28.Lower.Classification.CapTransport
