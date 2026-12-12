module

public import DiskCovering.N19.Lower.Residual.CapacityAnchorData
public import DiskCovering.N19.Lower.Energy.Scalar.RawSupport
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive

@[expose] public section

/-!
Actual-input binding for every capacity row: the center is the original
RawCircle face witness, scaled by the SAME critical N19 radius.  The charged
scalar is the original owner's responsibility arc.  The source profile is
proved inverse to the original radial T; no independent angle is selected.
-/
namespace DiskCovering.N19.Lower.Residual.Hexagon.RawCapacity
open Root (radius radius_eq_def radius_pos radius_sq)
open DiskCovering.Geometry.Radial (length_vsmul_nonneg)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqNorm sqNorm_scale vsmul)

open Classification.Model DiskCovering.N19.Lower.Residual.Hexagon.CapacityProfile
noncomputable section

/-- Exact radial interval and the cosine inverse identity at the same
radius.  These statements need r<1, and do not use the old 17*r²≤1 gate. -/
theorem radial_facts {a : ℝ} (ha : a ∈ Set.Icc 0 A) :
    lowerT ≤ T a ∧ T a ≤ upperT ∧ cosine (T a) = Real.cos (Real.pi * a) := by
  have ha0 : 0 ≤ Real.pi * a := mul_nonneg Real.pi_pos.le ha.1
  have haA : Real.pi * a ≤ Real.arcsin radius := by
    have h := (le_div_iff₀ Real.pi_pos).mp ha.2
    nlinarith
  have hahalf : Real.pi * a < Real.pi / 2 :=
    haA.trans_lt (Real.arcsin_lt_pi_div_two.mpr DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_lt_one)
  have hs0 : 0 ≤ Real.sin (Real.pi * a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos])
  have hsr : Real.sin (Real.pi * a) ≤ radius := by
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi * a)
      (Real.arcsin_le_pi_div_two radius) haA
    simpa only [Real.sin_arcsin (by linarith [radius_pos] : -1 ≤ radius)
      DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_lt_one.le] using h
  have hrad : 0 ≤ radius ^ 2 - Real.sin (Real.pi * a) ^ 2 := by
    exact sub_nonneg.mpr ((sq_le_sq₀ hs0 radius_pos.le).mpr hsr)
  let q := Real.sqrt (radius ^ 2 - Real.sin (Real.pi * a) ^ 2)
  let k := q / radius
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = radius ^ 2 - Real.sin (Real.pi * a) ^ 2 := Real.sq_sqrt hrad
  have hqr : q ≤ radius := (sq_le_sq₀ hq0 radius_pos.le).mp
    (by nlinarith [sq_nonneg (Real.sin (Real.pi * a))])
  have hk0 : 0 ≤ k := div_nonneg hq0 radius_pos.le
  have hk1 : k ≤ 1 := (div_le_one radius_pos).mpr hqr
  have hT0 : 0 < T a := lt_of_lt_of_le (by norm_num) (DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ha).1
  have hfund : radius ^ 2 * ((T a) ^ 2 + 2 * T a * k) = 1 - radius ^ 2 := by
    dsimp [k, T, q]
    field_simp [radius_pos.ne']
    have hcircle := Real.cos_sq_add_sin_sq (Real.pi * a)
    dsimp [q] at hq2
    nlinarith
  have hrel : (T a) ^ 2 + 2 * T a * k = 12 := by
    rw [radius_sq] at hfund
    nlinarith
  have hT2 : (T a) ^ 2 ≤ 12 := by
    have h := mul_nonneg (show 0 ≤ 2 * T a by positivity) hk0
    nlinarith
  have hTplus : 13 ≤ (T a + 1) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hk1 (show 0 ≤ 2 * T a by positivity)
    nlinarith
  have hlow : lowerT ≤ T a := by
    have h : Real.sqrt 13 ≤ T a + 1 :=
      (sq_le_sq₀ sqrt13_pos.le (by linarith : 0 ≤ T a + 1)).mp
        (by simpa only [sqrt13_sq] using hTplus)
    unfold lowerT
    linarith
  have hupp : T a ≤ upperT := by
    exact (sq_le_sq₀ hT0.le sqrt12_pos.le).mp
      (by simpa only [upperT, sqrt12_sq] using hT2)
  have hcos : Real.cos (Real.pi * a) = radius * (T a + k) := by
    dsimp [T, k, q]
    field_simp [radius_pos.ne']
    ring
  have hr : Real.sqrt 13 * radius = 1 := by
    rw [radius_eq_def]
    field_simp [sqrt13_pos.ne']
  have hinv : Real.sqrt 13 * Real.cos (Real.pi * a) = T a + k := by
    rw [hcos, ← mul_assoc, hr, one_mul]
  refine ⟨hlow, hupp, ?_⟩
  have hm := congrArg (fun x : ℝ => 2 * T a * x) hinv
  unfold cosine shell
  field_simp [hT0.ne', sqrt13_pos.ne']
  nlinarith

/-- The source capacity is exactly inverse to T on the full arc interval. -/
theorem capacity_inverse {a : ℝ} (ha : a ∈ Set.Icc 0 A) :
    capacity ((T a - 1) ^ 2) = a := by
  have hf := radial_facts ha
  rw [capacity_anchor (by linarith [lowerT_gt_one]) hf.2.1, hf.2.2]
  have ha1 : a ≤ 1 := by linarith [ha.2, DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.A_lt]
  rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le ha.1)
    (by simpa using mul_le_mul_of_nonneg_left ha1 Real.pi_pos.le)]
  field_simp [Real.pi_ne_zero]

/-- Every center at normalized distance at least T(a)-1 has enough of the
original source capacity to pay for the original responsibility a. -/
theorem arc_le_capacity {a d : ℝ} (ha : a ∈ Set.Icc 0 A)
    (hd0 : 0 ≤ d) (hd : T a - 1 ≤ d) :
    lowerZ ≤ d ^ 2 ∧ a ≤ capacity (d ^ 2) := by
  have hf := radial_facts ha
  have hbase := DiskCovering.N19.Lower.Residual.Hexagon.CapacityProfile.anchor_mem hf.1
  have hsmall : 0 ≤ T a - 1 := by linarith [hf.1, lowerT_gt_one]
  have hsq : (T a - 1) ^ 2 ≤ d ^ 2 := (sq_le_sq₀ hsmall hd0).mpr hd
  have hlarge := hbase.trans hsq
  have hcap := capacity_monotone hbase hlarge hsq
  rw [capacity_inverse ha] at hcap
  exact ⟨hlarge, hcap⟩

def normalizedWitness {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) : Point :=
  vsmul (1 / radius) (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j)

theorem normalizedWitness_length {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    length (normalizedWitness raw j) = length (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) / radius := by
  rw [normalizedWitness, length_vsmul_nonneg _ _ (div_nonneg (by norm_num) radius_pos.le)]
  ring

/-- The original true face witness is inside the unit disk.  Scaling by
the same radius gives a global squared-norm bound 13, stronger than 25. -/
theorem normalizedWitness_sq_lt_thirteen {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    sqNorm (normalizedWitness raw j) < 13 := by
  have h := raw.face_witness (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.supportFace raw j)
    (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.supportFace_mem raw j)
  change nearestTripleAt raw.sites ρ (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.supportFace raw j)
    (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) at h
  have hw : sqNorm (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) < 1 := by
    simpa only [sqNorm, sqDist, sub_zero] using h.1
  have hr : (1 / radius : ℝ) ^ 2 = 13 := by
    rw [radius_eq_def, one_div_one_div, sqrt13_sq]
  rw [normalizedWitness, sqNorm_scale, hr]
  linarith

/-- No replacement witness: the true original nearest-face circumcenter
supplies the lowerZ domain and the exact responsibility-capacity bound. -/
theorem witness_capacity {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    lowerZ ≤ sqNorm (normalizedWitness raw j) ∧
      raw.arc (raw.supportOwner j) ≤ capacity (sqNorm (normalizedWitness raw j)) := by
  have hrod := DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_length_lower raw j
  have hd : T (raw.arc (raw.supportOwner j)) - 1 ≤ length (normalizedWitness raw j) := by
    rw [normalizedWitness_length]
    exact (le_div_iff₀ radius_pos).mpr (by nlinarith)
  have h := arc_le_capacity (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner j))
    (length_nonneg (normalizedWitness raw j)) hd
  simpa only [length_sq] using h

/-- All 45 ACTUAL source lines apply to every actual RawCircle support
witness; both ends of the physical squared-radius domain are proved. -/
theorem witness_line {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) (i : Fin 45) :
    raw.arc (raw.supportOwner j) ≤
      ((DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.line i).slope : ℝ) * sqNorm (normalizedWitness raw j) +
        ((DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.line i).intercept : ℝ) := by
  have h := witness_capacity raw j
  exact h.2.trans (DiskCovering.N19.Lower.Residual.Hexagon.CapacityAnchorData.actual_lines_bound i h.1
    (by linarith [normalizedWitness_sq_lt_thirteen raw j]))

end
end DiskCovering.N19.Lower.Residual.Hexagon.RawCapacity
