module

public import DiskCovering.N15.Lower.Classification.CapacityValues

@[expose] public section

/-!
Monotonicity on the complete physical interval, including both endpoints.
The proof uses the positive reciprocal form of the inner quadratic root;
there are no derivatives at the zero-square-root endpoint.
-/

namespace DiskCovering.N15.Lower.Classification

noncomputable section

def PhysicalResponsibility (a : ℝ) : Prop :=
  a ∈ Set.Icc (0 : ℝ) physicalResponsibilityLimit

theorem physicalResponsibilityLimit_nonneg :
    0 ≤ physicalResponsibilityLimit := by
  have ha : 0 ≤ Real.arcsin radiusMajorant := by
    simpa only [Real.arcsin_zero] using
      (Real.arcsin_le_arcsin radiusMajorant_pos.le)
  exact div_nonneg ha Real.pi_pos.le

theorem physicalResponsibilityLimit_lt_cap :
    physicalResponsibilityLimit < responsibilityCap := by
  have hU : radiusMajorant ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [radiusMajorant_pos], by linarith [radiusMajorant_lt_one_third]⟩
  have ha : Real.pi * responsibilityCap ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hp0 := mul_nonneg Real.pi_pos.le responsibilityCap_pos.le
    have hp1 := mul_lt_mul_of_pos_left responsibilityCap_lt_one_ninth Real.pi_pos
    constructor <;> nlinarith [Real.pi_pos]
  have h := (Real.arcsin_lt_iff_lt_sin hU ha).mpr
    radiusMajorant_lt_sin_responsibilityCap
  unfold physicalResponsibilityLimit
  apply (div_lt_iff₀ Real.pi_pos).mpr
  nlinarith

theorem physical_angle_bounds {a : ℝ} (ha : PhysicalResponsibility a) :
    0 ≤ Real.pi * a ∧ Real.pi * a ≤ Real.arcsin radiusMajorant ∧
      Real.pi * a ≤ Real.pi / 2 := by
  have hlo := mul_nonneg Real.pi_pos.le ha.1
  have hhi : a * Real.pi ≤ Real.arcsin radiusMajorant :=
    (le_div_iff₀ Real.pi_pos).mp ha.2
  refine ⟨hlo, by nlinarith, ?_⟩
  have h := Real.arcsin_le_pi_div_two radiusMajorant
  nlinarith

theorem physical_sine_bounds {a : ℝ} (ha : PhysicalResponsibility a) :
    0 ≤ Real.sin (Real.pi * a) ∧
      Real.sin (Real.pi * a) ≤ radiusMajorant := by
  obtain ⟨hlo, hhi, hhalf⟩ := physical_angle_bounds ha
  have hsin0 := Real.sin_nonneg_of_nonneg_of_le_pi hlo
    (by linarith [Real.pi_pos])
  have hm := Real.monotoneOn_sin
    (show Real.pi * a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], hhalf⟩)
    (Real.arcsin_mem_Icc radiusMajorant) hhi
  have hUlo : -1 ≤ radiusMajorant := by linarith [radiusMajorant_pos]
  have hUhi : radiusMajorant ≤ 1 := by linarith [radiusMajorant_lt_one_third]
  rw [Real.sin_arcsin hUlo hUhi] at hm
  exact ⟨hsin0, hm⟩

theorem physical_radical_nonneg {a : ℝ} (ha : PhysicalResponsibility a) :
    0 ≤ radiusMajorant ^ 2 - Real.sin (Real.pi * a) ^ 2 := by
  obtain ⟨hs0, hsU⟩ := physical_sine_bounds ha
  have hp := mul_nonneg (sub_nonneg.mpr hsU)
    (add_nonneg radiusMajorant_pos.le hs0)
  nlinarith

theorem physical_cosine_pos {a : ℝ} (ha : PhysicalResponsibility a) :
    0 < Real.cos (Real.pi * a) := by
  obtain ⟨hlo, _, hhi⟩ := physical_angle_bounds ha
  have hc := Real.cos_nonneg_of_mem_Icc
    (show Real.pi * a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], hhi⟩)
  have hrad := physical_radical_nonneg ha
  have hid := Real.sin_sq_add_cos_sq (Real.pi * a)
  have hU0 := radiusMajorant_pos
  have hU1 := radiusMajorant_lt_one_third
  nlinarith

theorem supportingRadius_reciprocal {a : ℝ} (ha : PhysicalResponsibility a) :
    supportingRadius a = (1 - radiusMajorant ^ 2) /
      (Real.cos (Real.pi * a) +
        Real.sqrt (radiusMajorant ^ 2 - Real.sin (Real.pi * a) ^ 2)) := by
  have hc := physical_cosine_pos ha
  have hd := Real.sqrt_nonneg
    (radiusMajorant ^ 2 - Real.sin (Real.pi * a) ^ 2)
  have hn : Real.cos (Real.pi * a) +
      Real.sqrt (radiusMajorant ^ 2 - Real.sin (Real.pi * a) ^ 2) ≠ 0 := by
    linarith
  apply (eq_div_iff hn).mpr
  have hs := Real.sq_sqrt (physical_radical_nonneg ha)
  have hid := Real.sin_sq_add_cos_sq (Real.pi * a)
  unfold supportingRadius
  nlinarith

theorem supportingRadius_monotone :
    MonotoneOn supportingRadius (Set.Icc (0 : ℝ) physicalResponsibilityLimit) := by
  intro a ha b hb hab
  have harg := mul_le_mul_of_nonneg_left hab Real.pi_pos.le
  obtain ⟨ha0, _, ha2⟩ := physical_angle_bounds ha
  obtain ⟨hb0, _, hb2⟩ := physical_angle_bounds hb
  have hc : Real.cos (Real.pi * b) ≤ Real.cos (Real.pi * a) :=
    Real.cos_le_cos_of_nonneg_of_le_pi ha0
      (by linarith [Real.pi_pos]) harg
  have hs : Real.sin (Real.pi * a) ≤ Real.sin (Real.pi * b) :=
    Real.monotoneOn_sin
      ⟨by linarith [Real.pi_pos], ha2⟩
      ⟨by linarith [Real.pi_pos], hb2⟩ harg
  have hsa := (physical_sine_bounds ha).1
  have hsb := (physical_sine_bounds hb).1
  have hs2 : Real.sin (Real.pi * a) ^ 2 ≤ Real.sin (Real.pi * b) ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hs) (add_nonneg hsb hsa)
    nlinarith
  have hd : Real.sqrt (radiusMajorant ^ 2 - Real.sin (Real.pi * b) ^ 2) ≤
      Real.sqrt (radiusMajorant ^ 2 - Real.sin (Real.pi * a) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hda : 0 < Real.cos (Real.pi * a) +
      Real.sqrt (radiusMajorant ^ 2 - Real.sin (Real.pi * a) ^ 2) :=
    add_pos_of_pos_of_nonneg (physical_cosine_pos ha) (Real.sqrt_nonneg _)
  have hdb : 0 < Real.cos (Real.pi * b) +
      Real.sqrt (radiusMajorant ^ 2 - Real.sin (Real.pi * b) ^ 2) :=
    add_pos_of_pos_of_nonneg (physical_cosine_pos hb) (Real.sqrt_nonneg _)
  have hnum : 0 ≤ 1 - radiusMajorant ^ 2 := by
    nlinarith [radiusMajorant_pos, radiusMajorant_lt_one_third]
  rw [supportingRadius_reciprocal ha, supportingRadius_reciprocal hb]
  apply (div_le_div_iff₀ hda hdb).mpr
  exact mul_le_mul_of_nonneg_left (add_le_add hc hd) hnum

theorem supportingRadius_lower {a : ℝ} (ha : PhysicalResponsibility a) :
    1 - radiusMajorant ≤ supportingRadius a := by
  have hzero : PhysicalResponsibility 0 :=
    ⟨le_rfl, physicalResponsibilityLimit_nonneg⟩
  have h := supportingRadius_monotone hzero ha ha.1
  simpa only [supportingRadius_zero] using h

theorem two_radiusMajorant_lt_supportingRadius {a : ℝ}
    (ha : PhysicalResponsibility a) :
    2 * radiusMajorant < supportingRadius a := by
  have h := supportingRadius_lower ha
  linarith [radiusMajorant_lt_one_third]

theorem singleCapacity_antitone :
    AntitoneOn singleCapacity (Set.Icc (0 : ℝ) physicalResponsibilityLimit) := by
  intro a ha b hb hab
  have ht := supportingRadius_monotone ha hb hab
  have hda : 0 < supportingRadius a - radiusMajorant := by
    have h := two_radiusMajorant_lt_supportingRadius ha
    linarith [radiusMajorant_pos]
  have hdb : 0 < supportingRadius b - radiusMajorant := by
    have h := two_radiusMajorant_lt_supportingRadius hb
    linarith [radiusMajorant_pos]
  have hquot : radiusMajorant / (supportingRadius b - radiusMajorant) ≤
      radiusMajorant / (supportingRadius a - radiusMajorant) := by
    apply (div_le_div_iff₀ hdb hda).mpr
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht _) radiusMajorant_pos.le
  exact div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hquot) Real.pi_pos.le

theorem mergedCapacity_antitone :
    AntitoneOn mergedCapacity (Set.Icc (0 : ℝ) physicalResponsibilityLimit) := by
  intro a ha b hb hab
  have ht := supportingRadius_monotone ha hb hab
  have hda : 0 < supportingRadius a :=
    (mul_pos (by norm_num) radiusMajorant_pos).trans
      (two_radiusMajorant_lt_supportingRadius ha)
  have hdb : 0 < supportingRadius b :=
    (mul_pos (by norm_num) radiusMajorant_pos).trans
      (two_radiusMajorant_lt_supportingRadius hb)
  have hquot : 2 * radiusMajorant / supportingRadius b ≤
      2 * radiusMajorant / supportingRadius a := by
    apply (div_le_div_iff₀ hdb hda).mpr
    exact mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num) radiusMajorant_pos.le)
  exact div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hquot) Real.pi_pos.le

theorem mergedCapacity_lt {a : ℝ} (ha : PhysicalResponsibility a) :
    mergedCapacity a < 48 / 125 := by
  have hz : PhysicalResponsibility 0 :=
    ⟨le_rfl, physicalResponsibilityLimit_nonneg⟩
  exact (mergedCapacity_antitone hz ha ha.1).trans_lt mergedCapacity_zero_lt

end
end DiskCovering.N15.Lower.Classification
