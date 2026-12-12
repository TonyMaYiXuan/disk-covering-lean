module

public import DiskCovering.N19.Lower.Energy.Scalar.B14AnchorData
public import DiskCovering.N19.Lower.Energy.Scalar.BasicBounds

@[expose] public section

/-!
Real bindings of the two B14 reference-point certificates.
Every value below is evaluated at the original radius and responsibility
angle.  The derivative *formula* enclosures here are bound to actual
derivatives separately in B14Analytic; no derivative is assumed by the data.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.B14Anchors
open Root (radius radius_pos radius_sq)

open Classification.Model DiskCovering.N19.Lower.Energy.Scalar.B14AnchorData
open Exact.Interval

noncomputable section

def J (a : ℝ) : ℝ :=
  (F a + Real.arccos ((T a - 1) / 2) / Real.pi) / 2

def fSlope (a : ℝ) : ℝ :=
  -(Real.sin (Real.pi * a) * T a /
    (Real.sqrt (radius ^ 2 - Real.sin (Real.pi * a) ^ 2) * (T a - 1) *
      Real.sqrt ((T a - 1) ^ 2 - 1)))

def jSlope (a : ℝ) : ℝ :=
  (fSlope a - Real.sin (Real.pi * a) * T a /
    (Real.sqrt (radius ^ 2 - Real.sin (Real.pi * a) ^ 2) *
      Real.sqrt (4 - (T a - 1) ^ 2))) / 2

theorem v1_eq (a : ℝ) : v1 a = radius := by
  simp [v1, v0, radius]

theorem v7_eq (a : ℝ) :
    v7 a = Real.sqrt (radius ^ 2 - Real.sin (Real.pi * a) ^ 2) := by
  rw [radius_sq]
  simp [v7, v6, v5, v4, v2, v0, pow_two, sub_eq_add_neg]

theorem v11_eq (a : ℝ) : v11 a = T a := by
  simp only [v11, v9, v3, v8, v7_eq, v10, v1_eq, T,
    sub_eq_add_neg, div_eq_mul_inv]

theorem v13_eq (a : ℝ) : v13 a = T a - 1 := by
  simp [v13, v11_eq, v12, sub_eq_add_neg]

theorem v14_eq (a : ℝ) : v14 a = 1 / (T a - 1) := by
  simp [v14, v13_eq, one_div]

theorem v17_eq (a : ℝ) : v17 a = Real.sqrt ((T a - 1) ^ 2 - 1) := by
  simp [v17, v16, v15, v13_eq, v12, pow_two, sub_eq_add_neg]

theorem v23_eq (a : ℝ) : v23 a = fSlope a := by
  simp only [v23, v22, v21, v20, v19, v18, v2, v11_eq, v7_eq,
    v13_eq, v17_eq, fSlope, div_eq_mul_inv]

theorem v27_eq (a : ℝ) : v27 a = Real.sqrt (4 - (T a - 1) ^ 2) := by
  simp [v27, v26, v24, v25, v15, v13_eq, pow_two, sub_eq_add_neg]

theorem v33_eq (a : ℝ) : v33 a = jSlope a := by
  have h22 : v22 a = -fSlope a := by
    simpa only [v23, neg_neg] using (congrArg Neg.neg (v23_eq a))
  simp only [v33, v31, h22, v30, v21, v29, v28, v2, v11_eq, v7_eq,
    v27_eq, v32, jSlope, div_eq_mul_inv]
  norm_num
  ring

theorem v35_eq (a : ℝ) : v35 a = (T a - 1) / 2 := by
  simp [v35, v13_eq, v34, div_eq_mul_inv]

private theorem arcsin_turn_le {x y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) (hs : x ≤ Real.sin (Real.pi * y)) :
    Real.arcsin x / Real.pi ≤ y := by
  have h := Real.arcsin_le_arcsin hs
  rw [Real.arcsin_sin (by nlinarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi * y)
    (by nlinarith [Real.pi_pos] : Real.pi * y ≤ Real.pi / 2)] at h
  exact (div_le_iff₀ Real.pi_pos).mpr (by nlinarith)

private theorem arccos_turn_le {x y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hs : Real.cos (Real.pi * y) ≤ x) :
    Real.arccos x / Real.pi ≤ y := by
  have h := Real.arccos_le_arccos hs
  rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le hy0)
    (by nlinarith [Real.pi_pos] : Real.pi * y ≤ Real.pi)] at h
  exact (div_le_iff₀ Real.pi_pos).mpr (by nlinarith)

theorem F_value : F (2 / 45) ≤ 4986 / 25000 := by
  apply arcsin_turn_le (by norm_num) (by norm_num)
  have hratio := rF14.2
  rw [v14_eq] at hratio
  have hs := sinValueF_contains.1
  norm_num [bF14] at hratio
  norm_num at hs ⊢
  linarith

theorem J_value : J (1 / 32) ≤ 2483 / 12500 := by
  have hf : F (1 / 32) ≤ 206853 / 1000000 := by
    apply arcsin_turn_le (by norm_num) (by norm_num)
    have hratio := rJ14.2
    rw [v14_eq] at hratio
    have hs := sinValueJ_contains.1
    norm_num [bJ14] at hratio
    norm_num at hs ⊢
    simp only [one_div] at hratio ⊢
    linarith
  have hg : Real.arccos ((T (1 / 32) - 1) / 2) / Real.pi ≤ 23801 / 125000 := by
    apply arccos_turn_le (by norm_num) (by norm_num)
    have hratio := rJ35.1
    rw [v35_eq] at hratio
    have hs := cosValueJ_contains.2
    norm_num [bJ35] at hratio
    norm_num at hs
    linarith
  unfold J
  linarith

theorem F_slope : -667 / 1000 ≤ fSlope (2 / 45) ∧
    fSlope (2 / 45) ≤ -333 / 500 := by
  have h := rF23
  rw [v23_eq] at h
  norm_num [Contains, bF23] at h
  constructor <;> linarith [h.1, h.2]

theorem J_slope : -169 / 250 ≤ jSlope (1 / 32) ∧
    jSlope (1 / 32) ≤ -27 / 40 := by
  have h := rJ33
  rw [v33_eq] at h
  norm_num [Contains, bJ33] at h
  constructor <;> linarith [h.1, h.2]

private theorem anchor_mem {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    (hs : Real.sin (Real.pi * a) < radius) : a ∈ Set.Ioo 0 A := by
  refine ⟨ha0, ?_⟩
  have harc := (Real.lt_arcsin_iff_sin_lt
    (show Real.pi * a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
    (show radius ∈ Set.Icc (-1 : ℝ) 1 from
      ⟨by linarith [radius_pos], DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_lt_one.le⟩)).mpr hs
  unfold A
  exact (lt_div_iff₀ Real.pi_pos).mpr (by nlinarith)

theorem F_anchor_mem : (2 / 45 : ℝ) ∈ Set.Ioo 0 A := by
  apply anchor_mem (by norm_num) (by norm_num)
  have hr := rF1.1
  rw [v1_eq] at hr
  have hs := sinF_contains.2
  norm_num [bF1] at hr
  norm_num at hs
  linarith

theorem J_anchor_mem : (1 / 32 : ℝ) ∈ Set.Ioo 0 A := by
  apply anchor_mem (by norm_num) (by norm_num)
  have hr := rJ1.1
  rw [v1_eq] at hr
  have hs := sinJ_contains.2
  norm_num [bJ1] at hr
  norm_num at hs
  linarith

theorem J_anchor_radial_lt : T (1 / 32) < 3 := by
  have h := rJ11.2
  rw [v11_eq] at h
  norm_num [bJ11] at h
  linarith

end
end DiskCovering.N19.Lower.Energy.Scalar.B14Anchors
