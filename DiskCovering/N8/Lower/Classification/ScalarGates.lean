module

public import DiskCovering.N8.Root.ExactRoot
public import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

/-! Generated exact rational interval proofs.
Every gate is tied to the imported exact radius and an explicit real
formula. A Python PASS does not establish Lean kernel acceptance. -/

namespace DiskCovering.N8.Lower.Classification.ScalarGates
open Root (lower radius radius_isolated upper)
open Exact.Interval
noncomputable section

def a : ℝ := (Real.arcsin radius)

def b : ℝ := (Real.arcsin (2 * radius))

private def v0 : ℝ := radius
private def b0 : Bounds := ⟨(278151167445393 / 625000000000000), (4450418679126289 / 10000000000000000)⟩
private theorem h0 : Contains b0 v0 := by
  constructor
  · have h := radius_isolated.1.le
    norm_num [b0, v0, lower] at h ⊢
    exact h
  · have h := radius_isolated.2.le
    norm_num [b0, v0, upper] at h ⊢
    exact h

private def v1 : ℝ := Real.pi
private def b1 : Bounds := ⟨(157079632679489661923 / 50000000000000000000), (314159265358979323847 / 100000000000000000000)⟩
private theorem h1 : Contains b1 v1 := by
  have h := Exact.Interval.ScalarTrigInterval.pi_contains
  norm_num [Contains, b1, v1, Exact.Interval.ScalarTrigInterval.piBounds] at h ⊢
  exact h

private def v2 : ℝ := (Real.arcsin v0)
private def b2 : Bounds := ⟨(115305253363 / 250000000000), (92244202691 / 200000000000)⟩
private theorem h2 : Contains b2 v2 := by
  exact Exact.Interval.ScalarTrigInterval.arcsin_contains
    (222520933955783579 / 500000000000000000) (445041867911567159 / 1000000000000000000)
    (55630233489281711 / 125000000000000000) (445041867914253689 / 1000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h0

private def v3 : ℝ := 2
private def b3 : Bounds := ⟨2, 2⟩
private theorem h3 : Contains b3 v3 := by
  norm_num [Contains, b3, v3]

private def v4 : ℝ := (v3 * v0)
private def b4 : Bounds := ⟨(35603349433 / 40000000000), (445041867913 / 500000000000)⟩
private theorem h4 : Contains b4 v4 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b3 b0 b4) h3 h0

private def v5 : ℝ := (Real.arcsin v4)
private def b5 : Bounds := ⟨(1097528849543 / 1000000000000), (274382212387 / 250000000000)⟩
private theorem h5 : Contains b5 v5 := by
  exact Exact.Interval.ScalarTrigInterval.arcsin_contains
    (890083735824319819 / 1000000000000000000) (44504186791215991 / 50000000000000000)
    (222520933956649701 / 250000000000000000) (178016747165319761 / 200000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h4

private def v6 : ℝ := (v0 ^ 2)
private def b6 : Bounds := ⟨(39612452839 / 200000000000), (49515566049 / 250000000000)⟩
private theorem h6 : Contains b6 v6 := by
  simpa only [v6, pow_two] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b0 b0 b6) h0 h0)

private def v7 : ℝ := (789 / 2000)
private def b7 : Bounds := ⟨(789 / 2000), (789 / 2000)⟩
private theorem h7 : Contains b7 v7 := by
  norm_num [Contains, b7, v7]

private def v8 : ℝ := (v0 - v7)
private def b8 : Bounds := ⟨(6317733489 / 125000000000), (50541867913 / 1000000000000)⟩
private theorem h8 : Contains b8 v8 := by
  simpa only [v8, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b0 ⟨(-789 / 2000), (-789 / 2000)⟩ b8) h0
      (Exact.Interval.neg (by decide +kernel : CheckNeg b7 ⟨(-789 / 2000), (-789 / 2000)⟩) h7))

private def v9 : ℝ := (1 / 2)
private def b9 : Bounds := ⟨(1 / 2), (1 / 2)⟩
private theorem h9 : Contains b9 v9 := by
  norm_num [Contains, b9, v9]

private def v10 : ℝ := (v9 - v0)
private def b10 : Bounds := ⟨(54958132087 / 1000000000000), (6869766511 / 125000000000)⟩
private theorem h10 : Contains b10 v10 := by
  simpa only [v10, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b9 ⟨(-4450418679126289 / 10000000000000000), (-278151167445393 / 625000000000000)⟩ b10) h9
      (Exact.Interval.neg (by decide +kernel : CheckNeg b0 ⟨(-4450418679126289 / 10000000000000000), (-278151167445393 / 625000000000000)⟩) h0))

private def v11 : ℝ := 8
private def b11 : Bounds := ⟨8, 8⟩
private theorem h11 : Contains b11 v11 := by
  norm_num [Contains, b11, v11]

private def v12 : ℝ := (v11 * v0)
private def b12 : Bounds := ⟨(3560334943301 / 1000000000000), (1780167471651 / 500000000000)⟩
private theorem h12 : Contains b12 v12 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b11 b0 b12) h11 h0

private def v13 : ℝ := (v6 - v12)
private def b13 : Bounds := ⟨(-3362272679107 / 1000000000000), (-672454535821 / 200000000000)⟩
private theorem h13 : Contains b13 v13 := by
  simpa only [v13, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b6 ⟨(-1780167471651 / 500000000000), (-3560334943301 / 1000000000000)⟩ b13) h6
      (Exact.Interval.neg (by decide +kernel : CheckNeg b12 ⟨(-1780167471651 / 500000000000), (-3560334943301 / 1000000000000)⟩) h12))

private def v14 : ℝ := 3
private def b14 : Bounds := ⟨3, 3⟩
private theorem h14 : Contains b14 v14 := by
  norm_num [Contains, b14, v14]

private def v15 : ℝ := (v13 + v14)
private def b15 : Bounds := ⟨(-362272679107 / 1000000000000), (-72454535821 / 200000000000)⟩
private theorem h15 : Contains b15 v15 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b13 b14 b15) h13 h14

private def v16 : ℝ := (-v15)
private def b16 : Bounds := ⟨(72454535821 / 200000000000), (362272679107 / 1000000000000)⟩
private theorem h16 : Contains b16 v16 := by
  exact Exact.Interval.neg (by decide +kernel : CheckNeg b15 b16) h15

private def v17 : ℝ := 4
private def b17 : Bounds := ⟨4, 4⟩
private theorem h17 : Contains b17 v17 := by
  norm_num [Contains, b17, v17]

private def v18 : ℝ := (v16 / v17)
private def b18 : Bounds := ⟨(5660510611 / 62500000000), (90568169777 / 1000000000000)⟩
private theorem h18 : Contains b18 v18 := by
  simpa only [v18, div_eq_mul_inv] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b16 ⟨(1 / 4), (1 / 4)⟩ b18) h16
      (Exact.Interval.inv (by decide +kernel : CheckInv b17 ⟨(1 / 4), (1 / 4)⟩) h17))

private def v19 : ℝ := 6
private def b19 : Bounds := ⟨6, 6⟩
private theorem h19 : Contains b19 v19 := by
  norm_num [Contains, b19, v19]

private def v20 : ℝ := (v19 * v2)
private def b20 : Bounds := ⟨(345915760089 / 125000000000), (276732608073 / 100000000000)⟩
private theorem h20 : Contains b20 v20 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b19 b2 b20) h19 h2

private def v21 : ℝ := (v1 - v20)
private def b21 : Bounds := ⟨(374266572859 / 1000000000000), (187133286439 / 500000000000)⟩
private theorem h21 : Contains b21 v21 := by
  simpa only [v21, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b1 ⟨(-276732608073 / 100000000000), (-345915760089 / 125000000000)⟩ b21) h1
      (Exact.Interval.neg (by decide +kernel : CheckNeg b20 ⟨(-276732608073 / 100000000000), (-345915760089 / 125000000000)⟩) h20))

private def v22 : ℝ := (v17 * v2)
private def b22 : Bounds := ⟨(115305253363 / 62500000000), (92244202691 / 50000000000)⟩
private theorem h22 : Contains b22 v22 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b17 b2 b22) h17 h2

private def v23 : ℝ := (v1 - v22)
private def b23 : Bounds := ⟨(1296708599769 / 1000000000000), (648354299891 / 500000000000)⟩
private theorem h23 : Contains b23 v23 := by
  simpa only [v23, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b1 ⟨(-92244202691 / 50000000000), (-115305253363 / 62500000000)⟩ b23) h1
      (Exact.Interval.neg (by decide +kernel : CheckNeg b22 ⟨(-92244202691 / 50000000000), (-115305253363 / 62500000000)⟩) h22))

private def v24 : ℝ := (v23 - v5)
private def b24 : Bounds := ⟨(199179750221 / 1000000000000), (199179750239 / 1000000000000)⟩
private theorem h24 : Contains b24 v24 := by
  simpa only [v24, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b23 ⟨(-274382212387 / 250000000000), (-1097528849543 / 1000000000000)⟩ b24) h23
      (Exact.Interval.neg (by decide +kernel : CheckNeg b5 ⟨(-274382212387 / 250000000000), (-1097528849543 / 1000000000000)⟩) h5))

/-- Actual strict scalar gate; rational lower margin is 6317733489/125000000000. -/
theorem radius_gt_789_over_2000 : 0 < (radius - (789 / 2000)) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b8.lo) h8
  simpa only [v0, v7, v8, a, b] using h

/-- Actual strict scalar gate; rational lower margin is 54958132087/1000000000000. -/
theorem radius_lt_half : 0 < ((1 / 2) - radius) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b10.lo) h10
  simpa only [v0, v9, v10, a, b] using h

/-- Actual strict scalar gate; rational lower margin is 5660510611/62500000000. -/
theorem wheel_endpoint_derivative_negative : 0 < ((-(((radius ^ 2) - (8 * radius)) + 3)) / 4) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b18.lo) h18
  simpa only [v0, v6, v11, v12, v13, v14, v15, v16, v17, v18, a, b] using h

/-- Actual strict scalar gate; rational lower margin is 374266572859/1000000000000. -/
theorem boundary_count : 0 < (Real.pi - (6 * a)) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b21.lo) h21
  simpa only [v0, v1, v2, v19, v20, v21, a, b] using h

/-- Actual strict scalar gate; rational lower margin is 199179750221/1000000000000. -/
theorem outer_triple_exclusion : 0 < ((Real.pi - (4 * a)) - b) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b24.lo) h24
  simpa only [v0, v1, v2, v3, v4, v5, v17, v22, v23, v24, a, b] using h

end
end DiskCovering.N8.Lower.Classification.ScalarGates
