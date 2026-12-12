module

public import DiskCovering.Geometry.Circle.CirclePairInnerPoint
public import DiskCovering.Geometry.Basic.CoverStability

@[expose] public section

/-! Polynomial identities and radial bounds for a point equidistant from the
ends of a chord. The signed unit-lens bounds apply also to the degenerate chord. -/

namespace DiskCovering.Geometry.Circle.EqualRadiusBisector
open DiskCovering.Geometry.Basic (blend cross dot length length_le_of_sq_le length_vsub_swap length_vsub_triangle sqNorm sqNorm_nonneg vsub)

noncomputable section

def middle (x y : Point) : Point := ((x.1 + y.1) / 2, (x.2 + y.2) / 2)

private theorem middle_eq_midpoint (x y : Point) :
    middle x y = DiskCovering.Geometry.Circle.CirclePairInnerPoint.midpoint x y := by
  apply Prod.ext <;> dsimp [middle, DiskCovering.Geometry.Circle.CirclePairInnerPoint.midpoint, blend] <;> ring

def normal (x y c : Point) : Point := vsub c (middle x y)

theorem gram (x y : Point) :
    (dot x y)^2 + (cross x y)^2 = sqNorm x * sqNorm y := by
  unfold dot cross sqNorm
  ring

private theorem perpendicular_gram (a m u : Point) (h : dot a u = 0) :
    sqNorm a * (dot m u)^2 = sqNorm u * (cross a m)^2 := by
  have expand :
      sqNorm a * (dot m u)^2 - sqNorm u * (cross a m)^2 =
        dot a u * (2 * dot a m * dot m u - dot a u * sqNorm m) := by
    unfold dot sqNorm cross
    ring
  rw [h, zero_mul, sub_eq_zero] at expand
  exact expand

/-- Two squared identities with the same chord and the same witness. -/
theorem conservation {x y c : Point} (eq : sqDist c x = sqDist c y) :
    let d := sqDist x y
    let e := sqDist c x
    let j := cross x y
    4 * e - d = 4 * sqNorm (normal x y c) ∧
      d * (e + dot x y - sqNorm c)^2 = (4 * e - d) * j^2 := by
  dsimp only
  have pyth := DiskCovering.Geometry.Circle.CirclePairInnerPoint.bisector_pythagoras eq
  rw [← middle_eq_midpoint] at pyth
  change sqDist c x = sqNorm (normal x y c) + sqDist x y / 4 at pyth
  have len : 4 * sqDist c x - sqDist x y = 4 * sqNorm (normal x y c) := by
    linarith only [pyth]
  refine ⟨len, ?_⟩
  have perp : dot (vsub x y) (normal x y c) = 0 := by
    dsimp [normal, middle, vsub, dot, sqDist] at eq ⊢
    linear_combination -(1/2 : ℝ) * eq
  have proj : sqDist c x + dot x y - sqNorm c = -2 * dot (middle x y) (normal x y c) := by
    dsimp [normal, middle, vsub, dot, sqDist, sqNorm] at eq ⊢
    linear_combination (1/2 : ℝ) * eq
  have cross_mid : cross (vsub x y) (middle x y) = cross x y := by
    dsimp [middle, cross, vsub]
    ring
  have key := perpendicular_gram (vsub x y) (middle x y) (normal x y c) perp
  change sqDist x y * (dot (middle x y) (normal x y c))^2 = _ at key
  rw [cross_mid] at key
  rw [proj, len]
  linear_combination 4 * key

private theorem inner_squared {d e j q : ℝ} (hd : 0 ≤ d) (hj : 0 ≤ j)
    (hcap : e ≤ 1) (hlens : 0 ≤ 4 * e - d)
    (hconservation : d * q^2 = (4 * e - d) * j)
    (hcut : d * (4 - d) ≤ 4 * j) :
    d * (1 - e + q)^2 ≤ (4 - d) * j := by
  have hwidth : 0 ≤ 4 - d := by linarith only [hlens, hcap]
  rcases hj.eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero] at hcut hconservation ⊢
    rcases mul_eq_zero.mp (le_antisymm hcut (mul_nonneg hd hwidth)) with half | half
    · simp [half]
    · have he : e = 1 := by linarith only [hcap, hlens, half]
      simpa [he] using hconservation.le
  · have hyoung : 4 * d * q ≤ d * (4 * e - d) + 4 * j := by
      apply le_of_mul_le_mul_right _ hpos
      nlinarith only [sq_nonneg (d * q - 2 * j), congrArg (d * ·) hconservation]
    have hdelta : d * (1 - e + 2 * q) ≤ 4 * j := by
      nlinarith only [hyoung, hcut, mul_nonneg hd (sub_nonneg.mpr hcap)]
    nlinarith only [hconservation,
      mul_le_mul_of_nonneg_left hdelta (sub_nonneg.mpr hcap)]

/-- Signed radial constraints on a single physical equal-distance witness
within squared distance one of the two chord ends. -/
theorem radial {x y c : Point} (eq : sqDist c x = sqDist c y) (cap : sqDist c x ≤ 1) :
    let d := sqDist x y
    let j := cross x y
    let g := sqNorm c - 1 - dot x y
    let h := 1 + dot x y - sqNorm c
    (0 ≤ g → d * g^2 ≤ (4 - d) * j^2) ∧
      (sqNorm x - sqNorm y)^2 ≤ 4 * sqNorm c * d ∧
      (d * (4 - d) ≤ 4 * j^2 → 0 ≤ h → d * h^2 ≤ (4 - d) * j^2) ∧
      length (middle x y) ≤ length c + Real.sqrt (1 - d / 4) := by
  dsimp only
  let d := sqDist x y
  let e := sqDist c x
  let j := cross x y
  let q := e + dot x y - sqNorm c
  have hd : 0 ≤ d := sqNorm_nonneg (vsub x y)
  have hj : 0 ≤ j^2 := sq_nonneg j
  obtain ⟨len, conserve⟩ := conservation eq
  change 4 * e - d = 4 * sqNorm (normal x y c) at len
  change d * q^2 = (4 * e - d) * j^2 at conserve
  have he : e ≤ 1 := cap
  have hlens : 0 ≤ 4 * e - d := by
    rw [len]
    exact mul_nonneg (by norm_num) (sqNorm_nonneg _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · let g := sqNorm c - 1 - dot x y
    change 0 ≤ g → d * g^2 ≤ (4 - d) * j^2
    intro hg
    have hq : g ≤ -q := by dsimp only [g, q]; linarith only [he]
    calc
      d * g^2 ≤ d * (-q)^2 :=
        mul_le_mul_of_nonneg_left ((sq_le_sq₀ hg (hg.trans hq)).2 hq) hd
      _ = (4 * e - d) * j^2 := by rw [neg_sq, conserve]
      _ ≤ (4 - d) * j^2 := mul_le_mul_of_nonneg_right (by linarith only [he]) hj
  · have spread : sqNorm x - sqNorm y = 2 * dot (vsub x y) c := by
      unfold sqNorm dot vsub sqDist at *
      linear_combination eq
    have h := gram (vsub x y) c
    change (dot (vsub x y) c)^2 + (cross (vsub x y) c)^2 = d * sqNorm c at h
    rw [spread]
    nlinarith only [h, sq_nonneg (cross (vsub x y) c)]
  · change d * (4 - d) ≤ 4 * j^2 → 0 ≤ 1 + dot x y - sqNorm c → _
    intro cut _
    have shift : 1 + dot x y - sqNorm c = 1 - e + q := by dsimp only [q]; ring
    rw [shift]
    exact inner_squared hd hj he hlens conserve cut
  · have lim : 0 ≤ 1 - d / 4 := by linarith only [hlens, he]
    have hnormal : length (normal x y c) ≤ Real.sqrt (1 - d / 4) := by
      apply length_le_of_sq_le (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt lim]
      linarith only [len, he]
    have tri := length_vsub_triangle (middle x y) c (0, 0)
    have zero (p : Point) : vsub p (0, 0) = p := by simp [vsub]
    rw [zero, zero, length_vsub_swap (middle x y) c] at tri
    change length (middle x y) ≤ length (normal x y c) + length c at tri
    change length (middle x y) ≤ length c + Real.sqrt (1 - d / 4)
    exact tri.trans (by linarith only [hnormal])

end
end DiskCovering.Geometry.Circle.EqualRadiusBisector
