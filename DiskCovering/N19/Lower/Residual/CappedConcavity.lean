module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Tactic

@[expose] public section

/-!
The resource-allocation step in the central-H geometry.  The envelope is
written with the original two caps.  Its proof needs monotonicity and
concavity, never differentiability across the cap seam.
-/
namespace DiskCovering.N19.Lower.Residual.Hexagon.CappedConcavity

/-- Moving two arguments toward each other, at fixed sum, increases the
sum of a concave function.  Both original endpoints belong to the domain. -/
theorem balance {f : ℝ → ℝ} {S : Set ℝ} (hf : ConcaveOn ℝ S f)
    {x a b y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hxa : x ≤ a) (hab : a ≤ b) (hby : b ≤ y) (hsum : x + y = a + b) :
    f x + f y ≤ f a + f b := by
  by_cases hxy : x = y
  · have ha : a = x := by linarith
    have hb : b = x := by linarith
    simp [hxy, ha, hb]
  have hxy' : x < y := lt_of_le_of_ne (hxa.trans (hab.trans hby)) hxy
  let t := (a - x) / (y - x)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxa) (sub_nonneg.mpr hxy'.le)
  have ht1 : t ≤ 1 := by
    apply (div_le_one (sub_pos.mpr hxy')).mpr
    linarith
  have htcomp : 0 ≤ 1 - t := by linarith
  have ha : (1 - t) * x + t * y = a := by
    dsimp [t]
    field_simp [ne_of_gt (sub_pos.mpr hxy')]
    ring
  have hb : t * x + (1 - t) * y = b := by
    nlinarith [ha]
  have h₀ := hf.2 hx hy htcomp ht0 (show (1 - t) + t = 1 by ring)
  have h₁ := hf.2 hx hy ht0 htcomp (show t + (1 - t) = 1 by ring)
  simp only [smul_eq_mul, ha, hb] at h₀ h₁
  nlinarith

/-- Exact capped allocation used in central_h_interval.cpp. -/
def H (f : ℝ → ℝ) (Q c₁ c₂ : ℝ) : ℝ :=
  f (min Q c₁) + f (min (2 * Q - min Q c₁) c₂)

/-- Two actual squared support radii lie below their individual caps and
have total at most `2*Q`.  Their capacities are bounded by `H`. -/
theorem two_resource_bound {f : ℝ → ℝ} {L Q c₁ c₂ x y : ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici L) f)
    (hmono : MonotoneOn f (Set.Ici L))
    (hx : L ≤ x) (hy : L ≤ y) (hcap : c₁ ≤ c₂)
    (hxc : x ≤ c₁) (hyc : y ≤ c₂) (hbudget : x + y ≤ 2 * Q) :
    f x + f y ≤ H f Q c₁ c₂ := by
  have hc₁ : L ≤ c₁ := hx.trans hxc
  have hc₂ : L ≤ c₂ := hy.trans hyc
  have hQ : L ≤ Q := by linarith
  by_cases hQc : Q ≤ c₁
  · have hm : L ≤ (x + y) / 2 := by linarith
    have hmq : (x + y) / 2 ≤ Q := by linarith
    have hj := hconc.2 hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    have he : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 := by ring
    simp only [smul_eq_mul, he] at hj
    have hu := hmono hm hQ hmq
    have hH : H f Q c₁ c₂ = 2 * f Q := by
      simp only [H, min_eq_left hQc]
      have he : 2 * Q - Q = Q := by ring
      rw [he, min_eq_left (hQc.trans hcap)]
      ring
    rw [hH]
    linarith
  · have hcQ : c₁ ≤ Q := le_of_lt (lt_of_not_ge hQc)
    simp only [H, min_eq_right hcQ]
    by_cases hsat : c₂ ≤ 2 * Q - c₁
    · rw [min_eq_right hsat]
      exact add_le_add (hmono hx hc₁ hxc) (hmono hy hc₂ hyc)
    · have hfree : 2 * Q - c₁ ≤ c₂ := le_of_lt (lt_of_not_ge hsat)
      rw [min_eq_left hfree]
      have hly : L ≤ 2 * Q - x := by linarith
      have hygrow : y ≤ 2 * Q - x := by linarith
      have hgrow := hmono hy hly hygrow
      have hb := balance hconc hx hly hxc
        (show c₁ ≤ 2 * Q - c₁ by linarith)
        (show 2 * Q - c₁ ≤ 2 * Q - x by linarith)
        (show x + (2 * Q - x) = c₁ + (2 * Q - c₁) by ring)
      linarith

/-- At the second/third branch seam, the formulas agree in value.  This
identity intentionally makes no claim about equality of their derivatives. -/
theorem saturated_seam {f : ℝ → ℝ} {Q c₁ c₂ : ℝ}
    (h : 2 * Q - c₁ = c₂) :
    f c₁ + f (2 * Q - c₁) = f c₁ + f c₂ := by rw [h]

/-- Increasing the joint budget and each individual cap increases the
maximal concave capacity.  This justifies the central range checker's
upper-endpoint allocation, and avoids subtracting an interval lower cap. -/
theorem H_mono_resources {f : ℝ → ℝ} {L Q Q' c₁ c₂ c₁' c₂' : ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici L) f)
    (hmono : MonotoneOn f (Set.Ici L))
    (hLQ : L ≤ Q) (hLc : L ≤ c₁) (hcc : c₁ ≤ c₂)
    (hQ : Q ≤ Q') (hc₁ : c₁ ≤ c₁') (hc₂ : c₂ ≤ c₂') (hcc' : c₁' ≤ c₂') :
    H f Q c₁ c₂ ≤ H f Q' c₁' c₂' := by
  let x := min Q c₁
  let y := min (2 * Q - x) c₂
  have hxL : L ≤ x := le_min hLQ hLc
  have hxQ : x ≤ Q := min_le_left _ _
  have hxc : x ≤ c₁ := min_le_right _ _
  have hyL : L ≤ y := le_min (by linarith) (hLc.trans hcc)
  have hyQ : y ≤ 2 * Q - x := min_le_left _ _
  have hyc : y ≤ c₂ := min_le_right _ _
  exact two_resource_bound hconc hmono hxL hyL hcc'
    (hxc.trans hc₁) (hyc.trans hc₂) (by linarith)

end DiskCovering.N19.Lower.Residual.Hexagon.CappedConcavity
