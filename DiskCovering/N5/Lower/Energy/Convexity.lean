module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

@[expose] public section

/-! Lower support for the five-anchor energy on the full angular gap domain. -/

namespace DiskCovering.N5.Lower.Energy.EnergyConvexity

open scoped BigOperators

noncomputable section

/-- Forward gaps in a lifted, cyclically ordered set of five anchor angles. -/
def gap (θ : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![θ 1 - θ 0, θ 2 - θ 1, θ 3 - θ 2, θ 4 - θ 3, 2 * Real.pi + θ 0 - θ 4]

/-- The shorter oriented chain for each edge, in lexicographic pair order. -/
def separation (θ : Fin 5 → ℝ) : Fin 10 → ℝ :=
  ![θ 1 - θ 0, θ 2 - θ 0, 2 * Real.pi + θ 0 - θ 3, 2 * Real.pi + θ 0 - θ 4,
    θ 2 - θ 1, θ 3 - θ 1, 2 * Real.pi + θ 1 - θ 4, θ 3 - θ 2, θ 4 - θ 2, θ 4 - θ 3]

/-- The five gaps of an admissible angular lift lie between zero and `β`. -/
def Admissible (β : ℝ) (θ : Fin 5 → ℝ) : Prop :=
  ∀ i, gap θ i ∈ Set.Icc 0 β

/-- The Schur energy on the five boundary anchors. -/
def energy (W : Fin 10 → ℝ) (θ : Fin 5 → ℝ) : ℝ :=
  ∑ i, W i * (2 - 2 * Real.cos (separation θ i))

/-- The first-order term of the anchor energy at `a`, in the direction `b - a`. -/
def tangent (W : Fin 10 → ℝ) (a b : Fin 5 → ℝ) : ℝ :=
  ∑ i, 2 * W i * Real.sin (separation a i) * (separation b i - separation a i)

/-- Squared angle deficits for the two ears whose chords are diameters at the candidate. -/
def earDeficits (β : ℝ) (θ : Fin 5 → ℝ) : ℝ :=
  (β - separation θ 4) ^ 2 + (β - separation θ 9) ^ 2

private def adjacent : Fin 10 → Bool :=
  ![true, false, false, true, true, false, false, true, false, true]

private def weightLimit : Fin 10 → ℝ :=
  ![0.450, 0.100, 0.100, 0.450, 0.430, 0.052, 0.036, 0.475, 0.052, 0.430]

/-- The required lower bounds on adjacent weights and upper bounds on diagonal weights. -/
structure WeightBounds (W : Fin 10 → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ W i
  adj01 : 0.450 ≤ W 0
  diag02 : W 1 ≤ 0.100
  diag03 : W 2 ≤ 0.100
  adj04 : 0.450 ≤ W 3
  adj12 : 0.430 ≤ W 4
  diag13 : W 5 ≤ 0.052
  diag14 : W 6 ≤ 0.036
  adj23 : 0.475 ≤ W 7
  diag24 : W 8 ≤ 0.052
  adj34 : 0.430 ≤ W 9

private theorem WeightBounds.bound {W : Fin 10 → ℝ} (hW : WeightBounds W) (i : Fin 10) :
    if adjacent i then weightLimit i ≤ W i else W i ≤ weightLimit i := by
  rcases hW with ⟨_, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  fin_cases i <;> simpa [adjacent, weightLimit] using
    (by first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 |
      exact h7 | exact h8 | exact h9)

private theorem separation_mem {β : ℝ} {θ : Fin 5 → ℝ} (hθ : Admissible β θ) (i : Fin 10) :
    separation θ i ∈ Set.Icc 0 (if adjacent i then β else 2 * β) := by
  have h0 := hθ 0
  have h1 := hθ 1
  have h2 := hθ 2
  have h3 := hθ 3
  have h4 := hθ 4
  simp [gap, Set.mem_Icc] at h0 h1 h2 h3 h4
  fin_cases i <;> simp [separation, adjacent, Set.mem_Icc] <;> constructor <;> linarith

private theorem cosine_tangent_lower {w k a b : ℝ}
    (hk : ∀ x ∈ Set.uIcc a b, k ≤ w * Real.cos x) :
    w * (2 - 2 * Real.cos a) + 2 * w * Real.sin a * (b - a) + k * (b - a) ^ 2 ≤
      w * (2 - 2 * Real.cos b) := by
  let f : ℝ → ℝ := fun x => w * (2 - 2 * Real.cos x) - k * x ^ 2
  let f' : ℝ → ℝ := fun x => 2 * w * Real.sin x - 2 * k * x
  have hder (x : ℝ) : HasDerivAt f (f' x) x := by
    have hcos := (hasDerivAt_const x (2 : ℝ)).sub ((Real.hasDerivAt_cos x).const_mul 2)
    have hsq := (hasDerivAt_pow 2 x).const_mul k
    change HasDerivAt (fun y => w * (2 - 2 * Real.cos y) - k * y ^ 2) _ x
    convert (hcos.const_mul w).sub hsq using 1
    dsimp [f']
    ring
  have hder' (x : ℝ) : HasDerivAt f' (2 * (w * Real.cos x - k)) x := by
    have hsin := (Real.hasDerivAt_sin x).const_mul (2 * w)
    have hlin := (hasDerivAt_id x).const_mul (2 * k)
    change HasDerivAt (fun y => 2 * w * Real.sin y - 2 * k * y) _ x
    convert hsin.sub hlin using 1
    · rfl
    · ring
  have hcv : ConvexOn ℝ (Set.uIcc a b) f :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_uIcc a b)
      (fun x _ => (hder x).continuousAt.continuousWithinAt)
      (fun x _ => (hder x).hasDerivWithinAt) (fun x _ => (hder' x).hasDerivWithinAt)
      (fun x hx => by linarith [hk x (interior_subset hx)])
  have ha : a ∈ Set.uIcc a b := Set.left_mem_uIcc
  have hb : b ∈ Set.uIcc a b := Set.right_mem_uIcc
  have htan : f a + f' a * (b - a) ≤ f b := by
    rcases lt_trichotomy a b with hab | rfl | hba
    · have h := hcv.le_slope_of_hasDerivAt ha hb hab (hder a)
      rw [slope_def_field] at h
      linarith [(le_div_iff₀ (sub_pos.mpr hab)).1 h]
    · simp
    · have h := hcv.slope_le_of_hasDerivAt hb ha hba (hder a)
      rw [slope_def_field] at h
      have h' := (div_le_iff₀ (sub_pos.mpr hba)).1 h
      linarith
  dsimp [f, f'] at htan
  linarith only [htan]

private def curvature (i : Fin 10) : ℝ :=
  weightLimit i * (if adjacent i then 1 / 4 else -7 / 8)

private theorem curvature_le {W : Fin 10 → ℝ} (hW : WeightBounds W) {β x : ℝ}
    (hβ : 0 ≤ β) (hπ : 2 * β ≤ Real.pi) (hc1 : 1 / 4 ≤ Real.cos β)
    (hc2 : -7 / 8 ≤ Real.cos (2 * β)) {i : Fin 10}
    (hx : x ∈ Set.Icc 0 (if adjacent i then β else 2 * β)) :
    curvature i ≤ W i * Real.cos x := by
  have hbound := hW.bound i
  by_cases h : adjacent i = true
  · simp [curvature, h] at hbound hx ⊢
    have hcx := Real.cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith) hx.2
    have hlow := mul_le_mul_of_nonneg_right hbound (by norm_num : 0 ≤ (1 / 4 : ℝ))
    simpa only [one_div] using hlow.trans (mul_le_mul_of_nonneg_left (hc1.trans hcx) (hW.nonneg i))
  · simp [curvature, h] at hbound hx ⊢
    have hcx := Real.cos_le_cos_of_nonneg_of_le_pi hx.1 hπ hx.2
    have hlow := mul_le_mul_of_nonpos_right hbound (by norm_num : (-7 / 8 : ℝ) ≤ 0)
    exact hlow.trans (mul_le_mul_of_nonneg_left (hc2.trans hcx) (hW.nonneg i))

/-- The rational curvature bound plus the two ear squares is nonnegative.
Reflection separates its four variables into symmetric and antisymmetric pairs. -/
private theorem curvature_form_nonneg (a b : Fin 5 → ℝ) :
    0 ≤ (∑ i, curvature i * (separation b i - separation a i) ^ 2) +
      (7 / 10) * ((separation b 4 - separation a 4) ^ 2 +
        (separation b 9 - separation a 9) ^ 2) := by
  let x := b 1 - a 1 - (b 0 - a 0)
  let y := b 2 - a 2 - (b 0 - a 0)
  let z := b 3 - a 3 - (b 0 - a 0)
  let w := b 4 - a 4 - (b 0 - a 0)
  let u := (x + w) / 2
  let v := (y + z) / 2
  let s := (x - w) / 2
  let t := (y - z) / 2
  calc
    0 ≤ (1749 / 1000) * (u - (508 / 583) * v) ^ 2 + (491 / 23320) * v ^ 2 +
        (1623 / 1000) * (s - (1706 / 1623) * t) ^ 2 + (12479 / 405750) * t ^ 2 := by
      positivity
    _ = _ := by
      norm_num [Fin.sum_univ_succ, curvature, weightLimit, adjacent, separation]
      dsimp [u, v, s, t, x, y, z, w]
      ring

/-- A stationary candidate with both ear gaps saturated minimizes the anchor
energy after adding the two ear-deficit squares. -/
theorem energy_lower {W : Fin 10 → ℝ} (hW : WeightBounds W) {β : ℝ}
    (hβ : 0 ≤ β) (hπ : 2 * β ≤ Real.pi) (hc1 : 1 / 4 ≤ Real.cos β)
    (hc2 : -7 / 8 ≤ Real.cos (2 * β)) {a b : Fin 5 → ℝ}
    (ha : Admissible β a) (hb : Admissible β b)
    (hstationary : tangent W a b = 0)
    (hear1 : separation a 4 = β) (hear2 : separation a 9 = β) :
    energy W a ≤ energy W b + (7 / 10) * earDeficits β b := by
  have hterm (i : Fin 10) :
      W i * (2 - 2 * Real.cos (separation a i)) +
          2 * W i * Real.sin (separation a i) * (separation b i - separation a i) +
          curvature i * (separation b i - separation a i) ^ 2 ≤
        W i * (2 - 2 * Real.cos (separation b i)) := by
    apply cosine_tangent_lower
    intro x hx
    apply curvature_le hW hβ hπ hc1 hc2
    exact Set.uIcc_subset_Icc (separation_mem ha i) (separation_mem hb i) hx
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 10))) (fun i _ => hterm i)
  simp only [Finset.sum_add_distrib] at hsum
  change energy W a + tangent W a b + _ ≤ energy W b at hsum
  rw [hstationary, add_zero] at hsum
  have hquad := curvature_form_nonneg a b
  rw [hear1, hear2] at hquad
  have hsquares : (separation b 4 - β) ^ 2 + (separation b 9 - β) ^ 2 = earDeficits β b := by
    unfold earDeficits
    ring
  rw [hsquares] at hquad
  linarith

/-- The trig and size bounds used by the scalar comparison, obtained from a
single coarse rational bound on the radius. -/
theorem radius_angle_bounds {r β : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 0.61)
    (hβ : β = 2 * Real.arcsin r) :
    0 ≤ β ∧ β ≤ 4 / 3 ∧ 2 * β ≤ Real.pi ∧
      1 / 4 ≤ Real.cos β ∧ -7 / 8 ≤ Real.cos (2 * β) := by
  have hasin0 : 0 ≤ Real.arcsin r := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hr0
  have hdom : r ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsin : r ≤ Real.sin (2 / 3) := by
    linarith [Real.sin_gt_sub_cube (x := 2 / 3) (by norm_num)]
  have hasin : Real.arcsin r ≤ 2 / 3 :=
    (Real.arcsin_le_iff_le_sin hdom
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩).2 hsin
  have hβarea : β ≤ 4 / 3 := by linarith
  have hcos : Real.cos β = 1 - 2 * r ^ 2 := by
    have hp := Real.sin_sq_add_cos_sq (Real.arcsin r)
    rw [Real.sin_arcsin hdom.1 hdom.2] at hp
    rw [hβ, Real.cos_two_mul]
    linarith
  have hc1 : 1 / 4 ≤ Real.cos β := by
    have hsq := (sq_le_sq₀ hr0 (by norm_num)).2 hr1
    linarith
  have hc2 : -7 / 8 ≤ Real.cos (2 * β) := by
    have hsq := (sq_le_sq₀ (by norm_num) (by linarith : 0 ≤ Real.cos β)).2 hc1
    rw [Real.cos_two_mul]
    linarith
  exact ⟨by linarith, hβarea, by linarith [Real.pi_gt_three], hc1, hc2⟩

/-- The other four gaps have a combined length of at most `4*β`. -/
theorem gap_lower {β : ℝ} {θ : Fin 5 → ℝ} (h : Admissible β θ) (i : Fin 5) :
    2 * Real.pi - 4 * β ≤ gap θ i := by
  have h0 := (h 0).2
  have h1 := (h 1).2
  have h2 := (h 2).2
  have h3 := (h 3).2
  have h4 := (h 4).2
  simp [gap] at h0 h1 h2 h3 h4
  fin_cases i <;> simp [gap] <;> linarith

/-- Each squared ear deficit costs less than the weighted squared chord
slack from its diameter budget. -/
theorem ear_deficit_le_chord_slack {β d e : ℝ} (hβ : β ≤ 4 / 3)
    (hgap : 2 * Real.pi - 4 * β ≤ d) (hdb : d ≤ β) (he : 0.38 ≤ e) :
    (7 / 10) * (β - d) ^ 2 ≤
      e * ((2 - 2 * Real.cos β) - (2 - 2 * Real.cos d)) := by
  have hd0 : 0 ≤ d := by linarith [Real.pi_gt_three]
  have hβπ : β ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hmin : Real.pi / 6 ≤ d := by linarith [Real.pi_gt_three]
  have hδ0 : 0 ≤ β - d := sub_nonneg.mpr hdb
  have hδ1 : β - d ≤ 1 / 2 := by linarith [Real.pi_gt_d2]
  have hs : 1 / 2 ≤ Real.sin d := by
    rw [← Real.sin_pi_div_six]
    exact Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hdb.trans hβπ⟩ hmin
  have htan := cosine_tangent_lower (a := d) (b := β) (w := 1) (k := 0) (by
    intro x hx
    rw [Set.uIcc_of_le hdb] at hx
    simpa only [one_mul] using
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans hβπ⟩)
  have hlinear : β - d ≤ (2 - 2 * Real.cos β) - (2 - 2 * Real.cos d) := by
    nlinarith only [htan, mul_le_mul_of_nonneg_right hs hδ0]
  calc
    _ ≤ (0.35 : ℝ) * (β - d) := by nlinarith only [mul_le_mul_of_nonneg_left hδ1 hδ0]
    _ ≤ e * (β - d) := mul_le_mul_of_nonneg_right (by linarith) hδ0
    _ ≤ _ := mul_le_mul_of_nonneg_left hlinear (by linarith)

end
end DiskCovering.N5.Lower.Energy.EnergyConvexity
