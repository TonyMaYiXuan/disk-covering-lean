module

public import DiskCovering.N26.Lower.Candidate.Incidence
public import DiskCovering.Energy.Harmonic.HarmonicFourier

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate
open Geometry.Basic (cross dot sqNorm)
open scoped BigOperators
noncomputable section

def unitAt (a : ℝ) : Point := (Real.cos a, Real.sin a)

theorem unitAt_norm (a : ℝ) : sqNorm (unitAt a) = 1 := by
  dsimp [sqNorm, unitAt]
  linarith [Real.sin_sq_add_cos_sq a]

theorem four_directions (q z : Point) (x y : ℝ) (hu : sqNorm q = 1)
    (hxp : dot z q ≤ x) (hxm : -dot z q ≤ x)
    (hyp : cross q z ≤ y) (hym : -cross q z ≤ y) : sqNorm z ≤ x^2+y^2 := by
  have decomposition : sqNorm z * sqNorm q = (dot z q)^2 + (cross q z)^2 := by
    dsimp [sqNorm, dot, cross]
    ring
  rw [hu, mul_one] at decomposition
  have hx := mul_nonneg (sub_nonneg.mpr hxp) (show 0 ≤ x + dot z q by linarith)
  have hy := mul_nonneg (sub_nonneg.mpr hyp) (show 0 ≤ y + cross q z by linarith)
  nlinarith

theorem parallel_component (D θ : Anchor → ℝ) (a : ℝ) :
    dot (Energy.Harmonic.HarmonicFourier.point D θ) (unitAt a) =
      ∑ j, D j * Real.cos (θ j - a) := by
  dsimp [dot, Energy.Harmonic.HarmonicFourier.point, unitAt]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.cos_sub]
  ring

theorem perpendicular_component (D θ : Anchor → ℝ) (a : ℝ) :
    cross (unitAt a) (Energy.Harmonic.HarmonicFourier.point D θ) =
      ∑ j, D j * Real.sin (θ j - a) := by
  dsimp [cross, Energy.Harmonic.HarmonicFourier.point, unitAt]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.sin_sub]
  ring

/-- Four independent interval upper bounds are taken in *one* reference frame. -/
theorem response_square_of_projections (D θ : Anchor → ℝ) (ref : Anchor)
    (up down left right : Anchor → ℝ) (X Y : ℝ)
    (hr : ∀ j, D j * Real.cos (θ j - θ ref) ≤ right j)
    (hl : ∀ j, -(D j * Real.cos (θ j - θ ref)) ≤ left j)
    (hu : ∀ j, D j * Real.sin (θ j - θ ref) ≤ up j)
    (hd : ∀ j, -(D j * Real.sin (θ j - θ ref)) ≤ down j)
    (hrX : (∑ j, right j) ≤ X) (hlX : (∑ j, left j) ≤ X)
    (huY : (∑ j, up j) ≤ Y) (hdY : (∑ j, down j) ≤ Y) :
    sqNorm (Energy.Harmonic.HarmonicFourier.point D θ) ≤ X^2 + Y^2 := by
  apply four_directions (unitAt (θ ref)) _ X Y (unitAt_norm _)
  · rw [parallel_component]
    exact le_trans (Finset.sum_le_sum (fun j _ => hr j)) hrX
  · rw [parallel_component, ← Finset.sum_neg_distrib]
    exact le_trans (Finset.sum_le_sum (fun j _ => hl j)) hlX
  · rw [perpendicular_component]
    exact le_trans (Finset.sum_le_sum (fun j _ => hu j)) huY
  · rw [perpendicular_component, ← Finset.sum_neg_distrib]
    exact le_trans (Finset.sum_le_sum (fun j _ => hd j)) hdY

theorem variance_guard {r l : ℝ} (h : l^2 ≤ (27/10 : ℝ) * r^2) :
    (1/7 : ℝ) * (l+r)^2 ≤ r^2 := by
  nlinarith [sq_nonneg (l - 5*r/3), sq_nonneg r]

end
end DiskCovering.N26.Lower.Candidate
