module

public import DiskCovering.N26.Lower.Candidate.Hessian.Accepted

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Hessian
open scoped BigOperators
open Energy.Harmonic.HarmonicFourier
noncomputable section

def gapCap : ℝ := 37705402307/500000000000
def surplus : ℝ := 16*gapCap-1

theorem surplus_pos : 0 < surplus := by norm_num [surplus,gapCap]

def deficit (d : Anchor → ℝ) (i : Anchor) : ℝ := (gapCap-d i)/surplus

def Lifted (θ : Anchor → ℝ) : Prop :=
  ∃ β : ℝ, ∃ x : Anchor → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
    ∀ j, θ j = β + cappedAngles gapCap surplus x j

/-- Ordered boundary-angle gaps give barycentric coordinates, also when a gap
    meets the cap or has zero length. The offset β is in radians, d in turns. -/
theorem lifted_of_gaps (θ d : Anchor → ℝ) (β : ℝ) (hc : ∀ i, d i ≤ gapCap)
    (hs : ∑ i, d i = 1) (hp : ∀ j, θ j = β + 2*Real.pi*(∑ i, if i<j then d i else 0)) :
    Lifted θ := by
  refine ⟨β,deficit d,fun i => div_nonneg (sub_nonneg.mpr (hc i)) surplus_pos.le,?_,?_⟩
  · simp only [deficit,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,hs]
    simp [surplus,show (16*gapCap-1) ≠ 0 from surplus_pos.ne']
  · intro j
    rw [hp j]
    apply congrArg (fun z : ℝ => β+z)
    unfold cappedAngles
    apply congrArg (fun z : ℝ => 2*Real.pi*z)
    have hcount : (∑ i : Anchor, if i<j then (1:ℝ) else 0) = j.val := by
      have he : (Finset.univ : Finset Anchor).filter (fun i => i<j) = Finset.Iio j := by
        ext i
        simp
      simp [he,Fin.card_Iio]
    have hd (i : Anchor) : (if i<j then d i else 0) =
        (if i<j then (1:ℝ) else 0)*gapCap-surplus*(if i<j then deficit d i else 0) := by
      by_cases hi : i<j
      · simp only [ite_eq_left hi,one_mul,deficit]
        field_simp [surplus_pos.ne']
        ring
      · simp [hi]
    simp_rw [hd]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,hcount]

private theorem capped_convex (x y : Anchor → ℝ) (t : ℝ) (j : Anchor) :
    cappedAngles gapCap surplus (fun i => (1-t)*x i+t*y i) j =
      (1-t)*cappedAngles gapCap surplus x j+t*cappedAngles gapCap surplus y j := by
  unfold cappedAngles
  have term (i : Anchor) :
      (if i<j then (1-t)*x i+t*y i else 0) =
        (1-t)*(if i<j then x i else 0)+t*(if i<j then y i else 0) := by split_ifs <;> ring
  simp_rw [term]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  ring

theorem lifted_segment (θ h : Anchor → ℝ) (hθ : Lifted θ)
    (hη : Lifted (Energy.Analytic.CosinePolynomial.line θ h 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    Lifted (Energy.Analytic.CosinePolynomial.line θ h t) := by
  obtain ⟨a,x,hx,hs,hv⟩ := hθ
  obtain ⟨b,y,hy,hu,hw⟩ := hη
  refine ⟨(1-t)*a+t*b, fun i => (1-t)*x i+t*y i,?_,?_,?_⟩
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hx i)) (mul_nonneg ht.1 (hy i))
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hs,hu]
    ring
  · intro j
    have hj := hw j
    simp only [Energy.Analytic.CosinePolynomial.line,one_mul] at hj
    rw [capped_convex]
    unfold Energy.Analytic.CosinePolynomial.line
    linear_combination (1-t)*hv j + t*hj

def anchoredDirection (h : Anchor → ℝ) (j : Anchor) : ℝ := h j - h 0

def reducedDirection (h : Anchor → ℝ) (i : Fin 15) : ℝ := anchoredDirection h i.succ

private theorem shifted_phase (m : RawMode 16) (u : Anchor → ℝ) (c : ℝ) :
    Energy.Analytic.CosinePolynomial.phase (rawFrequencyReal m) (fun j => c+u j) =
      Energy.Analytic.CosinePolynomial.phase (rawFrequencyReal m) u := by
  rcases m with p|p
  · rw [raw_phase_pair,raw_phase_pair]
    ring
  · rw [raw_phase_fourth,raw_phase_fourth]
    ring

theorem second_anchored (C : RawMode 16 → ℝ) (g h : Anchor → ℝ) (β : ℝ) :
    Energy.Analytic.CosinePolynomial.second rawFrequencyReal C (fun j => β+g j) h =
      Energy.Analytic.CosinePolynomial.second rawFrequencyReal C g (anchoredDirection h) := by
  have hd (m : RawMode 16) :
      Energy.Analytic.CosinePolynomial.phase (rawFrequencyReal m) (anchoredDirection h) =
      Energy.Analytic.CosinePolynomial.phase (rawFrequencyReal m) h := by
    have he : anchoredDirection h = (fun j => -h 0 + h j) := by
      funext j
      unfold anchoredDirection
      ring
    rw [he]
    exact shifted_phase m h (-h 0)
  simp only [Energy.Analytic.CosinePolynomial.second,shifted_phase,hd]

theorem full_norm_eq (h : Anchor → ℝ) :
    (∑ j, (anchoredDirection h j)^2) = ∑ i, (reducedDirection h i)^2 := by
  rw [Fin.sum_univ_succ]
  simp [anchoredDirection,reducedDirection]

end
end DiskCovering.N26.Lower.Candidate.Hessian
