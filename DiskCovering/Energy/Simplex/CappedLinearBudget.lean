module

public import DiskCovering.Energy.Graph.AffineSchurChord

@[expose] public section

/-!
# Exact linear and negative-square budgets on a capped gap simplex

The gap vector is arbitrary in 0 ≤ gᵢ ≤ h, ∑gᵢ = 1. For every real
threshold b, c·g ≤ b+h∑max(cᵢ-b,0). This gives a full-domain bound on
each negative Gram direction without enumerating simplex vertices.

The coefficients, thresholds and radii can all be rational. Eigenvectors
used in discovery are never trusted: the consumer checks the rational
positive remainder H + ∑w vvᵀ and pays the complete negative squares.
-/

namespace DiskCovering.Energy.Simplex.CappedLinearBudget

open Graph.AffineSchurChord
open scoped BigOperators Matrix

noncomputable section

def linear {I : Type*} [Fintype I] (c g : I → ℝ) : ℝ := ∑ i, c i*g i

def thresholdUpper {I : Type*} [Fintype I] (c : I → ℝ) (h b : ℝ) : ℝ :=
  b+h*∑ i, max (c i-b) 0

/-- A dual upper bound for a capped unit-mass vector. No optimality or
sorting of the selected threshold is needed for soundness. -/
theorem threshold_upper {I : Type*} [Fintype I]
    (c g : I → ℝ) (h b : ℝ)
    (hg0 : ∀ i, 0≤g i) (hgh : ∀ i, g i≤h) (hgs : ∑ i, g i=1) :
    linear c g ≤ thresholdUpper c h b := by
  have hi (i : I) : (c i-b)*g i ≤ h*max (c i-b) 0 := by
    calc
      (c i-b)*g i ≤ max (c i-b) 0*g i :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hg0 i)
      _ ≤ max (c i-b) 0*h :=
        mul_le_mul_of_nonneg_left (hgh i) (le_max_right _ _)
      _ = _ := by ring
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  have he : linear c g=b+∑ i, (c i-b)*g i := by
    calc
      linear c g = b*(∑ i, g i)+∑ i, (c i-b)*g i := by
        simp only [linear,Finset.mul_sum,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hgs]; ring
  rw [←Finset.mul_sum] at hs
  unfold thresholdUpper
  linarith

theorem linear_sub {I : Type*} [Fintype I] (c g a : I → ℝ) :
    linear c (fun i => g i-a i)=linear c g-linear c a := by
  simp only [linear,mul_sub,Finset.sum_sub_distrib]

theorem linear_neg {I : Type*} [Fintype I] (c g : I → ℝ) :
    linear (fun i => -c i) g = -linear c g := by
  simp only [linear,neg_mul,Finset.sum_neg_distrib]

/-- Pay both signs of the same retained linear direction. -/
theorem displacement_abs_le {I : Type*} [Fintype I]
    (c g a : I → ℝ) (h positiveThreshold negativeThreshold r : ℝ)
    (hg0 : ∀ i, 0≤g i) (hgh : ∀ i, g i≤h) (hgs : ∑ i, g i=1)
    (hpos : thresholdUpper c h positiveThreshold-linear c a≤r)
    (hneg : thresholdUpper (fun i => -c i) h negativeThreshold+linear c a≤r) :
    |linear c (fun i => g i-a i)|≤r := by
  have hp := threshold_upper c g h positiveThreshold hg0 hgh hgs
  have hn := threshold_upper (fun i => -c i) g h negativeThreshold hg0 hgh hgs
  rw [linear_neg] at hn
  rw [linear_sub]
  apply abs_le.mpr
  constructor <;> linarith

theorem displacement_sq_le {I : Type*} [Fintype I]
    (c g a : I → ℝ) (h positiveThreshold negativeThreshold r : ℝ)
    (hg0 : ∀ i, 0≤g i) (hgh : ∀ i, g i≤h) (hgs : ∑ i, g i=1)
    (hpos : thresholdUpper c h positiveThreshold-linear c a≤r)
    (hneg : thresholdUpper (fun i => -c i) h negativeThreshold+linear c a≤r) :
    (linear c (fun i => g i-a i))^2≤r^2 := by
  have hh := displacement_abs_le c g a h positiveThreshold negativeThreshold r
    hg0 hgh hgs hpos hneg
  have hr : 0≤r := (abs_nonneg _).trans hh
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hr).2 hh

def rowGram {n s : Nat} (w : Fin s → ℝ) (v : Fin s → Fin n → ℝ) :
    RMatrix n n := fun i j => ∑ k, w k*v k i*v k j

/-- The finite matrix check uses precisely these complete negative rows. -/
theorem quadratic_rowGram {n s : Nat}
    (w : Fin s → ℝ) (v : Fin s → Fin n → ℝ) (z : Fin n → ℝ) :
    quadratic (rowGram w v) z = ∑ k, w k*(linear (v k) z)^2 := by
  unfold quadratic bilinear rowGram
  simp only [Finset.sum_mul]
  calc
    (∑ i, ∑ j, ∑ k, w k*v k i*v k j*z i*z j) =
        ∑ i, ∑ k, ∑ j, w k*v k i*v k j*z i*z j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, w k*v k i*v k j*z i*z j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [linear,pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem quadratic_add {n : Nat} (A B : RMatrix n n) (z : Fin n → ℝ) :
    quadratic (A+B) z=quadratic A z+quadratic B z := by
  simp only [quadratic,bilinear,Matrix.add_apply,add_mul,Finset.sum_add_distrib]

/-- A rational PSD remainder and finite scalar budgets control an
indefinite Hessian on the entire capped gap simplex. -/
theorem quadratic_lower_on_capped {n s : Nat}
    (H : RMatrix n n) (w : Fin s → ℝ) (v : Fin s → Fin n → ℝ)
    (g a : Fin n → ℝ) (h : ℝ)
    (positiveThreshold negativeThreshold r : Fin s → ℝ)
    (hw : ∀ k, 0≤w k)
    (hP : (H+rowGram w v).PosSemidef)
    (hg0 : ∀ i, 0≤g i) (hgh : ∀ i, g i≤h) (hgs : ∑ i, g i=1)
    (hpos : ∀ k, thresholdUpper (v k) h (positiveThreshold k)-linear (v k) a≤r k)
    (hneg : ∀ k, thresholdUpper (fun i => -v k i) h (negativeThreshold k)+
      linear (v k) a≤r k) :
    -(∑ k, w k*(r k)^2) ≤ quadratic H (fun i => g i-a i) := by
  have hp := quadratic_nonneg _ hP (fun i => g i-a i)
  rw [quadratic_add,quadratic_rowGram] at hp
  have hb : (∑ k, w k*(linear (v k) (fun i => g i-a i))^2) ≤
      ∑ k, w k*(r k)^2 := by
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_left
      (displacement_sq_le (v k) g a h (positiveThreshold k)
        (negativeThreshold k) (r k) hg0 hgh hgs (hpos k) (hneg k)) (hw k)
  linarith

/-- The same threshold bound also pays the actual nonzero linear Taylor
term. There is no assumption of exact stationarity at a numerical anchor. -/
theorem linear_lower_on_capped {I : Type*} [Fintype I]
    (c g a : I → ℝ) (h b : ℝ)
    (hg0 : ∀ i, 0≤g i) (hgh : ∀ i, g i≤h) (hgs : ∑ i, g i=1) :
    -thresholdUpper (fun i => -c i) h b-linear c a ≤
      linear c (fun i => g i-a i) := by
  have hh := threshold_upper (fun i => -c i) g h b hg0 hgh hgs
  rw [linear_neg] at hh
  rw [linear_sub]
  linarith

/-- The exact gradient need only lie in certified rational intervals.
The anchor and the target both belong to the original capped domain. -/
theorem linear_rounding_error {I : Type*} [Fintype I]
    (c c₀ eps g a : I → ℝ) (h : ℝ)
    (hg0 : ∀ i, 0≤g i) (hgh : ∀ i, g i≤h)
    (ha0 : ∀ i, 0≤a i) (hah : ∀ i, a i≤h)
    (herr : ∀ i, |c i-c₀ i|≤eps i) :
    linear c₀ (fun i => g i-a i)-h*(∑ i, eps i) ≤
      linear c (fun i => g i-a i) := by
  have hi (i : I) : c₀ i*(g i-a i)-h*eps i≤c i*(g i-a i) := by
    have hd : |g i-a i|≤h := by
      apply abs_le.mpr
      constructor <;> linarith [hg0 i,hgh i,ha0 i,hah i]
    have he0 : 0≤eps i := (abs_nonneg _).trans (herr i)
    have hm : |(c i-c₀ i)*(g i-a i)|≤eps i*h := by
      rw [abs_mul]
      exact mul_le_mul (herr i) hd (abs_nonneg _) he0
    have hl := (abs_le.mp hm).1
    nlinarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  simpa only [Finset.sum_sub_distrib,←Finset.mul_sum,linear] using hs

theorem rounded_linear_lower_on_capped {I : Type*} [Fintype I]
    (c c₀ eps g a : I → ℝ) (h b : ℝ)
    (hg0 : ∀ i, 0≤g i) (hgh : ∀ i, g i≤h) (hgs : ∑ i, g i=1)
    (ha0 : ∀ i, 0≤a i) (hah : ∀ i, a i≤h)
    (herr : ∀ i, |c i-c₀ i|≤eps i) :
    -thresholdUpper (fun i => -c₀ i) h b-linear c₀ a-h*(∑ i, eps i) ≤
      linear c (fun i => g i-a i) := by
  have hl := linear_lower_on_capped c₀ g a h b hg0 hgh hgs
  have he := linear_rounding_error c c₀ eps g a h hg0 hgh ha0 hah herr
  linarith

end
end DiskCovering.Energy.Simplex.CappedLinearBudget
