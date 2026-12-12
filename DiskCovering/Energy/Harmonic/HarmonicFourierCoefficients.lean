module

public import DiskCovering.Energy.Harmonic.HarmonicFourier
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-! A finite, exact definition of the Fourier coefficients generated from
rational weights and response rows. Opposite modes are merged by a proved
cosine identity. The generator's dictionary is not a semantic premise. -/

namespace DiskCovering.Energy.Harmonic.HarmonicFourier
open scoped BigOperators
noncomputable section

abbrev Frequency (n : ℕ) := Fin n → ℤ

def canonical {n : ℕ} (a : Frequency n) : Frequency n :=
  match (List.finRange n).find? (fun i => a i != 0) with
  | none => a
  | some i => if 0 < a i then a else -a

theorem canonical_eq_or_neg {n : ℕ} (a : Frequency n) : canonical a = a ∨ canonical a = -a := by
  unfold canonical
  split
  · exact Or.inl rfl
  · split_ifs <;> simp

def integerPhase {n : ℕ} (a : Frequency n) (θ : Fin n → ℝ) : ℝ :=
  ∑ i, (a i : ℝ) * θ i

theorem canonical_cosine {n : ℕ} (a : Frequency n) (θ : Fin n → ℝ) :
    Real.cos (integerPhase (canonical a) θ) = Real.cos (integerPhase a θ) := by
  rcases canonical_eq_or_neg a with hp | hn
  · rw [hp]
  · simp [hn, integerPhase, Finset.sum_neg_distrib]

def pairFrequency {n : ℕ} (i j : Fin n) : Frequency n := Pi.single i 1 - Pi.single j 1
def fourthFrequency {n : ℕ} (i j k l : Fin n) : Frequency n :=
  pairFrequency i j + pairFrequency k l

theorem pair_phase {n : ℕ} (i j : Fin n) (θ : Fin n → ℝ) :
    integerPhase (pairFrequency i j) θ = θ i - θ j := by
  have hs (j : Fin n) : (∑ v, (((Pi.single j (1 : ℤ) : Fin n → ℤ) v : ℤ) : ℝ) * θ v) = θ j := by
    simp only [Pi.single_apply, apply_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul]
    simp
  simp only [integerPhase, pairFrequency, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hs, hs]

theorem fourth_phase {n : ℕ} (i j k l : Fin n) (θ : Fin n → ℝ) :
    integerPhase (fourthFrequency i j k l) θ = (θ i - θ j) + (θ k - θ l) := by
  change (∑ v, ((pairFrequency i j v + pairFrequency k l v : ℤ) : ℝ) * θ v) = _
  simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
  rw [show (∑ v, (pairFrequency i j v : ℝ) * θ v) = θ i - θ j from pair_phase i j θ,
    show (∑ v, (pairFrequency k l v : ℝ) * θ v) = θ k - θ l from pair_phase k l θ]

def evaluateCoefficients {n : ℕ} (C : Frequency n →₀ ℚ) (θ : Fin n → ℝ) : ℝ :=
  Finsupp.linearCombination ℚ (fun a => Real.cos (integerPhase a θ)) C

variable {n : ℕ} {E : Type*} [Fintype E]

def quadraticCoefficients (w : E → ℚ) (D : E → Fin n → ℚ) (c : ℚ) : Frequency n →₀ ℚ :=
  ∑ e, ∑ i, ∑ j,
    Finsupp.single (canonical (pairFrequency i j)) ((1-2*c) * w e * D e i * D e j)

def quarticCoefficients (w : E → ℚ) (D : E → Fin n → ℚ) (t c : ℚ) : Frequency n →₀ ℚ :=
  ∑ e, ∑ i, ∑ j, ∑ k, ∑ l,
    Finsupp.single (canonical (fourthFrequency i j k l)) (c/t * w e * D e i * D e j * D e k * D e l)

def coefficients (w : E → ℚ) (D : E → Fin n → ℚ) (t c : ℚ) : Frequency n →₀ ℚ :=
  quadraticCoefficients w D c + quarticCoefficients w D t c

theorem quadratic_coefficients_sound (w : E → ℚ) (D : E → Fin n → ℚ) (c : ℚ) (θ : Fin n → ℝ) :
    evaluateCoefficients (quadraticCoefficients w D c) θ =
      (1-2*(c : ℝ)) * ∑ e, (w e : ℝ) * quadratic (fun i => (D e i : ℝ)) θ := by
  simp only [evaluateCoefficients, quadraticCoefficients, map_sum,
    Finsupp.linearCombination_single, canonical_cosine, pair_phase, Rat.smul_def]
  push_cast
  simp only [quadratic, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quartic_coefficients_sound (w : E → ℚ) (D : E → Fin n → ℚ) (t c : ℚ) (θ : Fin n → ℝ) :
    evaluateCoefficients (quarticCoefficients w D t c) θ =
      (c : ℝ)/(t : ℝ) * ∑ e, (w e : ℝ) * quartic (fun i => (D e i : ℝ)) θ := by
  simp only [evaluateCoefficients, quarticCoefficients, map_sum,
    Finsupp.linearCombination_single, canonical_cosine, fourth_phase, Rat.smul_def]
  push_cast
  simp only [quartic, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem coefficients_sound (w : E → ℚ) (D : E → Fin n → ℚ) (t c : ℚ) (θ : Fin n → ℝ) :
    evaluateCoefficients (coefficients w D t c) θ =
      (1-2*(c : ℝ)) * (∑ e, (w e : ℝ) * quadratic (fun i => (D e i : ℝ)) θ) +
      (c : ℝ)/(t : ℝ) * (∑ e, (w e : ℝ) * quartic (fun i => (D e i : ℝ)) θ) := by
  change (Finsupp.linearCombination ℚ _)
    (quadraticCoefficients w D c + quarticCoefficients w D t c) = _
  rw [map_add]
  exact congrArg₂ (· + ·) (quadratic_coefficients_sound w D c θ)
    (quartic_coefficients_sound w D t c θ)

end
end DiskCovering.Energy.Harmonic.HarmonicFourier
