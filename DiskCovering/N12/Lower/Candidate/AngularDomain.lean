module

public import DiskCovering.Energy.Analytic.CosinePolynomial
public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.Exact.Interval.GapAngleBox

@[expose] public section

/-!
The closed angular domain and the analytic part of the twelve-disk
candidate lower bound.  No restriction to the dihedral-symmetric subspace
is made: the comparison point and every direction have all nine gaps.

The finite Hessian certificate and the actual KKT-to-reduced-energy bridge
are separate obligations.  Theorems below keep those hypotheses explicit;
in particular a proposition asserting convexity is not certificate data.
-/

namespace DiskCovering.N12.Lower.Candidate
open scoped BigOperators
open Energy.Analytic.CosinePolynomial

noncomputable section

def delta : ℚ := 73891 / 100000

/-- Every gap, including the closing gap, is retained. -/
def Admissible {n : ℕ} (g : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ g i ∧ g i ≤ (delta : ℝ)) ∧ ∑ i, g i = 2 * Real.pi

def interpolate {n : ℕ} (g h : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i => (1-t)*g i+t*h i

theorem admissible_interpolate {n : ℕ} {g h : Fin n → ℝ}
    (hg : Admissible g) (hh : Admissible h) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : Admissible (interpolate g h t) := by
  refine ⟨?_, ?_⟩
  · intro i
    have h0 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    constructor
    · exact add_nonneg (mul_nonneg h0 (hg.1 i).1)
        (mul_nonneg ht.1 (hh.1 i).1)
    · have h₁ := mul_le_mul_of_nonneg_left (hg.1 i).2 h0
      have h₂ := mul_le_mul_of_nonneg_left (hh.1 i).2 ht.1
      dsimp [interpolate]
      nlinarith
  · simp only [interpolate, Finset.sum_add_distrib, ← Finset.mul_sum,
      hg.2, hh.2]
    ring

theorem line_admissible {n : ℕ} {g h : Fin n → ℝ}
    (hg : Admissible g) (hh : Admissible h) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Admissible (line g (fun i => h i-g i) t) := by
  have he : line g (fun i => h i-g i) t = interpolate g h t := by
    funext i
    dsimp [line, interpolate]
    ring
  rw [he]
  exact admissible_interpolate hg hh ht

variable {n m : ℕ}

/-- A reduced network energy, with genuine linear angle differences. -/
def cosineEnergy (freq : Fin m → Fin n → ℝ) (weight : Fin m → ℝ)
    (g : Fin n → ℝ) : ℝ :=
  ∑ e, weight e * (1-Real.cos (phase (freq e) g))

theorem cosineEnergy_eq (freq : Fin m → Fin n → ℝ)
    (weight : Fin m → ℝ) (g : Fin n → ℝ) :
    cosineEnergy freq weight g =
      (∑ e, weight e) + evaluate freq (fun e => -weight e) g := by
  simp only [cosineEnergy, evaluate, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- A signed curvature bound must choose the upper conductance endpoint
when the cosine lower bound is negative. -/
theorem signed_conductance_lower {lo hi k c z : ℝ}
    (hk0 : 0 ≤ k) (hklo : lo ≤ k) (hkhi : k ≤ hi) (hc : c ≤ z) :
    (if 0 ≤ c then lo*c else hi*c) ≤ k*z := by
  have hcz := mul_le_mul_of_nonneg_left hc hk0
  by_cases h : 0 ≤ c
  · rw [ite_eq_left h]
    exact (mul_le_mul_of_nonneg_right hklo h).trans hcz
  · rw [ite_eq_right h]
    exact (mul_le_mul_of_nonpos_right hkhi (le_of_not_ge h)).trans hcz

/-- The full finite quadratic lower bound implies nonnegative actual
second derivatives in every direction, with no symmetry restriction. -/
theorem second_nonneg_of_coefficient_lower
    (freq : Fin m → Fin n → ℝ) (weight lower : Fin m → ℝ)
    (g v : Fin n → ℝ)
    (hcoeff : ∀ e, lower e ≤ weight e * Real.cos (phase (freq e) g))
    (hquad : 0 ≤ ∑ e, lower e * (phase (freq e) v)^2) :
    0 ≤ second freq (fun e => -weight e) g v := by
  have h := Finset.sum_le_sum (fun e (_ : e ∈ (Finset.univ : Finset (Fin m))) =>
    mul_le_mul_of_nonneg_right (hcoeff e) (sq_nonneg (phase (freq e) v)))
  simpa only [second, neg_neg] using hquad.trans h

/-- The exact rational Gram checker gives the Hessian lower bound for
all real directions.  Frequencies are part of the matrix being checked. -/
theorem checked_quadratic_nonneg {rank : ℕ}
    (freq : Fin m → Fin n → ℚ) (lower : Fin m → ℚ)
    (cert : Energy.Graph.GramDomination.Certificate n rank)
    (hcheck : Energy.Graph.GramDomination.check
      (fun i j => ∑ e, lower e*freq e i*freq e j) cert = true)
    (v : Fin n → ℝ) :
    0 ≤ ∑ e, (lower e : ℝ) *
      (phase (fun i => (freq e i : ℝ)) v)^2 := by
  have h := Energy.Graph.GramDomination.check_sound
    (fun i j => ∑ e, lower e*freq e i*freq e j) cert hcheck v
  have hid := Energy.Graph.GramDomination.quad_gram_identity
    (fun i j => ((∑ e, lower e*freq e i*freq e j : ℚ) : ℝ))
    (fun e i => (freq e i : ℝ)) (fun e => (lower e : ℝ))
    (by intro i j; simp only [Rat.cast_sum, Rat.cast_mul]) v
  rw [hid] at h
  simpa only [phase] using h

/-- Full closed-domain minimum from actual stationarity and a lower
Hessian valid throughout the domain.  Boundary comparison points and all
split planes are included. -/
theorem full_domain_minimum
    (freq : Fin m → Fin n → ℝ) (weight : Fin m → ℝ)
    (g₀ g : Fin n → ℝ) (hg₀ : Admissible g₀) (hg : Admissible g)
    (hcurvature : ∀ y, Admissible y → ∀ v,
      0 ≤ second freq (fun e => -weight e) y v)
    (hstationary : first freq (fun e => -weight e) g₀
      (fun i => g i-g₀ i) = 0) :
    cosineEnergy freq weight g₀ ≤ cosineEnergy freq weight g := by
  have hm := line_minimum freq (fun e => -weight e) g₀ (fun i => g i-g₀ i)
    (fun t ht => hcurvature _ (line_admissible hg₀ hg ht) _) hstationary
  have hend : line g₀ (fun i => g i-g₀ i) 1 = g := by
    funext i
    simp [line]
  rw [hend] at hm
  rw [cosineEnergy_eq, cosineEnergy_eq]
  simpa only [add_comm] using add_le_add_left hm (∑ e, weight e)

/-- This is a conditional semantic adapter, not a closed N12 result.
The two energy identities must refer to the actual Schur network and KKT
point; the final inequality then applies to every admissible angle vector. -/
theorem radius_sq_le_network
    (freq : Fin m → Fin n → ℝ) (weight : Fin m → ℝ)
    (g₀ g : Fin n → ℝ) (r network : ℝ)
    (hg₀ : Admissible g₀) (hg : Admissible g)
    (hcurvature : ∀ y, Admissible y → ∀ v,
      0 ≤ second freq (fun e => -weight e) y v)
    (hstationary : first freq (fun e => -weight e) g₀
      (fun i => g i-g₀ i) = 0)
    (hvalue : cosineEnergy freq weight g₀ = r^2)
    (hnetwork : cosineEnergy freq weight g ≤ network) : r^2 ≤ network := by
  rw [← hvalue]
  exact (full_domain_minimum freq weight g₀ g hg₀ hg hcurvature hstationary).trans hnetwork

end
end DiskCovering.N12.Lower.Candidate
