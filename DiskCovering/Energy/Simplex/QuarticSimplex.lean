module

public import DiskCovering.Energy.Analytic.TrigonometricQuartic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
Ordered polarization for the wheel's four-degree polynomial.  The small
generic averaging calculation also works at degree two.  No quotient of
tuples, multinomial multiplicity, or symmetry orbit needs to be trusted:
all functions Fin d → I occur in the definition.
-/

namespace DiskCovering.Energy.Simplex.QuarticSimplex

open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] {d : ℕ}

def weight (x : I → ℝ) (t : Fin d → I) : ℝ := ∏ k, x (t k)

def average (x : I → ℝ) (f : (Fin d → I) → ℝ) : ℝ :=
  ∑ t, weight x t*f t

theorem weight_sum (x : I → ℝ) (hx : ∑ i, x i = 1) :
    ∑ t : Fin d → I, weight x t = 1 := by
  simpa [weight, hx] using (Fintype.sum_pow x d).symm

theorem average_const (x : I → ℝ) (hx : ∑ i, x i = 1) (c : ℝ) :
    average (d := d) x (fun _ => c) = c := by
  simp only [average, ← Finset.sum_mul, weight_sum x hx, one_mul]

theorem average_add (x : I → ℝ) (f g : (Fin d → I) → ℝ) :
    average x (fun t => f t+g t) = average x f+average x g := by
  simp [average, mul_add, Finset.sum_add_distrib]

theorem average_sub (x : I → ℝ) (f g : (Fin d → I) → ℝ) :
    average x (fun t => f t-g t) = average x f-average x g := by
  simp [average, mul_sub, Finset.sum_sub_distrib]

theorem average_smul (x : I → ℝ) (f : (Fin d → I) → ℝ) (c : ℝ) :
    average x (fun t => c*f t) = c*average x f := by
  unfold average
  have ht (t : Fin d → I) : weight x t*(c*f t) = c*(weight x t*f t) := by ring
  simp_rw [ht, ← Finset.mul_sum]

theorem average_sum {J : Type*} (s : Finset J) (x : I → ℝ)
    (f : J → (Fin d → I) → ℝ) :
    average x (fun t => ∑ j ∈ s, f j t) = ∑ j ∈ s, average x (f j) := by
  simp only [average, Finset.mul_sum]
  exact Finset.sum_comm

theorem average_factorized (x : I → ℝ) (f : Fin d → I → ℝ) :
    average x (fun t => ∏ k, f k (t k)) =
      ∏ k, ∑ i, x i*f k i := by
  unfold average weight
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k i => x i*f k i)).symm

def monomial (z : I → ℝ) (s : Finset (Fin d)) (t : Fin d → I) : ℝ :=
  ∏ k ∈ s, z (t k)

theorem average_monomial (x z : I → ℝ) (hx : ∑ i, x i = 1)
    (s : Finset (Fin d)) :
    average x (monomial z s) = (∑ i, x i*z i)^s.card := by
  have hfun : monomial z s = fun t : Fin d → I =>
      ∏ k, if k ∈ s then z (t k) else 1 := by
    funext t
    exact (Fintype.prod_ite_mem s (fun k => z (t k))).symm
  let f : Fin d → I → ℝ := fun k i => if k ∈ s then z i else 1
  rw [hfun]
  change average x (fun t : Fin d → I => ∏ k, f k (t k)) = _
  rw [average_factorized x f]
  have hterm (k : Fin d) :
      (∑ i, x i*f k i) =
        if k ∈ s then (∑ i, x i*z i) else 1 := by
    dsimp [f]
    by_cases hk : k ∈ s <;> simp [hk, hx]
  simp_rw [hterm]
  rw [Fintype.prod_ite_mem]
  simp

/-- Polarization averages over subsets of the d labelled positions. -/
def polar (z : I → ℝ) (coefficient : Fin (d+1) → ℝ) (t : Fin d → I) : ℝ :=
  ∑ k : Fin (d+1), coefficient k/(Nat.choose d k.val : ℝ)*
    ∑ s ∈ (Finset.univ : Finset (Fin d)).powersetCard k.val, monomial z s t

theorem polar_representation (x z : I → ℝ) (hx : ∑ i, x i = 1)
    (coefficient : Fin (d+1) → ℝ) :
    average x (polar z coefficient) =
      ∑ k : Fin (d+1), coefficient k*(∑ i, x i*z i)^k.val := by
  unfold polar
  rw [average_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [average_smul, average_sum]
  simp_rw [average_monomial x z hx]
  have hinner :
      (∑ s ∈ (Finset.univ : Finset (Fin d)).powersetCard k.val,
        (∑ i, x i*z i)^s.card) =
        (Nat.choose d k.val : ℝ)*(∑ i, x i*z i)^k.val := by
    calc
      _ = ∑ _s ∈ (Finset.univ : Finset (Fin d)).powersetCard k.val,
          (∑ i, x i*z i)^k.val := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [(Finset.mem_powersetCard.mp hs).2]
      _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]
  rw [hinner]
  have hchoose : (Nat.choose d k.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k.val ≤ d)).ne'
  field_simp [hchoose]

theorem average_mono (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (f g : (Fin d → I) → ℝ) (hfg : ∀ t, f t ≤ g t) :
    average x f ≤ average x g := by
  apply Finset.sum_le_sum
  intro t ht
  exact mul_le_mul_of_nonneg_left (hfg t)
    (Finset.prod_nonneg (fun k _ => hx (t k)))

/-- Convex averaging keeps the phase in its supplied symmetric interval.
This short local lemma avoids making the quartic layer depend on the separate
quadratic-candidate Taylor module. -/
theorem phase_abs_le (x z : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) (R : ℝ) (hz : ∀ i, |z i| ≤ R) :
    |∑ i, x i*z i| ≤ R := by
  calc
    _ ≤ ∑ i, |x i*z i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, x i*|z i| := by simp_rw [abs_mul, abs_of_nonneg (hx _)]
    _ ≤ ∑ i, x i*R := Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hz i) (hx i))
    _ = R := by rw [← Finset.sum_mul, hsum, one_mul]

def cosineCoefficients (c R : ℝ) : Fin 5 → ℝ := ![
  Real.cos c*(1-R^6/23040),
  -Real.sin c*(1-R^4/384),
  Real.cos c*(-1/2+R^4/1280),
  -Real.sin c*(-1/6+R^2/96),
  Real.cos c*(1/24-R^2/480)]

def cosinePolar (z : I → ℝ) (c R : ℝ) (t : Fin 4 → I) : ℝ :=
  polar z (cosineCoefficients c R) t

theorem cosine_representation (x z : I → ℝ) (hx : ∑ i, x i = 1)
    (c R : ℝ) :
    average x (cosinePolar z c R) =
      Analytic.TrigonometricQuartic.cosine c R (∑ i, x i*z i) := by
  unfold cosinePolar
  rw [polar_representation x z hx]
  simp [Fin.sum_univ_succ, cosineCoefficients, Analytic.TrigonometricQuartic.cosine]
  ring

/-- Entrywise lower bounds produce a lower bound on the full angular domain.
The coefficient table still must be connected to these explicit polar values;
no continuous-domain assertion is accepted as a finite check. -/
theorem energy_lower (x z : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) (c R : ℝ)
    (lower : (Fin 4 → I) → ℝ) (hz : ∀ i, |z i| ≤ R)
    (hcoeff : ∀ t, lower t ≤ 1-cosinePolar z c R t-Analytic.TrigonometricQuartic.error c R) :
    average x lower ≤ 1-Real.cos (c+∑ i, x i*z i) := by
  have hmono := average_mono x hx lower
    (fun t => 1-cosinePolar z c R t-Analytic.TrigonometricQuartic.error c R) hcoeff
  have hid : average x
      (fun t => 1-cosinePolar z c R t-Analytic.TrigonometricQuartic.error c R) =
      1-Analytic.TrigonometricQuartic.cosine c R (∑ i, x i*z i)-
        Analytic.TrigonometricQuartic.error c R := by
    rw [average_sub, average_sub, average_const x hsum,
      average_const x hsum, cosine_representation x z hsum]
  rw [hid] at hmono
  have he := (abs_le.mp (Analytic.TrigonometricQuartic.cosine_error c R
    (∑ i, x i*z i) (phase_abs_le x z hx hsum R hz))).2
  linarith


end
end DiskCovering.Energy.Simplex.QuarticSimplex
