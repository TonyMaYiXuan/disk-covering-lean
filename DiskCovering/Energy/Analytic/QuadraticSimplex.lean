module

public import DiskCovering.Energy.Analytic.TrigonometricQuadratic

@[expose] public section

/-! No degree-three indices or multiplicities. -/

namespace DiskCovering.Energy.Analytic.QuadraticSimplex

open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

def average (x : I → ℝ) (f : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, x i*x j*f i j

def polar (z : I → ℝ) (a₀ a₁ a₂ : ℝ) (i j : I) : ℝ :=
  a₀ + a₁/2*(z i+z j) + a₂*z i*z j

theorem average_add (x : I → ℝ) (f g : I → I → ℝ) :
    average x (fun i j => f i j+g i j) = average x f+average x g := by
  simp [average, mul_add, Finset.sum_add_distrib]

theorem average_smul (x : I → ℝ) (f : I → I → ℝ) (c : ℝ) :
    average x (fun i j => c*f i j) = c*average x f := by
  unfold average
  have ht (i j : I) : x i*x j*(c*f i j) = c*(x i*x j*f i j) := by ring
  simp_rw [ht, ← Finset.mul_sum]

theorem average_separated (x f g : I → ℝ) :
    average x (fun i j => f i*g j) =
      (∑ i, x i*f i)*(∑ j, x j*g j) := by
  unfold average
  have ht (i j : I) : x i*x j*(f i*g j) = (x i*f i)*(x j*g j) := by ring
  simp only [ht, ← Finset.mul_sum, ← Finset.sum_mul]

theorem average_const (x : I → ℝ) (hx : ∑ i, x i = 1) (c : ℝ) :
    average x (fun _ _ => c) = c := by
  simpa [← Finset.sum_mul, hx] using average_separated x (fun _ => c) (fun _ => 1)

theorem polar_representation (x z : I → ℝ) (hx : ∑ i, x i = 1)
    (a₀ a₁ a₂ : ℝ) :
    average x (polar z a₀ a₁ a₂) =
      a₀+a₁*(∑ i, x i*z i)+a₂*(∑ i, x i*z i)^2 := by
  let S : ℝ := ∑ i, x i*z i
  have hid : polar z a₀ a₁ a₂ = fun i j =>
      a₀*(1*1) + a₁/2*(z i*1) + a₁/2*(1*z j) + a₂*(z i*z j) := by
    funext i j
    unfold polar
    ring
  have h00 : average x (fun (_ : I) (_ : I) => (1 : ℝ)) = 1 :=
    average_const x hx 1
  have h10 : average x (fun (i j : I) => z i * 1) = S := by
    calc
      _ = (∑ i, x i*z i)*(∑ j, x j*1) := average_separated x z (fun _ => 1)
      _ = S := by simp [S, hx]
  have h01 : (1 : ℝ) * average x (fun (_ : I) (j : I) => z j) = S := by
    have hfun : (fun (_ : I) (j : I) => z j) =
        (fun i j => (1 : ℝ)*z j) := by
      funext i j
      simp
    rw [hfun, average_separated]
    simp [S, hx]
  have h11 : average x (fun (i j : I) => z i*z j) = S^2 := by
    calc
      _ = (∑ i, x i*z i)*(∑ j, x j*z j) := average_separated x z z
      _ = S^2 := by simp [S, pow_two]
  rw [hid]
  simp only [average_add, average_smul]
  rw [h00, h10, h01, h11]
  simp [S]
  ring

theorem average_mono (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (f g : I → I → ℝ) (hfg : ∀ i j, f i j ≤ g i j) :
    average x f ≤ average x g := by
  unfold average
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_left (hfg i j) (mul_nonneg (hx i) (hx j))))

theorem phase_abs_le (x z : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) (R : ℝ) (hz : ∀ i, |z i| ≤ R) :
    |∑ i, x i*z i| ≤ R := by
  calc
    _ ≤ ∑ i, |x i*z i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, x i*|z i| := by simp_rw [abs_mul, abs_of_nonneg (hx _)]
    _ ≤ ∑ i, x i*R := Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hz i) (hx i))
    _ = R := by rw [← Finset.sum_mul, hsum, one_mul]

def cosinePolar (z : I → ℝ) (a c R : ℝ) (i j : I) : ℝ :=
  polar z (a*Real.cos c*(1-R^4/192))
    (-a*Real.sin c*(1-R^2/8)) (a*Real.cos c*(-1/2+R^2/24)) i j

theorem cosine_representation (x z : I → ℝ) (hx : ∑ i, x i = 1)
    (a c R : ℝ) :
    average x (cosinePolar z a c R) =
      a*DiskCovering.Energy.Analytic.TrigonometricQuadratic.cosine c R (∑ i, x i*z i) := by
  unfold cosinePolar
  rw [polar_representation x z hx]
  unfold DiskCovering.Energy.Analytic.TrigonometricQuadratic.cosine
  ring

/-- Only individual coefficient bounds occur in the hypotheses. All-domain
function representation and analytic remainder are conclusions. -/
theorem cosine_lower (x z : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) (a c R : ℝ) (lower : I → I → ℝ)
    (hz : ∀ i, |z i| ≤ R)
    (hlower : ∀ i j, lower i j ≤
      cosinePolar z a c R i j - |a| * DiskCovering.Energy.Analytic.TrigonometricQuadratic.error c R) :
    average x lower ≤ a*Real.cos (c+∑ i, x i*z i) := by
  have havg := average_mono x hx lower
    (fun i j => cosinePolar z a c R i j - |a| * DiskCovering.Energy.Analytic.TrigonometricQuadratic.error c R) hlower
  have hid : average x
      (fun i j => cosinePolar z a c R i j - |a| * DiskCovering.Energy.Analytic.TrigonometricQuadratic.error c R) =
      a*DiskCovering.Energy.Analytic.TrigonometricQuadratic.cosine c R (∑ i, x i*z i) -
        |a| * DiskCovering.Energy.Analytic.TrigonometricQuadratic.error c R := by
    simp only [sub_eq_add_neg, average_add, average_const x hsum,
      cosine_representation x z hsum]
  rw [hid] at havg
  have he := (abs_le.mp (DiskCovering.Energy.Analytic.TrigonometricQuadratic.weighted_cosine_error
    a c R (∑ i, x i*z i) (phase_abs_le x z hx hsum R hz))).1
  linarith


end
end DiskCovering.Energy.Analytic.QuadraticSimplex
