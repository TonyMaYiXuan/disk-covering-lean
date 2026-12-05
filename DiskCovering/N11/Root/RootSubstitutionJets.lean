module

public import DiskCovering.N11.Root.RootSubstitutionCore
public import DiskCovering.N11.Lower.Exact.DualNormClosure

@[expose] public section

/-!
The three scalar identities N=x*N_x=b*N_b=0 imply N=0 on the two fixed
proportional Jet seeds.  This step is pure algebra, not differentiation.
In particular it does not incorrectly impose the shape substitution x=a/d
on a Jet which deliberately varies x while holding R fixed.
-/

namespace DiskCovering.N11.RootSubstitution11

open BoundedPolynomialCircuit DualNormClosure
noncomputable section

theorem coefficients_evaluate_inl (cs : List ℤ) (R : ℝ) :
    Coefficients.evaluate cs (TrivSqZeroExt.inl R : Jet) =
      TrivSqZeroExt.inl (Coefficients.evaluate cs R) := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    simp only [Coefficients.evaluate,ih]
    apply TrivSqZeroExt.ext <;> simp

private theorem seed_proportional_pow (x : ℝ) (i : ℕ) :
    (seed x x)^i = seed (x^i) ((i : ℝ)*x^i) := by
  apply TrivSqZeroExt.ext
  · rfl
  · exact snd_pow_proportional x i

private theorem inl_pow (x : ℝ) (i : ℕ) :
    (TrivSqZeroExt.inl x : Jet)^i = TrivSqZeroExt.inl (x^i) := by
  apply TrivSqZeroExt.ext <;> simp

theorem monomial_seed_x (a x b : ℝ) (i j : ℕ) :
    (TrivSqZeroExt.inl a : Jet)*(seed x x)^i*(TrivSqZeroExt.inl b)^j =
      seed (a*x^i*b^j) ((i : ℝ)*(a*x^i*b^j)) := by
  rw [seed_proportional_pow, inl_pow]
  apply TrivSqZeroExt.ext
  · change a*x^i*b^j = a*x^i*b^j
    rfl
  · rw [DualNumber.snd_mul, DualNumber.snd_mul]
    simp only [
      TrivSqZeroExt.fst_inl,TrivSqZeroExt.snd_inl,seed,
      TrivSqZeroExt.fst_mk,TrivSqZeroExt.snd_mk,
      mul_zero,zero_mul,zero_add,add_zero]
    ring

theorem monomial_seed_b (a x b : ℝ) (i j : ℕ) :
    (TrivSqZeroExt.inl a : Jet)*(TrivSqZeroExt.inl x)^i*(seed b b)^j =
      seed (a*x^i*b^j) ((j : ℝ)*(a*x^i*b^j)) := by
  rw [inl_pow, seed_proportional_pow]
  apply TrivSqZeroExt.ext
  · change a*x^i*b^j = a*x^i*b^j
    rfl
  · rw [DualNumber.snd_mul, DualNumber.snd_mul]
    simp only [TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_inl,TrivSqZeroExt.snd_inl,seed,
      TrivSqZeroExt.fst_mk,TrivSqZeroExt.snd_mk,
      mul_zero,zero_mul,add_zero]
    ring

theorem groupValue_seed_x (g : Group) (x b R : ℝ) :
    groupValue g 0 (seed x x) (seed b 0) (seed R 0) =
      seed (groupValue g 0 x b R) (groupValue g 1 x b R) := by
  simp only [groupValue]
  rw [show (multiplier g 0 : Jet) = 1 by simp [multiplier], one_mul,
    show (seed R 0 : Jet) = TrivSqZeroExt.inl R by rfl,
    coefficients_evaluate_inl,
    show (seed b 0 : Jet) = TrivSqZeroExt.inl b by rfl,
    monomial_seed_x]
  apply TrivSqZeroExt.ext <;> simp [multiplier,seed]; ring

theorem groupValue_seed_b (g : Group) (x b R : ℝ) :
    groupValue g 0 (seed x 0) (seed b b) (seed R 0) =
      seed (groupValue g 0 x b R) (groupValue g 2 x b R) := by
  simp only [groupValue]
  rw [show (multiplier g 0 : Jet) = 1 by simp [multiplier], one_mul,
    show (seed R 0 : Jet) = TrivSqZeroExt.inl R by rfl,
    coefficients_evaluate_inl,
    show (seed x 0 : Jet) = TrivSqZeroExt.inl x by rfl,
    monomial_seed_b]
  apply TrivSqZeroExt.ext <;> simp [multiplier,seed]; ring

theorem familyValue_seed_x (groups : List Group) (x b R : ℝ) :
    familyValue 0 (seed x x) (seed b 0) (seed R 0) groups =
      seed (familyValue 0 x b R groups) (familyValue 1 x b R groups) := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    rw [familyValue,groupValue_seed_x,ih]
    rfl

theorem familyValue_seed_b (groups : List Group) (x b R : ℝ) :
    familyValue 0 (seed x 0) (seed b b) (seed R 0) groups =
      seed (familyValue 0 x b R groups) (familyValue 2 x b R groups) := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    rw [familyValue,groupValue_seed_b,ih]
    rfl

theorem family_jets_zero (groups : List Group) (x b R : ℝ)
    (h : ∀ kind : Fin 3, familyValue kind x b R groups = 0) :
    familyValue 0 (seed x x) (seed b 0) (seed R 0) groups = 0 ∧
      familyValue 0 (seed x 0) (seed b b) (seed R 0) groups = 0 := by
  constructor
  · rw [familyValue_seed_x,h 0,h 1]
    rfl
  · rw [familyValue_seed_b,h 0,h 2]
    rfl

end
end DiskCovering.N11.RootSubstitution11
