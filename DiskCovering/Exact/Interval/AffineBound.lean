module

public import DiskCovering.Exact.Interval.IntervalArithmetic
public import Mathlib.Tactic

@[expose] public section

/-! Exact affine dual bounds with a full residual payment on a coordinate box.
Only nonnegative rational prices and four endpoint inequalities per
coordinate are checked. There is no assumption of dual optimality, exact
gradient reconstruction, or that a small numerical residual is zero. -/
namespace DiskCovering.Exact.Interval.AffineBound
open scoped BigOperators

structure System (n m : ℕ) where
  A : Fin m → Fin n → ℚ
  rhs : Fin m → ℚ
  box : Fin n → DiskCovering.Exact.Interval.Bounds

noncomputable def dot {n : ℕ} (a x : Fin n → ℝ) : ℝ := ∑ i, a i * x i

def System.Holds {n m : ℕ} (S : System n m) (x : Fin n → ℝ) : Prop :=
  (∀ i, DiskCovering.Exact.Interval.Contains (S.box i) (x i)) ∧
  ∀ j, (S.rhs j : ℝ) ≤ dot (fun i => (S.A j i : ℝ)) x

structure Certificate (n m : ℕ) where
  price : Fin m → ℚ
  /-- Lower payment of the ENTIRE residual on the actual coordinate box. -/
  payment : Fin n → ℚ

def residual {n m : ℕ} (S : System n m) (g : Fin n → DiskCovering.Exact.Interval.Bounds)
    (c : Certificate n m) (i : Fin n) : DiskCovering.Exact.Interval.Bounds :=
  let priced := ∑ j, c.price j * S.A j i
  ⟨(g i).lo - priced, (g i).hi - priced⟩

def value {n m : ℕ} (S : System n m) (c : Certificate n m) : ℚ :=
  (∑ j, c.price j * S.rhs j) + ∑ i, c.payment i

def check {n m : ℕ} (S : System n m) (g : Fin n → DiskCovering.Exact.Interval.Bounds)
    (c : Certificate n m) : Bool :=
  decide ((∀ j, 0 ≤ c.price j) ∧ ∀ i,
    c.payment i ≤ (residual S g c i).lo * (S.box i).lo ∧
    c.payment i ≤ (residual S g c i).lo * (S.box i).hi ∧
    c.payment i ≤ (residual S g c i).hi * (S.box i).lo ∧
    c.payment i ≤ (residual S g c i).hi * (S.box i).hi)

theorem check_sound {n m : ℕ} (S : System n m) (g : Fin n → DiskCovering.Exact.Interval.Bounds)
    (c : Certificate n m) (hc : check S g c = true)
    (actualGradient x : Fin n → ℝ)
    (hg : ∀ i, DiskCovering.Exact.Interval.Contains (g i) (actualGradient i)) (hx : S.Holds x) :
    (value S c : ℝ) ≤ dot actualGradient x := by
  have hcheck : (∀ j, 0 ≤ c.price j) ∧ ∀ i,
      c.payment i ≤ (residual S g c i).lo * (S.box i).lo ∧
      c.payment i ≤ (residual S g c i).lo * (S.box i).hi ∧
      c.payment i ≤ (residual S g c i).hi * (S.box i).lo ∧
      c.payment i ≤ (residual S g c i).hi * (S.box i).hi := by
    simpa only [check, decide_eq_true_eq] using hc
  let priced : Fin n → ℝ := fun i => ∑ j, (c.price j : ℝ) * (S.A j i : ℝ)
  have hres (i : Fin n) : DiskCovering.Exact.Interval.Contains (residual S g c i)
      (actualGradient i - priced i) := by
    dsimp [DiskCovering.Exact.Interval.Contains, residual, priced]
    push_cast
    exact ⟨sub_le_sub_right (hg i).1 _, sub_le_sub_right (hg i).2 _⟩
  have hpay (i : Fin n) : (c.payment i : ℝ) ≤
      (actualGradient i - priced i) * x i := by
    apply DiskCovering.Exact.Interval.IntervalHorner.rectangle_lower (hres i) (hx.1 i)
    exact ⟨by exact_mod_cast (hcheck.2 i).1,
      by exact_mod_cast (hcheck.2 i).2.1,
      by exact_mod_cast (hcheck.2 i).2.2.1,
      by exact_mod_cast (hcheck.2 i).2.2.2⟩
  have hprices (j : Fin m) : (c.price j : ℝ) * (S.rhs j : ℝ) ≤
      (c.price j : ℝ) * dot (fun i => (S.A j i : ℝ)) x := by
    exact mul_le_mul_of_nonneg_left (hx.2 j) (by exact_mod_cast hcheck.1 j)
  have hid : (∑ j, (c.price j : ℝ) * dot (fun i => (S.A j i : ℝ)) x) +
      (∑ i, (actualGradient i - priced i) * x i) = dot actualGradient x := by
    have hp : (∑ j, (c.price j : ℝ) * dot (fun i => (S.A j i : ℝ)) x) =
        ∑ i, priced i * x i := by
      simp only [dot, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [priced, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hp, ← Finset.sum_add_distrib]
    unfold dot
    apply Finset.sum_congr rfl
    intro i _
    ring
  have htotal :
      (∑ j : Fin m, (c.price j : ℝ) * (S.rhs j : ℝ)) +
          (∑ i : Fin n, (c.payment i : ℝ)) ≤
        (∑ j : Fin m, (c.price j : ℝ) * dot (fun i => (S.A j i : ℝ)) x) +
          (∑ i : Fin n, (actualGradient i - priced i) * x i) :=
    add_le_add (Finset.sum_le_sum (fun j _ => hprices j))
      (Finset.sum_le_sum (fun i _ => hpay i))
  rw [hid] at htotal
  simpa only [value, Rat.cast_add, Rat.cast_sum, Rat.cast_mul] using htotal

/-- A positive lower bound for the zero affine form is an exact Farkas
contradiction, with residual errors paid just as in tangent leaves. -/
theorem empty_of_check {n m : ℕ} (S : System n m) (c : Certificate n m)
    (hc : check S (fun _ => DiskCovering.Exact.Interval.pointBounds 0) c = true)
    (hv : 0 < value S c) : ¬ ∃ x, S.Holds x := by
  rintro ⟨x, hx⟩
  have h := check_sound S (fun _ => DiskCovering.Exact.Interval.pointBounds 0) c hc
    (fun _ => 0) x (fun _ => by
      simpa only [Rat.cast_zero] using (DiskCovering.Exact.Interval.pointBounds_contains (0 : ℚ))) hx
  have hp : (0 : ℝ) < value S c := by exact_mod_cast hv
  simp only [dot, zero_mul, Finset.sum_const_zero] at h
  linarith

/-- Exact linear projection bounds, with both duals independently checked. -/
theorem projection_bounds {n m : ℕ} (S : System n m) (v : Fin n → ℚ)
    (lower upper : Certificate n m) (lo hi : ℚ)
    (hl : check S (fun i => DiskCovering.Exact.Interval.pointBounds (v i)) lower = true)
    (hu : check S (fun i => DiskCovering.Exact.Interval.pointBounds (-v i)) upper = true)
    (hlo : lo ≤ value S lower) (hhi : -hi ≤ value S upper)
    {x : Fin n → ℝ} (hx : S.Holds x) :
    (lo : ℝ) ≤ dot (fun i => (v i : ℝ)) x ∧
      dot (fun i => (v i : ℝ)) x ≤ (hi : ℝ) := by
  have a := check_sound S (fun i => DiskCovering.Exact.Interval.pointBounds (v i)) lower hl
    (fun i => (v i : ℝ)) x (fun i => DiskCovering.Exact.Interval.pointBounds_contains (v i)) hx
  have b := check_sound S (fun i => DiskCovering.Exact.Interval.pointBounds (-v i)) upper hu
    (fun i => (-v i : ℚ)) x (fun i => DiskCovering.Exact.Interval.pointBounds_contains (-v i)) hx
  have hlR : (lo : ℝ) ≤ value S lower := by exact_mod_cast hlo
  have hhR : -(hi : ℝ) ≤ value S upper := by exact_mod_cast hhi
  have hneg : dot (fun i => ((-v i : ℚ) : ℝ)) x =
      -dot (fun i => (v i : ℝ)) x := by
    simp only [dot, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
  rw [hneg] at b
  exact ⟨hlR.trans a, by linarith⟩

end DiskCovering.Exact.Interval.AffineBound
