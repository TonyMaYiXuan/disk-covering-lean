module

public import DiskCovering.N12.Root.Thresholds
public import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

/-! A rational Farkas certificate excludes a continuous angle vector.  This
file proves the implication over all real nonnegative gaps; it does not
replace them by a finite grid or by the certificate box midpoints. -/

namespace DiskCovering.N12.Lower.Energy.Metric

open scoped BigOperators

def piLower : ℚ := 314159265358979323846 / 100000000000000000000

theorem piLower_lt_pi : (piLower : ℝ) < Real.pi := by
  have h := Real.pi_gt_d20
  norm_num [piLower] at h ⊢
  exact h

def alpha : ℕ → ℚ
  | 2 => 73891/100000
  | 3 => 57241/50000
  | 4 => 161399/100000
  | 5 => 22523/10000
  | _ => 0

structure FarkasCertificate (B R : ℕ) where
  a : Fin R → Fin B → ℚ
  b : Fin R → ℚ
  lam : Fin R → ℚ

def FarkasCertificate.Check {B R : ℕ} (C : FarkasCertificate B R) : Prop :=
  (∀ i, 0 ≤ C.lam i) ∧
  (∀ j, 1 ≤ ∑ i, C.lam i * C.a i j) ∧
  (∑ i, C.lam i * C.b i) < 2*piLower

instance {B R : ℕ} (C : FarkasCertificate B R) : Decidable C.Check := by
  unfold FarkasCertificate.Check
  infer_instance

def FarkasCertificate.check {B R : ℕ} (C : FarkasCertificate B R) : Bool :=
  decide C.Check

theorem FarkasCertificate.check_sound {B R : ℕ}
    (C : FarkasCertificate B R) (hc : C.check = true)
    (g : Fin B → ℝ) (hg : ∀ j, 0 ≤ g j)
    (hsum : ∑ j, g j = 2*Real.pi)
    (hrow : ∀ i, (∑ j, (C.a i j : ℝ)*g j) ≤ (C.b i : ℝ)) : False := by
  obtain ⟨hlam, hcov, hcost⟩ := of_decide_eq_true hc
  have hlamR (i : Fin R) : (0 : ℝ) ≤ C.lam i := by exact_mod_cast hlam i
  have hcovR (j : Fin B) :
      (1 : ℝ) ≤ ∑ i, (C.lam i : ℝ)*(C.a i j : ℝ) := by
    exact_mod_cast hcov j
  have hcR : (∑ i, (C.lam i : ℝ)*(C.b i : ℝ)) < 2*(piLower : ℝ) := by
    exact_mod_cast hcost
  have hbound : 2*Real.pi ≤ ∑ i, (C.lam i : ℝ)*(C.b i : ℝ) := by
    calc
      2*Real.pi = ∑ j, g j := hsum.symm
      _ ≤ ∑ j, (∑ i, (C.lam i : ℝ)*(C.a i j : ℝ))*g j := by
        exact Finset.sum_le_sum (fun j _ => by
          simpa using mul_le_mul_of_nonneg_right (hcovR j) (hg j))
      _ = ∑ i, (C.lam i : ℝ)*(∑ j, (C.a i j : ℝ)*g j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ ≤ ∑ i, (C.lam i : ℝ)*(C.b i : ℝ) := by
        exact Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (hrow i) (hlamR i))
  linarith [piLower_lt_pi]

/-- Compact representation of a 0/1 gap row, and the original graph-distance
cap used as its right-hand side. -/
structure GapRow where
  mask : ℕ
  distance : ℕ
  deriving DecidableEq, Repr

def GapRow.coeff (r : GapRow) (j : ℕ) : ℚ :=
  if r.mask.testBit j then 1 else 0

structure FarkasInput where
  boundary : ℕ
  rows : List GapRow
  numerators : List ℕ
  deriving DecidableEq, Repr

def farkasDenominator : ℕ := 1000000000000

def FarkasInput.certificate (D : FarkasInput) :
    FarkasCertificate D.boundary D.rows.length where
  a i j := (D.rows.get i).coeff j
  b i := alpha (D.rows.get i).distance
  lam i := (D.numerators[i.val]?.getD 0 : ℚ) / farkasDenominator

def FarkasInput.check (D : FarkasInput) : Bool :=
  decide (D.numerators.length = D.rows.length ∧
    ∀ r ∈ D.rows, r.mask < 2^D.boundary ∧ 2 ≤ r.distance ∧ r.distance ≤ 5) &&
  D.certificate.check

theorem FarkasInput.check_sound (D : FarkasInput) (hc : D.check = true)
    (g : Fin D.boundary → ℝ) (hg : ∀ j, 0 ≤ g j)
    (hsum : ∑ j, g j = 2*Real.pi)
    (hrow : ∀ i : Fin D.rows.length,
      (∑ j : Fin D.boundary, ((D.rows.get i).coeff j : ℝ)*g j) ≤
        (alpha (D.rows.get i).distance : ℝ)) : False := by
  apply D.certificate.check_sound (Bool.and_eq_true_iff.mp hc).2 g hg hsum
  exact hrow

end DiskCovering.N12.Lower.Energy.Metric
