module

public import DiskCovering.N15.Lower.Classification.FiniteModel

@[expose] public section

/-! Rational weighted infeasibility and the actual N15 gap inequalities.

All values evaluated by the checker are rational.  The soundness theorem
quantifies over arbitrary real gap vectors; neither a real solver nor a
numerical feasibility flag occurs in the certificate.
-/
namespace DiskCovering.N15.Lower.Classification.Census

open scoped BigOperators

structure LinearRow where
  coeff : Array ℚ
  bound : ℚ
  deriving Repr, DecidableEq

structure LinearCertificate where
  dim : Nat
  rows : List LinearRow
  weights : Array ℚ
  deriving Repr, DecidableEq

def LinearCertificate.weight (c : LinearCertificate) (j : Fin c.rows.length) : ℚ :=
  c.weights.getD j.val 0

def LinearCertificate.coeff (c : LinearCertificate)
    (j : Fin c.rows.length) (i : Fin c.dim) : ℚ :=
  (c.rows.get j).coeff.getD i.val 0

def LinearCertificate.Valid (c : LinearCertificate) : Prop :=
  c.weights.size = c.rows.length ∧
  (∀ row ∈ c.rows, row.coeff.size = c.dim) ∧
  (∀ j : Fin c.rows.length, 0 ≤ c.weight j) ∧
  (∀ i : Fin c.dim, 1 ≤ ∑ j : Fin c.rows.length, c.weight j * c.coeff j i) ∧
  (∑ j : Fin c.rows.length, c.weight j * (c.rows.get j).bound) < 1

instance LinearCertificate.instDecidableValid (c : LinearCertificate) : Decidable c.Valid := by
  unfold LinearCertificate.Valid
  infer_instance

def LinearCertificate.check (c : LinearCertificate) : Bool := decide c.Valid

def LinearCertificate.Feasible (c : LinearCertificate) (x : Fin c.dim → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∀ j : Fin c.rows.length,
      (∑ i, (c.coeff j i : ℝ) * x i) ≤ ((c.rows.get j).bound : ℝ)

theorem LinearCertificate.sound (c : LinearCertificate) (hc : c.check = true)
    (x : Fin c.dim → ℝ) : ¬ c.Feasible x := by
  have hv : c.Valid := of_decide_eq_true hc
  rintro ⟨hx, hsum, hrows⟩
  have hw : ∀ j : Fin c.rows.length, (0 : ℝ) ≤ c.weight j := by
    intro j
    exact_mod_cast hv.2.2.1 j
  have hcol : ∀ i : Fin c.dim,
      (1 : ℝ) ≤ ∑ j : Fin c.rows.length, (c.weight j : ℝ) * (c.coeff j i : ℝ) := by
    intro i
    exact_mod_cast hv.2.2.2.1 i
  have hcost : (∑ j : Fin c.rows.length,
      (c.weight j : ℝ) * ((c.rows.get j).bound : ℝ)) < 1 := by
    exact_mod_cast hv.2.2.2.2
  have hlower : (1 : ℝ) ≤ ∑ j : Fin c.rows.length,
      (c.weight j : ℝ) * (∑ i : Fin c.dim, (c.coeff j i : ℝ) * x i) := by
    calc
      1 = ∑ i : Fin c.dim, x i := hsum.symm
      _ ≤ ∑ i : Fin c.dim,
          (∑ j : Fin c.rows.length, (c.weight j : ℝ) * (c.coeff j i : ℝ)) * x i := by
        apply Finset.sum_le_sum
        intro i hi
        simpa using mul_le_mul_of_nonneg_right (hcol i) (hx i)
      _ = ∑ j : Fin c.rows.length,
          (c.weight j : ℝ) * (∑ i : Fin c.dim, (c.coeff j i : ℝ) * x i) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum, mul_assoc]
  have hupper : (∑ j : Fin c.rows.length,
      (c.weight j : ℝ) * (∑ i : Fin c.dim, (c.coeff j i : ℝ) * x i)) ≤
      ∑ j : Fin c.rows.length, (c.weight j : ℝ) * ((c.rows.get j).bound : ℝ) := by
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (hrows j) (hw j)
  exact (not_lt_of_ge (hlower.trans hupper)) hcost

def arcCap : ℚ := 10306 / 100000
def fourRodCap : ℚ := 21954 / 100000

def maskValue (B mask : Nat) (x : Fin B → ℝ) : ℝ :=
  ∑ i : Fin B, if mask.testBit i.val then x i else 0

def unitRow (B j : Nat) : LinearRow :=
  ⟨Array.ofFn (fun i : Fin B => if i.val = j then 1 else 0), arcCap⟩

def maskRow (B mask : Nat) : LinearRow :=
  ⟨Array.ofFn (fun i : Fin B => if mask.testBit i.val then 1 else 0), fourRodCap⟩

structure FarkasInput where
  B : Nat
  masks : List Nat
  weights : List Nat
  deriving Repr, DecidableEq

def FarkasInput.certificate (d : FarkasInput) : LinearCertificate :=
  { dim := d.B
    rows := (List.range d.B).map (unitRow d.B) ++ d.masks.map (maskRow d.B)
    weights := (d.weights.map (fun w => (w : ℚ) / 10^12)).toArray }

def FarkasInput.check (d : FarkasInput) : Bool :=
  decide (d.B = 10 ∨ d.B = 11) &&
  decide (d.masks.Nodup ∧ ∀ m ∈ d.masks, 0 < m ∧ m < 2^d.B) &&
  d.certificate.check

def GapConstraints (B : Nat) (masks : List Nat) (x : Fin B → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ (arcCap : ℝ)) ∧ (∑ i, x i) = 1 ∧
    ∀ m ∈ masks, maskValue B m x ≤ (fourRodCap : ℝ)

theorem GapConstraints.cast {B C : Nat} {masks : List Nat} (h : B = C)
    {x : Fin B → ℝ} (hx : GapConstraints B masks x) :
    GapConstraints C masks (fun i => x (Fin.cast h.symm i)) := by
  subst C
  simpa using hx

private theorem unitRow_value (B : Nat) (j : Fin B) (x : Fin B → ℝ) :
    (∑ i : Fin B, ((unitRow B j.val).coeff.getD i.val 0 : ℝ) * x i) = x j := by
  simp only [unitRow]
  have hcoeff (i : Fin B) :
      ((Array.ofFn (fun i : Fin B => if i.val = j.val then (1 : ℚ) else 0)).getD
        i.val 0 : ℝ) = if i = j then 1 else 0 := by
    by_cases h : i.val = j.val <;>
      simp [Array.getD, i.isLt, Fin.ext_iff, h]
  simp_rw [hcoeff]
  simp

private theorem maskRow_value (B mask : Nat) (x : Fin B → ℝ) :
    (∑ i : Fin B, ((maskRow B mask).coeff.getD i.val 0 : ℝ) * x i) =
      maskValue B mask x := by
  unfold maskValue
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : mask.testBit i.val = true <;>
    simp [maskRow, Array.getD, i.isLt, h]

/-- Any real gap vector satisfying the elementary cap and the listed
four-rod inequalities would be a solution of the checked rational rows. -/
theorem FarkasInput.feasible_of_gaps (d : FarkasInput) (x : Fin d.B → ℝ)
    (hx : GapConstraints d.B d.masks x) : d.certificate.Feasible x := by
  refine ⟨fun i => (hx.1 i).1, hx.2.1, ?_⟩
  intro j
  have hmem : d.certificate.rows.get j ∈ d.certificate.rows := List.get_mem _ _
  change d.certificate.rows.get j ∈
    (List.range d.B).map (unitRow d.B) ++ d.masks.map (maskRow d.B) at hmem
  rcases List.mem_append.mp hmem with hunit | hmask
  · obtain ⟨k, hk, heq⟩ := List.mem_map.mp hunit
    have hlt : k < d.B := List.mem_range.mp hk
    change (∑ i : Fin d.B,
      ((d.certificate.rows.get j).coeff.getD i.val 0 : ℝ) * x i) ≤ _
    rw [← heq, unitRow_value d.B ⟨k, hlt⟩ x]
    exact (hx.1 ⟨k, hlt⟩).2
  · obtain ⟨m, hm, heq⟩ := List.mem_map.mp hmask
    change (∑ i : Fin d.B,
      ((d.certificate.rows.get j).coeff.getD i.val 0 : ℝ) * x i) ≤ _
    rw [← heq, maskRow_value]
    exact hx.2.2 m hm

theorem FarkasInput.sound (d : FarkasInput) (hc : d.check = true)
    (x : Fin d.B → ℝ) : ¬ GapConstraints d.B d.masks x := by
  have hlinear : d.certificate.check = true := (Bool.and_eq_true_iff.mp hc).2
  intro hx
  exact d.certificate.sound hlinear x (d.feasible_of_gaps x hx)

end DiskCovering.N15.Lower.Classification.Census
