module

public import DiskCovering.Exact.Matrix.RationalMatrix

@[expose] public section

/-! # Finite exact certificates for matrix positive definiteness

The public data are integers and rationals only.  In particular, the LDL
factors are checked against the scaled input matrix; they are not assumed to
be a factorization merely because they are present in the certificate.
-/

namespace DiskCovering.Exact.Matrix.FiniteMatrixCertificate

open _root_.Matrix

/-- Finite exact data for a symmetric integer matrix divided by a positive
natural scale.  `lower` and `lowerInverse` are full rational matrices so the
certificate has no hidden real-valued witnesses. -/
structure Certificate (n : ℕ) where
  matrix : Matrix (Fin n) (Fin n) ℤ
  scale : ℕ
  lower : Matrix (Fin n) (Fin n) ℚ
  lowerInverse : Matrix (Fin n) (Fin n) ℚ
  pivots : Fin n → ℚ

/-- The rational matrix represented by the integer input and its scale. -/
def rationalMatrix {n : ℕ} (cert : Certificate n) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (cert.matrix i j : ℚ) / (cert.scale : ℚ)

/-- The requested real interpretation of a finite certificate. -/
noncomputable def realMatrix {n : ℕ} (cert : Certificate n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (cert.matrix i j : ℝ) / (cert.scale : ℝ)

/-- The finite structural requirements on an LDL witness. -/
def UnitLower {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  (∀ i, L i i = 1) ∧ ∀ i j, i < j → L i j = 0

/-- A computable exhaustive Boolean quantifier on a finite type. -/
def allFin {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [∀ a, Decidable (P a)] : Bool :=
  decide (∀ a, P a)

theorem allFin_eq_true_iff {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [∀ a, Decidable (P a)] :
    allFin P = true ↔ ∀ a, P a := by
  simp [allFin]

/-- Finite entrywise equality.  This avoids treating equality of functions as
an opaque proposition in an executable checker. -/
def matrixEqb {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  allFin (fun p : Fin n × Fin n => A p.1 p.2 = B p.1 p.2)

theorem matrixEqb_eq_true_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    matrixEqb A B = true ↔ A = B := by
  rw [matrixEqb, allFin_eq_true_iff]
  constructor
  · intro h
    ext i j
    exact h (i, j)
  · intro h p
    simp [h]

/-- Checked unit-lower-triangular shape. -/
def unitLowerCheck {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  allFin (fun i : Fin n => L i i = 1) &&
  allFin (fun p : Fin n × Fin n => p.1 < p.2 → L p.1 p.2 = 0)

theorem unitLowerCheck_eq_true_iff {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ) :
    unitLowerCheck L = true ↔ UnitLower L := by
  simp [unitLowerCheck, UnitLower, allFin_eq_true_iff]

/-- Exact finite conditions checked by `check`.  The factorization is for the
represented matrix itself, not for an unrelated rational matrix. -/
def check {n : ℕ} (cert : Certificate n) : Bool :=
  decide (0 < cert.scale) &&
  allFin (fun p : Fin n × Fin n => cert.matrix p.1 p.2 = cert.matrix p.2 p.1) &&
  unitLowerCheck cert.lower &&
  matrixEqb (rationalMatrix cert)
    (cert.lower * Matrix.diagonal cert.pivots * cert.lower.transpose) &&
  matrixEqb (cert.lower * cert.lowerInverse) (1 : Matrix (Fin n) (Fin n) ℚ) &&
  allFin (fun i : Fin n => 0 < cert.pivots i)

/-- Exact finite Boolean checker.  Matrix equalities, triangular structure,
and positivity are all decidable over the finite index type and `ℚ`. -/
theorem check_sound {n : ℕ} (cert : Certificate n) (hcheck : check cert = true) :
    (realMatrix cert).PosDef := by
  simp [check, allFin, unitLowerCheck, matrixEqb] at hcheck
  rcases hcheck with
    ⟨⟨⟨⟨⟨hscale, hsymm⟩, hlower⟩, hfactorEntries⟩, hinverseEntries⟩, hpivots⟩
  rcases hlower with ⟨hdiag, hupper⟩
  have hlower : UnitLower cert.lower := ⟨hdiag, hupper⟩
  have hfactor : rationalMatrix cert =
      cert.lower * Matrix.diagonal cert.pivots * cert.lower.transpose := by
    ext i j
    exact hfactorEntries i j
  have hinverse : cert.lower * cert.lowerInverse =
      (1 : Matrix (Fin n) (Fin n) ℚ) := by
    ext i j
    exact hinverseEntries i j
  have hpos := rational_ldl_posDef (rationalMatrix cert) cert.lower
    cert.lowerInverse cert.pivots hfactor hinverse hpivots
  have hcast : (rationalMatrix cert).map ((↑) : ℚ → ℝ) = realMatrix cert := by
    ext i j
    simp [rationalMatrix, realMatrix]
  rw [hcast] at hpos
  exact hpos

end DiskCovering.Exact.Matrix.FiniteMatrixCertificate
