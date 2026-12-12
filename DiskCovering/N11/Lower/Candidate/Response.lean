module

public import DiskCovering.N11.Lower.Candidate.Witness
public import DiskCovering.Exact.Matrix.HarmonicResponse

@[expose] public section

/-! The finite approximate-inverse/response part of the N11 witness.
This checker does not check the Bernstein table and is not checkCandidate11.
All arithmetic acceptance conditions are integer inequalities. -/

namespace DiskCovering.N11.Lower.Candidate.CandidateResponse11
open scoped BigOperators Matrix
noncomputable section

structure Certificate where
  weights : Fin 45 → ℤ
  inverse : Matrix (Fin 20) (Fin 20) ℤ
  response : Matrix (Fin 20) (Fin 9) ℤ

def actual : Certificate := ⟨DiskCovering.N11.Lower.Candidate.CandidateWitness11.weights,
  DiskCovering.N11.Lower.Candidate.CandidateWitness11.inverse, DiskCovering.N11.Lower.Candidate.CandidateWitness11.response⟩

def q : ℤ := DiskCovering.N11.Lower.Candidate.CandidateWitness11.scale

theorem q_pos : 0 < q := by norm_num [q, DiskCovering.N11.Lower.Candidate.CandidateWitness11.scale]

def incidence (e : Fin 45) (v : Fin 29) : ℤ :=
  (if (DiskCovering.N11.Lower.Candidate.CandidateWitness11.graph e).1 = v then 1 else 0) -
  (if (DiskCovering.N11.Lower.Candidate.CandidateWitness11.graph e).2 = v then 1 else 0)

def laplacian (cert : Certificate) (v u : Fin 29) : ℤ :=
  ∑ e, cert.weights e * incidence e v * incidence e u

def AFor (cert : Certificate) (inc : Matrix (Fin 45) (Fin 29) ℤ) :
    Matrix (Fin 20) (Fin 20) ℤ :=
  fun i j => ∑ e, cert.weights e * inc e (Fin.natAdd 9 i) * inc e (Fin.natAdd 9 j)

def FFor (cert : Certificate) (inc : Matrix (Fin 45) (Fin 29) ℤ) :
    Matrix (Fin 20) (Fin 9) ℤ :=
  fun i j => ∑ e, cert.weights e * inc e (Fin.natAdd 9 i) * inc e (Fin.castAdd 20 j)

def A (cert : Certificate) := AFor cert incidence
def F (cert : Certificate) := FFor cert incidence

def inverseResidualFor (cert : Certificate) (a : Matrix (Fin 20) (Fin 20) ℤ) :
    Matrix (Fin 20) (Fin 20) ℤ :=
  fun i j => (if i = j then q^2 else 0) - (cert.inverse * a) i j

def responseResidualFor (cert : Certificate) (a : Matrix (Fin 20) (Fin 20) ℤ)
    (f : Matrix (Fin 20) (Fin 9) ℤ) : Matrix (Fin 20) (Fin 9) ℤ :=
  fun i j => (a * cert.response) i j + q * f i j

def inverseResidual (cert : Certificate) := inverseResidualFor cert (A cert)
def responseResidual (cert : Certificate) := responseResidualFor cert (A cert) (F cert)

def rowSum {m n : Type*} [Fintype n] (M : Matrix m n ℤ) (i : m) : ℤ :=
  ∑ j, |M i j|

def FiniteFactsFor (cert : Certificate) (a : Matrix (Fin 20) (Fin 20) ℤ)
    (f : Matrix (Fin 20) (Fin 9) ℤ) : Prop :=
  (∀ i, rowSum cert.inverse i ≤ 10^6 * q) ∧
  (∀ i, rowSum (inverseResidualFor cert a) i * 10^25 ≤ q^2) ∧
  (∀ i, rowSum (responseResidualFor cert a f) i * 10^30 ≤ q^2) ∧
  (∀ i, (∑ j, cert.response i j) = q) ∧
  (∀ i j, 0 ≤ cert.response i j)

def FiniteFacts (cert : Certificate) : Prop := FiniteFactsFor cert (A cert) (F cert)


end

structure MatrixData (m n : ℕ) where
  rows : Vector (Vector ℤ n) m

def MatrixData.get {m n : ℕ} (d : MatrixData m n) (i : Fin m) (j : Fin n) : ℤ :=
  (d.rows.get i).get j

@[noinline] def matrixData {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : MatrixData m n :=
  ⟨Vector.ofFn fun i => Vector.ofFn fun j => M i j⟩

theorem matrixData_get {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    (matrixData M).get = M := by
  funext i j
  simp only [matrixData, MatrixData.get, Vector.get, Vector.ofFn, Array.getElem_ofFn]
  apply congrArg₂ M <;> apply Fin.ext <;> rfl

theorem vector_get_ofFn {n : ℕ} (v : Fin n → ℤ) : (Vector.ofFn v).get = v := by
  funext i
  simp only [Vector.get, Vector.ofFn, Array.getElem_ofFn]
  apply congrArg v
  apply Fin.ext
  rfl

@[noinline] def cacheCertificate (cert : Certificate) : Certificate :=
  let weights := Vector.ofFn cert.weights
  let inverse := matrixData cert.inverse
  let response := matrixData cert.response
  ⟨weights.get, inverse.get, response.get⟩

theorem cacheCertificate_eq (cert : Certificate) : cacheCertificate cert = cert := by
  simp only [cacheCertificate, vector_get_ofFn, matrixData_get]

-- Keep the runtime arrays opaque during semantic elaboration; rewrite by
-- the preceding exact projection theorems instead of expanding literals.
attribute [irreducible] matrixData MatrixData.get cacheCertificate

def allFin {n : ℕ} (f : Fin n → Bool) : Bool := (List.finRange n).all f

theorem allFin_true {n : ℕ} (f : Fin n → Bool) :
    allFin f = true ↔ ∀ i, f i = true := by
  simp [allFin, List.all_eq_true]

def checkFinite (cert : Certificate) (a : Matrix (Fin 20) (Fin 20) ℤ)
    (f : Matrix (Fin 20) (Fin 9) ℤ) : Bool :=
  allFin (fun i => decide (rowSum cert.inverse i ≤ 10^6 * q)) &&
  allFin (fun i => decide (rowSum (inverseResidualFor cert a) i * 10^25 ≤ q^2)) &&
  allFin (fun i => decide (rowSum (responseResidualFor cert a f) i * 10^30 ≤ q^2)) &&
  allFin (fun i => decide ((∑ j, cert.response i j) = q)) &&
  allFin (fun i => allFin (fun j => decide (0 ≤ cert.response i j)))

theorem finiteFactsFor_of_check {cert : Certificate}
    {a : Matrix (Fin 20) (Fin 20) ℤ} {f : Matrix (Fin 20) (Fin 9) ℤ}
    (h : checkFinite cert a f = true) : FiniteFactsFor cert a f := by
  simpa only [checkFinite, Bool.and_eq_true, allFin_true, decide_eq_true_eq,
    and_assoc, FiniteFactsFor] using h

def checkResponse11 (cert : Certificate) : Bool :=
  let cert := cacheCertificate cert
  let inc := matrixData incidence
  let a := matrixData (AFor cert inc.get)
  let f := matrixData (FFor cert inc.get)
  checkFinite cert a.get f.get

theorem finiteFacts_of_check {cert : Certificate} (h : checkResponse11 cert = true) :
    FiniteFacts cert := by
  have hinc : (matrixData incidence).get = incidence := matrixData_get incidence
  have hf : FiniteFactsFor (cacheCertificate cert)
      (matrixData (AFor (cacheCertificate cert) (matrixData incidence).get)).get
      (matrixData (FFor (cacheCertificate cert) (matrixData incidence).get)).get :=
    @finiteFactsFor_of_check (cacheCertificate cert)
      (matrixData (AFor (cacheCertificate cert) (matrixData incidence).get)).get
      (matrixData (FFor (cacheCertificate cert) (matrixData incidence).get)).get h
  simpa only [hinc, matrixData_get, cacheCertificate_eq, FiniteFacts, A, F] using hf

noncomputable section

def scaled {m n : Type*} (M : Matrix m n ℤ) (s : ℤ) : Matrix m n ℝ :=
  fun i j => (M i j : ℝ) / (s : ℝ)

def weights (cert : Certificate) (e : Fin 45) : ℝ := (cert.weights e : ℝ) / q

theorem scaled_rowNorm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℤ) (s : ℤ) (hs : 0 < s) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i, (rowSum M i : ℝ) ≤ b * s) :
    Exact.Matrix.HarmonicResponse.rowNorm (scaled M s) ≤ b := by
  apply Exact.Matrix.HarmonicResponse.rowNorm_le _ hb
  intro i
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  simp only [scaled, abs_div, abs_of_pos hsR, ← Finset.sum_div]
  apply (div_le_iff₀ hsR).mpr
  simpa only [rowSum, Int.cast_sum, Int.cast_abs] using h i

theorem scaled_mul {m n k : Type*} [Fintype n]
    (M : Matrix m n ℤ) (N : Matrix n k ℤ) (s t : ℤ) :
    scaled M s * scaled N t = scaled (M * N) (s * t) := by
  ext i j
  simp only [scaled, Matrix.mul_apply, Int.cast_sum, Int.cast_mul,
    div_mul_div_comm, ← Finset.sum_div]

theorem inverse_residual_identity (cert : Certificate) :
    1 - scaled cert.inverse q * scaled (A cert) q =
      scaled (inverseResidual cert) (q^2) := by
  rw [scaled_mul]
  ext i j
  simp only [scaled, inverseResidual, inverseResidualFor, Matrix.sub_apply,
    Matrix.one_apply, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_ite, Int.cast_zero]
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast q_pos.ne'
  split_ifs <;> field_simp [hqR]
  ring

theorem response_residual_identity (cert : Certificate) :
    scaled (A cert) q * scaled cert.response q + scaled (F cert) q =
      scaled (responseResidual cert) (q^2) := by
  rw [scaled_mul]
  ext i j
  simp only [scaled, responseResidual, responseResidualFor, Matrix.add_apply,
    Int.cast_add, Int.cast_mul, Int.cast_pow]
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast q_pos.ne'
  field_simp [hqR]

/-- Soundness of the finite response checker, with all matrices tied to the
same integer graph and proposal. -/
theorem bounds_of_check {cert : Certificate} (h : checkResponse11 cert = true) :
    Exact.Matrix.HarmonicResponse.rowNorm (scaled cert.inverse q) ≤ 10^6 ∧
    Exact.Matrix.HarmonicResponse.rowNorm (1 - scaled cert.inverse q * scaled (A cert) q) ≤ 1 / 10^25 ∧
    Exact.Matrix.HarmonicResponse.rowNorm (scaled (A cert) q * scaled cert.response q + scaled (F cert) q)
      ≤ 1 / 10^30 ∧
    Exact.Matrix.HarmonicResponse.rowNorm (scaled cert.response q) ≤ 1 := by
  obtain ⟨hY, hR, hS, hsum, hnonneg⟩ := finiteFacts_of_check h
  refine ⟨scaled_rowNorm _ q q_pos (10^6) (by norm_num) (fun i => by
      exact_mod_cast hY i), ?_, ?_, ?_⟩
  · rw [inverse_residual_identity]
    apply scaled_rowNorm _ (q^2) (sq_pos_of_pos q_pos) (1 / 10^25) (by norm_num)
    intro i
    have hi : (rowSum (inverseResidual cert) i : ℝ) * 10^25 ≤ (q : ℝ)^2 := by
      exact_mod_cast hR i
    push_cast
    nlinarith
  · rw [response_residual_identity]
    apply scaled_rowNorm _ (q^2) (sq_pos_of_pos q_pos) (1 / 10^30) (by norm_num)
    intro i
    have hi : (rowSum (responseResidual cert) i : ℝ) * 10^30 ≤ (q : ℝ)^2 := by
      exact_mod_cast hS i
    push_cast
    nlinarith
  · apply scaled_rowNorm _ q q_pos 1 (by norm_num)
    intro i
    have hi : rowSum cert.response i = q := by
      simp only [rowSum, abs_of_nonneg (hnonneg _ _), hsum]
    simp [hi]

end
end DiskCovering.N11.Lower.Candidate.CandidateResponse11
