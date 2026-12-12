module

public import DiskCovering.N23.Lower.Candidate.Modal
public import DiskCovering.N23.Lower.Candidate.ModalBridge
public import DiskCovering.Energy.Simplex.SimplexBernstein
public import DiskCovering.Exact.Matrix.RationalLDL
meta import DiskCovering.N23.Lower.Candidate.Modal
meta import DiskCovering.N23.Lower.Candidate.ModalBridge
meta import DiskCovering.Energy.Simplex.SimplexBernstein
meta import DiskCovering.Exact.Matrix.RationalLDL

@[expose] public section

/-! The fixed finite matrix gate. Matrices are reconstructed from 5,670
small mode rows; no family of 38,760 matrices is serialized. The checker
visits only nondecreasing six-tuples and the proved multiset equivalence
covers all degree-six Bernstein coefficients. -/
namespace DiskCovering.N23.Lower.Candidate.ModalMatrices
open DiskCovering.Geometry.Basic (length)
open scoped BigOperators Matrix
open DiskCovering.N23.Lower.Candidate.Modal Energy.Simplex.SimplexBernstein

abbrev Index := SimplexIndex Angle 6

def positiveCount (c : Cert) (m : Mode) (k : Index) : ℕ :=
  (k.1.val.filter (fun i => code c m i = 1)).card
def negativeCount (c : Cert) (m : Mode) (k : Index) : ℕ :=
  (k.1.val.filter (fun i => code c m i = -1)).card

def scalar (c : Cert) (m : Mode) (k : Index) : ℤ :=
  u c m*polynomialCos c (rangeCode c m).toNat (positiveCount c m k) (negativeCount c m k)+
  v c m*polynomialSin c (rangeCode c m).toNat (positiveCount c m k) (negativeCount c m k)-
  remainder c m

def matrix (c : Cert) (k : Index) : Matrix Direction Direction ℚ :=
  fun i j => ((∑ m : Mode, scalar c m k*frequency c m i*frequency c m j : ℤ) : ℚ)/10^24

def reduced (c : Cert) (k : Index) : Matrix Direction Direction ℚ :=
  matrix c k-(1/10000 : ℚ) • (1 : Matrix Direction Direction ℚ)

def choices (a : Angle) : List Angle := (List.finRange 15).filter (fun b => decide (a ≤ b))

def indices : List Index :=
  (List.finRange 15).flatMap fun a0 =>
  (choices a0).flatMap fun a1 =>
  (choices a1).flatMap fun a2 =>
  (choices a2).flatMap fun a3 =>
  (choices a3).flatMap fun a4 =>
  (choices a4).map fun a5 => tupleSimplexIndex ![a0,a1,a2,a3,a4,a5]

theorem indices_length : indices.length = 38760 := by native_decide

theorem sorted_mem (a0 a1 a2 a3 a4 a5 : Angle)
    (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3)
    (h34 : a3 ≤ a4) (h45 : a4 ≤ a5) :
    tupleSimplexIndex ![a0,a1,a2,a3,a4,a5] ∈ indices := by
  apply List.mem_flatMap.mpr
  refine ⟨a0, List.mem_finRange _, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨a1, by simp [choices,h01], ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨a2, by simp [choices,h12], ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨a3, by simp [choices,h23], ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨a4, by simp [choices,h34], ?_⟩
  exact List.mem_map.mpr ⟨a5, by simp [choices,h45], rfl⟩

/-- Streaming finite gate. The exact LDL proposal is materialized by the
shared checker; every factorization and pivot is checked again before use. -/
def check (c : Cert) : Bool := indices.all (fun k => Exact.Matrix.RationalLDL.check (reduced c k))

theorem check_each (c : Cert) (hc : check c = true) (k : Index) :
    Exact.Matrix.RationalLDL.check (reduced c k) = true := by
  apply (forall_simplexIndex_six_iff).mpr ?_ k
  intro a0 a1 a2 a3 a4 a5 h01 h12 h23 h34 h45
  exact List.all_eq_true.mp hc _ (sorted_mem a0 a1 a2 a3 a4 a5 h01 h12 h23 h34 h45)

theorem check_sound (c : Cert) (hc : check c = true) (k : Index) :
    ((reduced c k).map ((↑) : ℚ → ℝ)).PosDef :=
  Exact.Matrix.RationalLDL.check_sound (reduced c k) (check_each c hc k)

theorem coefficient_lower (c : Cert) (hc : check c = true) (k : Index)
    (h : Direction → ℝ) :
    (1/10000 : ℝ)*(∑ i, h i^2) ≤
      quadraticForm ((matrix c k).map ((↑) : ℚ → ℝ)) h := by
  have hp := (check_sound c hc k).posSemidef.dotProduct_mulVec_nonneg h
  have hm : (reduced c k).map ((↑) : ℚ → ℝ) =
      (matrix c k).map ((↑) : ℚ → ℝ)-(1/10000 : ℝ) •
        (1 : Matrix Direction Direction ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [reduced, Matrix.map_apply]
    · simp [reduced, Matrix.map_apply, hij]
  rw [hm] at hp
  change 0 ≤ quadraticForm _ h at hp
  rw [quadraticForm_sub_smul_one] at hp
  linarith

/-- The matrix gate's actual quadratic form is the very same modal sum
that is lifted by Chebyshev.second_lower. -/
theorem quadratic_eq_modes (c : Cert) (k : Index) (h : Direction → ℝ) :
    quadraticForm ((matrix c k).map ((↑) : ℚ → ℝ)) h =
      ∑ m : Mode, ((scalar c m k : ℝ)/10^24)*
        (Energy.Analytic.CosinePolynomial.phase (fun i => (frequency c m i : ℝ)) h)^2 := by
  have hmatrix (i j : Direction) : ((matrix c k).map ((↑) : ℚ → ℝ)) i j =
      ∑ m : Mode, (scalar c m k : ℝ) * (frequency c m i : ℝ) *
        (frequency c m j : ℝ) / 10^24 := by
    rw [Matrix.map_apply]
    change (((((∑ m : Mode, scalar c m k * frequency c m i * frequency c m j) : ℤ) : ℚ) /
      10^24 : ℚ) : ℝ) = _
    simp only [Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat,
      Int.cast_sum, Int.cast_mul, Finset.sum_div]
  simp only [quadraticForm, Energy.Analytic.CosinePolynomial.phase, Matrix.mulVec, dotProduct,
    hmatrix, pow_two, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i : Direction, ∑ m : Mode, ∑ j : Direction,
        h i*((scalar c m k : ℝ)*(frequency c m i : ℝ)*(frequency c m j : ℝ)/
          (10 : ℝ)^24*h j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ m : Mode, ∑ i : Direction, ∑ j : Direction,
        h i*((scalar c m k : ℝ)*(frequency c m i : ℝ)*(frequency c m j : ℝ)/
          (10 : ℝ)^24*h j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem modal_lower (c : Cert) (hc : check c = true) (t : Fin 6 → Angle)
    (h : Direction → ℝ) :
    (1/10000 : ℝ)*(∑ i, h i^2) ≤
      ∑ m : Mode, ((scalar c m (tupleSimplexIndex t) : ℝ)/10^24)*
        (Energy.Analytic.CosinePolynomial.phase (fun i => (frequency c m i : ℝ)) h)^2 := by
  rw [← quadratic_eq_modes]
  exact coefficient_lower c hc (tupleSimplexIndex t) h

/- The local runner materializes one scalar vector and one rational matrix
at a time. Sparse frequency supports are prepared once per prefix block.
The serialized data remains 5,670 mode rows, not 38,760 dense matrices. -/
def support (c : Cert) (i j : Direction) : Finset Mode :=
  Finset.univ.filter fun m => frequency c m i ≠ 0 ∧ frequency c m j ≠ 0
def supportArray (c : Cert) : Array (Array (Finset Mode)) :=
  Array.ofFn fun i : Direction => Array.ofFn fun j : Direction => support c i j
def readSupport (a : Array (Array (Finset Mode))) (i j : Direction) : Finset Mode :=
  (a.getD i.val #[]).getD j.val ∅

private theorem getD_ofFn {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n) (fallback : α) :
    (Array.ofFn f).getD i.val fallback = f i := by
  simp [Array.getD_eq_getD_getElem?, i.isLt]

theorem readSupport_array (c : Cert) (i j : Direction) :
    readSupport (supportArray c) i j = support c i j := by
  simp only [readSupport, supportArray, getD_ofFn]

theorem sum_support (c : Cert) (k : Index) (i j : Direction) :
    (∑ m ∈ support c i j, scalar c m k*frequency c m i*frequency c m j) =
      ∑ m : Mode, scalar c m k*frequency c m i*frequency c m j := by
  rw [support,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hi : frequency c m i = 0
  · simp [hi]
  · by_cases hj : frequency c m j = 0 <;> simp [hi,hj]

def matrixArray (c : Cert) (supports : Array (Array (Finset Mode))) (k : Index) :
    Array (Array ℚ) :=
  let values := Array.ofFn fun m : Mode => scalar c m k
  Array.ofFn fun i : Direction => Array.ofFn fun j : Direction =>
    ((∑ m ∈ readSupport supports i j,
      values.getD m.val 0*frequency c m i*frequency c m j : ℤ) : ℚ)/10^24-
        if i = j then (1/10000 : ℚ) else 0

def readMatrix (a : Array (Array ℚ)) (i j : Direction) : ℚ :=
  (a.getD i.val #[]).getD j.val 0

theorem read_matrixArray (c : Cert) (k : Index) (i j : Direction) :
    readMatrix (matrixArray c (supportArray c) k) i j = reduced c k i j := by
  have h : readMatrix (matrixArray c (supportArray c) k) i j =
      ((∑ m ∈ support c i j, scalar c m k*frequency c m i*frequency c m j : ℤ) : ℚ)/10^24-
        if i = j then (1/10000 : ℚ) else 0 := by
    simp only [readMatrix, matrixArray, getD_ofFn, readSupport_array]
  rw [h]
  rw [sum_support]
  by_cases hij : i = j <;> simp [reduced, matrix, hij]

def checkWithSupports (c : Cert) (supports : Array (Array (Finset Mode))) (k : Index) : Bool :=
  let values := matrixArray c supports k
  Exact.Matrix.RationalLDL.check (readMatrix values)

theorem checkWithSupports_eq (c : Cert) (k : Index) :
    checkWithSupports c (supportArray c) k = Exact.Matrix.RationalLDL.check (reduced c k) := by
  have hmatrix : (readMatrix (matrixArray c (supportArray c) k) :
      Matrix Direction Direction ℚ) = reduced c k := by
    ext i j
    exact read_matrixArray c k i j
  change Exact.Matrix.RationalLDL.check (n := 14) (readMatrix (matrixArray c (supportArray c) k)) = _
  rw [hmatrix]

def prefixIndices (a0 a1 : Angle) : List Index :=
  (choices a1).flatMap fun a2 =>
  (choices a2).flatMap fun a3 =>
  (choices a3).flatMap fun a4 =>
  (choices a4).map fun a5 => tupleSimplexIndex ![a0,a1,a2,a3,a4,a5]

def prefixCheck (c : Cert) (a0 a1 : Angle) : Bool :=
  let supports := supportArray c
  (prefixIndices a0 a1).all (checkWithSupports c supports)

theorem prefixCheck_eq (c : Cert) (a0 a1 : Angle) :
    prefixCheck c a0 a1 = (prefixIndices a0 a1).all (fun k => Exact.Matrix.RationalLDL.check (reduced c k)) := by
  have hcheck : checkWithSupports c (supportArray c) =
      (fun k => Exact.Matrix.RationalLDL.check (reduced c k)) := funext (checkWithSupports_eq c)
  simp only [prefixCheck, hcheck]

@[no_expose]
def prefixCheckNative (c : Cert) (a0 a1 : Angle) : Bool :=
  DiskCovering.N23.Lower.NativeKernel.modalPrefixCheckI64 c.modes c.polynomials a0.val a1.val

@[csimp] theorem prefixCheck_eq_native : @prefixCheck = @prefixCheckNative := by
  funext c a0 a1
  rw [Bool.eq_iff_iff, prefixCheck_eq, prefixCheckNative, DiskCovering.N23.Lower.Candidate.ModalBridge.modalPrefixCheckI64_iff]
  have hpos : ModalMatrices.positiveCount c = DiskCovering.N23.Lower.Candidate.ModalBridge.posCount c := rfl
  have hneg : ModalMatrices.negativeCount c = DiskCovering.N23.Lower.Candidate.ModalBridge.negCount c := rfl
  have hred (b2 b3 b4 b5 : Angle) :
      reduced c (tupleSimplexIndex ![a0, a1, b2, b3, b4, b5]) =
        ((fun i j =>
          ((∑ m : Mode,
            (u c m * polynomialCos c (rangeCode c m).toNat
              (DiskCovering.N23.Lower.Candidate.ModalBridge.posCount c m (tupleSimplexIndex ![a0, a1, b2, b3, b4, b5]))
              (DiskCovering.N23.Lower.Candidate.ModalBridge.negCount c m (tupleSimplexIndex ![a0, a1, b2, b3, b4, b5])) +
            v c m * polynomialSin c (rangeCode c m).toNat
              (DiskCovering.N23.Lower.Candidate.ModalBridge.posCount c m (tupleSimplexIndex ![a0, a1, b2, b3, b4, b5]))
              (DiskCovering.N23.Lower.Candidate.ModalBridge.negCount c m (tupleSimplexIndex ![a0, a1, b2, b3, b4, b5])) -
            remainder c m) * frequency c m i * frequency c m j : ℤ) : ℚ) / 10^24 -
          if i = j then (1 / 10000 : ℚ) else 0) : Matrix Direction Direction ℚ) := by
    ext i j
    by_cases hij : i = j <;> simp [reduced, matrix, scalar, hij, hpos, hneg]
  constructor
  · intro h b2 b3 b4 b5 h12 h23 h34 h45
    have hmem : tupleSimplexIndex ![a0, a1, b2, b3, b4, b5] ∈ prefixIndices a0 a1 := by
      apply List.mem_flatMap.mpr
      refine ⟨b2, by simp [choices, h12], ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨b3, by simp [choices, h23], ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨b4, by simp [choices, h34], ?_⟩
      exact List.mem_map.mpr ⟨b5, by simp [choices, h45], rfl⟩
    rw [← hred b2 b3 b4 b5]
    exact List.all_eq_true.mp h _ hmem
  · intro h
    apply List.all_eq_true.mpr
    intro k hk
    obtain ⟨b2, hb2, hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨b3, hb3, hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨b4, hb4, hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨b5, hb5, rfl⟩ := List.mem_map.mp hk
    have h12 : a1 ≤ b2 := by simpa [choices] using hb2
    have h23 : b2 ≤ b3 := by simpa [choices] using hb3
    have h34 : b3 ≤ b4 := by simpa [choices] using hb4
    have h45 : b4 ≤ b5 := by simpa [choices] using hb5
    rw [hred b2 b3 b4 b5]
    exact h b2 b3 b4 b5 h12 h23 h34 h45

theorem check_of_prefixes (c : Cert)
    (h : ∀ a0 a1 : Angle, a0 ≤ a1 → prefixCheck c a0 a1 = true) : check c = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨a0,_,hk⟩ := List.mem_flatMap.mp hk
  obtain ⟨a1,ha1,hk⟩ := List.mem_flatMap.mp hk
  have hle : a0 ≤ a1 := by simpa [choices] using ha1
  have hp := h a0 a1 hle
  rw [prefixCheck_eq] at hp
  exact List.all_eq_true.mp hp k hk

end DiskCovering.N23.Lower.Candidate.ModalMatrices
