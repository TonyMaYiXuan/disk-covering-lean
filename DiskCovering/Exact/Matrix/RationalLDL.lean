module

public import DiskCovering.Exact.Matrix.FiniteMatrixCertificate
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

/-! A computable exact LDL replay for a rational matrix.

The replay is deliberately checked after construction: the recursive update is
only an efficient producer of a candidate factor, while the Boolean checks
below verify the factorization and every pivot before the positivity theorem
uses it.  Thus a zero pivot or a buggy update cannot enter the semantic layer.
-/

namespace DiskCovering.Exact.Matrix.RationalLDL

open scoped BigOperators _root_.Matrix
open DiskCovering.Exact.Matrix.FiniteMatrixCertificate

structure State (n : ℕ) where
  lower : Matrix (Fin n) (Fin n) ℚ
  pivots : Fin n → ℚ

def initial {n : ℕ} : State n where
  lower := 1
  pivots := fun _ => 0

def step {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (s : State n) (k : Fin n) : State n :=
  let pivot := A k k - ∑ j, if j.val < k.val then
      s.lower k j * s.lower k j * s.pivots j else 0
  let lower := fun i j =>
    if j = k then
      if i = k then 1 else if k < i then
        (A i k - ∑ j, if j.val < k.val then
          s.lower i j * s.lower k j * s.pivots j else 0) / pivot
      else 0
    else s.lower i j
  let pivots := Function.update s.pivots k pivot
  { lower := lower, pivots := pivots }

def run {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Nat → State n
  | 0 => initial
  | k + 1 => if h : k < n then
      step A (run A k) ⟨k, h⟩
    else run A k

def final {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : State n := run A n

def check {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  let s := final A
  unitLowerCheck s.lower &&
    matrixEqb A (s.lower * Matrix.diagonal s.pivots * s.lower.transpose) &&
    allFin (fun i : Fin n => 0 < s.pivots i)

/-! The same finite certificate checker with the producer state supplied by
the caller.  This is the materialized-input path: a generated LDL state can
be checked without recursively replaying `run A n` during every audit. -/
def checkState {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (s : State n) : Bool :=
  unitLowerCheck s.lower &&
    matrixEqb A (s.lower * Matrix.diagonal s.pivots * s.lower.transpose) &&
    allFin (fun i : Fin n => 0 < s.pivots i)

theorem unitLower_isUnit {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ)
    (h : UnitLower L) : IsUnit L := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have htri : L.IsLowerTriangular := by
    intro i j hij
    exact h.2 i j hij
  rw [Matrix.det_of_isLowerTriangular L htri]
  simp [h.1]

theorem check_sound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hcheck : check A = true) :
    (A.map ((↑) : ℚ → ℝ)).PosDef := by
  change (unitLowerCheck (final A).lower &&
      matrixEqb A ((final A).lower * Matrix.diagonal (final A).pivots *
        (final A).lower.transpose) &&
      allFin (fun i : Fin n => 0 < (final A).pivots i)) = true at hcheck
  have hcheck' := (Bool.and_eq_true_iff).mp hcheck
  have hleft := (Bool.and_eq_true_iff).mp hcheck'.1
  have hlowerCheck := hleft.1
  have hfactorCheck := hleft.2
  have hpivotsCheck := hcheck'.2
  have hlower := (unitLowerCheck_eq_true_iff _).mp hlowerCheck
  have hfactor := (matrixEqb_eq_true_iff _ _).mp hfactorCheck
  have hpivots := (allFin_eq_true_iff _).mp hpivotsCheck
  have hfactor' : A =
      (final A).lower * Matrix.diagonal (final A).pivots *
        (final A).lower.transpose := by
    exact hfactor
  have hinv : (final A).lower * (final A).lower⁻¹ =
      (1 : Matrix (Fin n) (Fin n) ℚ) := by
    exact Matrix.mul_nonsing_inv _
      ((final A).lower.isUnit_iff_isUnit_det.mp
        (unitLower_isUnit _ hlower))
  exact rational_ldl_posDef A (final A).lower (final A).lower⁻¹
    (final A).pivots hfactor' hinv hpivots

theorem checkState_sound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (s : State n) (hcheck : checkState A s = true) :
    (A.map ((↑) : ℚ → ℝ)).PosDef := by
  change (unitLowerCheck s.lower &&
      matrixEqb A (s.lower * Matrix.diagonal s.pivots * s.lower.transpose) &&
      allFin (fun i : Fin n => 0 < s.pivots i)) = true at hcheck
  have hcheck' := (Bool.and_eq_true_iff).mp hcheck
  have hleft := (Bool.and_eq_true_iff).mp hcheck'.1
  have hlowerCheck := hleft.1
  have hfactorCheck := hleft.2
  have hpivotsCheck := hcheck'.2
  have hlower := (unitLowerCheck_eq_true_iff _).mp hlowerCheck
  have hfactor := (matrixEqb_eq_true_iff _ _).mp hfactorCheck
  have hpivots := (allFin_eq_true_iff _).mp hpivotsCheck
  have hfactor' : A = s.lower * Matrix.diagonal s.pivots * s.lower.transpose := by
    exact hfactor
  have hinv : s.lower * s.lower⁻¹ =
      (1 : Matrix (Fin n) (Fin n) ℚ) := by
    exact Matrix.mul_nonsing_inv _
      (s.lower.isUnit_iff_isUnit_det.mp (unitLower_isUnit _ hlower))
  exact rational_ldl_posDef A s.lower s.lower⁻¹ s.pivots hfactor' hinv hpivots

open Certificate.FiniteTable

@[noinline] def cacheState {n : ℕ} (s : State n) : State n :=
  let lower := materialize s.lower
  let pivots := Vector.ofFn s.pivots
  ⟨lower.get, pivots.get⟩

theorem cacheState_eq {n : ℕ} (s : State n) : cacheState s = s := by
  cases s with
  | mk lower pivots =>
    have hl : (materialize lower).get = lower := materialize_get lower
    simp only [cacheState, hl, vector_get_ofFn]

def runCached {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : ℕ → State n
  | 0 => cacheState initial
  | k + 1 => if h : k < n then
      cacheState (step A (runCached A k) ⟨k, h⟩)
    else runCached A k

theorem runCached_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    runCached A k = run A k := by
  induction k with
  | zero => simp only [runCached, run, cacheState_eq]
  | succ k ih => simp only [runCached, run, ih, cacheState_eq]

@[noinline] def finalCached {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : State n :=
  let saved := materialize A
  runCached saved.get n

theorem finalCached_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    finalCached A = final A := by
  change runCached (materialize A).get n = run A n
  have hA : ((materialize A).get : Matrix (Fin n) (Fin n) ℚ) = A := materialize_get A
  rw [hA]
  exact runCached_eq A n

@[csimp] theorem final_eq_cached : @final = @finalCached := by
  funext n A
  exact (finalCached_eq A).symm

private def factorTerm {n : ℕ} (s : State n) (i j k : Fin n) : ℚ :=
  let lik := s.lower i k
  if lik = 0 then 0
  else
    let ljk := s.lower j k
    if ljk = 0 then 0
    else lik * s.pivots k * ljk

private theorem factorTerm_eq {n : ℕ} (s : State n) (i j k : Fin n) :
    factorTerm s i j k = s.lower i k * s.pivots k * s.lower j k := by
  by_cases h1 : s.lower i k = 0 <;> by_cases h2 : s.lower j k = 0 <;>
    simp [factorTerm, h1, h2]

@[no_expose] def checkStateCached {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (s : State n) : Bool :=
  let m := materialize A
  let cs := cacheState s
  unitLowerCheck cs.lower &&
    allFin (fun p : Fin n × Fin n =>
      m.get p.1 p.2 = ((List.finRange n).map (factorTerm cs p.1 p.2)).sum) &&
    allFin (fun i : Fin n => 0 < cs.pivots i)

theorem checkStateCached_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (s : State n) :
    checkStateCached A s = checkState A s := by
  unfold checkStateCached checkState matrixEqb
  dsimp only
  have hm : ((materialize A).get : Matrix (Fin n) (Fin n) ℚ) = A := materialize_get A
  have hcs : cacheState s = s := cacheState_eq s
  rw [hm, hcs]
  congr 2
  unfold allFin
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor <;> intro h ⟨i, j⟩ <;> specialize h ⟨i, j⟩
  · simpa only [← Fin.sum_univ_def, factorTerm_eq, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  · simpa only [← Fin.sum_univ_def, factorTerm_eq, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

@[csimp] theorem checkState_eq_cached : @checkState = @checkStateCached := by
  funext n A s
  exact (checkStateCached_eq A s).symm

def checkCached {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  let m := materialize A
  checkStateCached m.get (finalCached m.get)

theorem checkCached_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    checkCached A = check A := by
  unfold checkCached check
  dsimp only
  have hA : ((materialize A).get : Matrix (Fin n) (Fin n) ℚ) = A := materialize_get A
  rw [hA, finalCached_eq, checkStateCached_eq]
  rfl

@[csimp] theorem check_eq_cached : @check = @checkCached := by
  funext n A
  exact (checkCached_eq A).symm

end DiskCovering.Exact.Matrix.RationalLDL
