module

public import DiskCovering.N23.Lower.Exact.NativeBridge
public import DiskCovering.N23.Lower.Candidate.Modal
public import DiskCovering.Energy.Simplex.SimplexBernstein
public import DiskCovering.Exact.Matrix.RationalLDL

@[expose] public section

namespace DiskCovering.N23.Lower.Candidate.ModalBridge
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators Matrix
open DiskCovering.N23.Lower.NativeKernel
open DiskCovering.N23.Lower.Exact.NativeBridge
open DiskCovering.N23.Lower.Candidate.Modal
open Energy.Simplex.SimplexBernstein

abbrev Index := SimplexIndex Angle 6

def posCount (c : Cert) (m : Mode) (k : Index) : ℕ :=
  (k.1.val.filter (fun i => code c m i = 1)).card

def negCount (c : Cert) (m : Mode) (k : Index) : ℕ :=
  (k.1.val.filter (fun i => code c m i = -1)).card

/-! ### Part 1: Exact symmetric LDL & Bareiss equivalence -/

private theorem getD_ofFn {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n) (d : α) :
    (Array.ofFn f).getD i.val d = f i := by
  simp [Array.getD_eq_getD_getElem?, i.isLt]

private theorem getD_setIfInBounds {α : Type} (a : Array α) (k j : ℕ) (v d : α) :
    (a.setIfInBounds k v).getD j d = if j = k ∧ k < a.size then v else a.getD j d := by
  by_cases hk : k < a.size
  · by_cases hjk : j = k
    · subst hjk
      simp [Array.getD_eq_getD_getElem?, hk]
    · simp [Array.getD_eq_getD_getElem?, hk, Ne.symm hjk, hjk]
  · simp [Array.setIfInBounds, hk]

private theorem ldl_run_scale {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (c : ℚ) (hc : c ≠ 0)
    (k : ℕ) :
    (Exact.Matrix.RationalLDL.run (c • A) k).lower = (Exact.Matrix.RationalLDL.run A k).lower ∧
    (Exact.Matrix.RationalLDL.run (c • A) k).pivots = fun i => c * (Exact.Matrix.RationalLDL.run A k).pivots i := by
  induction k with
  | zero =>
    constructor
    · rfl
    · funext i; simp [Exact.Matrix.RationalLDL.run, Exact.Matrix.RationalLDL.initial]
  | succ k ih =>
    rcases ih with ⟨hL, hP⟩
    unfold Exact.Matrix.RationalLDL.run
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte]
      have hpiv : (Exact.Matrix.RationalLDL.step (c • A) (Exact.Matrix.RationalLDL.run (c • A) k) ⟨k, hk⟩).pivots =
          fun i => c * (Exact.Matrix.RationalLDL.step A (Exact.Matrix.RationalLDL.run A k) ⟨k, hk⟩).pivots i := by
        funext i
        simp only [Exact.Matrix.RationalLDL.step, Function.update, hL, hP]
        split_ifs with hik
        · subst hik
          simp only [Matrix.smul_apply, smul_eq_mul]
          rw [mul_sub, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> ring
        · rfl
      have hlow : (Exact.Matrix.RationalLDL.step (c • A) (Exact.Matrix.RationalLDL.run (c • A) k) ⟨k, hk⟩).lower =
          (Exact.Matrix.RationalLDL.step A (Exact.Matrix.RationalLDL.run A k) ⟨k, hk⟩).lower := by
        ext i j
        simp only [Exact.Matrix.RationalLDL.step, hL, hP]
        split_ifs with hjk hik hki
        · rfl
        · simp only [Matrix.smul_apply, smul_eq_mul]
          have hnum : c * A i ⟨k, hk⟩ - ∑ m : Fin n,
              (if m.val < k then (Exact.Matrix.RationalLDL.run A k).lower i m *
                (Exact.Matrix.RationalLDL.run A k).lower ⟨k, hk⟩ m * (c * (Exact.Matrix.RationalLDL.run A k).pivots m)
              else 0) =
              c * (A i ⟨k, hk⟩ - ∑ m : Fin n,
                (if m.val < k then (Exact.Matrix.RationalLDL.run A k).lower i m *
                  (Exact.Matrix.RationalLDL.run A k).lower ⟨k, hk⟩ m * (Exact.Matrix.RationalLDL.run A k).pivots m
                else 0)) := by
            rw [mul_sub, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro m _
            split_ifs <;> ring
          have hden : c * A ⟨k, hk⟩ ⟨k, hk⟩ - ∑ m : Fin n,
              (if m.val < k then (Exact.Matrix.RationalLDL.run A k).lower ⟨k, hk⟩ m *
                (Exact.Matrix.RationalLDL.run A k).lower ⟨k, hk⟩ m * (c * (Exact.Matrix.RationalLDL.run A k).pivots m)
              else 0) =
              c * (A ⟨k, hk⟩ ⟨k, hk⟩ - ∑ m : Fin n,
                (if m.val < k then (Exact.Matrix.RationalLDL.run A k).lower ⟨k, hk⟩ m *
                  (Exact.Matrix.RationalLDL.run A k).lower ⟨k, hk⟩ m * (Exact.Matrix.RationalLDL.run A k).pivots m
                else 0)) := by
            rw [mul_sub, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro m _
            split_ifs <;> ring
          rw [hnum, hden, mul_div_mul_left _ _ hc]
        · rfl
        · rfl
      exact ⟨hlow, hpiv⟩
    · simp only [hk, ↓reduceDIte]
      exact ⟨hL, hP⟩

private theorem ldl_check_scale {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (c : ℚ) (hc : 0 < c) :
    Exact.Matrix.RationalLDL.check (c • A) = Exact.Matrix.RationalLDL.check A := by
  have hcne : c ≠ 0 := ne_of_gt hc
  obtain ⟨hL, hP⟩ := ldl_run_scale A c hcne n
  rw [Bool.eq_iff_iff]
  unfold Exact.Matrix.RationalLDL.check Exact.Matrix.RationalLDL.final
  simp only [Bool.and_eq_true, Exact.Matrix.FiniteMatrixCertificate.unitLowerCheck_eq_true_iff,
    Exact.Matrix.FiniteMatrixCertificate.matrixEqb_eq_true_iff, Exact.Matrix.FiniteMatrixCertificate.allFin_eq_true_iff,
    hL, hP]
  have hdiag : (Exact.Matrix.RationalLDL.run A n).lower * Matrix.diagonal (fun i => c * (Exact.Matrix.RationalLDL.run A n).pivots i) *
      (Exact.Matrix.RationalLDL.run A n).lower.transpose =
      c • ((Exact.Matrix.RationalLDL.run A n).lower * Matrix.diagonal (Exact.Matrix.RationalLDL.run A n).pivots *
        (Exact.Matrix.RationalLDL.run A n).lower.transpose) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  rw [hdiag]
  have hmat : (c • A = c • ((Exact.Matrix.RationalLDL.run A n).lower * Matrix.diagonal (Exact.Matrix.RationalLDL.run A n).pivots *
      (Exact.Matrix.RationalLDL.run A n).lower.transpose)) ↔
      (A = (Exact.Matrix.RationalLDL.run A n).lower * Matrix.diagonal (Exact.Matrix.RationalLDL.run A n).pivots *
        (Exact.Matrix.RationalLDL.run A n).lower.transpose) := by
    constructor
    · intro h
      ext i j
      have hij := congrFun (congrFun h i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      exact mul_left_cancel₀ hcne hij
    · intro h; exact congrArg (c • ·) h
  have hpos : (∀ i : Fin n, 0 < c * (Exact.Matrix.RationalLDL.run A n).pivots i) ↔
      (∀ i : Fin n, 0 < (Exact.Matrix.RationalLDL.run A n).pivots i) := by
    constructor
    · intro h i
      exact pos_of_mul_pos_right (h i) (le_of_lt hc)
    · intro h i
      exact mul_pos hc (h i)
  rw [hmat, hpos]

private theorem ldl_run_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) :
    Exact.Matrix.RationalLDL.run A (m + 1) =
      if hm : m < n then Exact.Matrix.RationalLDL.step A (Exact.Matrix.RationalLDL.run A m) ⟨m, hm⟩
      else Exact.Matrix.RationalLDL.run A m := rfl

private theorem ldl_run_stable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k m : ℕ) (hkm : k ≤ m) :
    (∀ i j : Fin n, j.val < k → (Exact.Matrix.RationalLDL.run A m).lower i j = (Exact.Matrix.RationalLDL.run A k).lower i j) ∧
    (∀ j : Fin n, j.val < k → (Exact.Matrix.RationalLDL.run A m).pivots j = (Exact.Matrix.RationalLDL.run A k).pivots j) := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    by_cases hkm' : k = m + 1
    · subst hkm'; exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
    · have hle : k ≤ m := by omega
      obtain ⟨hL, hP⟩ := ih hle
      rw [ldl_run_succ]
      by_cases hm : m < n
      · simp only [hm, ↓reduceDIte]
        constructor
        · intro i j hj
          have hjm : j ≠ ⟨m, hm⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp only [Exact.Matrix.RationalLDL.step, hjm, ↓reduceIte]
          exact hL i j hj
        · intro j hj
          have hjm : j ≠ ⟨m, hm⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp only [Exact.Matrix.RationalLDL.step, Function.update, hjm, ↓reduceDIte]
          exact hP j hj
      · simp only [hm, ↓reduceDIte]
        exact ⟨hL, hP⟩

private theorem ldl_run_unitLower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    Exact.Matrix.FiniteMatrixCertificate.UnitLower (Exact.Matrix.RationalLDL.run A k).lower := by
  induction k with
  | zero =>
    refine ⟨fun i => by simp [Exact.Matrix.RationalLDL.run, Exact.Matrix.RationalLDL.initial],
      fun i j hij => by simp [Exact.Matrix.RationalLDL.run, Exact.Matrix.RationalLDL.initial, ne_of_lt hij]⟩
  | succ k ih =>
    rw [ldl_run_succ]
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte]
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · simp only [Exact.Matrix.RationalLDL.step]
        split_ifs with h1
        · rfl
        · exact ih.1 i
      · simp only [Exact.Matrix.RationalLDL.step]
        split_ifs with h1 h2 h3
        · subst h1; subst h2; exact absurd hij (lt_irrefl _)
        · subst h1; exact absurd (lt_trans hij h3) (lt_irrefl _)
        · rfl
        · exact ih.2 i j hij
    · simp only [hk, ↓reduceDIte]
      exact ih

private theorem ldl_symm_factor_of_pivots_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hsym : ∀ i j, A i j = A j i)
    (hpiv : ∀ k : Fin n, (Exact.Matrix.RationalLDL.final A).pivots k ≠ 0) :
    A = (Exact.Matrix.RationalLDL.final A).lower * Matrix.diagonal (Exact.Matrix.RationalLDL.final A).pivots *
      (Exact.Matrix.RationalLDL.final A).lower.transpose := by
  unfold Exact.Matrix.RationalLDL.final at hpiv ⊢
  have hunit := ldl_run_unitLower A n
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  -- Prove for j ≤ i first, then use symmetry
  suffices hle : ∀ r c : Fin n, c.val ≤ r.val →
      A r c = ∑ m : Fin n, (Exact.Matrix.RationalLDL.run A n).lower r m *
        (Exact.Matrix.RationalLDL.run A n).pivots m * (Exact.Matrix.RationalLDL.run A n).lower c m by
    by_cases hji : j.val ≤ i.val
    · exact hle i j hji
    · rw [hsym i j, hle j i (by omega)]
      apply Finset.sum_congr rfl
      intro m _
      ring
  intro r c hcr
  have hlt_split : (∑ m : Fin n, (Exact.Matrix.RationalLDL.run A n).lower r m *
      (Exact.Matrix.RationalLDL.run A n).pivots m * (Exact.Matrix.RationalLDL.run A n).lower c m) =
      (∑ m : Fin n, if m.val < c.val then
        (Exact.Matrix.RationalLDL.run A n).lower r m * (Exact.Matrix.RationalLDL.run A n).lower c m *
          (Exact.Matrix.RationalLDL.run A n).pivots m else 0) +
      (Exact.Matrix.RationalLDL.run A n).lower r c * (Exact.Matrix.RationalLDL.run A n).pivots c := by
    have hterm : ∀ m : Fin n,
        (Exact.Matrix.RationalLDL.run A n).lower r m * (Exact.Matrix.RationalLDL.run A n).pivots m *
          (Exact.Matrix.RationalLDL.run A n).lower c m =
        (if m.val < c.val then
          (Exact.Matrix.RationalLDL.run A n).lower r m * (Exact.Matrix.RationalLDL.run A n).lower c m *
            (Exact.Matrix.RationalLDL.run A n).pivots m else 0) +
        (if m = c then (Exact.Matrix.RationalLDL.run A n).lower r c * (Exact.Matrix.RationalLDL.run A n).pivots c else 0) := by
      intro m
      by_cases hmc : m = c
      · subst hmc
        simp only [lt_irrefl, ↓reduceIte, hunit.1 m, mul_one, zero_add]
      · by_cases hlt : m.val < c.val
        · simp only [hlt, ↓reduceIte, hmc, add_zero]; ring
        · have hgt : c < m := lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hmc)
          simp only [hlt, ↓reduceIte, hmc, hunit.2 c m hgt, mul_zero, add_zero]
    rw [Finset.sum_congr rfl (fun m _ => hterm m), Finset.sum_add_distrib]
    simp
  rw [hlt_split]
  have hstab := ldl_run_stable A c.val n (le_of_lt c.isLt)
  have hstab1 := ldl_run_stable A (c.val + 1) n c.isLt
  have hsum_eq : (∑ m : Fin n, if m.val < c.val then
      (Exact.Matrix.RationalLDL.run A n).lower r m * (Exact.Matrix.RationalLDL.run A n).lower c m *
        (Exact.Matrix.RationalLDL.run A n).pivots m else 0) =
      ∑ m : Fin n, if m.val < c.val then
        (Exact.Matrix.RationalLDL.run A c.val).lower r m * (Exact.Matrix.RationalLDL.run A c.val).lower c m *
          (Exact.Matrix.RationalLDL.run A c.val).pivots m else 0 := by
    apply Finset.sum_congr rfl
    intro m _
    split_ifs with hmc
    · rw [hstab.1 r m hmc, hstab.1 c m hmc, hstab.2 m hmc]
    · rfl
  have hfc : (⟨c.val, c.isLt⟩ : Fin n) = c := Fin.eta c c.isLt
  have hp_c : (Exact.Matrix.RationalLDL.run A n).pivots c =
      A c c - ∑ m : Fin n, if m.val < c.val then
        (Exact.Matrix.RationalLDL.run A c.val).lower c m * (Exact.Matrix.RationalLDL.run A c.val).lower c m *
          (Exact.Matrix.RationalLDL.run A c.val).pivots m else 0 := by
    rw [hstab1.2 c (Nat.lt_succ_self _), ldl_run_succ]
    simp only [c.isLt, ↓reduceDIte, Exact.Matrix.RationalLDL.step, hfc, Function.update_self]
  rw [hsum_eq]
  by_cases hrc : r = c
  · subst hrc
    rw [hunit.1 r, one_mul, hp_c]
    ring
  · have hgt : c < r := lt_of_le_of_ne hcr (Ne.symm hrc)
    have hL_rc : (Exact.Matrix.RationalLDL.run A n).lower r c =
        (A r c - ∑ m : Fin n, if m.val < c.val then
          (Exact.Matrix.RationalLDL.run A c.val).lower r m * (Exact.Matrix.RationalLDL.run A c.val).lower c m *
            (Exact.Matrix.RationalLDL.run A c.val).pivots m else 0) / (Exact.Matrix.RationalLDL.run A n).pivots c := by
      rw [hstab1.1 r c (Nat.lt_succ_self _), hp_c, ldl_run_succ]
      simp only [c.isLt, ↓reduceDIte, Exact.Matrix.RationalLDL.step, hfc, hrc, hgt, ↓reduceIte]
    rw [hL_rc, div_mul_cancel₀ _ (hpiv c)]
    ring

private theorem ldl_check_iff_pivots_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hsym : ∀ i j, A i j = A j i) :
    Exact.Matrix.RationalLDL.check A = true ↔ ∀ k : Fin n, 0 < (Exact.Matrix.RationalLDL.final A).pivots k := by
  unfold Exact.Matrix.RationalLDL.check
  simp only [Bool.and_eq_true, Exact.Matrix.FiniteMatrixCertificate.unitLowerCheck_eq_true_iff,
    Exact.Matrix.FiniteMatrixCertificate.matrixEqb_eq_true_iff, Exact.Matrix.FiniteMatrixCertificate.allFin_eq_true_iff]
  constructor
  · intro h; exact h.2
  · intro hp
    refine ⟨⟨ldl_run_unitLower A n, ?_⟩, hp⟩
    exact ldl_symm_factor_of_pivots_ne_zero A hsym (fun k => ne_of_gt (hp k))

private def schurQ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (i j : Fin n) : ℚ :=
  A i j - ∑ m : Fin n, if m.val < k then
    (Exact.Matrix.RationalLDL.run A k).lower i m * (Exact.Matrix.RationalLDL.run A k).lower j m *
      (Exact.Matrix.RationalLDL.run A k).pivots m else 0

private theorem schurQ_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    schurQ A 0 i j = A i j := by
  simp [schurQ]

private theorem schurQ_diag_eq_pivot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : Fin n) :
    schurQ A k.val k k = (Exact.Matrix.RationalLDL.final A).pivots k := by
  unfold Exact.Matrix.RationalLDL.final
  have hstab := ldl_run_stable A (k.val + 1) n k.isLt
  have hfk : (⟨k.val, k.isLt⟩ : Fin n) = k := Fin.eta k k.isLt
  rw [hstab.2 k (Nat.lt_succ_self _), ldl_run_succ]
  simp only [k.isLt, ↓reduceDIte, Exact.Matrix.RationalLDL.step, hfk, Function.update_self]
  rfl

private theorem schurQ_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : Fin n)
    (i j : Fin n) (hi : k.val < i.val) (hj : k.val < j.val) :
    schurQ A (k.val + 1) i j =
      schurQ A k.val i j - schurQ A k.val i k * schurQ A k.val j k / schurQ A k.val k k := by
  unfold schurQ
  have hstab := ldl_run_stable A k.val (k.val + 1) (Nat.le_succ _)
  have hfk : (⟨k.val, k.isLt⟩ : Fin n) = k := Fin.eta k k.isLt
  have hsplit : ∀ m : Fin n,
      (if m.val < k.val + 1 then
        (Exact.Matrix.RationalLDL.run A (k.val + 1)).lower i m * (Exact.Matrix.RationalLDL.run A (k.val + 1)).lower j m *
          (Exact.Matrix.RationalLDL.run A (k.val + 1)).pivots m else 0) =
      (if m.val < k.val then
        (Exact.Matrix.RationalLDL.run A k.val).lower i m * (Exact.Matrix.RationalLDL.run A k.val).lower j m *
          (Exact.Matrix.RationalLDL.run A k.val).pivots m else 0) +
      (if m = k then
        (Exact.Matrix.RationalLDL.run A (k.val + 1)).lower i k * (Exact.Matrix.RationalLDL.run A (k.val + 1)).lower j k *
          (Exact.Matrix.RationalLDL.run A (k.val + 1)).pivots k else 0) := by
    intro m
    by_cases hmk : m = k
    · subst hmk
      simp
    · by_cases hlt : m.val < k.val
      · have hlt1 : m.val < k.val + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt1, hlt, ↓reduceIte, hmk, add_zero]
        rw [hstab.1 i m hlt, hstab.1 j m hlt, hstab.2 m hlt]
      · have hnot : ¬(m.val < k.val + 1) := by
          have : m.val ≠ k.val := fun h => hmk (Fin.ext h)
          omega
        simp [hnot, hlt, hmk]
  rw [Finset.sum_congr rfl (fun m _ => hsplit m), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hki : i ≠ k := fun h => by subst h; exact Nat.lt_irrefl _ hi
  have hkj : j ≠ k := fun h => by subst h; exact Nat.lt_irrefl _ hj
  have hp : (Exact.Matrix.RationalLDL.run A (k.val + 1)).pivots k =
      A k k - ∑ m : Fin n, if m.val < k.val then
        (Exact.Matrix.RationalLDL.run A k.val).lower k m * (Exact.Matrix.RationalLDL.run A k.val).lower k m *
          (Exact.Matrix.RationalLDL.run A k.val).pivots m else 0 := by
    rw [ldl_run_succ]
    simp only [k.isLt, ↓reduceDIte, Exact.Matrix.RationalLDL.step, hfk, Function.update_self]
  have hLi : (Exact.Matrix.RationalLDL.run A (k.val + 1)).lower i k =
      (A i k - ∑ m : Fin n, if m.val < k.val then
        (Exact.Matrix.RationalLDL.run A k.val).lower i m * (Exact.Matrix.RationalLDL.run A k.val).lower k m *
          (Exact.Matrix.RationalLDL.run A k.val).pivots m else 0) / (Exact.Matrix.RationalLDL.run A (k.val + 1)).pivots k := by
    rw [hp, ldl_run_succ]
    have hgt : k < i := hi
    simp only [k.isLt, ↓reduceDIte, Exact.Matrix.RationalLDL.step, hfk, hki, hgt, ↓reduceIte]
  have hLj : (Exact.Matrix.RationalLDL.run A (k.val + 1)).lower j k =
      (A j k - ∑ m : Fin n, if m.val < k.val then
        (Exact.Matrix.RationalLDL.run A k.val).lower j m * (Exact.Matrix.RationalLDL.run A k.val).lower k m *
          (Exact.Matrix.RationalLDL.run A k.val).pivots m else 0) / (Exact.Matrix.RationalLDL.run A (k.val + 1)).pivots k := by
    rw [hp, ldl_run_succ]
    have hgt : k < j := hj
    simp only [k.isLt, ↓reduceDIte, Exact.Matrix.RationalLDL.step, hfk, hkj, hgt, ↓reduceIte]
  rw [hLi, hLj, hp]
  by_cases h0 : (A k k - ∑ m : Fin n, if m.val < k.val then
      (Exact.Matrix.RationalLDL.run A k.val).lower k m * (Exact.Matrix.RationalLDL.run A k.val).lower k m *
        (Exact.Matrix.RationalLDL.run A k.val).pivots m else 0) = 0
  · rw [h0]; simp
  · field_simp [h0]
    ring

private def lowerArraySized (n : ℕ) (A : Array (Array Int)) : Prop :=
  A.size = n ∧ ∀ i < n, (A.getD i #[]).size = i + 1

private theorem bareissUpdateRow_spec {i j : ℕ} {piv prevPiv aik : Int}
    {colK rowI rowOut : Array Int}
    (hsz : rowI.size = i + 1)
    (hres : bareissUpdateRow i j piv prevPiv aik colK rowI = some rowOut) :
    rowOut.size = i + 1 ∧
    (∀ c, c < j → rowOut.getD c 0 = rowI.getD c 0) ∧
    (∀ c, j ≤ c → c ≤ i →
      (piv * rowI.getD c 0 - aik * colK.getD c 0) % prevPiv = 0 ∧
      rowOut.getD c 0 = (piv * rowI.getD c 0 - aik * colK.getD c 0) / prevPiv) := by
  unfold bareissUpdateRow at hres
  split at hres
  · rename_i hji
    dsimp only at hres
    split at hres
    · rename_i hdiv
      have hrem : (piv * rowI.getD j 0 - aik * colK.getD j 0) % prevPiv = 0 := beq_iff_eq.mp hdiv
      have hsz' : (rowI.setIfInBounds j ((piv * rowI.getD j 0 - aik * colK.getD j 0) / prevPiv)).size = i + 1 := by
        rw [Array.size_setIfInBounds]; exact hsz
      obtain ⟨h1, h2, h3⟩ := bareissUpdateRow_spec hsz' hres
      refine ⟨h1, fun c hc => ?_, fun c hjc hci => ?_⟩
      · rw [h2 c (by omega), getD_setIfInBounds]
        have hcj : c ≠ j := by omega
        simp [hcj]
      · by_cases hcj : c = j
        · subst hcj
          refine ⟨hrem, ?_⟩
          rw [h2 c (Nat.lt_succ_self _), getD_setIfInBounds]
          have hlt : c < rowI.size := by omega
          simp [hlt]
        · have hgt : j + 1 ≤ c := by omega
          have hrowc : (rowI.setIfInBounds j ((piv * rowI.getD j 0 - aik * colK.getD j 0) / prevPiv)).getD c 0 =
              rowI.getD c 0 := by
            rw [getD_setIfInBounds]; simp [hcj]
          simpa only [hrowc] using h3 c hgt hci
    · cases hres
  · rename_i hgt
    have heq := Option.some.inj hres
    subst heq
    exact ⟨hsz, fun _ _ => rfl, fun _ h1 h2 => by omega⟩
termination_by i + 1 - j

private theorem bareissUpdateRows_spec {n k i : ℕ} {piv prevPiv : Int}
    {colK : Array Int} {A AOut : Array (Array Int)}
    (hs : lowerArraySized n A)
    (hres : bareissUpdateRows n k i piv prevPiv colK A = some AOut) :
    lowerArraySized n AOut ∧
    (∀ r < i, AOut.getD r #[] = A.getD r #[]) ∧
    (∀ r, i ≤ r → r < n → ∀ c, k + 1 ≤ c → c ≤ r →
      (piv * (A.getD r #[]).getD c 0 - colK.getD r 0 * colK.getD c 0) % prevPiv = 0 ∧
      (AOut.getD r #[]).getD c 0 =
        (piv * (A.getD r #[]).getD c 0 - colK.getD r 0 * colK.getD c 0) / prevPiv) := by
  unfold bareissUpdateRows at hres
  split at hres
  · rename_i hin
    dsimp only at hres
    cases hrow : bareissUpdateRow i (k + 1) piv prevPiv (colK.getD i 0) colK (A.getD i #[]) with
    | none =>
      rw [hrow] at hres; cases hres
    | some rowI' =>
      rw [hrow] at hres
      obtain ⟨hrsz, _, hrspec⟩ := bareissUpdateRow_spec (hs.2 i hin) hrow
      have hs' : lowerArraySized n (A.setIfInBounds i rowI') := by
        refine ⟨by rw [Array.size_setIfInBounds]; exact hs.1, fun r hr => ?_⟩
        rw [getD_setIfInBounds]
        by_cases hri : r = i
        · subst hri; simp [hs.1, hin, hrsz]
        · simpa [hri] using hs.2 r hr
      obtain ⟨h1, h2, h3⟩ := bareissUpdateRows_spec hs' hres
      refine ⟨h1, fun r hr => ?_, fun r hir hrn c hkc hcr => ?_⟩
      · rw [h2 r (by omega), getD_setIfInBounds]
        have hri : r ≠ i := by omega
        simp [hri]
      · by_cases hri : r = i
        · subst hri
          have hget : AOut.getD r #[] = rowI' := by
            rw [h2 r (Nat.lt_succ_self _), getD_setIfInBounds]
            simp [hs.1, hrn]
          rw [hget]
          exact hrspec c hkc hcr
        · have hgt : i + 1 ≤ r := by omega
          have hget : (A.setIfInBounds i rowI').getD r #[] = A.getD r #[] := by
            rw [getD_setIfInBounds]; simp [hri]
          simpa only [hget] using h3 r hgt hrn c hkc hcr
  · rename_i hge
    have heq := Option.some.inj hres
    subst heq
    exact ⟨hs, fun _ _ => rfl, fun _ h1 h2 => by omega⟩
termination_by n - i

private theorem bareissLoop_sound {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hsym : ∀ i j, M i j = M j i)
    {prevPiv : Int} (hprev : 0 < prevPiv)
    {A : Array (Array Int)} (hs : lowerArraySized n A)
    (hpivs : ∀ m : Fin n, m.val < k → 0 < (Exact.Matrix.RationalLDL.final M).pivots m)
    (hinv : ∀ i j : Fin n, k ≤ j.val → j.val ≤ i.val →
      ((A.getD i.val #[]).getD j.val 0 : ℚ) = (prevPiv : ℚ) * schurQ M k i j)
    {b : Bool} (hres : bareissLoop n k prevPiv A = some b) :
    b = Exact.Matrix.RationalLDL.check M := by
  unfold bareissLoop at hres
  split at hres
  · rename_i hkn
    dsimp only at hres
    let fk : Fin n := ⟨k, hkn⟩
    have hfk_val : fk.val = k := rfl
    have hdiag : ((A.getD k #[]).getD k 0 : ℚ) = (prevPiv : ℚ) * (Exact.Matrix.RationalLDL.final M).pivots fk := by
      rw [← schurQ_diag_eq_pivot M fk, hfk_val]
      exact hinv fk fk le_rfl le_rfl
    have hprevQ : (0 : ℚ) < (prevPiv : ℚ) := Int.cast_pos.mpr hprev
    split at hres
    · rename_i hpiv_le
      have hb : b = false := (Option.some.inj hres).symm
      subst hb
      symm
      rw [Bool.eq_false_iff]
      intro hchk
      have hpos := (ldl_check_iff_pivots_pos M hsym).mp hchk fk
      have hmul : (0 : ℚ) < (prevPiv : ℚ) * (Exact.Matrix.RationalLDL.final M).pivots fk := mul_pos hprevQ hpos
      rw [← hdiag] at hmul
      have hpiv_pos : (0 : Int) < (A.getD k #[]).getD k 0 := Int.cast_pos.mp hmul
      omega
    · rename_i hpiv_not_le
      have hpiv_pos : 0 < (A.getD k #[]).getD k 0 := by omega
      have hfk_pos : 0 < (Exact.Matrix.RationalLDL.final M).pivots fk := by
        have hmul : (0 : ℚ) < ((A.getD k #[]).getD k 0 : ℚ) := Int.cast_pos.mpr hpiv_pos
        rw [hdiag] at hmul
        exact pos_of_mul_pos_right hmul (le_of_lt hprevQ)
      set piv := (A.getD k #[]).getD k 0
      set colK := Array.ofFn (n := n) fun r => (A.getD r.val #[]).getD k 0
      cases hupd : bareissUpdateRows n k (k + 1) piv prevPiv colK A with
      | none => rw [hupd] at hres; cases hres
      | some A' =>
        rw [hupd] at hres
        obtain ⟨hs', _, hspec⟩ := bareissUpdateRows_spec hs hupd
        have hpivs' : ∀ m : Fin n, m.val < k + 1 → 0 < (Exact.Matrix.RationalLDL.final M).pivots m := by
          intro m hm
          by_cases hmk : m.val < k
          · exact hpivs m hmk
          · have heq : m = fk := Fin.ext (by omega)
            subst heq; exact hfk_pos
        have hinv' : ∀ i j : Fin n, k + 1 ≤ j.val → j.val ≤ i.val →
            ((A'.getD i.val #[]).getD j.val 0 : ℚ) = (piv : ℚ) * schurQ M (k + 1) i j := by
          intro i j hkj hji
          have hki : k < i.val := by omega
          have hkj' : k < j.val := by omega
          obtain ⟨hrem, hval⟩ := hspec i.val (by omega) i.isLt j.val hkj hji
          rw [hval]
          have hdvd : prevPiv ∣ (piv * (A.getD i.val #[]).getD j.val 0 -
              colK.getD i.val 0 * colK.getD j.val 0) := Int.dvd_of_emod_eq_zero hrem
          have hdivQ : (((piv * (A.getD i.val #[]).getD j.val 0 -
              colK.getD i.val 0 * colK.getD j.val 0) / prevPiv : Int) : ℚ) * (prevPiv : ℚ) =
              ((piv * (A.getD i.val #[]).getD j.val 0 -
                colK.getD i.val 0 * colK.getD j.val 0 : Int) : ℚ) := by
            have he := Int.ediv_mul_cancel hdvd
            have hq := congrArg ((↑) : Int → ℚ) he
            simpa only [Int.cast_mul] using hq
          have hcolI : colK.getD i.val 0 = (A.getD i.val #[]).getD k 0 := by
            exact getD_ofFn (fun r : Fin n => (A.getD r.val #[]).getD k 0) i 0
          have hcolJ : colK.getD j.val 0 = (A.getD j.val #[]).getD k 0 := by
            exact getD_ofFn (fun r : Fin n => (A.getD r.val #[]).getD k 0) j 0
          have hAij := hinv i j (by omega) hji
          have hAik := hinv i fk (by omega) (by omega)
          have hAjk := hinv j fk (by omega) (by omega)
          have hAkk := hinv fk fk (by omega) le_rfl
          have hsch := schurQ_succ M fk i j (by omega) (by omega)
          rw [hfk_val] at hsch
          have hprevNe : (prevPiv : ℚ) ≠ 0 := ne_of_gt hprevQ
          have hdkNe : schurQ M k fk fk ≠ 0 := by
            rw [← hfk_val, schurQ_diag_eq_pivot]; exact ne_of_gt hfk_pos
          apply mul_right_cancel₀ hprevNe
          rw [hdivQ, hcolI, hcolJ]
          push_cast
          rw [hAij, hAik, hAjk, hsch]
          have hpivEq : (piv : ℚ) = (prevPiv : ℚ) * schurQ M k fk fk := hAkk
          rw [hpivEq]
          field_simp [hprevNe, hdkNe]
        exact bareissLoop_sound hsym hpiv_pos hs' hpivs' hinv' hres
  · rename_i hge
    have hb : b = true := (Option.some.inj hres).symm
    subst hb
    symm
    rw [ldl_check_iff_pivots_pos M hsym]
    intro m
    exact hpivs m (by omega)
termination_by n - k

private theorem modalCheckLowerInt_eq (M : Array (Array Int)) (hs : lowerArraySized 14 M) :
    modalCheckLowerInt M =
      Exact.Matrix.RationalLDL.check (n := 14) (fun i j =>
        ((if j.val ≤ i.val then (M.getD i.val #[]).getD j.val 0
          else (M.getD j.val #[]).getD i.val 0 : Int) : ℚ) / 10^24) := by
  let Mint : Matrix (Fin 14) (Fin 14) ℚ := fun i j =>
    ((if j.val ≤ i.val then (M.getD i.val #[]).getD j.val 0
      else (M.getD j.val #[]).getD i.val 0 : Int) : ℚ)
  have hsym : ∀ i j : Fin 14, Mint i j = Mint j i := by
    intro i j
    dsimp [Mint]
    by_cases h1 : j.val ≤ i.val
    · by_cases h2 : i.val ≤ j.val
      · have heq : i.val = j.val := by omega
        simp [heq]
      · simp [h1, h2]
    · have h2 : i.val ≤ j.val := by omega
      simp [h1, h2]
  have hscale : (fun i j : Fin 14 =>
      ((if j.val ≤ i.val then (M.getD i.val #[]).getD j.val 0
        else (M.getD j.val #[]).getD i.val 0 : Int) : ℚ) / 10^24) =
      ((1 / 10^24 : ℚ) • Mint) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    dsimp only [Mint]
    ring
  unfold modalCheckLowerInt
  cases hbar : bareissChecked 14 M with
  | some b =>
    rw [hscale, ldl_check_scale Mint (1 / 10^24 : ℚ) (by norm_num)]
    exact bareissLoop_sound (k := 0) hsym (by decide : (0 : Int) < 1) hs
      (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun i j _ hji => by
        rw [schurQ_zero]
        simp only [Mint, hji, ↓reduceIte, Int.cast_one, one_mul])
      hbar
  | none =>
    let Qm := lowerIntMatToQ 14 (10^24) M
    have hvalid : qTableValid 14 Qm := by
      intro i j
      simp only [Qm, lowerIntMatToQ, getD_ofFn]
      exact Q.norm_valid _ _
    rw [ldlCheck_eq Qm hvalid]
    apply congrArg (Exact.Matrix.RationalLDL.check (n := 14))
    ext i j
    simp only [qTableView, Qm, lowerIntMatToQ, getD_ofFn]
    rw [Q.norm_toRat _ (10^24) (by decide)]
    norm_num

/-! ### Part 2: Support buckets bridge -/

private def bucketSumVal (scalars : Array Int) (b : SupportBucket) : Int :=
  sumBucket scalars b

private theorem sumAddIdxs_push (scalars : Array Int) (idxs : Array Nat) (x : Nat) (k : ℕ) (acc : Int) :
    sumAddIdxs scalars (idxs.push x) k acc =
      sumAddIdxs scalars idxs k acc + if k ≤ idxs.size then scalars.getD x 0 else 0 := by
  unfold sumAddIdxs
  by_cases hk : k < idxs.size
  · have hk' : k < (idxs.push x).size := by simp; omega
    simp only [hk, hk', ↓reduceDIte, Array.getElem_push_lt hk]
    rw [sumAddIdxs_push scalars idxs x (k + 1)]
    have hle1 : k ≤ idxs.size := by omega
    have hle2 : k + 1 ≤ idxs.size := by omega
    simp [hle1, hle2]
  · by_cases heq : k = idxs.size
    · subst heq
      have hk' : idxs.size < (idxs.push x).size := by simp
      have hnot : ¬(idxs.size + 1 < (idxs.push x).size) := by simp
      simp only [lt_irrefl, hk', ↓reduceDIte, Array.getElem_push_eq, le_refl]
      unfold sumAddIdxs
      simp
    · have hnotle : ¬(k ≤ idxs.size) := by omega
      simp [hk, hnotle]
termination_by idxs.size + 1 - k

private theorem sumSubIdxs_push (scalars : Array Int) (idxs : Array Nat) (x : Nat) (k : ℕ) (acc : Int) :
    sumSubIdxs scalars (idxs.push x) k acc =
      sumSubIdxs scalars idxs k acc - if k ≤ idxs.size then scalars.getD x 0 else 0 := by
  unfold sumSubIdxs
  by_cases hk : k < idxs.size
  · have hk' : k < (idxs.push x).size := by simp; omega
    simp only [hk, hk', ↓reduceDIte, Array.getElem_push_lt hk]
    rw [sumSubIdxs_push scalars idxs x (k + 1)]
    have hle1 : k ≤ idxs.size := by omega
    have hle2 : k + 1 ≤ idxs.size := by omega
    simp [hle1, hle2]
  · by_cases heq : k = idxs.size
    · subst heq
      have hk' : idxs.size < (idxs.push x).size := by simp
      simp only [lt_irrefl, hk', ↓reduceDIte, Array.getElem_push_eq, le_refl]
      unfold sumSubIdxs
      simp
    · have hnotle : ¬(k ≤ idxs.size) := by omega
      simp [hk, hnotle]
termination_by idxs.size + 1 - k

private theorem sumSubIdxs_add_acc (scalars : Array Int) (idxs : Array Nat) (k : ℕ) (acc d : Int) :
    sumSubIdxs scalars idxs k (acc + d) = sumSubIdxs scalars idxs k acc + d := by
  unfold sumSubIdxs
  split
  · rw [show acc + d - scalars.getD idxs[k] 0 = (acc - scalars.getD idxs[k] 0) + d by omega]
    exact sumSubIdxs_add_acc scalars idxs (k + 1) _ d
  · rfl
termination_by idxs.size - k

private theorem sumSupportEntries_push (scalars : Array Int) (sup : Array (Nat × Int))
    (p : Nat × Int) (k : ℕ) (acc : Int) :
    sumSupportEntries scalars (sup.push p) k acc =
      sumSupportEntries scalars sup k acc + if k ≤ sup.size then scalars.getD p.1 0 * p.2 else 0 := by
  unfold sumSupportEntries
  by_cases hk : k < sup.size
  · have hk' : k < (sup.push p).size := by simp; omega
    simp only [hk, hk', ↓reduceDIte, Array.getElem_push_lt hk]
    rw [sumSupportEntries_push scalars sup p (k + 1)]
    have hle1 : k ≤ sup.size := by omega
    have hle2 : k + 1 ≤ sup.size := by omega
    simp [hle1, hle2]
  · by_cases heq : k = sup.size
    · subst heq
      have hk' : sup.size < (sup.push p).size := by simp
      simp only [lt_irrefl, hk', ↓reduceDIte, Array.getElem_push_eq, le_refl]
      unfold sumSupportEntries
      simp
    · have hnotle : ¬(k ≤ sup.size) := by omega
      simp [hk, hnotle]
termination_by sup.size + 1 - k

private theorem sum_fin_split_ge {n : ℕ} (f : Fin n → Int) (j : ℕ) (hjn : j < n) :
    (∑ m : Fin n, if j ≤ m.val then f m else 0) =
      f ⟨j, hjn⟩ + ∑ m : Fin n, if j + 1 ≤ m.val then f m else 0 := by
  have h : ∀ m : Fin n, (if j ≤ m.val then f m else 0) =
      (if m = ⟨j, hjn⟩ then f ⟨j, hjn⟩ else 0) + (if j + 1 ≤ m.val then f m else 0) := by
    intro m
    by_cases hmj : m = ⟨j, hjn⟩
    · subst hmj; simp
    · have hne : m.val ≠ j := fun he => hmj (Fin.ext he)
      by_cases hle : j ≤ m.val
      · have hgt : j + 1 ≤ m.val := by omega
        simp [hle, hgt, hmj]
      · have hnot : ¬(j + 1 ≤ m.val) := by omega
        simp [hle, hnot, hmj]
  rw [Finset.sum_congr rfl (fun m _ => h m), Finset.sum_add_distrib]
  simp

private def bucketCount (b : SupportBucket) : ℕ :=
  b.p1.size + b.n1.size + b.p2.size + b.n2.size + b.p4.size + b.n4.size + b.other.size

private theorem buildBucketAux_spec (c : Cert) (i j : Direction) (m : ℕ)
    (acc : SupportBucket) (scalars : Array Int) :
    bucketCount (buildBucketAux c.modes i.val j.val m acc) ≤ bucketCount acc + (5670 - m) ∧
    sumBucket scalars (buildBucketAux c.modes i.val j.val m acc) =
      sumBucket scalars acc + ∑ r : Mode, if m ≤ r.val then
        scalars.getD r.val 0 * frequency c r i * frequency c r j else 0 := by
  unfold buildBucketAux
  split
  · rename_i hm
    dsimp only
    let fm : Mode := ⟨m, hm⟩
    have hfi : (c.modes.getD m #[]).getD (19 + i.val) 0 = frequency c fm i := by
      simp [frequency, cell, fm, Array.getD_eq_getD_getElem?]
    have hfj : (c.modes.getD m #[]).getD (19 + j.val) 0 = frequency c fm j := by
      simp [frequency, cell, fm, Array.getD_eq_getD_getElem?]
    set prod := (c.modes.getD m #[]).getD (19 + i.val) 0 * (c.modes.getD m #[]).getD (19 + j.val) 0
    have hprod : prod = frequency c fm i * frequency c fm j := by rw [← hfi, ← hfj]
    set acc' :=
      if prod == 0 then acc
      else if prod == 1 then { acc with p1 := acc.p1.push m }
      else if prod == -1 then { acc with n1 := acc.n1.push m }
      else if prod == 2 then { acc with p2 := acc.p2.push m }
      else if prod == -2 then { acc with n2 := acc.n2.push m }
      else if prod == 4 then { acc with p4 := acc.p4.push m }
      else if prod == -4 then { acc with n4 := acc.n4.push m }
      else { acc with other := acc.other.push (m, prod) }
    have hcnt : bucketCount acc' ≤ bucketCount acc + 1 := by
      dsimp only [acc']
      split_ifs <;> simp [bucketCount] <;> omega
    have hsum_step : sumBucket scalars acc' =
        sumBucket scalars acc + scalars.getD m 0 * frequency c fm i * frequency c fm j := by
      rw [mul_assoc, ← hprod]
      dsimp only [acc']
      split_ifs with h0 h1 hn1 h2 hn2 h4 hn4
      · have : prod = 0 := beq_iff_eq.mp h0; simp [this]
      · have : prod = 1 := beq_iff_eq.mp h1
        simp only [this, mul_one, sumBucket, sumAddIdxs_push, Nat.zero_le, ↓reduceIte,
          sumSubIdxs_add_acc]
        ring
      · have : prod = -1 := beq_iff_eq.mp hn1
        simp only [this, sumBucket, sumSubIdxs_push, Nat.zero_le, ↓reduceIte]
        ring
      · have : prod = 2 := beq_iff_eq.mp h2
        simp only [this, sumBucket, sumAddIdxs_push, Nat.zero_le, ↓reduceIte, sumSubIdxs_add_acc]
        ring
      · have : prod = -2 := beq_iff_eq.mp hn2
        simp only [this, sumBucket, sumSubIdxs_push, Nat.zero_le, ↓reduceIte]
        ring
      · have : prod = 4 := beq_iff_eq.mp h4
        simp only [this, sumBucket, sumAddIdxs_push, Nat.zero_le, ↓reduceIte, sumSubIdxs_add_acc]
        ring
      · have : prod = -4 := beq_iff_eq.mp hn4
        simp only [this, sumBucket, sumSubIdxs_push, Nat.zero_le, ↓reduceIte]
        ring
      · simp only [sumBucket, sumSupportEntries_push, Nat.zero_le, ↓reduceIte]
        ring
    obtain ⟨ih1, ih2⟩ := buildBucketAux_spec c i j (m + 1) acc' scalars
    refine ⟨?_, ?_⟩
    · exact le_trans ih1 (by omega)
    · rw [ih2, hsum_step, sum_fin_split_ge _ m hm]
      dsimp only [fm]
      ring
  · rename_i hge
    have h0 : (∑ r : Mode, if m ≤ r.val then
        scalars.getD r.val 0 * frequency c r i * frequency c r j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      have : ¬(m ≤ r.val) := by omega
      simp [this]
    refine ⟨by omega, by rw [h0, add_zero]⟩
termination_by 5670 - m

private theorem buildLowerBuckets_spec (c : Cert) (i j : Direction) (hji : j.val ≤ i.val)
    (scalars : Array Int) :
    let empty : SupportBucket := ⟨#[], #[], #[], #[], #[], #[], #[]⟩
    let b := ((buildLowerBuckets c.modes).getD i.val #[]).getD j.val empty
    bucketCount b ≤ 5670 ∧
    sumBucket scalars b = ∑ r : Mode, scalars.getD r.val 0 * frequency c r i * frequency c r j := by
  dsimp only
  let empty : SupportBucket := ⟨#[], #[], #[], #[], #[], #[], #[]⟩
  have hget : ((buildLowerBuckets c.modes).getD i.val #[]).getD j.val empty =
      buildBucketAux c.modes i.val j.val 0 empty := by
    unfold buildLowerBuckets
    rw [getD_ofFn (i := i), getD_ofFn (i := ⟨j.val, by omega⟩)]
  rw [hget]
  obtain ⟨h1, h2⟩ := buildBucketAux_spec c i j 0 empty scalars
  have hempty_cnt : bucketCount empty = 0 := rfl
  have hempty_sum : sumBucket scalars empty = 0 := by
    unfold sumBucket empty
    unfold sumAddIdxs sumSubIdxs sumSupportEntries
    simp
  refine ⟨by omega, ?_⟩
  rw [h2, hempty_sum, zero_add]
  simp

/-! ### Part 3: Two-limb Int64 exactness bridge -/

private theorem i64_ofInt_toInt {x : Int} (hlo : -(2^62 : Int) ≤ x) (hhi : x ≤ 2^62) :
    (Int64.ofInt x).toInt = x := by
  rw [Int64.toInt_ofInt]
  exact Int.bmod_eq_of_le (by change -(2^64 / 2 : Int) ≤ x; omega)
    (by change x < (2^64 + 1) / 2; omega)

private theorem i64_add_toInt {a b : Int64} (hlo : -(2^62 : Int) ≤ a.toInt + b.toInt)
    (hhi : a.toInt + b.toInt ≤ 2^62) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem i64_sub_toInt {a b : Int64} (hlo : -(2^62 : Int) ≤ a.toInt - b.toInt)
    (hhi : a.toInt - b.toInt ≤ 2^62) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem i64_mul_toInt {a b : Int64} (hlo : -(2^62 : Int) ≤ a.toInt * b.toInt)
    (hhi : a.toInt * b.toInt ≤ 2^62) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [Int64.toInt_mul]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem i64_div_toInt {a b : Int64} (hb : 0 < b.toInt)
    (hlo : -(2^62 : Int) ≤ a.toInt) (hhi : a.toInt ≤ 2^62) :
    (a / b).toInt = a.toInt.tdiv b.toInt := by
  rw [Int64.toInt_div]
  have hsplit : b.toInt * a.toInt.tdiv b.toInt + a.toInt.tmod b.toInt = a.toInt :=
    Int.mul_tdiv_add_tmod a.toInt b.toInt
  have hmod_lt : a.toInt.tmod b.toInt < b.toInt := Int.tmod_lt_of_pos a.toInt hb
  have hmod_gt : -b.toInt < a.toInt.tmod b.toInt := by
    have h := Int.tmod_lt_of_pos (-a.toInt) hb
    rw [Int.neg_tmod] at h
    omega
  have h1 : -(2^62 : Int) ≤ a.toInt.tdiv b.toInt := by nlinarith
  have h2 : a.toInt.tdiv b.toInt ≤ 2^62 := by nlinarith
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem modesFitI64Aux_iff (modes : Array (Array Int)) (m : ℕ) :
    modesFitI64Aux modes m = true ↔
      ∀ r : Mode, m ≤ r.val →
        -maxUVBound < (modes.getD r.val #[]).getD 0 0 ∧
        (modes.getD r.val #[]).getD 0 0 < maxUVBound ∧
        -maxUVBound < (modes.getD r.val #[]).getD 1 0 ∧
        (modes.getD r.val #[]).getD 1 0 < maxUVBound ∧
        -maxRemBound < (modes.getD r.val #[]).getD 2 0 ∧
        (modes.getD r.val #[]).getD 2 0 < maxRemBound := by
  unfold modesFitI64Aux
  split
  · rename_i hm
    dsimp only
    by_cases hok : (intAbsLT ((modes.getD m #[]).getD 0 0) maxUVBound &&
        intAbsLT ((modes.getD m #[]).getD 1 0) maxUVBound &&
        intAbsLT ((modes.getD m #[]).getD 2 0) maxRemBound) = true
    · rw [ite_eq_left hok, modesFitI64Aux_iff modes (m + 1)]
      simp only [Bool.and_eq_true, intAbsLT, decide_eq_true_eq] at hok
      constructor
      · intro hrest r hmr
        by_cases hrm : r.val = m
        · rw [hrm]; exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2.1, hok.1.2.2, hok.2.1, hok.2.2⟩
        · exact hrest r (by omega)
      · intro hall r hmr; exact hall r (by omega)
    · rw [ite_eq_right hok]
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      have hm' := hall ⟨m, hm⟩ le_rfl
      apply hok
      simp only [Bool.and_eq_true, intAbsLT, decide_eq_true_eq]
      exact ⟨⟨⟨hm'.1, hm'.2.1⟩, ⟨hm'.2.2.1, hm'.2.2.2.1⟩⟩, ⟨hm'.2.2.2.2.1, hm'.2.2.2.2.2⟩⟩
  · rename_i hge
    simp only [true_iff]
    intro r hr; omega
termination_by 5670 - m

private theorem polysFitI64Aux_iff (pCos pSin : Array Int) (k : ℕ) :
    polysFitI64Aux pCos pSin k = true ↔
      ∀ j, k ≤ j → j < pCos.size →
        -maxPolyBound < pCos.getD j 0 ∧ pCos.getD j 0 < maxPolyBound ∧
        -maxPolyBound < pSin.getD j 0 ∧ pSin.getD j 0 < maxPolyBound := by
  unfold polysFitI64Aux
  split
  · rename_i hk
    have hpk : pCos.getInternal k hk = pCos.getD k 0 := by
      simp [Array.getD_eq_getD_getElem?, hk]
    rw [hpk]
    by_cases hok : (intAbsLT (pCos.getD k 0) maxPolyBound &&
        intAbsLT (pSin.getD k 0) maxPolyBound) = true
    · rw [ite_eq_left hok, polysFitI64Aux_iff pCos pSin (k + 1)]
      simp only [Bool.and_eq_true, intAbsLT, decide_eq_true_eq] at hok
      constructor
      · intro hrest j hkj hjsz
        by_cases hjk : j = k
        · subst hjk; exact ⟨hok.1.1, hok.1.2, hok.2.1, hok.2.2⟩
        · exact hrest j (by omega) hjsz
      · intro hall j hkj hjsz; exact hall j (by omega) hjsz
    · rw [ite_eq_right hok]
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      have hk' := hall k le_rfl hk
      apply hok
      simp only [Bool.and_eq_true, intAbsLT, decide_eq_true_eq]
      exact ⟨⟨hk'.1, hk'.2.1⟩, ⟨hk'.2.2.1, hk'.2.2.2⟩⟩
  · rename_i hge
    simp only [true_iff]
    intro j h1 h2; omega
termination_by pCos.size - k

private theorem bucketsNoOtherAux_sound (buckets : Array (Array SupportBucket)) (i j : ℕ)
    (h : bucketsNoOtherAux buckets i j = true) :
    ∀ r c, r < 14 → c ≤ r → (i < r ∨ (r = i ∧ j ≤ c)) →
      ((buckets.getD r #[]).getD c ⟨#[], #[], #[], #[], #[], #[], #[]⟩).other = #[] := by
  unfold bucketsNoOtherAux at h
  split at h
  · rename_i hi
    split at h
    · rename_i hji
      dsimp only at h
      split at h
      · rename_i hempty
        have ih := bucketsNoOtherAux_sound buckets i (j + 1) h
        intro r c hr hcr hord
        by_cases hrc : r = i ∧ c = j
        · rcases hrc with ⟨rfl, rfl⟩
          exact Array.size_eq_zero_iff.mp (by simpa [Array.isEmpty] using hempty)
        · exact ih r c hr hcr (by omega)
      · cases h
    · rename_i hgt
      have ih := bucketsNoOtherAux_sound buckets (i + 1) 0 h
      intro r c hr hcr hord
      exact ih r c hr hcr (by omega)
  · rename_i hge
    intro r c hr hcr hord; omega
termination_by (14 - i, i + 1 - j)

private theorem sumAdd64_spec (vals : Array Int64) (idxs : Array Nat) (k : ℕ) (acc : Int64)
    (hvals : ∀ t, -(B44Int : Int) ≤ (vals.getD t 0).toInt ∧ (vals.getD t 0).toInt ≤ B44Int)
    (c0 : ℕ) (hc0 : c0 + (idxs.size - k) ≤ 5670)
    (hacc : -(c0 : Int) * B44Int ≤ acc.toInt ∧ acc.toInt ≤ (c0 : Int) * B44Int) :
    ((sumAdd64 vals idxs k acc).toInt =
      acc.toInt + ∑ t : Fin idxs.size, if k ≤ t.val then (vals.getD idxs[t] 0).toInt else 0) ∧
    -((c0 + (idxs.size - k) : ℕ) : Int) * B44Int ≤ (sumAdd64 vals idxs k acc).toInt ∧
    (sumAdd64 vals idxs k acc).toInt ≤ ((c0 + (idxs.size - k) : ℕ) : Int) * B44Int := by
  unfold sumAdd64
  split
  · rename_i hk
    have hv := hvals idxs[k]
    have hadd : (acc + vals.getD idxs[k] 0).toInt = acc.toInt + (vals.getD idxs[k] 0).toInt := by
      apply i64_add_toInt <;> (unfold B44Int at *; omega)
    have hacc' : -((c0 + 1 : ℕ) : Int) * B44Int ≤ (acc + vals.getD idxs[k] 0).toInt ∧
        (acc + vals.getD idxs[k] 0).toInt ≤ ((c0 + 1 : ℕ) : Int) * B44Int := by
      rw [hadd]; push_cast; unfold B44Int at *; constructor <;> linarith
    obtain ⟨ih1, ih2, ih3⟩ := sumAdd64_spec vals idxs (k + 1) (acc + vals.getD idxs[k] 0)
      hvals (c0 + 1) (by omega) hacc'
    have hcnt : c0 + 1 + (idxs.size - (k + 1)) = c0 + (idxs.size - k) := by omega
    rw [hcnt] at ih2 ih3
    refine ⟨?_, ih2, ih3⟩
    rw [ih1, hadd, sum_fin_split_ge (fun t : Fin idxs.size => (vals.getD idxs[t] 0).toInt) k hk]
    simp only [Fin.getElem_fin]
    ring
  · rename_i hge
    have h0 : (∑ t : Fin idxs.size, if k ≤ t.val then (vals.getD idxs[t] 0).toInt else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have : ¬(k ≤ t.val) := by omega
      simp [this]
    have hsub : idxs.size - k = 0 := by omega
    refine ⟨by rw [h0, add_zero], by simpa [hsub] using hacc.1, by simpa [hsub] using hacc.2⟩
termination_by idxs.size - k

private theorem sumSub64_spec (vals : Array Int64) (idxs : Array Nat) (k : ℕ) (acc : Int64)
    (hvals : ∀ t, -(B44Int : Int) ≤ (vals.getD t 0).toInt ∧ (vals.getD t 0).toInt ≤ B44Int)
    (c0 : ℕ) (hc0 : c0 + (idxs.size - k) ≤ 5670)
    (hacc : -(c0 : Int) * B44Int ≤ acc.toInt ∧ acc.toInt ≤ (c0 : Int) * B44Int) :
    ((sumSub64 vals idxs k acc).toInt =
      acc.toInt - ∑ t : Fin idxs.size, if k ≤ t.val then (vals.getD idxs[t] 0).toInt else 0) ∧
    -((c0 + (idxs.size - k) : ℕ) : Int) * B44Int ≤ (sumSub64 vals idxs k acc).toInt ∧
    (sumSub64 vals idxs k acc).toInt ≤ ((c0 + (idxs.size - k) : ℕ) : Int) * B44Int := by
  unfold sumSub64
  split
  · rename_i hk
    have hv := hvals idxs[k]
    have hsub : (acc - vals.getD idxs[k] 0).toInt = acc.toInt - (vals.getD idxs[k] 0).toInt := by
      apply i64_sub_toInt <;> (unfold B44Int at *; omega)
    have hacc' : -((c0 + 1 : ℕ) : Int) * B44Int ≤ (acc - vals.getD idxs[k] 0).toInt ∧
        (acc - vals.getD idxs[k] 0).toInt ≤ ((c0 + 1 : ℕ) : Int) * B44Int := by
      rw [hsub]; push_cast; unfold B44Int at *; constructor <;> linarith
    obtain ⟨ih1, ih2, ih3⟩ := sumSub64_spec vals idxs (k + 1) (acc - vals.getD idxs[k] 0)
      hvals (c0 + 1) (by omega) hacc'
    have hcnt : c0 + 1 + (idxs.size - (k + 1)) = c0 + (idxs.size - k) := by omega
    rw [hcnt] at ih2 ih3
    refine ⟨?_, ih2, ih3⟩
    rw [ih1, hsub, sum_fin_split_ge (fun t : Fin idxs.size => (vals.getD idxs[t] 0).toInt) k hk]
    simp only [Fin.getElem_fin]
    ring
  · rename_i hge
    have h0 : (∑ t : Fin idxs.size, if k ≤ t.val then (vals.getD idxs[t] 0).toInt else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have : ¬(k ≤ t.val) := by omega
      simp [this]
    have hsub : idxs.size - k = 0 := by omega
    refine ⟨by rw [h0, sub_zero], by simpa [hsub] using hacc.1, by simpa [hsub] using hacc.2⟩
termination_by idxs.size - k

private theorem sumAddIdxs_eq_sum (scalars : Array Int) (idxs : Array Nat) (k : ℕ) (acc : Int) :
    sumAddIdxs scalars idxs k acc =
      acc + ∑ t : Fin idxs.size, if k ≤ t.val then scalars.getD idxs[t] 0 else 0 := by
  unfold sumAddIdxs
  split
  · rename_i hk
    rw [sumAddIdxs_eq_sum scalars idxs (k + 1),
      sum_fin_split_ge (fun t : Fin idxs.size => scalars.getD idxs[t] 0) k hk]
    simp only [Fin.getElem_fin]
    ring
  · rename_i hge
    have h0 : (∑ t : Fin idxs.size, if k ≤ t.val then scalars.getD idxs[t] 0 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have : ¬(k ≤ t.val) := by omega
      simp [this]
    rw [h0, add_zero]
termination_by idxs.size - k

private theorem sumSubIdxs_eq_sum (scalars : Array Int) (idxs : Array Nat) (k : ℕ) (acc : Int) :
    sumSubIdxs scalars idxs k acc =
      acc - ∑ t : Fin idxs.size, if k ≤ t.val then scalars.getD idxs[t] 0 else 0 := by
  unfold sumSubIdxs
  split
  · rename_i hk
    rw [sumSubIdxs_eq_sum scalars idxs (k + 1),
      sum_fin_split_ge (fun t : Fin idxs.size => scalars.getD idxs[t] 0) k hk]
    simp only [Fin.getElem_fin]
    ring
  · rename_i hge
    have h0 : (∑ t : Fin idxs.size, if k ≤ t.val then scalars.getD idxs[t] 0 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have : ¬(k ≤ t.val) := by omega
      simp [this]
    rw [h0, sub_zero]
termination_by idxs.size - k

private theorem sumBucket64_eq (scalars : Array Int) (sHi sLo : Array Int64) (b : SupportBucket)
    (hcnt : bucketCount b ≤ 5670) (hother : b.other = #[])
    (hHiB : ∀ t, -(B44Int : Int) ≤ (sHi.getD t 0).toInt ∧ (sHi.getD t 0).toInt ≤ B44Int)
    (hLoB : ∀ t, -(B44Int : Int) ≤ (sLo.getD t 0).toInt ∧ (sLo.getD t 0).toInt ≤ B44Int)
    (hrep : ∀ t, (sHi.getD t 0).toInt * B44Int + (sLo.getD t 0).toInt = scalars.getD t 0) :
    sumBucket64 sHi sLo b = sumBucket scalars b := by
  have hpair (pa na : Array Nat) (hsz : pa.size + na.size ≤ 5670) :
      ((sumSub64 sHi na 0 (sumAdd64 sHi pa 0 0)).toInt) * B44Int +
        (sumSub64 sLo na 0 (sumAdd64 sLo pa 0 0)).toInt =
      sumSubIdxs scalars na 0 (sumAddIdxs scalars pa 0 0) := by
    obtain ⟨haH, haH1, haH2⟩ := sumAdd64_spec sHi pa 0 0 hHiB 0 (by omega) (by simp)
    obtain ⟨hsH, _, _⟩ := sumSub64_spec sHi na 0 (sumAdd64 sHi pa 0 0) hHiB pa.size (by omega)
      ⟨by simpa using haH1, by simpa using haH2⟩
    obtain ⟨haL, haL1, haL2⟩ := sumAdd64_spec sLo pa 0 0 hLoB 0 (by omega) (by simp)
    obtain ⟨hsL, _, _⟩ := sumSub64_spec sLo na 0 (sumAdd64 sLo pa 0 0) hLoB pa.size (by omega)
      ⟨by simpa using haL1, by simpa using haL2⟩
    rw [hsH, haH, hsL, haL, sumSubIdxs_eq_sum, sumAddIdxs_eq_sum]
    simp only [Nat.zero_le, ↓reduceIte, Int64.toInt_zero, zero_add]
    have hp : (∑ t : Fin pa.size, (sHi.getD pa[t] 0).toInt) * B44Int +
        (∑ t : Fin pa.size, (sLo.getD pa[t] 0).toInt) =
        ∑ t : Fin pa.size, scalars.getD pa[t] 0 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => hrep pa[t]
    have hn : (∑ t : Fin na.size, (sHi.getD na[t] 0).toInt) * B44Int +
        (∑ t : Fin na.size, (sLo.getD na[t] 0).toInt) =
        ∑ t : Fin na.size, scalars.getD na[t] 0 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => hrep na[t]
    linarith
  have h1 := hpair b.p1 b.n1 (by unfold bucketCount at hcnt; omega)
  have h2 := hpair b.p2 b.n2 (by unfold bucketCount at hcnt; omega)
  have h4 := hpair b.p4 b.n4 (by unfold bucketCount at hcnt; omega)
  have hO : sumSupportEntries scalars b.other 0 0 = 0 := by
    rw [hother]; unfold sumSupportEntries; simp
  unfold sumBucket64 sumBucket
  rw [hO]
  linarith

private theorem mul_bound_le {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have h1 : |a| ≤ A := abs_le.mpr ha
  have h2 : |b| ≤ B := abs_le.mpr hb
  have hm : |a * b| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg b) ((abs_nonneg a).trans h1)
  exact abs_le.mp hm

private theorem two_limb_mul_exact {x y : Int}
    (hx : -maxUVBound < x ∧ x < maxUVBound) (hy : -maxPolyBound < y ∧ y < maxPolyBound) :
    let xh := Int64.ofInt (x.tdiv B22Int)
    let xl := Int64.ofInt (x.tmod B22Int)
    let yh := Int64.ofInt (y.tdiv B22Int)
    let yl := Int64.ofInt (y.tmod B22Int)
    let mid := xh * yl + xl * yh
    let hi := xh * yh + mid / B22I64
    let lo := xl * yl + (mid % B22I64) * B22I64
    hi.toInt * B44Int + lo.toInt = x * y ∧
    -(1000000000000 : Int) < hi.toInt ∧ hi.toInt < 1000000000000 ∧
    -(40000000000000 : Int) < lo.toInt ∧ lo.toInt < 40000000000000 := by
  have hB44 : B44Int = B22Int * B22Int := by decide
  have hB22I : B22I64.toInt = B22Int := by decide
  have hx_eq : x.tdiv B22Int * B22Int + x.tmod B22Int = x := by
    rw [mul_comm]; exact Int.mul_tdiv_add_tmod x B22Int
  have hy_eq : y.tdiv B22Int * B22Int + y.tmod B22Int = y := by
    rw [mul_comm]; exact Int.mul_tdiv_add_tmod y B22Int
  have hxl_b : -B22Int < x.tmod B22Int ∧ x.tmod B22Int < B22Int := by
    have hlt := Int.tmod_lt_of_pos x (by decide : (0 : Int) < B22Int)
    have hgt : -B22Int < x.tmod B22Int := by
      have h := Int.tmod_lt_of_pos (-x) (by decide : (0 : Int) < B22Int)
      rw [Int.neg_tmod] at h
      omega
    exact ⟨hgt, hlt⟩
  have hyl_b : -B22Int < y.tmod B22Int ∧ y.tmod B22Int < B22Int := by
    have hlt := Int.tmod_lt_of_pos y (by decide : (0 : Int) < B22Int)
    have hgt : -B22Int < y.tmod B22Int := by
      have h := Int.tmod_lt_of_pos (-y) (by decide : (0 : Int) < B22Int)
      rw [Int.neg_tmod] at h
      omega
    exact ⟨hgt, hlt⟩
  have hB22_val : B22Int = 4194304 := rfl
  have hxh_b : -(1048576 : Int) ≤ x.tdiv B22Int ∧ x.tdiv B22Int ≤ 1048576 := by
    unfold maxUVBound at hx
    have h1 : x.tdiv B22Int * 4194304 + x.tmod B22Int = x := by simpa only [hB22_val] using hx_eq
    have h2 : -4194304 < x.tmod B22Int ∧ x.tmod B22Int < 4194304 := by simpa only [hB22_val] using hxl_b
    omega
  have hyh_b : -(262144 : Int) ≤ y.tdiv B22Int ∧ y.tdiv B22Int ≤ 262144 := by
    unfold maxPolyBound at hy
    have h1 : y.tdiv B22Int * 4194304 + y.tmod B22Int = y := by simpa only [hB22_val] using hy_eq
    have h2 : -4194304 < y.tmod B22Int ∧ y.tmod B22Int < 4194304 := by simpa only [hB22_val] using hyl_b
    omega
  have hxl_num : -(4194304 : Int) ≤ x.tmod B22Int ∧ x.tmod B22Int ≤ 4194304 := by
    rw [← hB22_val]; exact ⟨le_of_lt hxl_b.1, le_of_lt hxl_b.2⟩
  have hyl_num : -(4194304 : Int) ≤ y.tmod B22Int ∧ y.tmod B22Int ≤ 4194304 := by
    rw [← hB22_val]; exact ⟨le_of_lt hyl_b.1, le_of_lt hyl_b.2⟩
  have hxh : (Int64.ofInt (x.tdiv B22Int)).toInt = x.tdiv B22Int :=
    i64_ofInt_toInt (by linarith only [hxh_b.1]) (by linarith only [hxh_b.2])
  have hxl : (Int64.ofInt (x.tmod B22Int)).toInt = x.tmod B22Int :=
    i64_ofInt_toInt (by linarith only [hxl_num.1]) (by linarith only [hxl_num.2])
  have hyh : (Int64.ofInt (y.tdiv B22Int)).toInt = y.tdiv B22Int :=
    i64_ofInt_toInt (by linarith only [hyh_b.1]) (by linarith only [hyh_b.2])
  have hyl : (Int64.ofInt (y.tmod B22Int)).toInt = y.tmod B22Int :=
    i64_ofInt_toInt (by linarith only [hyl_num.1]) (by linarith only [hyl_num.2])
  set xh := Int64.ofInt (x.tdiv B22Int)
  set xl := Int64.ofInt (x.tmod B22Int)
  set yh := Int64.ofInt (y.tdiv B22Int)
  set yl := Int64.ofInt (y.tmod B22Int)
  have hxh' : -(1048576 : Int) ≤ xh.toInt ∧ xh.toInt ≤ 1048576 := by simpa only [hxh] using hxh_b
  have hxl' : -(4194304 : Int) ≤ xl.toInt ∧ xl.toInt ≤ 4194304 := by simpa only [hxl] using hxl_num
  have hyh' : -(262144 : Int) ≤ yh.toInt ∧ yh.toInt ≤ 262144 := by simpa only [hyh] using hyh_b
  have hyl' : -(4194304 : Int) ≤ yl.toInt ∧ yl.toInt ≤ 4194304 := by simpa only [hyl] using hyl_num
  have hb_m1 := mul_bound_le hxh' hyl'
  have hb_m2 := mul_bound_le hxl' hyh'
  have hb_xyh := mul_bound_le hxh' hyh'
  have hb_xyl := mul_bound_le hxl' hyl'
  have hm1 : (xh * yl).toInt = xh.toInt * yl.toInt :=
    i64_mul_toInt (by linarith only [hb_m1.1]) (by linarith only [hb_m1.2])
  have hm2 : (xl * yh).toInt = xl.toInt * yh.toInt :=
    i64_mul_toInt (by linarith only [hb_m2.1]) (by linarith only [hb_m2.2])
  have hmid : (xh * yl + xl * yh).toInt = xh.toInt * yl.toInt + xl.toInt * yh.toInt := by
    rw [i64_add_toInt, hm1, hm2]
    · linarith only [hm1, hm2, hb_m1.1, hb_m2.1]
    · linarith only [hm1, hm2, hb_m1.2, hb_m2.2]
  set mid := xh * yl + xl * yh
  have hmid_b : -(10000000000000 : Int) ≤ mid.toInt ∧ mid.toInt ≤ 10000000000000 := by
    rw [hmid]; exact ⟨by linarith only [hb_m1.1, hb_m2.1], by linarith only [hb_m1.2, hb_m2.2]⟩
  have hmd : (mid / B22I64).toInt = mid.toInt.tdiv B22Int := by
    rw [← hB22I]
    exact i64_div_toInt (by rw [hB22I, hB22_val]; norm_num) (by linarith only [hmid_b.1]) (by linarith only [hmid_b.2])
  have hmm : (mid % B22I64).toInt = mid.toInt.tmod B22Int := by
    rw [Int64.toInt_mod, hB22I]
  have hmm_b : -B22Int < mid.toInt.tmod B22Int ∧ mid.toInt.tmod B22Int < B22Int := by
    have hlt := Int.tmod_lt_of_pos mid.toInt (by decide : (0 : Int) < B22Int)
    have hgt : -B22Int < mid.toInt.tmod B22Int := by
      have h := Int.tmod_lt_of_pos (-mid.toInt) (by decide : (0 : Int) < B22Int)
      rw [Int.neg_tmod] at h
      linarith only [h]
    exact ⟨hgt, hlt⟩
  have hmm_num : -(4194304 : Int) ≤ mid.toInt.tmod B22Int ∧ mid.toInt.tmod B22Int ≤ 4194304 := by
    rw [← hB22_val]; exact ⟨le_of_lt hmm_b.1, le_of_lt hmm_b.2⟩
  have hmid_split : mid.toInt.tdiv B22Int * B22Int + mid.toInt.tmod B22Int = mid.toInt := by
    rw [mul_comm]; exact Int.mul_tdiv_add_tmod mid.toInt B22Int
  have hmd_b : -(3000000 : Int) ≤ mid.toInt.tdiv B22Int ∧ mid.toInt.tdiv B22Int ≤ 3000000 := by
    have h1 : mid.toInt.tdiv B22Int * 4194304 + mid.toInt.tmod B22Int = mid.toInt := by
      simpa only [hB22_val] using hmid_split
    exact ⟨by linarith only [h1, hmid_b.1, hmm_num.2], by linarith only [h1, hmid_b.2, hmm_num.1]⟩
  have hxyh : (xh * yh).toInt = xh.toInt * yh.toInt :=
    i64_mul_toInt (by linarith only [hb_xyh.1]) (by linarith only [hb_xyh.2])
  have hhi : (xh * yh + mid / B22I64).toInt = xh.toInt * yh.toInt + mid.toInt.tdiv B22Int := by
    rw [i64_add_toInt, hxyh, hmd]
    · linarith only [hxyh, hmd, hb_xyh.1, hmd_b.1]
    · linarith only [hxyh, hmd, hb_xyh.2, hmd_b.2]
  have hxyl : (xl * yl).toInt = xl.toInt * yl.toInt :=
    i64_mul_toInt (by linarith only [hb_xyl.1]) (by linarith only [hb_xyl.2])
  have hB22_bound : -(B22Int : Int) ≤ B22Int ∧ B22Int ≤ B22Int := by decide
  have hb_mmB : -(17592186044416 : Int) ≤ mid.toInt.tmod B22Int * B22Int ∧
      mid.toInt.tmod B22Int * B22Int ≤ 17592186044416 := by
    have h := mul_bound_le hmm_num hB22_bound
    rwa [show (4194304 : Int) * B22Int = 17592186044416 from by decide] at h
  have hmmB : ((mid % B22I64) * B22I64).toInt = mid.toInt.tmod B22Int * B22Int := by
    rw [i64_mul_toInt, hmm, hB22I]
    · rw [hmm, hB22I]; linarith only [hb_mmB.1]
    · rw [hmm, hB22I]; linarith only [hb_mmB.2]
  have hlo : (xl * yl + (mid % B22I64) * B22I64).toInt =
      xl.toInt * yl.toInt + mid.toInt.tmod B22Int * B22Int := by
    rw [i64_add_toInt, hxyl, hmmB]
    · linarith only [hxyl, hmmB, hb_xyl.1, hb_mmB.1]
    · linarith only [hxyl, hmmB, hb_xyl.2, hb_mmB.2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hhi, hlo]
    calc
      (xh.toInt * yh.toInt + mid.toInt.tdiv B22Int) * B44Int +
          (xl.toInt * yl.toInt + mid.toInt.tmod B22Int * B22Int)
          = xh.toInt * yh.toInt * (B22Int * B22Int) +
            (mid.toInt.tdiv B22Int * B22Int + mid.toInt.tmod B22Int) * B22Int +
            xl.toInt * yl.toInt := by rw [hB44]; ring
      _ = xh.toInt * yh.toInt * (B22Int * B22Int) + mid.toInt * B22Int + xl.toInt * yl.toInt := by
            rw [hmid_split]
      _ = (xh.toInt * B22Int + xl.toInt) * (yh.toInt * B22Int + yl.toInt) := by rw [hmid]; ring
      _ = x * y := by rw [hxh, hxl, hyh, hyl, hx_eq, hy_eq]
  · rw [hhi]; linarith only [hb_xyh.1, hmd_b.1]
  · rw [hhi]; linarith only [hb_xyh.2, hmd_b.2]
  · rw [hlo]; linarith only [hb_xyl.1, hb_mmB.1]
  · rw [hlo]; linarith only [hb_xyl.2, hb_mmB.2]

private theorem combine_two_limb_exact {uVal vVal remVal cVal sVal : Int}
    (hu : -maxUVBound < uVal ∧ uVal < maxUVBound)
    (hv : -maxUVBound < vVal ∧ vVal < maxUVBound)
    (hrem : -maxRemBound < remVal ∧ remVal < maxRemBound)
    (hc : -maxPolyBound < cVal ∧ cVal < maxPolyBound)
    (hs : -maxPolyBound < sVal ∧ sVal < maxPolyBound) :
    let uH := Int64.ofInt (uVal.tdiv B22Int)
    let uL := Int64.ofInt (uVal.tmod B22Int)
    let cH := Int64.ofInt (cVal.tdiv B22Int)
    let cL := Int64.ofInt (cVal.tmod B22Int)
    let vH := Int64.ofInt (vVal.tdiv B22Int)
    let vL := Int64.ofInt (vVal.tmod B22Int)
    let sH := Int64.ofInt (sVal.tdiv B22Int)
    let sL := Int64.ofInt (sVal.tmod B22Int)
    let rH := Int64.ofInt (remVal.tdiv B44Int)
    let rL := Int64.ofInt (remVal.tmod B44Int)
    let mid1 := uH * cL + uL * cH
    let hi1 := uH * cH + mid1 / B22I64
    let lo1 := uL * cL + (mid1 % B22I64) * B22I64
    let mid2 := vH * sL + vL * sH
    let hi2 := vH * sH + mid2 / B22I64
    let lo2 := vL * sL + (mid2 % B22I64) * B22I64
    let rawHi := hi1 + hi2 - rH
    let rawLo := lo1 + lo2 - rL
    let finHi := rawHi + rawLo / B44I64
    let finLo := rawLo % B44I64
    (-(B44Int : Int) ≤ finHi.toInt) ∧ finHi.toInt ≤ B44Int ∧
    (-(B44Int : Int) ≤ finLo.toInt) ∧ finLo.toInt ≤ B44Int ∧
    finHi.toInt * B44Int + finLo.toInt = uVal * cVal + vVal * sVal - remVal := by
  have hm1 := two_limb_mul_exact hu hc
  have hm2 := two_limb_mul_exact hv hs
  dsimp only at hm1 hm2 ⊢
  set hi1 := Int64.ofInt (uVal.tdiv B22Int) * Int64.ofInt (cVal.tdiv B22Int) +
    (Int64.ofInt (uVal.tdiv B22Int) * Int64.ofInt (cVal.tmod B22Int) +
      Int64.ofInt (uVal.tmod B22Int) * Int64.ofInt (cVal.tdiv B22Int)) / B22I64
  set lo1 := Int64.ofInt (uVal.tmod B22Int) * Int64.ofInt (cVal.tmod B22Int) +
    ((Int64.ofInt (uVal.tdiv B22Int) * Int64.ofInt (cVal.tmod B22Int) +
      Int64.ofInt (uVal.tmod B22Int) * Int64.ofInt (cVal.tdiv B22Int)) % B22I64) * B22I64
  set hi2 := Int64.ofInt (vVal.tdiv B22Int) * Int64.ofInt (sVal.tdiv B22Int) +
    (Int64.ofInt (vVal.tdiv B22Int) * Int64.ofInt (sVal.tmod B22Int) +
      Int64.ofInt (vVal.tmod B22Int) * Int64.ofInt (sVal.tdiv B22Int)) / B22I64
  set lo2 := Int64.ofInt (vVal.tmod B22Int) * Int64.ofInt (sVal.tmod B22Int) +
    ((Int64.ofInt (vVal.tdiv B22Int) * Int64.ofInt (sVal.tmod B22Int) +
      Int64.ofInt (vVal.tmod B22Int) * Int64.ofInt (sVal.tdiv B22Int)) % B22I64) * B22I64
  obtain ⟨hm1_eq, hm1_hlo, hm1_hhi, hm1_llo, hm1_lhi⟩ := hm1
  obtain ⟨hm2_eq, hm2_hlo, hm2_hhi, hm2_llo, hm2_lhi⟩ := hm2
  have hB44_val : B44Int = 17592186044416 := rfl
  have hB44I : B44I64.toInt = B44Int := by decide
  have hrem_eq : remVal.tdiv B44Int * B44Int + remVal.tmod B44Int = remVal := by
    rw [mul_comm]; exact Int.mul_tdiv_add_tmod remVal B44Int
  have hrLo_b : -B44Int < remVal.tmod B44Int ∧ remVal.tmod B44Int < B44Int := by
    have hlt := Int.tmod_lt_of_pos remVal (by decide : (0 : Int) < B44Int)
    have hgt : -B44Int < remVal.tmod B44Int := by
      have h := Int.tmod_lt_of_pos (-remVal) (by decide : (0 : Int) < B44Int)
      rw [Int.neg_tmod] at h; omega
    exact ⟨hgt, hlt⟩
  have hrLo_num : -(17592186044416 : Int) < remVal.tmod B44Int ∧ remVal.tmod B44Int < 17592186044416 := by
    rw [← hB44_val]; exact hrLo_b
  have hrHi_b : -(20000 : Int) ≤ remVal.tdiv B44Int ∧ remVal.tdiv B44Int ≤ 20000 := by
    unfold maxRemBound at hrem
    have h1 : remVal.tdiv B44Int * 17592186044416 + remVal.tmod B44Int = remVal := by
      simpa only [hB44_val] using hrem_eq
    omega
  set rH := Int64.ofInt (remVal.tdiv B44Int)
  set rL := Int64.ofInt (remVal.tmod B44Int)
  have hrHi_to : rH.toInt = remVal.tdiv B44Int :=
    i64_ofInt_toInt (by linarith only [hrHi_b.1]) (by linarith only [hrHi_b.2])
  have hrLo_to : rL.toInt = remVal.tmod B44Int :=
    i64_ofInt_toInt (by linarith only [hrLo_num.1]) (by linarith only [hrLo_num.2])
  have hhi12 : (hi1 + hi2).toInt = hi1.toInt + hi2.toInt :=
    i64_add_toInt (by linarith only [hm1_hlo, hm2_hlo]) (by linarith only [hm1_hhi, hm2_hhi])
  have hrawHi : (hi1 + hi2 - rH).toInt = hi1.toInt + hi2.toInt - rH.toInt := by
    rw [i64_sub_toInt, hhi12]
    · linarith only [hhi12, hrHi_to, hm1_hlo, hm2_hlo, hrHi_b.2]
    · linarith only [hhi12, hrHi_to, hm1_hhi, hm2_hhi, hrHi_b.1]
  have hlo12 : (lo1 + lo2).toInt = lo1.toInt + lo2.toInt :=
    i64_add_toInt (by linarith only [hm1_llo, hm2_llo]) (by linarith only [hm1_lhi, hm2_lhi])
  have hrawLo : (lo1 + lo2 - rL).toInt = lo1.toInt + lo2.toInt - rL.toInt := by
    rw [i64_sub_toInt, hlo12]
    · linarith only [hlo12, hrLo_to, hm1_llo, hm2_llo, hrLo_num.2]
    · linarith only [hlo12, hrLo_to, hm1_lhi, hm2_lhi, hrLo_num.1]
  set rawHi := hi1 + hi2 - rH
  set rawLo := lo1 + lo2 - rL
  have hrawLo_b : -(100000000000000 : Int) < rawLo.toInt ∧ rawLo.toInt < 100000000000000 := by
    rw [hrawLo, hrLo_to]
    exact ⟨by linarith only [hm1_llo, hm2_llo, hrLo_num.2], by linarith only [hm1_lhi, hm2_lhi, hrLo_num.1]⟩
  have hdiv44 : (rawLo / B44I64).toInt = rawLo.toInt.tdiv B44Int := by
    rw [← hB44I]
    exact i64_div_toInt (by rw [hB44I]; decide) (by linarith only [hrawLo_b.1]) (by linarith only [hrawLo_b.2])
  have hmod44 : (rawLo % B44I64).toInt = rawLo.toInt.tmod B44Int := by
    rw [Int64.toInt_mod, hB44I]
  have hfinLo_b : -B44Int < (rawLo % B44I64).toInt ∧ (rawLo % B44I64).toInt < B44Int := by
    rw [hmod44]
    have hlt := Int.tmod_lt_of_pos rawLo.toInt (by decide : (0 : Int) < B44Int)
    have hgt : -B44Int < rawLo.toInt.tmod B44Int := by
      have h := Int.tmod_lt_of_pos (-rawLo.toInt) (by decide : (0 : Int) < B44Int)
      rw [Int.neg_tmod] at h; linarith only [h]
    exact ⟨hgt, hlt⟩
  have hsplit44 : rawLo.toInt.tdiv B44Int * B44Int + rawLo.toInt.tmod B44Int = rawLo.toInt := by
    rw [mul_comm]; exact Int.mul_tdiv_add_tmod rawLo.toInt B44Int
  have hdiv44_b : -(10 : Int) ≤ rawLo.toInt.tdiv B44Int ∧ rawLo.toInt.tdiv B44Int ≤ 10 := by
    have h1 : rawLo.toInt.tdiv B44Int * 17592186044416 + rawLo.toInt.tmod B44Int = rawLo.toInt := by
      simpa only [hB44_val] using hsplit44
    have h2 : -(17592186044416 : Int) < rawLo.toInt.tmod B44Int ∧ rawLo.toInt.tmod B44Int < 17592186044416 := by
      rw [← hB44_val, ← hmod44]; exact hfinLo_b
    exact ⟨by linarith only [h1, h2.2, hrawLo_b.1], by linarith only [h1, h2.1, hrawLo_b.2]⟩
  have hfinHi : (rawHi + rawLo / B44I64).toInt = rawHi.toInt + rawLo.toInt.tdiv B44Int := by
    rw [i64_add_toInt, hdiv44]
    · linarith only [hrawHi, hrHi_to, hdiv44, hm1_hlo, hm2_hlo, hrHi_b.2, hdiv44_b.1]
    · linarith only [hrawHi, hrHi_to, hdiv44, hm1_hhi, hm2_hhi, hrHi_b.1, hdiv44_b.2]
  have hfinHi_b : -(B44Int : Int) ≤ (rawHi + rawLo / B44I64).toInt ∧
      (rawHi + rawLo / B44I64).toInt ≤ B44Int := by
    rw [hfinHi, hrawHi, hrHi_to]
    exact ⟨by linarith only [hm1_hlo, hm2_hlo, hrHi_b.2, hdiv44_b.1, hB44_val],
      by linarith only [hm1_hhi, hm2_hhi, hrHi_b.1, hdiv44_b.2, hB44_val]⟩
  refine ⟨hfinHi_b.1, hfinHi_b.2, le_of_lt hfinLo_b.1, le_of_lt hfinLo_b.2, ?_⟩
  rw [hfinHi, hmod44]
  calc
    (rawHi.toInt + rawLo.toInt.tdiv B44Int) * B44Int + rawLo.toInt.tmod B44Int
        = rawHi.toInt * B44Int + (rawLo.toInt.tdiv B44Int * B44Int + rawLo.toInt.tmod B44Int) := by ring
    _ = rawHi.toInt * B44Int + rawLo.toInt := by rw [hsplit44]
    _ = (hi1.toInt * B44Int + lo1.toInt) + (hi2.toInt * B44Int + lo2.toInt) -
          (rH.toInt * B44Int + rL.toInt) := by rw [hrawHi, hrawLo]; ring
    _ = uVal * cVal + vVal * sVal - remVal := by rw [hm1_eq, hm2_eq, hrHi_to, hrLo_to, hrem_eq]

private theorem unpackModes_uHi (modes : Array (Array Int)) (pCos pSin : Array Int) (m : ℕ) (hm : m < 5670) :
    (unpackModes modes pCos pSin).uHi.getD m 0 =
      Int64.ofInt (((modes.getD m #[]).getD 0 0).tdiv B22Int) := by
  unfold unpackModes; dsimp only
  change (Array.ofFn _).getD (⟨m, hm⟩ : Fin 5670).val 0 = _; rw [getD_ofFn]

private theorem unpackModes_uLo (modes : Array (Array Int)) (pCos pSin : Array Int) (m : ℕ) (hm : m < 5670) :
    (unpackModes modes pCos pSin).uLo.getD m 0 =
      Int64.ofInt (((modes.getD m #[]).getD 0 0).tmod B22Int) := by
  unfold unpackModes; dsimp only
  change (Array.ofFn _).getD (⟨m, hm⟩ : Fin 5670).val 0 = _; rw [getD_ofFn]

private theorem unpackModes_vHi (modes : Array (Array Int)) (pCos pSin : Array Int) (m : ℕ) (hm : m < 5670) :
    (unpackModes modes pCos pSin).vHi.getD m 0 =
      Int64.ofInt (((modes.getD m #[]).getD 1 0).tdiv B22Int) := by
  unfold unpackModes; dsimp only
  change (Array.ofFn _).getD (⟨m, hm⟩ : Fin 5670).val 0 = _; rw [getD_ofFn]

private theorem unpackModes_vLo (modes : Array (Array Int)) (pCos pSin : Array Int) (m : ℕ) (hm : m < 5670) :
    (unpackModes modes pCos pSin).vLo.getD m 0 =
      Int64.ofInt (((modes.getD m #[]).getD 1 0).tmod B22Int) := by
  unfold unpackModes; dsimp only
  change (Array.ofFn _).getD (⟨m, hm⟩ : Fin 5670).val 0 = _; rw [getD_ofFn]

private theorem unpackModes_rHi (modes : Array (Array Int)) (pCos pSin : Array Int) (m : ℕ) (hm : m < 5670) :
    (unpackModes modes pCos pSin).rHi.getD m 0 =
      Int64.ofInt (((modes.getD m #[]).getD 2 0).tdiv B44Int) := by
  unfold unpackModes; dsimp only
  change (Array.ofFn _).getD (⟨m, hm⟩ : Fin 5670).val 0 = _; rw [getD_ofFn]

private theorem unpackModes_rLo (modes : Array (Array Int)) (pCos pSin : Array Int) (m : ℕ) (hm : m < 5670) :
    (unpackModes modes pCos pSin).rLo.getD m 0 =
      Int64.ofInt (((modes.getD m #[]).getD 2 0).tmod B44Int) := by
  unfold unpackModes; dsimp only
  change (Array.ofFn _).getD (⟨m, hm⟩ : Fin 5670).val 0 = _; rw [getD_ofFn]

private theorem unpackModes_clOff (modes : Array (Array Int)) (pCos pSin : Array Int) (m : ℕ) (hm : m < 5670) :
    (unpackModes modes pCos pSin).clOff.getD m 0 =
      28 * (((modes.getD m #[]).getD 3 0).toNat - 1) := by
  unfold unpackModes; dsimp only
  change (Array.ofFn _).getD (⟨m, hm⟩ : Fin 5670).val 0 = _; rw [getD_ofFn]

private theorem unpackModes_codes (modes : Array (Array Int)) (pCos pSin : Array Int)
    (m a : ℕ) (hm : m < 5670) (ha : a < 15) :
    (unpackModes modes pCos pSin).codes.getD (m * 15 + a) 0 =
      if (modes.getD m #[]).getD (4 + a) 0 == 1 then (1 : UInt8)
      else if (modes.getD m #[]).getD (4 + a) 0 == -1 then (2 : UInt8)
      else (0 : UInt8) := by
  unfold unpackModes; dsimp only
  have hlt : m * 15 + a < 5670 * 15 := by omega
  change (Array.ofFn _).getD (⟨m * 15 + a, hlt⟩ : Fin (5670 * 15)).val 0 = _
  rw [getD_ofFn]
  have hdiv : (m * 15 + a) / 15 = m := by omega
  have hmod : (m * 15 + a) % 15 = a := by omega
  simp [hdiv, hmod]

private theorem unpackModes_pCosHi (modes : Array (Array Int)) (pCos pSin : Array Int) (k : ℕ) :
    (unpackModes modes pCos pSin).pCosHi.getD k 0 = Int64.ofInt ((pCos.getD k 0).tdiv B22Int) := by
  by_cases hlt : k < pCos.size
  · simp [unpackModes, Array.getD_eq_getD_getElem?, hlt]
  · simp [unpackModes, Array.getD_eq_getD_getElem?, hlt]

private theorem unpackModes_pCosLo (modes : Array (Array Int)) (pCos pSin : Array Int) (k : ℕ) :
    (unpackModes modes pCos pSin).pCosLo.getD k 0 = Int64.ofInt ((pCos.getD k 0).tmod B22Int) := by
  by_cases hlt : k < pCos.size
  · simp [unpackModes, Array.getD_eq_getD_getElem?, hlt]
  · simp [unpackModes, Array.getD_eq_getD_getElem?, hlt]

private theorem unpackModes_pSinHi (modes : Array (Array Int)) (pCos pSin : Array Int) (k : ℕ) :
    (unpackModes modes pCos pSin).pSinHi.getD k 0 = Int64.ofInt ((pSin.getD k 0).tdiv B22Int) := by
  by_cases hlt : k < pSin.size
  · simp [unpackModes, Array.getD_eq_getD_getElem?, hlt]
  · simp [unpackModes, Array.getD_eq_getD_getElem?, hlt]

private theorem unpackModes_pSinLo (modes : Array (Array Int)) (pCos pSin : Array Int) (k : ℕ) :
    (unpackModes modes pCos pSin).pSinLo.getD k 0 = Int64.ofInt ((pSin.getD k 0).tmod B22Int) := by
  by_cases hlt : k < pSin.size
  · simp [unpackModes, Array.getD_eq_getD_getElem?, hlt]
  · simp [unpackModes, Array.getD_eq_getD_getElem?, hlt]

private theorem modalScalarsFrom5_getD (modes : Array (Array Int)) (pCos pSin : Array Int)
    (pos5 neg5 : Array Nat) (a5 t : ℕ) (ht : t < 5670) :
    (modalScalarsFrom5 modes pCos pSin pos5 neg5 a5).getD t 0 =
      let row := modes.getD t #[]
      let c5 := row.getD (4 + a5) 0
      let pos := pos5.getD t 0 + if c5 == 1 then 1 else 0
      let neg := neg5.getD t 0 + if c5 == -1 then 1 else 0
      let cl := (row.getD 3 0).toNat
      let idx := 28 * (cl - 1) + pos * (15 - pos) / 2 + neg
      row.getD 0 0 * pCos.getD idx 0 + row.getD 1 0 * pSin.getD idx 0 - row.getD 2 0 := by
  unfold modalScalarsFrom5
  change (Array.ofFn _).getD (⟨t, ht⟩ : Fin 5670).val 0 = _
  rw [getD_ofFn]

private theorem modalCounts5_pos_getD (modes : Array (Array Int)) (a0 a1 a2 a3 a4 m : ℕ) (hm : m < 5670) :
    (modalCounts5 modes a0 a1 a2 a3 a4).1.getD m 0 =
      let row := modes.getD m #[]
      (if row.getD (4 + a0) 0 == 1 then 1 else 0) +
      (if row.getD (4 + a1) 0 == 1 then 1 else 0) +
      (if row.getD (4 + a2) 0 == 1 then 1 else 0) +
      (if row.getD (4 + a3) 0 == 1 then 1 else 0) +
      (if row.getD (4 + a4) 0 == 1 then 1 else 0) := by
  unfold modalCounts5; dsimp only
  change (Array.ofFn _).getD (⟨m, hm⟩ : Fin 5670).val 0 = _; rw [getD_ofFn]

private theorem modalCounts5_neg_getD (modes : Array (Array Int)) (a0 a1 a2 a3 a4 m : ℕ) (hm : m < 5670) :
    (modalCounts5 modes a0 a1 a2 a3 a4).2.getD m 0 =
      let row := modes.getD m #[]
      (if row.getD (4 + a0) 0 == -1 then 1 else 0) +
      (if row.getD (4 + a1) 0 == -1 then 1 else 0) +
      (if row.getD (4 + a2) 0 == -1 then 1 else 0) +
      (if row.getD (4 + a3) 0 == -1 then 1 else 0) +
      (if row.getD (4 + a4) 0 == -1 then 1 else 0) := by
  unfold modalCounts5; dsimp only
  change (Array.ofFn _).getD (⟨m, hm⟩ : Fin 5670).val 0 = _; rw [getD_ofFn]

private structure UnpackedMatch (unp : Lower.NativeKernel.UnpackedModes)
    (modes : Array (Array Int)) (pCos pSin : Array Int) : Prop where
  uHi : ∀ m < 5670, unp.uHi.getD m 0 = Int64.ofInt (((modes.getD m #[]).getD 0 0).tdiv B22Int)
  uLo : ∀ m < 5670, unp.uLo.getD m 0 = Int64.ofInt (((modes.getD m #[]).getD 0 0).tmod B22Int)
  vHi : ∀ m < 5670, unp.vHi.getD m 0 = Int64.ofInt (((modes.getD m #[]).getD 1 0).tdiv B22Int)
  vLo : ∀ m < 5670, unp.vLo.getD m 0 = Int64.ofInt (((modes.getD m #[]).getD 1 0).tmod B22Int)
  rHi : ∀ m < 5670, unp.rHi.getD m 0 = Int64.ofInt (((modes.getD m #[]).getD 2 0).tdiv B44Int)
  rLo : ∀ m < 5670, unp.rLo.getD m 0 = Int64.ofInt (((modes.getD m #[]).getD 2 0).tmod B44Int)
  clOff : ∀ m < 5670, unp.clOff.getD m 0 = 28 * (((modes.getD m #[]).getD 3 0).toNat - 1)
  codes : ∀ m < 5670, ∀ a < 15,
    unp.codes.getD (m * 15 + a) 0 =
      if (modes.getD m #[]).getD (4 + a) 0 == 1 then (1 : UInt8)
      else if (modes.getD m #[]).getD (4 + a) 0 == -1 then (2 : UInt8)
      else (0 : UInt8)
  pCosHi : ∀ k, unp.pCosHi.getD k 0 = Int64.ofInt ((pCos.getD k 0).tdiv B22Int)
  pCosLo : ∀ k, unp.pCosLo.getD k 0 = Int64.ofInt ((pCos.getD k 0).tmod B22Int)
  pSinHi : ∀ k, unp.pSinHi.getD k 0 = Int64.ofInt ((pSin.getD k 0).tdiv B22Int)
  pSinLo : ∀ k, unp.pSinLo.getD k 0 = Int64.ofInt ((pSin.getD k 0).tmod B22Int)

private theorem unpackModes_match (modes : Array (Array Int)) (pCos pSin : Array Int) :
    UnpackedMatch (unpackModes modes pCos pSin) modes pCos pSin :=
  ⟨unpackModes_uHi modes pCos pSin,
   unpackModes_uLo modes pCos pSin,
   unpackModes_vHi modes pCos pSin,
   unpackModes_vLo modes pCos pSin,
   unpackModes_rHi modes pCos pSin,
   unpackModes_rLo modes pCos pSin,
   unpackModes_clOff modes pCos pSin,
   fun m hm a ha => unpackModes_codes modes pCos pSin m a hm ha,
   unpackModes_pCosHi modes pCos pSin,
   unpackModes_pCosLo modes pCos pSin,
   unpackModes_pSinHi modes pCos pSin,
   unpackModes_pSinLo modes pCos pSin⟩

private theorem modalScalars64Loop_spec (modes : Array (Array Int)) (pCos pSin : Array Int)
    (unp : Lower.NativeKernel.UnpackedModes) (hu : UnpackedMatch unp modes pCos pSin)
    (hpSz : pCos.size = pSin.size)
    (hmFit : modesFitI64Aux modes 0 = true) (hpFit : polysFitI64Aux pCos pSin 0 = true)
    (pos5 neg5 : Array Nat) (a5 : Nat) (ha5 : a5 < 15)
    (m : ℕ) (hmLe : m ≤ 5670) (sHi0 sLo0 : Array Int64)
    (hszH : sHi0.size = m) (hszL : sLo0.size = m)
    (hprev : ∀ t < m,
      -(B44Int : Int) ≤ (sHi0.getD t 0).toInt ∧ (sHi0.getD t 0).toInt ≤ B44Int ∧
      -(B44Int : Int) ≤ (sLo0.getD t 0).toInt ∧ (sLo0.getD t 0).toInt ≤ B44Int ∧
      (sHi0.getD t 0).toInt * B44Int + (sLo0.getD t 0).toInt =
        let row := modes.getD t #[]
        let c5 := row.getD (4 + a5) 0
        let pos := pos5.getD t 0 + if c5 == 1 then 1 else 0
        let neg := neg5.getD t 0 + if c5 == -1 then 1 else 0
        let cl := (row.getD 3 0).toNat
        let idx := 28 * (cl - 1) + pos * (15 - pos) / 2 + neg
        row.getD 0 0 * pCos.getD idx 0 + row.getD 1 0 * pSin.getD idx 0 - row.getD 2 0) :
    let res := modalScalars64Loop unp pos5 neg5 a5 m sHi0 sLo0
    res.1.size = 5670 ∧ res.2.size = 5670 ∧
    ∀ t < 5670,
      -(B44Int : Int) ≤ (res.1.getD t 0).toInt ∧ (res.1.getD t 0).toInt ≤ B44Int ∧
      -(B44Int : Int) ≤ (res.2.getD t 0).toInt ∧ (res.2.getD t 0).toInt ≤ B44Int ∧
      (res.1.getD t 0).toInt * B44Int + (res.2.getD t 0).toInt =
        let row := modes.getD t #[]
        let c5 := row.getD (4 + a5) 0
        let pos := pos5.getD t 0 + if c5 == 1 then 1 else 0
        let neg := neg5.getD t 0 + if c5 == -1 then 1 else 0
        let cl := (row.getD 3 0).toNat
        let idx := 28 * (cl - 1) + pos * (15 - pos) / 2 + neg
        row.getD 0 0 * pCos.getD idx 0 + row.getD 1 0 * pSin.getD idx 0 - row.getD 2 0 := by
  unfold modalScalars64Loop
  split
  · rename_i hm
    dsimp only
    let fm : Mode := ⟨m, hm⟩
    have hmB := (modesFitI64Aux_iff modes 0).mp hmFit fm (Nat.zero_le _)
    have hpB := (polysFitI64Aux_iff pCos pSin 0).mp hpFit
    have hcode := hu.codes m hm a5 ha5
    have hc1 : (unp.codes.getD (m * 15 + a5) 0 == 1) =
        ((modes.getD m #[]).getD (4 + a5) 0 == 1) := by
      rw [hcode]
      split_ifs with h1 h2
      · rw [h1]; rfl
      · rw [Bool.eq_false_iff.mpr h1]; rfl
      · rw [Bool.eq_false_iff.mpr h1]; rfl
    have hc2 : (unp.codes.getD (m * 15 + a5) 0 == 2) =
        ((modes.getD m #[]).getD (4 + a5) 0 == -1) := by
      rw [hcode]
      split_ifs with h1 h2
      · rw [beq_iff_eq.mp h1]; rfl
      · rw [h2]; rfl
      · rw [Bool.eq_false_iff.mpr h2]; rfl
    have hclOff := hu.clOff m hm
    let pos := pos5.getD m 0 + if unp.codes.getD (m * 15 + a5) 0 == 1 then 1 else 0
    let neg := neg5.getD m 0 + if unp.codes.getD (m * 15 + a5) 0 == 2 then 1 else 0
    let idx := unp.clOff.getD m 0 + pos * (15 - pos) / 2 + neg
    have hpCos_b : -maxPolyBound < pCos.getD idx 0 ∧ pCos.getD idx 0 < maxPolyBound := by
      by_cases hlt : idx < pCos.size
      · exact ⟨(hpB idx (Nat.zero_le _) hlt).1, (hpB idx (Nat.zero_le _) hlt).2.1⟩
      · have h0 : pCos.getD idx 0 = 0 := by simp [Array.getD_eq_getD_getElem?, hlt]
        rw [h0]; unfold maxPolyBound; omega
    have hpSin_b : -maxPolyBound < pSin.getD idx 0 ∧ pSin.getD idx 0 < maxPolyBound := by
      by_cases hlt : idx < pCos.size
      · exact ⟨(hpB idx (Nat.zero_le _) hlt).2.2.1, (hpB idx (Nat.zero_le _) hlt).2.2.2⟩
      · have h0 : pSin.getD idx 0 = 0 := by simp [Array.getD_eq_getD_getElem?, ← hpSz, hlt]
        rw [h0]; unfold maxPolyBound; omega
    have huHi := hu.uHi m hm
    have huLo := hu.uLo m hm
    have hvHi := hu.vHi m hm
    have hvLo := hu.vLo m hm
    have hrHi := hu.rHi m hm
    have hrLo := hu.rLo m hm
    have hch := hu.pCosHi idx
    have hcl := hu.pCosLo idx
    have hsh := hu.pSinHi idx
    have hsl := hu.pSinLo idx
    have hcomb := combine_two_limb_exact
      ⟨hmB.1, hmB.2.1⟩ ⟨hmB.2.2.1, hmB.2.2.2.1⟩ hmB.2.2.2.2 hpCos_b hpSin_b
    rw [← huHi, ← huLo, ← hvHi, ← hvLo, ← hrHi, ← hrLo, ← hch, ← hcl, ← hsh, ← hsl] at hcomb
    dsimp only at hcomb
    let mid1 := unp.uHi.getD m 0 * unp.pCosLo.getD idx 0 +
      unp.uLo.getD m 0 * unp.pCosHi.getD idx 0
    let hi1 := unp.uHi.getD m 0 * unp.pCosHi.getD idx 0 +
      mid1 / B22I64
    let lo1 := unp.uLo.getD m 0 * unp.pCosLo.getD idx 0 +
      (mid1 % B22I64) * B22I64
    let mid2 := unp.vHi.getD m 0 * unp.pSinLo.getD idx 0 +
      unp.vLo.getD m 0 * unp.pSinHi.getD idx 0
    let hi2 := unp.vHi.getD m 0 * unp.pSinHi.getD idx 0 +
      mid2 / B22I64
    let lo2 := unp.vLo.getD m 0 * unp.pSinLo.getD idx 0 +
      (mid2 % B22I64) * B22I64
    let rawHi := hi1 + hi2 - unp.rHi.getD m 0
    let rawLo := lo1 + lo2 - unp.rLo.getD m 0
    let finHi := rawHi + rawLo / B44I64
    let finLo := rawLo % B44I64
    have hidx_eq : idx =
        28 * (((modes.getD m #[]).getD 3 0).toNat - 1) +
          (pos5.getD m 0 + if (modes.getD m #[]).getD (4 + a5) 0 == 1 then 1 else 0) *
            (15 - (pos5.getD m 0 + if (modes.getD m #[]).getD (4 + a5) 0 == 1 then 1 else 0)) / 2 +
          (neg5.getD m 0 + if (modes.getD m #[]).getD (4 + a5) 0 == -1 then 1 else 0) := by
      dsimp only [idx, pos, neg]
      rw [hclOff, hc1, hc2]
    have hfin_eq : finHi.toInt * B44Int + finLo.toInt =
        let row := modes.getD m #[]
        let c5 := row.getD (4 + a5) 0
        let pos' := pos5.getD m 0 + if c5 == 1 then 1 else 0
        let neg' := neg5.getD m 0 + if c5 == -1 then 1 else 0
        let cl := (row.getD 3 0).toNat
        let idx' := 28 * (cl - 1) + pos' * (15 - pos') / 2 + neg'
        row.getD 0 0 * pCos.getD idx' 0 + row.getD 1 0 * pSin.getD idx' 0 - row.getD 2 0 := by
      have heq := hcomb.2.2.2.2
      change finHi.toInt * B44Int + finLo.toInt = _ at heq
      rw [heq, hidx_eq]
    have hprev' : ∀ t < m + 1,
        -(B44Int : Int) ≤ ((sHi0.push finHi).getD t 0).toInt ∧
        ((sHi0.push finHi).getD t 0).toInt ≤ B44Int ∧
        -(B44Int : Int) ≤ ((sLo0.push finLo).getD t 0).toInt ∧
        ((sLo0.push finLo).getD t 0).toInt ≤ B44Int ∧
        ((sHi0.push finHi).getD t 0).toInt * B44Int + ((sLo0.push finLo).getD t 0).toInt =
          let row := modes.getD t #[]
          let c5 := row.getD (4 + a5) 0
          let pos' := pos5.getD t 0 + if c5 == 1 then 1 else 0
          let neg' := neg5.getD t 0 + if c5 == -1 then 1 else 0
          let cl := (row.getD 3 0).toNat
          let idx' := 28 * (cl - 1) + pos' * (15 - pos') / 2 + neg'
          row.getD 0 0 * pCos.getD idx' 0 + row.getD 1 0 * pSin.getD idx' 0 - row.getD 2 0 := by
      intro t ht
      by_cases htm : t < m
      · have h1 : (sHi0.push finHi).getD t 0 = sHi0.getD t 0 := by
          simp [Array.getD_eq_getD_getElem?, hszH, htm, Array.getElem?_push_lt]
        have h2 : (sLo0.push finLo).getD t 0 = sLo0.getD t 0 := by
          simp [Array.getD_eq_getD_getElem?, hszL, htm, Array.getElem?_push_lt]
        rw [h1, h2]
        exact hprev t htm
      · have heq : t = m := by omega
        subst heq
        have h1 : (sHi0.push finHi).getD t 0 = finHi := by
          simp [Array.getD_eq_getD_getElem?, ← hszH]
        have h2 : (sLo0.push finLo).getD t 0 = finLo := by
          simp [Array.getD_eq_getD_getElem?, ← hszL]
        rw [h1, h2]
        exact ⟨hcomb.1, hcomb.2.1, hcomb.2.2.1, hcomb.2.2.2.1, hfin_eq⟩
    exact modalScalars64Loop_spec modes pCos pSin unp hu hpSz hmFit hpFit pos5 neg5 a5 ha5
      (m + 1) (by omega) (sHi0.push finHi) (sLo0.push finLo) (by simp [hszH]) (by simp [hszL]) hprev'
  · rename_i hge
    have hmEq : m = 5670 := by omega
    dsimp only
    refine ⟨by rw [hszH, hmEq], by rw [hszL, hmEq], fun t ht => hprev t (by omega)⟩
termination_by 5670 - m

/-! ### Part 4: Tuple counts and prefix loop equivalence -/

private theorem list_filter_cons_len {α : Type*} (p : α → Bool) (a : α) (l : List α) :
    (List.filter p (a :: l)).length = (if p a = true then 1 else 0) + (List.filter p l).length := by
  cases h : p a <;> simp [h, Nat.add_comm]

private theorem posCount_tuple (c : Cert) (m : Mode) (a0 a1 a2 a3 a4 a5 : Angle) :
    posCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5]) =
      (if (code c m a0 == 1) = true then 1 else 0) +
      (if (code c m a1 == 1) = true then 1 else 0) +
      (if (code c m a2 == 1) = true then 1 else 0) +
      (if (code c m a3 == 1) = true then 1 else 0) +
      (if (code c m a4 == 1) = true then 1 else 0) +
      (if (code c m a5 == 1) = true then 1 else 0) := by
  have hval : (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5]).1.val =
      ([a0, a1, a2, a3, a4, a5] : List Angle) := by
    simp [tupleSimplexIndex, Sym.ofVector, List.ofFn_succ, List.ofFn_zero]
  unfold posCount
  rw [hval]
  simp only [Multiset.filter_coe, Multiset.coe_card, list_filter_cons_len, List.filter_nil,
    List.length_nil, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem negCount_tuple (c : Cert) (m : Mode) (a0 a1 a2 a3 a4 a5 : Angle) :
    negCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5]) =
      (if (code c m a0 == -1) = true then 1 else 0) +
      (if (code c m a1 == -1) = true then 1 else 0) +
      (if (code c m a2 == -1) = true then 1 else 0) +
      (if (code c m a3 == -1) = true then 1 else 0) +
      (if (code c m a4 == -1) = true then 1 else 0) +
      (if (code c m a5 == -1) = true then 1 else 0) := by
  have hval : (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5]).1.val =
      ([a0, a1, a2, a3, a4, a5] : List Angle) := by
    simp [tupleSimplexIndex, Sym.ofVector, List.ofFn_succ, List.ofFn_zero]
  unfold negCount
  rw [hval]
  simp only [Multiset.filter_coe, Multiset.coe_card, list_filter_cons_len, List.filter_nil,
    List.length_nil, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem modalScalar_eq_spec (c : Cert) (a0 a1 a2 a3 a4 a5 : Angle) (m : Mode) :
    let pCos := Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 0 0
    let pSin := Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 1 0
    let row := c.modes.getD m.val #[]
    let pos := (if row.getD (4 + a0.val) 0 == 1 then 1 else 0) +
      (if row.getD (4 + a1.val) 0 == 1 then 1 else 0) +
      (if row.getD (4 + a2.val) 0 == 1 then 1 else 0) +
      (if row.getD (4 + a3.val) 0 == 1 then 1 else 0) +
      (if row.getD (4 + a4.val) 0 == 1 then 1 else 0) +
      (if row.getD (4 + a5.val) 0 == 1 then 1 else 0)
    let neg := (if row.getD (4 + a0.val) 0 == -1 then 1 else 0) +
      (if row.getD (4 + a1.val) 0 == -1 then 1 else 0) +
      (if row.getD (4 + a2.val) 0 == -1 then 1 else 0) +
      (if row.getD (4 + a3.val) 0 == -1 then 1 else 0) +
      (if row.getD (4 + a4.val) 0 == -1 then 1 else 0) +
      (if row.getD (4 + a5.val) 0 == -1 then 1 else 0)
    let cl := (row.getD 3 0).toNat
    let idx := 28 * (cl - 1) + pos * (15 - pos) / 2 + neg
    row.getD 0 0 * pCos.getD idx 0 + row.getD 1 0 * pSin.getD idx 0 - row.getD 2 0 =
      u c m * polynomialCos c (rangeCode c m).toNat
        (posCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5]))
        (negCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5])) +
      v c m * polynomialSin c (rangeCode c m).toNat
        (posCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5]))
        (negCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5])) -
      remainder c m := by
  dsimp only
  have hcode (a : Angle) : (c.modes.getD m.val #[]).getD (4 + a.val) 0 = DiskCovering.N23.Lower.Candidate.Modal.code c m a := by
    simp [DiskCovering.N23.Lower.Candidate.Modal.code, cell, Array.getD_eq_getD_getElem?]
  have hu : (c.modes.getD m.val #[]).getD 0 0 = u c m := by simp [u, cell, Array.getD_eq_getD_getElem?]
  have hv : (c.modes.getD m.val #[]).getD 1 0 = v c m := by simp [v, cell, Array.getD_eq_getD_getElem?]
  have hrem : (c.modes.getD m.val #[]).getD 2 0 = remainder c m := by
    simp [remainder, cell, Array.getD_eq_getD_getElem?]
  have hrc : (c.modes.getD m.val #[]).getD 3 0 = rangeCode c m := by
    simp [rangeCode, cell, Array.getD_eq_getD_getElem?]
  have hpCos (k : ℕ) : (Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 0 0).getD k 0 =
      cell c.polynomials k 0 := by
    by_cases hlt : k < c.polynomials.size
    · simp [cell, Array.getD_eq_getD_getElem?, hlt]
    · simp [cell, Array.getD_eq_getD_getElem?, hlt]
  have hpSin (k : ℕ) : (Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 1 0).getD k 0 =
      cell c.polynomials k 1 := by
    by_cases hlt : k < c.polynomials.size
    · simp [cell, Array.getD_eq_getD_getElem?, hlt]
    · simp [cell, Array.getD_eq_getD_getElem?, hlt]
  rw [posCount_tuple, negCount_tuple]
  simp only [hcode, hu, hv, hrem, hrc, hpCos, hpSin, polynomialCos, polynomialSin, polynomialIndex]

private def reducedMat (c : Cert) (a0 a1 a2 a3 a4 a5 : Angle) : Matrix Direction Direction ℚ :=
  fun i j =>
    ((∑ m : Mode,
      (u c m * polynomialCos c (rangeCode c m).toNat
        (posCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5]))
        (negCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5])) +
      v c m * polynomialSin c (rangeCode c m).toNat
        (posCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5]))
        (negCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5])) -
      remainder c m) * frequency c m i * frequency c m j : ℤ) : ℚ) / 10^24 -
    if i = j then (1 / 10000 : ℚ) else 0

private theorem modalCheckLowerInt_tuple_eq (c : Cert) (a0 a1 a2 a3 a4 a5 : Angle)
    (scalars : Array Int)
    (hsc : ∀ m : Mode, scalars.getD m.val 0 =
      u c m * polynomialCos c (rangeCode c m).toNat
        (posCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5]))
        (negCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5])) +
      v c m * polynomialSin c (rangeCode c m).toNat
        (posCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5]))
        (negCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5])) -
      remainder c m) :
    modalCheckLowerInt (modalLowerIntMat scalars (buildLowerBuckets c.modes)) =
      Exact.Matrix.RationalLDL.check (n := 14) (reducedMat c a0 a1 a2 a3 a4 a5) := by
  have hs : lowerArraySized 14 (modalLowerIntMat scalars (buildLowerBuckets c.modes)) := by
    refine ⟨by simp [modalLowerIntMat], fun i hi => ?_⟩
    have h := getD_ofFn (n := 14) (fun r : Fin 14 =>
      let rowB := (buildLowerBuckets c.modes).getD r.val #[]
      Array.ofFn (n := r.val + 1) fun j =>
        let s := sumBucket scalars (rowB.getD j.val ⟨#[], #[], #[], #[], #[], #[], #[]⟩)
        if r.val == j.val then s - (10^20 : Int) else s) ⟨i, hi⟩ #[]
    rw [show (modalLowerIntMat scalars (buildLowerBuckets c.modes)).getD i #[] = _ from h]
    simp
  rw [modalCheckLowerInt_eq _ hs]
  congr 1
  ext i j
  have hget (r s : Direction) (hsr : s.val ≤ r.val) :
      ((modalLowerIntMat scalars (buildLowerBuckets c.modes)).getD r.val #[]).getD s.val 0 =
        (∑ m : Mode, scalars.getD m.val 0 * frequency c m r * frequency c m s) -
          if r = s then (10^20 : Int) else 0 := by
    unfold modalLowerIntMat
    rw [getD_ofFn (i := r), getD_ofFn (i := ⟨s.val, by omega⟩)]
    rw [(buildLowerBuckets_spec c r s hsr scalars).2]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hne : (r.val == s.val) = false := beq_false_of_ne (fun h => hrs (Fin.ext h))
      simp [hrs, hne]
  have hsum_eq (r s : Direction) :
      (∑ m : Mode, scalars.getD m.val 0 * frequency c m r * frequency c m s) =
        ∑ m : Mode,
          (u c m * polynomialCos c (rangeCode c m).toNat
            (posCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5]))
            (negCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5])) +
          v c m * polynomialSin c (rangeCode c m).toNat
            (posCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5]))
            (negCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5])) -
          remainder c m) * frequency c m r * frequency c m s := by
    apply Finset.sum_congr rfl; intro m _; rw [hsc m]
  by_cases hji : j.val ≤ i.val
  · rw [ite_eq_left hji, hget i j hji, hsum_eq i j]
    by_cases hij : i = j
    · subst hij; simp only [reducedMat, ↓reduceIte, Int.cast_sub]; ring
    · simp only [reducedMat, hij, ↓reduceIte, sub_zero]
  · have hij : i.val ≤ j.val := by omega
    have hne : i ≠ j := fun h => by subst h; omega
    have hne' : j ≠ i := Ne.symm hne
    rw [ite_eq_right hji, hget j i hij, hsum_eq j i]
    have hsum_sym :
        (∑ m : Mode,
          (u c m * polynomialCos c (rangeCode c m).toNat
            (posCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5]))
            (negCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5])) +
          v c m * polynomialSin c (rangeCode c m).toNat
            (posCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5]))
            (negCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5])) -
          remainder c m) * frequency c m j * frequency c m i) =
        ∑ m : Mode,
          (u c m * polynomialCos c (rangeCode c m).toNat
            (posCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5]))
            (negCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5])) +
          v c m * polynomialSin c (rangeCode c m).toNat
            (posCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5]))
            (negCount c m (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5])) -
          remainder c m) * frequency c m i * frequency c m j :=
      Finset.sum_congr rfl fun m _ => by ring
    simp only [reducedMat, hne, hne', ↓reduceIte, sub_zero, hsum_sym]

private theorem array_ofFn_ext {n : ℕ} {α : Type} {f g : Fin n → α} (h : ∀ i, f i = g i) :
    Array.ofFn f = Array.ofFn g :=
  congrArg Array.ofFn (funext h)

private theorem array_ext_getD {α : Type} [Inhabited α] {a b : Array α}
    (hsz : a.size = b.size) (h : ∀ i < a.size, a.getD i default = b.getD i default) : a = b := by
  apply Array.ext hsz
  intro i hi1 hi2
  have hg := h i hi1
  simpa [Array.getD_eq_getD_getElem?, hi1, hi2] using hg

private theorem modalCounts5U_pos_getD (unp : Lower.NativeKernel.UnpackedModes)
    (a0 a1 a2 a3 a4 m : ℕ) (hm : m < 5670) :
    (modalCounts5U unp a0 a1 a2 a3 a4).1.getD m 0 =
      (if unp.codes.getD (m * 15 + a0) 0 == 1 then 1 else 0) +
      (if unp.codes.getD (m * 15 + a1) 0 == 1 then 1 else 0) +
      (if unp.codes.getD (m * 15 + a2) 0 == 1 then 1 else 0) +
      (if unp.codes.getD (m * 15 + a3) 0 == 1 then 1 else 0) +
      (if unp.codes.getD (m * 15 + a4) 0 == 1 then 1 else 0) := by
  unfold modalCounts5U; dsimp only
  change (Array.ofFn _).getD (⟨m, hm⟩ : Fin 5670).val 0 = _; rw [getD_ofFn]

private theorem modalCounts5U_neg_getD (unp : Lower.NativeKernel.UnpackedModes)
    (a0 a1 a2 a3 a4 m : ℕ) (hm : m < 5670) :
    (modalCounts5U unp a0 a1 a2 a3 a4).2.getD m 0 =
      (if unp.codes.getD (m * 15 + a0) 0 == 2 then 1 else 0) +
      (if unp.codes.getD (m * 15 + a1) 0 == 2 then 1 else 0) +
      (if unp.codes.getD (m * 15 + a2) 0 == 2 then 1 else 0) +
      (if unp.codes.getD (m * 15 + a3) 0 == 2 then 1 else 0) +
      (if unp.codes.getD (m * 15 + a4) 0 == 2 then 1 else 0) := by
  unfold modalCounts5U; dsimp only
  change (Array.ofFn _).getD (⟨m, hm⟩ : Fin 5670).val 0 = _; rw [getD_ofFn]

private theorem modalCounts5U_eq (modes : Array (Array Int)) (unp : Lower.NativeKernel.UnpackedModes)
    (hcodes : ∀ m < 5670, ∀ a < 15,
      unp.codes.getD (m * 15 + a) 0 =
        if (modes.getD m #[]).getD (4 + a) 0 == 1 then (1 : UInt8)
        else if (modes.getD m #[]).getD (4 + a) 0 == -1 then (2 : UInt8)
        else (0 : UInt8))
    (a0 a1 a2 a3 a4 : Angle) :
    modalCounts5U unp a0.val a1.val a2.val a3.val a4.val =
      modalCounts5 modes a0.val a1.val a2.val a3.val a4.val := by
  have hc1 (m : ℕ) (hm : m < 5670) (a : Angle) :
      (unp.codes.getD (m * 15 + a.val) 0 == 1) =
        ((modes.getD m #[]).getD (4 + a.val) 0 == 1) := by
    rw [hcodes m hm a.val a.isLt]
    split_ifs with h1 h2
    · rw [h1]; rfl
    · rw [Bool.eq_false_iff.mpr h1]; rfl
    · rw [Bool.eq_false_iff.mpr h1]; rfl
  have hc2 (m : ℕ) (hm : m < 5670) (a : Angle) :
      (unp.codes.getD (m * 15 + a.val) 0 == 2) =
        ((modes.getD m #[]).getD (4 + a.val) 0 == -1) := by
    rw [hcodes m hm a.val a.isLt]
    split_ifs with h1 h2
    · rw [beq_iff_eq.mp h1]; rfl
    · rw [h2]; rfl
    · rw [Bool.eq_false_iff.mpr h2]; rfl
  apply Prod.ext
  · apply array_ext_getD (by unfold modalCounts5U modalCounts5; simp [Array.size_ofFn])
    intro m hm
    have hm' : m < 5670 := by simpa [modalCounts5U, Array.size_ofFn] using hm
    change (modalCounts5U unp a0.val a1.val a2.val a3.val a4.val).1.getD m 0 =
      (modalCounts5 modes a0.val a1.val a2.val a3.val a4.val).1.getD m 0
    rw [modalCounts5U_pos_getD _ _ _ _ _ _ _ hm', modalCounts5_pos_getD _ _ _ _ _ _ _ hm']
    dsimp only
    rw [hc1 m hm' a0, hc1 m hm' a1, hc1 m hm' a2, hc1 m hm' a3, hc1 m hm' a4]
  · apply array_ext_getD (by unfold modalCounts5U modalCounts5; simp [Array.size_ofFn])
    intro m hm
    have hm' : m < 5670 := by simpa [modalCounts5U, Array.size_ofFn] using hm
    change (modalCounts5U unp a0.val a1.val a2.val a3.val a4.val).2.getD m 0 =
      (modalCounts5 modes a0.val a1.val a2.val a3.val a4.val).2.getD m 0
    rw [modalCounts5U_neg_getD _ _ _ _ _ _ _ hm', modalCounts5_neg_getD _ _ _ _ _ _ _ hm']
    dsimp only
    rw [hc2 m hm' a0, hc2 m hm' a1, hc2 m hm' a2, hc2 m hm' a3, hc2 m hm' a4]

private theorem modalFastLoop5_iff_aux (c : Cert)
    (pCos pSin : Array Int) (buckets : Array (Array Lower.NativeKernel.SupportBucket))
    (hpCos : pCos = Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 0 0)
    (hpSin : pSin = Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 1 0)
    (hbuckets : buckets = buildLowerBuckets c.modes)
    (pos5 neg5 : Array Nat) (a0 a1 a2 a3 a4 : Angle)
    (hpos : pos5 = (modalCounts5 c.modes a0.val a1.val a2.val a3.val a4.val).1)
    (hneg : neg5 = (modalCounts5 c.modes a0.val a1.val a2.val a3.val a4.val).2)
    (a5 : ℕ) :
    modalFastLoop5 c.modes pCos pSin buckets pos5 neg5 a5 = true ↔
      ∀ b5 : Angle, a5 ≤ b5.val → Exact.Matrix.RationalLDL.check (n := 14) (reducedMat c a0 a1 a2 a3 a4 b5) = true := by
  unfold modalFastLoop5
  split
  · rename_i hlt
    let fb5 : Angle := ⟨a5, hlt⟩
    dsimp only
    have hcur : modalCheckLowerInt (modalLowerIntMat
        (modalScalarsFrom5 c.modes pCos pSin pos5 neg5 a5) buckets) =
        Exact.Matrix.RationalLDL.check (n := 14) (reducedMat c a0 a1 a2 a3 a4 fb5) := by
      rw [hpCos, hpSin, hbuckets, hpos, hneg]
      apply modalCheckLowerInt_tuple_eq
      intro m
      rw [modalScalarsFrom5_getD _ _ _ _ _ _ _ m.isLt,
        modalCounts5_pos_getD _ _ _ _ _ _ m.val m.isLt,
        modalCounts5_neg_getD _ _ _ _ _ _ m.val m.isLt]
      exact modalScalar_eq_spec c a0 a1 a2 a3 a4 fb5 m
    rw [hcur]
    cases hcheck : Exact.Matrix.RationalLDL.check (n := 14) (reducedMat c a0 a1 a2 a3 a4 fb5)
    · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      have h := hall fb5 le_rfl
      rw [hcheck] at h; cases h
    · simp only [↓reduceIte]
      rw [modalFastLoop5_iff_aux c pCos pSin buckets hpCos hpSin hbuckets pos5 neg5 a0 a1 a2 a3 a4 hpos hneg (a5 + 1)]
      constructor
      · intro hrest b5 hb5
        by_cases heq : b5.val = a5
        · have : b5 = fb5 := Fin.ext heq; subst this; exact hcheck
        · exact hrest b5 (by omega)
      · intro hall b5 hb5; exact hall b5 (by omega)
  · rename_i hge
    simp only [true_iff]
    intro b5 hb5; omega
termination_by 15 - a5

private theorem modalI64Loop5_eq_fast (c : Cert) (a0 a1 a2 a3 a4 : Angle) (a5 : ℕ)
    (hmFit : modesFitI64Aux c.modes 0 = true)
    (hpFit : polysFitI64Aux
      (Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 0 0)
      (Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 1 0) 0 = true)
    (hNoOther : bucketsNoOtherAux (buildLowerBuckets c.modes) 0 0 = true) :
    let pCos := Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 0 0
    let pSin := Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 1 0
    let buckets := buildLowerBuckets c.modes
    let u := unpackModes c.modes pCos pSin
    let pnU := modalCounts5U u a0.val a1.val a2.val a3.val a4.val
    let pn := modalCounts5 c.modes a0.val a1.val a2.val a3.val a4.val
    modalI64Loop5 u buckets pnU.1 pnU.2 a5 =
      modalFastLoop5 c.modes pCos pSin buckets pn.1 pn.2 a5 := by
  let pCos := Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 0 0
  let pSin := Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 1 0
  let buckets := buildLowerBuckets c.modes
  have hcounts : modalCounts5U (unpackModes c.modes pCos pSin) a0.val a1.val a2.val a3.val a4.val =
      modalCounts5 c.modes a0.val a1.val a2.val a3.val a4.val :=
    modalCounts5U_eq c.modes (unpackModes c.modes pCos pSin)
      (unpackModes_match c.modes pCos pSin).codes a0 a1 a2 a3 a4
  dsimp only
  rw [hcounts]
  unfold modalI64Loop5 modalFastLoop5
  split
  · rename_i hlt
    dsimp only
    have hpSz : pCos.size = pSin.size := by simp [pCos, pSin]
    have hsc64 := modalScalars64Loop_spec c.modes pCos pSin
      (unpackModes c.modes pCos pSin) (unpackModes_match c.modes pCos pSin)
      hpSz hmFit hpFit
      (modalCounts5 c.modes a0.val a1.val a2.val a3.val a4.val).1
      (modalCounts5 c.modes a0.val a1.val a2.val a3.val a4.val).2
      a5 hlt 0 (Nat.zero_le _) (Array.mkEmpty 5670) (Array.mkEmpty 5670) rfl rfl
      (fun _ h => absurd h (Nat.not_lt_zero _))
    set res := modalScalars64Loop (unpackModes c.modes pCos pSin)
      (modalCounts5 c.modes a0.val a1.val a2.val a3.val a4.val).1
      (modalCounts5 c.modes a0.val a1.val a2.val a3.val a4.val).2 a5 0
      (Array.mkEmpty 5670) (Array.mkEmpty 5670)
    set scalars := modalScalarsFrom5 c.modes pCos pSin
      (modalCounts5 c.modes a0.val a1.val a2.val a3.val a4.val).1
      (modalCounts5 c.modes a0.val a1.val a2.val a3.val a4.val).2 a5
    have hmat_eq : modalLowerIntMat64 res.1 res.2 buckets = modalLowerIntMat scalars buckets := by
      unfold modalLowerIntMat64 modalLowerIntMat
      dsimp only
      apply array_ofFn_ext; intro i
      apply array_ofFn_ext; intro j
      have hji : j.val ≤ i.val := by omega
      have hno := bucketsNoOtherAux_sound buckets 0 0 hNoOther i.val j.val i.isLt hji (by omega)
      have hcnt := (buildLowerBuckets_spec c i ⟨j.val, by omega⟩ hji scalars).1
      have hsb : sumBucket64 res.1 res.2
          ((buckets.getD i.val #[]).getD j.val ⟨#[], #[], #[], #[], #[], #[], #[]⟩) =
          sumBucket scalars
            ((buckets.getD i.val #[]).getD j.val ⟨#[], #[], #[], #[], #[], #[], #[]⟩) := by
        apply sumBucket64_eq scalars res.1 res.2 _ hcnt hno
        · intro t
          by_cases ht : t < 5670
          · exact ⟨(hsc64.2.2 t ht).1, (hsc64.2.2 t ht).2.1⟩
          · have h0 : res.1.getD t 0 = 0 := by
              simp [Array.getD_eq_getD_getElem?, hsc64.1, ht]
            rw [h0]; simp; unfold B44Int; omega
        · intro t
          by_cases ht : t < 5670
          · exact ⟨(hsc64.2.2 t ht).2.2.1, (hsc64.2.2 t ht).2.2.2.1⟩
          · have h0 : res.2.getD t 0 = 0 := by
              simp [Array.getD_eq_getD_getElem?, hsc64.2.1, ht]
            rw [h0]; simp; unfold B44Int; omega
        · intro t
          by_cases ht : t < 5670
          · rw [(hsc64.2.2 t ht).2.2.2.2, modalScalarsFrom5_getD _ _ _ _ _ _ _ ht]
          · have h1 : res.1.getD t 0 = 0 := by simp [Array.getD_eq_getD_getElem?, hsc64.1, ht]
            have h2 : res.2.getD t 0 = 0 := by simp [Array.getD_eq_getD_getElem?, hsc64.2.1, ht]
            have h3 : scalars.getD t 0 = 0 := by
              simp [scalars, modalScalarsFrom5, Array.getD_eq_getD_getElem?, ht]
            rw [h1, h2, h3]; simp
      rw [hsb]
    rw [hmat_eq]
    split_ifs
    · have ih := modalI64Loop5_eq_fast c a0 a1 a2 a3 a4 (a5 + 1) hmFit hpFit hNoOther
      change modalI64Loop5 (unpackModes c.modes pCos pSin) buckets
        (modalCounts5U (unpackModes c.modes pCos pSin) a0.val a1.val a2.val a3.val a4.val).1
        (modalCounts5U (unpackModes c.modes pCos pSin) a0.val a1.val a2.val a3.val a4.val).2 (a5 + 1) =
        modalFastLoop5 c.modes pCos pSin buckets
          (modalCounts5 c.modes a0.val a1.val a2.val a3.val a4.val).1
          (modalCounts5 c.modes a0.val a1.val a2.val a3.val a4.val).2 (a5 + 1) at ih
      rw [hcounts] at ih
      exact ih
    · rfl
  · rfl
termination_by 15 - a5

private theorem modalI64Loop4_eq_fast (c : Cert) (a0 a1 a2 a3 : Angle) (a4 : ℕ)
    (hmFit : modesFitI64Aux c.modes 0 = true)
    (hpFit : polysFitI64Aux
      (Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 0 0)
      (Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 1 0) 0 = true)
    (hNoOther : bucketsNoOtherAux (buildLowerBuckets c.modes) 0 0 = true) :
    let pCos := Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 0 0
    let pSin := Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 1 0
    let buckets := buildLowerBuckets c.modes
    modalI64Loop4 (unpackModes c.modes pCos pSin) buckets a0.val a1.val a2.val a3.val a4 =
      modalFastLoop4 c.modes pCos pSin buckets a0.val a1.val a2.val a3.val a4 := by
  unfold modalI64Loop4 modalFastLoop4
  split
  · rename_i hlt
    dsimp only
    rw [modalI64Loop5_eq_fast c a0 a1 a2 a3 ⟨a4, hlt⟩ a4 hmFit hpFit hNoOther]
    split_ifs
    · exact modalI64Loop4_eq_fast c a0 a1 a2 a3 (a4 + 1) hmFit hpFit hNoOther
    · rfl
  · rfl
termination_by 15 - a4

private theorem modalI64Loop3_eq_fast (c : Cert) (a0 a1 a2 : Angle) (a3 : ℕ)
    (hmFit : modesFitI64Aux c.modes 0 = true)
    (hpFit : polysFitI64Aux
      (Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 0 0)
      (Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 1 0) 0 = true)
    (hNoOther : bucketsNoOtherAux (buildLowerBuckets c.modes) 0 0 = true) :
    let pCos := Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 0 0
    let pSin := Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 1 0
    let buckets := buildLowerBuckets c.modes
    modalI64Loop3 (unpackModes c.modes pCos pSin) buckets a0.val a1.val a2.val a3 =
      modalFastLoop3 c.modes pCos pSin buckets a0.val a1.val a2.val a3 := by
  unfold modalI64Loop3 modalFastLoop3
  split
  · rename_i hlt
    dsimp only
    rw [modalI64Loop4_eq_fast c a0 a1 a2 ⟨a3, hlt⟩ a3 hmFit hpFit hNoOther]
    split_ifs
    · exact modalI64Loop3_eq_fast c a0 a1 a2 (a3 + 1) hmFit hpFit hNoOther
    · rfl
  · rfl
termination_by 15 - a3

private theorem modalI64Loop2_eq_fast (c : Cert) (a0 a1 : Angle) (a2 : ℕ)
    (hmFit : modesFitI64Aux c.modes 0 = true)
    (hpFit : polysFitI64Aux
      (Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 0 0)
      (Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 1 0) 0 = true)
    (hNoOther : bucketsNoOtherAux (buildLowerBuckets c.modes) 0 0 = true) :
    let pCos := Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 0 0
    let pSin := Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 1 0
    let buckets := buildLowerBuckets c.modes
    modalI64Loop2 (unpackModes c.modes pCos pSin) buckets a0.val a1.val a2 =
      modalFastLoop2 c.modes pCos pSin buckets a0.val a1.val a2 := by
  unfold modalI64Loop2 modalFastLoop2
  split
  · rename_i hlt
    dsimp only
    rw [modalI64Loop3_eq_fast c a0 a1 ⟨a2, hlt⟩ a2 hmFit hpFit hNoOther]
    split_ifs
    · exact modalI64Loop2_eq_fast c a0 a1 (a2 + 1) hmFit hpFit hNoOther
    · rfl
  · rfl
termination_by 15 - a2

private theorem bool_ite_false_eq_true (b c : Bool) :
    ((if b = true then c else false) = true) ↔ (b = true ∧ c = true) := by
  cases b <;> simp

private theorem modalFastLoop4_unfold_hlt (modes : Array (Array Int)) (pCos pSin : Array Int)
    (buckets : Array (Array Lower.NativeKernel.SupportBucket)) (a0 a1 a2 a3 a4 : ℕ)
    (hlt : a4 < 15) :
    modalFastLoop4 modes pCos pSin buckets a0 a1 a2 a3 a4 =
      if modalFastLoop5 modes pCos pSin buckets
          (modalCounts5 modes a0 a1 a2 a3 a4).1
          (modalCounts5 modes a0 a1 a2 a3 a4).2 a4 then
        modalFastLoop4 modes pCos pSin buckets a0 a1 a2 a3 (a4 + 1)
      else false := by
  conv_lhs => unfold modalFastLoop4
  simp [hlt]

private theorem modalFastLoop4_step_iff (c : Cert)
    (pCos pSin : Array Int) (buckets : Array (Array Lower.NativeKernel.SupportBucket))
    (hpCos : pCos = Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 0 0)
    (hpSin : pSin = Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 1 0)
    (hbuckets : buckets = buildLowerBuckets c.modes)
    (a0 a1 a2 a3 : Angle) (a4 : ℕ) (hlt : a4 < 15) :
    modalFastLoop4 c.modes pCos pSin buckets a0.val a1.val a2.val a3.val a4 = true ↔
      (∀ b5 : Angle, a4 ≤ b5.val →
        Exact.Matrix.RationalLDL.check (n := 14) (reducedMat c a0 a1 a2 a3 ⟨a4, hlt⟩ b5) = true) ∧
      modalFastLoop4 c.modes pCos pSin buckets a0.val a1.val a2.val a3.val (a4 + 1) = true := by
  rw [modalFastLoop4_unfold_hlt _ _ _ _ _ _ _ _ _ hlt, bool_ite_false_eq_true]
  have h5 := modalFastLoop5_iff_aux c pCos pSin buckets hpCos hpSin hbuckets
    (modalCounts5 c.modes a0.val a1.val a2.val a3.val a4).1
    (modalCounts5 c.modes a0.val a1.val a2.val a3.val a4).2
    a0 a1 a2 a3 ⟨a4, hlt⟩
    (congrArg (fun x => (modalCounts5 c.modes a0.val a1.val a2.val a3.val x).1)
      (rfl : a4 = (⟨a4, hlt⟩ : Angle).val))
    (congrArg (fun x => (modalCounts5 c.modes a0.val a1.val a2.val a3.val x).2)
      (rfl : a4 = (⟨a4, hlt⟩ : Angle).val))
    a4
  exact and_congr_left' h5

private theorem modalFastLoop4_iff_aux (c : Cert)
    (pCos pSin : Array Int) (buckets : Array (Array Lower.NativeKernel.SupportBucket))
    (hpCos : pCos = Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 0 0)
    (hpSin : pSin = Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 1 0)
    (hbuckets : buckets = buildLowerBuckets c.modes)
    (a0 a1 a2 a3 : Angle) (a4 : ℕ) :
    modalFastLoop4 c.modes pCos pSin buckets a0.val a1.val a2.val a3.val a4 = true ↔
      ∀ b4 b5 : Angle, a4 ≤ b4.val → b4 ≤ b5 →
        Exact.Matrix.RationalLDL.check (n := 14) (reducedMat c a0 a1 a2 a3 b4 b5) = true := by
  by_cases hlt : a4 < 15
  · let fb4 : Angle := ⟨a4, hlt⟩
    rw [modalFastLoop4_step_iff c pCos pSin buckets hpCos hpSin hbuckets a0 a1 a2 a3 a4 hlt,
      modalFastLoop4_iff_aux c pCos pSin buckets hpCos hpSin hbuckets a0 a1 a2 a3 (a4 + 1)]
    constructor
    · rintro ⟨hcur, hrest⟩ b4 b5 hb4 h45
      by_cases heq : b4.val = a4
      · have : b4 = fb4 := Fin.ext heq; subst this; exact hcur b5 h45
      · exact hrest b4 b5 (by omega) h45
    · intro hall
      exact ⟨fun b5 hb5 => hall fb4 b5 le_rfl hb5, fun b4 b5 hb4 h45 => hall b4 b5 (by omega) h45⟩
  · conv_lhs => unfold modalFastLoop4
    simp only [hlt, ↓reduceIte, true_iff]
    intro b4 _ hb4; omega
termination_by 15 - a4

private theorem modalFastLoop3_iff_aux (c : Cert)
    (pCos pSin : Array Int) (buckets : Array (Array Lower.NativeKernel.SupportBucket))
    (hpCos : pCos = Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 0 0)
    (hpSin : pSin = Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 1 0)
    (hbuckets : buckets = buildLowerBuckets c.modes)
    (a0 a1 a2 : Angle) (a3 : ℕ) :
    modalFastLoop3 c.modes pCos pSin buckets a0.val a1.val a2.val a3 = true ↔
      ∀ b3 b4 b5 : Angle, a3 ≤ b3.val → b3 ≤ b4 → b4 ≤ b5 →
        Exact.Matrix.RationalLDL.check (n := 14) (reducedMat c a0 a1 a2 b3 b4 b5) = true := by
  unfold modalFastLoop3
  split
  · rename_i hlt
    let fb3 : Angle := ⟨a3, hlt⟩
    cases h4 : modalFastLoop4 c.modes pCos pSin buckets a0.val a1.val a2.val a3 a3
    · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      have ht := (modalFastLoop4_iff_aux c pCos pSin buckets hpCos hpSin hbuckets a0 a1 a2 fb3 a3).mpr
        (fun b4 b5 hb4 h45 => hall fb3 b4 b5 le_rfl hb4 h45)
      rw [h4] at ht; cases ht
    · simp only [↓reduceIte]
      have hcur := (modalFastLoop4_iff_aux c pCos pSin buckets hpCos hpSin hbuckets a0 a1 a2 fb3 a3).mp h4
      rw [modalFastLoop3_iff_aux c pCos pSin buckets hpCos hpSin hbuckets a0 a1 a2 (a3 + 1)]
      constructor
      · intro hrest b3 b4 b5 hb3 h34 h45
        by_cases heq : b3.val = a3
        · have : b3 = fb3 := Fin.ext heq; subst this; exact hcur b4 b5 h34 h45
        · exact hrest b3 b4 b5 (by omega) h34 h45
      · intro hall b3 b4 b5 hb3 h34 h45; exact hall b3 b4 b5 (by omega) h34 h45
  · rename_i hge
    simp only [true_iff]
    intro b3 _ _ hb3; omega
termination_by 15 - a3

private theorem modalFastLoop2_iff_aux (c : Cert)
    (pCos pSin : Array Int) (buckets : Array (Array Lower.NativeKernel.SupportBucket))
    (hpCos : pCos = Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 0 0)
    (hpSin : pSin = Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 1 0)
    (hbuckets : buckets = buildLowerBuckets c.modes)
    (a0 a1 : Angle) (a2 : ℕ) :
    modalFastLoop2 c.modes pCos pSin buckets a0.val a1.val a2 = true ↔
      ∀ b2 b3 b4 b5 : Angle, a2 ≤ b2.val → b2 ≤ b3 → b3 ≤ b4 → b4 ≤ b5 →
        Exact.Matrix.RationalLDL.check (n := 14) (reducedMat c a0 a1 b2 b3 b4 b5) = true := by
  unfold modalFastLoop2
  split
  · rename_i hlt
    let fb2 : Angle := ⟨a2, hlt⟩
    cases h3 : modalFastLoop3 c.modes pCos pSin buckets a0.val a1.val a2 a2
    · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      have ht := (modalFastLoop3_iff_aux c pCos pSin buckets hpCos hpSin hbuckets a0 a1 fb2 a2).mpr
        (fun b3 b4 b5 hb3 h34 h45 => hall fb2 b3 b4 b5 le_rfl hb3 h34 h45)
      rw [h3] at ht; cases ht
    · simp only [↓reduceIte]
      have hcur := (modalFastLoop3_iff_aux c pCos pSin buckets hpCos hpSin hbuckets a0 a1 fb2 a2).mp h3
      rw [modalFastLoop2_iff_aux c pCos pSin buckets hpCos hpSin hbuckets a0 a1 (a2 + 1)]
      constructor
      · intro hrest b2 b3 b4 b5 hb2 h23 h34 h45
        by_cases heq : b2.val = a2
        · have : b2 = fb2 := Fin.ext heq; subst this; exact hcur b3 b4 b5 h23 h34 h45
        · exact hrest b2 b3 b4 b5 (by omega) h23 h34 h45
      · intro hall b2 b3 b4 b5 hb2 h23 h34 h45; exact hall b2 b3 b4 b5 (by omega) h23 h34 h45
  · rename_i hge
    simp only [true_iff]
    intro b2 _ _ _ hb2; omega
termination_by 15 - a2

private theorem modalFastLoop2_iff (c : Cert) (a0 a1 : Angle) (a2 : ℕ) :
    let pCos := Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 0 0
    let pSin := Array.ofFn (n := c.polynomials.size) fun i => (c.polynomials[i]).getD 1 0
    let buckets := buildLowerBuckets c.modes
    modalFastLoop2 c.modes pCos pSin buckets a0.val a1.val a2 = true ↔
      ∀ b2 b3 b4 b5 : Angle, a2 ≤ b2.val → b2 ≤ b3 → b3 ≤ b4 → b4 ≤ b5 →
        Exact.Matrix.RationalLDL.check (n := 14) (reducedMat c a0 a1 b2 b3 b4 b5) = true :=
  modalFastLoop2_iff_aux c _ _ _ rfl rfl rfl a0 a1 a2

theorem modalPrefixCheckI64_iff (c : Cert) (a0 a1 : Angle) :
    modalPrefixCheckI64 c.modes c.polynomials a0.val a1.val = true ↔
      ∀ b2 b3 b4 b5 : Angle, a1 ≤ b2 → b2 ≤ b3 → b3 ≤ b4 → b4 ≤ b5 →
        Exact.Matrix.RationalLDL.check (n := 14) ((fun i j =>
          ((∑ m : Mode,
            (u c m * polynomialCos c (rangeCode c m).toNat
              (posCount c m (tupleSimplexIndex ![a0, a1, b2, b3, b4, b5]))
              (negCount c m (tupleSimplexIndex ![a0, a1, b2, b3, b4, b5])) +
            v c m * polynomialSin c (rangeCode c m).toNat
              (posCount c m (tupleSimplexIndex ![a0, a1, b2, b3, b4, b5]))
              (negCount c m (tupleSimplexIndex ![a0, a1, b2, b3, b4, b5])) -
            remainder c m) * frequency c m i * frequency c m j : ℤ) : ℚ) / 10^24 -
          if i = j then (1 / 10000 : ℚ) else 0) : Matrix Direction Direction ℚ) = true := by
  unfold modalPrefixCheckI64
  dsimp only
  split_ifs with hfit
  · simp only [Bool.and_eq_true] at hfit
    rw [modalI64Loop2_eq_fast c a0 a1 a1.val hfit.1.1 hfit.1.2 hfit.2]
    exact modalFastLoop2_iff c a0 a1 a1.val
  · exact modalFastLoop2_iff c a0 a1 a1.val

end DiskCovering.N23.Lower.Candidate.ModalBridge
