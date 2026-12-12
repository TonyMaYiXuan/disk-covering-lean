module

public import DiskCovering.N27.Lower.Residual.PhaseBatch
public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.N27.Lower.NativeKernel

@[expose] public section

/-! The original deficit-copositive endpoint: a rational positive Gram
matrix plus an entrywise nonnegative remainder with a strict diagonal
floor. This covers the old principal-block construction, including the
entrywise-positive special case. It does not assert the missing angular
minorant/homogenization theorem. -/
namespace DiskCovering.N27.Lower.Residual.CopositivePhaseBatch
open scoped BigOperators

structure Certificate (n rank : ℕ) where
  matrix : Fin n → Fin n → ℚ
  positive : Fin n → Fin n → ℚ
  gram : Energy.Graph.GramDomination.Certificate n rank
  epsilon : ℚ

namespace Certificate

def check {n r : ℕ} (c : Certificate n r) : Bool :=
  Energy.Graph.GramDomination.check c.positive c.gram &&
    decide (0 < c.epsilon ∧ ∀ i j,
      (if i=j then c.epsilon else 0) ≤ c.matrix i j-c.positive i j)

theorem check_iff {n r : ℕ} (c : Certificate n r) :
    c.check = true ↔ Energy.Graph.GramDomination.check c.positive c.gram = true ∧
      0 < c.epsilon ∧ ∀ i j,
        (if i=j then c.epsilon else 0) ≤ c.matrix i j-c.positive i j := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]

theorem quadratic_lower {n r : ℕ} (c : Certificate n r) (hc : c.check = true)
    (y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i) :
    (c.epsilon : ℝ)*(∑ i, y i^2) ≤
      Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) y := by
  have hv := c.check_iff.mp hc
  have hp := Energy.Graph.GramDomination.check_sound c.positive c.gram hv.1 y
  have hsum : (∑ i, ∑ j, (if i=j then (c.epsilon : ℝ) else 0)*y i*y j) ≤
      ∑ i, ∑ j, ((c.matrix i j : ℝ)-(c.positive i j : ℝ))*y i*y j := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have hcoef : (if i=j then (c.epsilon : ℝ) else 0) ≤
        (c.matrix i j : ℝ)-(c.positive i j : ℝ) := by
      have hq := hv.2.2 i j
      by_cases hij : i=j <;>
        simp only [hij,ite_true,ite_false] at hq ⊢ <;> exact_mod_cast hq
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (hy i)) (hy j)
  have hdiag : (∑ i, ∑ j, (if i=j then (c.epsilon : ℝ) else 0)*y i*y j) =
      (c.epsilon : ℝ)*(∑ i, y i^2) := by
    simp only [ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [Finset.mul_sum, pow_two, mul_assoc]
  rw [hdiag] at hsum
  change (c.epsilon : ℝ)*(∑ i, y i^2) ≤
    Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)-(c.positive i j : ℝ)) y at hsum
  rw [Energy.Graph.GramDomination.quad_sub] at hsum
  linarith

theorem check_sound {n r : ℕ} (c : Certificate n r) (hc : c.check = true)
    (y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i) (hmass : ∑ i, y i = 1) :
    0 < Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) y := by
  have heps : (0 : ℝ) < c.epsilon := by
    exact Rat.cast_pos.mpr (c.check_iff.mp hc).2.1
  have hex : ∃ i, y i ≠ 0 := by
    by_contra hn
    push Not at hn
    have hzero : ∑ i, y i = 0 := Finset.sum_eq_zero (fun i _ => hn i)
    linarith
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < y i := by
    rcases (hy i).eq_or_lt with he | hlt
    · exact (hi he.symm).elim
    · exact hlt
  have hsquare : 0 < ∑ j, y j^2 :=
    (sq_pos_of_pos hpos).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i))
  exact (mul_pos heps hsquare).trans_le (c.quadratic_lower hc y hy)

theorem excludes_of_same_placement_minorant {n r actualCount : ℕ}
    (c : Certificate n r) (hc : c.check = true)
    (data : Data) (hd : data.check = true) (C : Fin actualCount → Point)
    (placement : Placement actualCount) (radius target D : ℝ)
    (hp : placement.Premises data C radius) (hbound : radius^2 ≤ target)
    (y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i) (hmass : ∑ i, y i = 1) (hD : 0 < D)
    (minorant : target+D^2*Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) y ≤
      placement.energy data C) : False := by
  have hupper := DiskCovering.N27.Lower.Residual.Placement.energy_le_sq (DiskCovering.N27.Lower.Residual.Data.check_sound hd) hp
  have hstrict := mul_pos (sq_pos_of_pos hD) (c.check_sound hc y hy hmass)
  linarith

/-! ## Soundness bridge to `NativeKernel.gramCheckCore` -/

private theorem rle_eq (a b : ℚ) : DiskCovering.N27.Lower.NativeKernel.rle a b = decide (a ≤ b) := by
  unfold DiskCovering.N27.Lower.NativeKernel.rle
  by_cases h : b < a
  · have h1 : ¬(a ≤ b) := not_le.mpr h
    have h2 : Rat.blt b a = true := by change decide (b < a) = true; simp [h]
    simp [h1, h2]
  · have h1 : a ≤ b := not_lt.mp h
    have h2 : Rat.blt b a = false := by change decide (b < a) = false; simp [h]
    simp [h1, h2]

private def flatMat {m n : ℕ} (M : Fin m → Fin n → ℚ) : Array ℚ :=
  Array.ofFn (fun k : Fin (m * n) =>
    if hn : 0 < n then
      M ⟨k.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m n))⟩
        ⟨k.val % n, Nat.mod_lt _ hn⟩
    else 0)

private theorem flatMat_get {m n : ℕ} (M : Fin m → Fin n → ℚ) (i : Fin m) (j : Fin n) :
    (flatMat M)[i.val * n + j.val]! = M i j := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hlt : i.val * n + j.val < m * n := by
    calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right n i.isLt
  rw [flatMat, getElem!_pos _ _ (by simp [hlt]), Array.getElem_ofFn]
  simp only [hn, ↓reduceDIte]
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * n + j.val) % n = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1 <;> apply Fin.ext <;> assumption

private theorem gramCheckPivots_iff {r : ℕ} (pivot : Fin r → ℚ) (k : Nat) :
    DiskCovering.N27.Lower.NativeKernel.gramCheckPivots (Array.ofFn pivot) r k = true ↔
      ∀ j : Fin r, k ≤ j.val → 0 ≤ pivot j := by
  unfold DiskCovering.N27.Lower.NativeKernel.gramCheckPivots
  split
  · rename_i hk
    have hp : (Array.ofFn pivot)[k]! = pivot ⟨k, hk⟩ := by
      rw [getElem!_pos _ _ (by simp [hk]), Array.getElem_ofFn]
    rw [hp, rle_eq]
    have ih := gramCheckPivots_iff pivot (k + 1)
    split
    · rename_i hcond
      rw [ih]
      have h0 : 0 ≤ pivot ⟨k, hk⟩ := of_decide_eq_true hcond
      constructor
      · intro hrest j hle
        rcases Nat.eq_or_lt_of_le hle with rfl | hgt
        · exact h0
        · exact hrest j hgt
      · intro hall j hgt
        exact hall j (by omega)
    · rename_i hcond
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hcond (decide_eq_true (hall ⟨k, hk⟩ le_rfl))
  · rename_i hk
    simp only [true_iff]
    intro j hle; omega
termination_by r - k

private theorem gramDot_eq {n r : ℕ} (factor : Fin r → Fin n → ℚ) (pivot : Fin r → ℚ)
    (i j : Fin n) (k : Nat) (acc : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.gramDot n r (flatMat factor) (Array.ofFn pivot) i.val j.val k acc =
      acc + ∑ t : Fin r, if k ≤ t.val then pivot t * factor t i * factor t j else 0 := by
  unfold DiskCovering.N27.Lower.NativeKernel.gramDot
  split
  · rename_i hk
    let kf : Fin r := ⟨k, hk⟩
    have hfki : (flatMat factor)[k * n + i.val]! = factor kf i := flatMat_get factor kf i
    have hfkj : (flatMat factor)[k * n + j.val]! = factor kf j := flatMat_get factor kf j
    have hpiv : (Array.ofFn pivot)[k]! = pivot kf := by
      rw [getElem!_pos _ _ (by simp [hk]), Array.getElem_ofFn]
    dsimp only
    rw [hfki, hfkj, hpiv]
    have hterm : (if factor kf i == 0 then acc
        else if factor kf j == 0 then acc
        else Rat.add acc (Rat.mul (Rat.mul (pivot kf) (factor kf i)) (factor kf j))) =
        acc + pivot kf * factor kf i * factor kf j := by
      by_cases hi0 : factor kf i = 0
      · simp [hi0]
      · simp only [beq_iff_eq, hi0, ↓reduceIte]
        by_cases hj0 : factor kf j = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceIte]; rfl
    rw [hterm, gramDot_eq factor pivot i j (k + 1)]
    have hsplit : (∑ t : Fin r, if k ≤ t.val then pivot t * factor t i * factor t j else 0) =
        pivot kf * factor kf i * factor kf j +
        ∑ t : Fin r, if k + 1 ≤ t.val then pivot t * factor t i * factor t j else 0 := by
      have hfun : (fun t : Fin r => if k ≤ t.val then pivot t * factor t i * factor t j else 0) =
          fun t : Fin r =>
            (if t = kf then pivot t * factor t i * factor t j else 0) +
            (if k + 1 ≤ t.val then pivot t * factor t i * factor t j else 0) := by
        funext t
        by_cases ht : t = kf
        · subst ht; simp [kf]
        · have hne : t.val ≠ k := fun h => ht (Fin.ext h)
          by_cases hle : k ≤ t.val
          · simp [ht, hle, show k + 1 ≤ t.val by omega]
          · simp [ht, hle, show ¬(k + 1 ≤ t.val) by omega]
      rw [hfun, Finset.sum_add_distrib]
      simp
    rw [hsplit, add_assoc]
  · rename_i hk
    have hzero : (∑ t : Fin r, if k ≤ t.val then pivot t * factor t i * factor t j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have : ¬(k ≤ t.val) := by omega
      simp [this]
    rw [hzero, add_zero]
termination_by r - k

private theorem gramCheckRow_iff {n r : ℕ} (A : Fin n → Fin n → ℚ)
    (cert : Energy.Graph.GramDomination.Certificate n r) (i : Fin n) (j : Nat) :
    DiskCovering.N27.Lower.NativeKernel.gramCheckRow n r (flatMat A) (flatMat cert.factor)
      (Array.ofFn cert.pivot) i.val j = true ↔
    ∀ k : Fin n, j ≤ k.val →
      A i k = ∑ t, cert.pivot t * cert.factor t i * cert.factor t k := by
  unfold DiskCovering.N27.Lower.NativeKernel.gramCheckRow
  split
  · rename_i hj
    let jf : Fin n := ⟨j, hj⟩
    rw [gramDot_eq cert.factor cert.pivot i jf 0 0, flatMat_get A i jf]
    simp only [Nat.zero_le, ↓reduceIte, zero_add]
    have ih := gramCheckRow_iff A cert i (j + 1)
    split
    · rename_i hcond
      have heq : A i jf = ∑ t, cert.pivot t * cert.factor t i * cert.factor t jf :=
        (beq_iff_eq.mp hcond).symm
      rw [ih]
      constructor
      · intro hrest k hle
        rcases Nat.eq_or_lt_of_le hle with rfl | hgt
        · exact heq
        · exact hrest k hgt
      · intro hall k hgt
        exact hall k (by omega)
    · rename_i hcond
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hcond (beq_iff_eq.mpr (hall jf le_rfl).symm)
  · rename_i hj
    simp only [true_iff]
    intro k hle; omega
termination_by n - j

private theorem gramCheckLoop_iff {n r : ℕ} (A : Fin n → Fin n → ℚ)
    (cert : Energy.Graph.GramDomination.Certificate n r) (i : Nat) :
    DiskCovering.N27.Lower.NativeKernel.gramCheckLoop n r (flatMat A) (flatMat cert.factor)
      (Array.ofFn cert.pivot) i = true ↔
    ∀ a : Fin n, i ≤ a.val → ∀ b : Fin n,
      A a b = ∑ t, cert.pivot t * cert.factor t a * cert.factor t b := by
  unfold DiskCovering.N27.Lower.NativeKernel.gramCheckLoop
  split
  · rename_i hi
    let af : Fin n := ⟨i, hi⟩
    have hrow := gramCheckRow_iff A cert af 0
    have ih := gramCheckLoop_iff A cert (i + 1)
    split
    · rename_i hcond
      rw [ih]
      constructor
      · intro hrest a hle b
        rcases Nat.eq_or_lt_of_le hle with rfl | hgt
        · exact hrow.mp hcond b (Nat.zero_le _)
        · exact hrest a hgt b
      · intro hall a hgt b
        exact hall a (by omega) b
    · rename_i hcond
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hcond (hrow.mpr (fun b _ => hall af le_rfl b))
  · rename_i hi
    simp only [true_iff]
    intro a hle; omega
termination_by n - i

@[no_expose, noinline] def checkFast {n r : ℕ} (c : Certificate n r) : Bool :=
  let posMat := flatMat c.positive
  DiskCovering.N27.Lower.NativeKernel.gramCheckCore n r posMat (flatMat c.gram.factor)
      (Array.ofFn c.gram.pivot) &&
    decide (0 < c.epsilon ∧ ∀ i j,
      (if i = j then c.epsilon else 0) ≤ c.matrix i j - c.positive i j)

theorem checkFast_eq {n r : ℕ} (c : Certificate n r) : c.checkFast = c.check := by
  unfold checkFast check
  dsimp only
  congr 1
  rw [Bool.eq_iff_iff]
  unfold DiskCovering.N27.Lower.NativeKernel.gramCheckCore Energy.Graph.GramDomination.check
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    gramCheckPivots_iff, gramCheckLoop_iff]
  constructor
  · rintro ⟨hp, hf⟩
    exact ⟨fun a b => hf a (Nat.zero_le _) b, fun k => hp k (Nat.zero_le _)⟩
  · rintro ⟨hf, hp⟩
    exact ⟨fun k _ => hp k, fun a _ b => hf a b⟩

@[csimp] theorem check_csimp : @check = @checkFast := by
  funext n r c
  exact (checkFast_eq c).symm

end Certificate

end DiskCovering.N27.Lower.Residual.CopositivePhaseBatch
