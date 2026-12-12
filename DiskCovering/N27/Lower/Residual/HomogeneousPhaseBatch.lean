module

public import DiskCovering.N27.Lower.Residual.MomentPhaseBatch
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.N27.Lower.NativeKernel

@[expose] public section

/-! Exact finite homogenization of a full quadratic deficit lower bound.
The constant and every linear coefficient are retained. Entrywise downward
bounds are used only on nonnegative deficit products. This is a semantic
bridge, not a stored energy-lower-bound premise in a certificate. -/
namespace DiskCovering.N27.Lower.Residual.HomogeneousPhaseBatch
open scoped BigOperators
open DiskCovering.Exact.Interval
open DiskCovering.N27.Lower.Residual.MomentPhaseBatch

structure Certificate (n : ℕ) where
  polynomial : Polynomial n
  target : ℚ
  mass : Bounds
  matrix : Fin n → Fin n → ℚ

namespace Certificate

def inverse {n : ℕ} (c : Certificate n) : Bounds := ⟨c.mass.hi⁻¹, c.mass.lo⁻¹⟩
def coefficientBounds {n : ℕ} (c : Certificate n) (i j : Fin n) : Bounds :=
  addBounds (pointBounds (c.polynomial.quadratic i j))
    (addBounds (scaleBounds c.inverse ((c.polynomial.linear i+c.polynomial.linear j)/2))
      (scaleBounds (nonnegativePowBounds c.inverse 2) (c.polynomial.constant-c.target)))
def check {n : ℕ} (c : Certificate n) : Bool := decide
  (0 < c.mass.lo ∧ 0 ≤ c.inverse.lo ∧ ∀ i j, c.matrix i j ≤ (c.coefficientBounds i j).lo)

noncomputable def actualMatrix {n : ℕ} (c : Certificate n) (D : ℝ) (i j : Fin n) : ℝ :=
  (c.polynomial.quadratic i j : ℝ)+
    (D⁻¹*(((c.polynomial.linear i : ℝ)+(c.polynomial.linear j : ℝ))/2)+
      (D⁻¹)^2*((c.polynomial.constant : ℝ)-(c.target : ℝ)))

theorem coefficient_lower {n : ℕ} (c : Certificate n) (hc : c.check=true)
    (D : ℝ) (hD : Contains c.mass D) (i j : Fin n) :
    (c.matrix i j : ℝ) ≤ c.actualMatrix D i j := by
  have hv : 0 < c.mass.lo ∧ 0 ≤ c.inverse.lo ∧
      ∀ i j, c.matrix i j ≤ (c.coefficientBounds i j).lo := of_decide_eq_true hc
  have hinv : Contains c.inverse D⁻¹ :=
    DiskCovering.Exact.Interval.inv ⟨Or.inl hv.1, le_rfl, le_rfl⟩ hD
  have hpow := nonnegativePowBounds_contains hv.2.1 hinv 2
  have hcoef := addBounds_contains (pointBounds_contains (c.polynomial.quadratic i j))
    (addBounds_contains (scaleBounds_contains hinv ((c.polynomial.linear i+c.polynomial.linear j)/2))
      (scaleBounds_contains hpow (c.polynomial.constant-c.target)))
  have hl : (c.matrix i j : ℝ) ≤ ((c.coefficientBounds i j).lo : ℝ) := by
    exact_mod_cast hv.2.2 i j
  apply hl.trans
  simpa only [actualMatrix, coefficientBounds, Rat.cast_add, Rat.cast_div,
    Rat.cast_ofNat, Rat.cast_sub] using hcoef.1

private theorem quad_outer {n : ℕ} (a b y : Fin n → ℝ) :
    Energy.Graph.GramDomination.quad (fun i j => a i*b j) y =
      (∑ i, a i*y i)*(∑ j, b j*y j) := by
  unfold Energy.Graph.GramDomination.quad
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem quad_affine {n : ℕ} (M : Fin n → Fin n → ℝ)
    (ell y : Fin n → ℝ) (constant : ℝ) :
    Energy.Graph.GramDomination.quad (fun i j => M i j+ell i+ell j+constant) y =
      Energy.Graph.GramDomination.quad M y+2*(∑ i, ell i*y i)*(∑ i, y i)+constant*(∑ i, y i)^2 := by
  have hleft : Energy.Graph.GramDomination.quad (fun i _ => ell i) y =
      (∑ i, ell i*y i)*(∑ i, y i) := by
    simpa only [mul_one, one_mul] using quad_outer ell (fun _ => 1) y
  have hright : Energy.Graph.GramDomination.quad (fun _ j => ell j) y =
      (∑ i, y i)*(∑ i, ell i*y i) := by
    simpa only [one_mul] using quad_outer (fun _ => 1) ell y
  have hconstant : Energy.Graph.GramDomination.quad (fun _ _ => constant) y =
      constant*(∑ i, y i)^2 := by
    have h := quad_outer (fun _ => constant) (fun _ => 1) y
    simp only [mul_one, one_mul, ← Finset.mul_sum] at h
    rw [h]
    ring
  have hsplit : Energy.Graph.GramDomination.quad (fun i j => M i j+ell i+ell j+constant) y =
      Energy.Graph.GramDomination.quad M y+Energy.Graph.GramDomination.quad (fun i _ => ell i) y+
      Energy.Graph.GramDomination.quad (fun _ j => ell j) y+Energy.Graph.GramDomination.quad (fun _ _ => constant) y := by
    simp only [Energy.Graph.GramDomination.quad, add_mul, Finset.sum_add_distrib]
  rw [hsplit, hleft, hright, hconstant]
  ring

private theorem polynomial_scale {n : ℕ} (p : Polynomial n) (D : ℝ) (y : Fin n → ℝ) :
    p.eval (fun i => D*y i) = (p.constant : ℝ)+
      D*(∑ i, (p.linear i : ℝ)*y i)+D^2*Energy.Graph.GramDomination.quad (fun i j => (p.quadratic i j : ℝ)) y := by
  have hlin : (∑ i, (p.linear i : ℝ)*(D*y i)) = D*(∑ i, (p.linear i : ℝ)*y i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hquad : (∑ i, ∑ j, (p.quadratic i j : ℝ)*(D*y i)*(D*y j)) =
      D^2*(∑ i, ∑ j, (p.quadratic i j : ℝ)*y i*y j) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact congrArg₂ (fun a b => (p.constant : ℝ)+a+b) hlin hquad

/-- This is the exact constant/linear/quadratic identity; no zero linear
term or stationarity hypothesis is used. -/
theorem identity {n : ℕ} (c : Certificate n) (D : ℝ) (hD : D ≠ 0)
    (y : Fin n → ℝ) (hmass : ∑ i, y i=1) :
    D^2*Energy.Graph.GramDomination.quad (c.actualMatrix D) y =
      c.polynomial.eval (fun i => D*y i)-(c.target : ℝ) := by
  have hmatrix : c.actualMatrix D = fun i j =>
      (c.polynomial.quadratic i j : ℝ)+
        D⁻¹/2*(c.polynomial.linear i : ℝ)+D⁻¹/2*(c.polynomial.linear j : ℝ)+
        (D⁻¹)^2*((c.polynomial.constant : ℝ)-(c.target : ℝ)) := by
    funext i j
    unfold actualMatrix
    ring
  rw [hmatrix, quad_affine, hmass, polynomial_scale]
  have hlin : (∑ i, (D⁻¹/2*(c.polynomial.linear i : ℝ))*y i) =
      D⁻¹/2*(∑ i, (c.polynomial.linear i : ℝ)*y i) := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [hlin]
  field_simp [hD] ; ring

/-- A checked rational homogeneous matrix is below the SAME full
polynomial at the SAME normalized deficits. All boundaries are closed. -/
theorem check_sound {n : ℕ} (c : Certificate n) (hc : c.check=true)
    (D : ℝ) (hD : Contains c.mass D) (y : Fin n → ℝ)
    (hy : ∀ i, 0 ≤ y i) (hmass : ∑ i, y i=1) :
    D^2*Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) y ≤
      c.polynomial.eval (fun i => D*y i)-(c.target : ℝ) := by
  have hpositive : 0 < D :=
    (Rat.cast_pos.mpr (of_decide_eq_true hc).1).trans_le hD.1
  have hquad : Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) y ≤
      Energy.Graph.GramDomination.quad (c.actualMatrix D) y := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (c.coefficient_lower hc D hD i j) (hy i)) (hy j)
  have hscaled := mul_le_mul_of_nonneg_left hquad (sq_nonneg D)
  rwa [c.identity D (ne_of_gt hpositive) y hmass] at hscaled

/-! ## Soundness bridge to `NativeKernel.homogeneousCheckCore` -/

private theorem rle_eq (a b : ℚ) : DiskCovering.N27.Lower.NativeKernel.rle a b = decide (a ≤ b) := by
  unfold DiskCovering.N27.Lower.NativeKernel.rle
  by_cases h : b < a
  · have h1 : ¬(a ≤ b) := not_le.mpr h
    have h2 : Rat.blt b a = true := by change decide (b < a) = true; simp [h]
    simp [h1, h2]
  · have h1 : a ≤ b := not_lt.mp h
    have h2 : Rat.blt b a = false := by change decide (b < a) = false; simp [h]
    simp [h1, h2]

private theorem rmin_eq (a b : ℚ) : DiskCovering.N27.Lower.NativeKernel.rmin a b = min a b := by
  unfold DiskCovering.N27.Lower.NativeKernel.rmin
  by_cases h : b < a
  · have h2 : Rat.blt b a = true := by change decide (b < a) = true; simp [h]
    simp [h2, min_eq_right h.le]
  · have h2 : Rat.blt b a = false := by change decide (b < a) = false; simp [h]
    simp [h2, min_eq_left (not_lt.mp h)]

private theorem rmax_eq (a b : ℚ) : DiskCovering.N27.Lower.NativeKernel.rmax a b = max a b := by
  unfold DiskCovering.N27.Lower.NativeKernel.rmax
  by_cases h : b < a
  · have h2 : Rat.blt b a = true := by change decide (b < a) = true; simp [h]
    simp [h2, max_eq_left h.le]
  · have h2 : Rat.blt b a = false := by change decide (b < a) = false; simp [h]
    simp [h2, max_eq_right (not_lt.mp h)]

private theorem rbScale_lo (a : Bounds) (q : ℚ) :
    (DiskCovering.N27.Lower.NativeKernel.rbScale ⟨a.lo, a.hi⟩ q).lo = (scaleBounds a q).lo := by
  simp only [DiskCovering.N27.Lower.NativeKernel.rbScale, DiskCovering.N27.Lower.NativeKernel.rbMul,
    DiskCovering.N27.Lower.NativeKernel.rbPoint, scaleBounds, mulBounds, pointBounds, rmin_eq]
  rfl

private theorem rbPow2_eq (a : Bounds) :
    DiskCovering.N27.Lower.NativeKernel.rbPow ⟨a.lo, a.hi⟩ 2 =
      ⟨(nonnegativePowBounds a 2).lo, (nonnegativePowBounds a 2).hi⟩ := by
  simp only [DiskCovering.N27.Lower.NativeKernel.rbPow, DiskCovering.N27.Lower.NativeKernel.rpow,
    nonnegativePowBounds]
  congr 1
  · change (1 * a.lo) * a.lo = a.lo ^ 2; ring
  · change (1 * a.hi) * a.hi = a.hi ^ 2; ring

private def flatMatrix {n : ℕ} (M : Fin n → Fin n → ℚ) : Array ℚ :=
  Array.ofFn (fun k : Fin (n * n) =>
    if hn : 0 < n then
      M ⟨k.val / n, Nat.div_lt_of_lt_mul k.isLt⟩
        ⟨k.val % n, Nat.mod_lt _ hn⟩
    else 0)

private theorem flatMatrix_get {n : ℕ} (M : Fin n → Fin n → ℚ) (i j : Fin n) :
    (flatMatrix M)[i.val * n + j.val]! = M i j := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hlt : i.val * n + j.val < n * n := by
    calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
  rw [flatMatrix, getElem!_pos _ _ (by simp [hlt]), Array.getElem_ofFn]
  simp only [hn, ↓reduceDIte]
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * n + j.val) % n = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1 <;> apply Fin.ext <;> assumption

private theorem homogeneousCheckRow_iff {n : ℕ} (c : Certificate n) (i : Fin n) (j : Nat) :
    DiskCovering.N27.Lower.NativeKernel.homogeneousCheckRow n (c.polynomial.linear i)
      (DiskCovering.N27.Lower.NativeKernel.rbScale
        (DiskCovering.N27.Lower.NativeKernel.rbPow ⟨c.mass.hi⁻¹, c.mass.lo⁻¹⟩ 2)
        (Rat.sub c.polynomial.constant c.target)).lo
      ⟨c.mass.hi⁻¹, c.mass.lo⁻¹⟩
      (Array.ofFn c.polynomial.linear)
      (flatMatrix c.polynomial.quadratic)
      (flatMatrix c.matrix) (i.val * n) j = true ↔
    ∀ k : Fin n, j ≤ k.val → c.matrix i k ≤ (c.coefficientBounds i k).lo := by
  unfold DiskCovering.N27.Lower.NativeKernel.homogeneousCheckRow
  split
  · rename_i hj
    let jf : Fin n := ⟨j, hj⟩
    have hlin : (Array.ofFn c.polynomial.linear)[j]! = c.polynomial.linear jf := by
      rw [getElem!_pos _ _ (by simp [hj]), Array.getElem_ofFn]
    have hq : (flatMatrix c.polynomial.quadratic)[i.val * n + j]! = c.polynomial.quadratic i jf :=
      flatMatrix_get c.polynomial.quadratic i jf
    have hm : (flatMatrix c.matrix)[i.val * n + j]! = c.matrix i jf :=
      flatMatrix_get c.matrix i jf
    have hbound : Rat.add (c.polynomial.quadratic i jf)
        (Rat.add (DiskCovering.N27.Lower.NativeKernel.rbScale ⟨c.mass.hi⁻¹, c.mass.lo⁻¹⟩
            (Rat.div (Rat.add (c.polynomial.linear i) (c.polynomial.linear jf))
              (DiskCovering.N27.Lower.NativeKernel.rnat 2))).lo
          (DiskCovering.N27.Lower.NativeKernel.rbScale
            (DiskCovering.N27.Lower.NativeKernel.rbPow ⟨c.mass.hi⁻¹, c.mass.lo⁻¹⟩ 2)
            (Rat.sub c.polynomial.constant c.target)).lo) =
        (c.coefficientBounds i jf).lo := by
      have h1 := rbScale_lo c.inverse ((c.polynomial.linear i + c.polynomial.linear jf) / 2)
      have h2 := rbPow2_eq c.inverse
      have h3 := rbScale_lo (nonnegativePowBounds c.inverse 2) (c.polynomial.constant - c.target)
      unfold coefficientBounds addBounds pointBounds
      unfold inverse at h1 h2 h3 ⊢
      dsimp only at h1 h2 h3 ⊢
      rw [h2]
      change c.polynomial.quadratic i jf +
        ((DiskCovering.N27.Lower.NativeKernel.rbScale ⟨c.mass.hi⁻¹, c.mass.lo⁻¹⟩
          ((c.polynomial.linear i + c.polynomial.linear jf) / 2)).lo +
         (DiskCovering.N27.Lower.NativeKernel.rbScale
          ⟨(nonnegativePowBounds ⟨c.mass.hi⁻¹, c.mass.lo⁻¹⟩ 2).lo,
           (nonnegativePowBounds ⟨c.mass.hi⁻¹, c.mass.lo⁻¹⟩ 2).hi⟩
          (c.polynomial.constant - c.target)).lo) = _
      rw [h1, h3]
    dsimp only
    rw [hlin, hq, hm, hbound, rle_eq]
    have ih := homogeneousCheckRow_iff c i (j + 1)
    split
    · rename_i hcond
      rw [ih]
      have hle0 : c.matrix i jf ≤ (c.coefficientBounds i jf).lo := of_decide_eq_true hcond
      constructor
      · intro hrest k hle
        rcases Nat.eq_or_lt_of_le hle with rfl | hgt
        · exact hle0
        · exact hrest k hgt
      · intro hall k hgt
        exact hall k (by omega)
    · rename_i hcond
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hcond (decide_eq_true (hall jf le_rfl))
  · rename_i hj
    simp only [true_iff]
    intro k hle; omega
termination_by n - j

private theorem homogeneousCheckLoop_iff {n : ℕ} (c : Certificate n) (i : Nat) :
    DiskCovering.N27.Lower.NativeKernel.homogeneousCheckLoop n
      (DiskCovering.N27.Lower.NativeKernel.rbScale
        (DiskCovering.N27.Lower.NativeKernel.rbPow ⟨c.mass.hi⁻¹, c.mass.lo⁻¹⟩ 2)
        (Rat.sub c.polynomial.constant c.target)).lo
      ⟨c.mass.hi⁻¹, c.mass.lo⁻¹⟩
      (Array.ofFn c.polynomial.linear)
      (flatMatrix c.polynomial.quadratic)
      (flatMatrix c.matrix) i = true ↔
    ∀ a : Fin n, i ≤ a.val → ∀ b : Fin n, c.matrix a b ≤ (c.coefficientBounds a b).lo := by
  unfold DiskCovering.N27.Lower.NativeKernel.homogeneousCheckLoop
  split
  · rename_i hi
    let af : Fin n := ⟨i, hi⟩
    have hlin : (Array.ofFn c.polynomial.linear)[i]! = c.polynomial.linear af := by
      rw [getElem!_pos _ _ (by simp [hi]), Array.getElem_ofFn]
    rw [hlin]
    have hrow := homogeneousCheckRow_iff c af 0
    have ih := homogeneousCheckLoop_iff c (i + 1)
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

@[no_expose, noinline] def checkFast {n : ℕ} (c : Certificate n) : Bool :=
  DiskCovering.N27.Lower.NativeKernel.homogeneousCheckCore n c.polynomial.constant
    (Array.ofFn c.polynomial.linear)
    (flatMatrix c.polynomial.quadratic)
    c.target c.mass.lo c.mass.hi
    (flatMatrix c.matrix)

theorem checkFast_eq {n : ℕ} (c : Certificate n) : c.checkFast = c.check := by
  rw [Bool.eq_iff_iff]
  unfold checkFast DiskCovering.N27.Lower.NativeKernel.homogeneousCheckCore check
  rw [decide_eq_true_eq]
  change (if !(decide (0 < c.mass.lo) && DiskCovering.N27.Lower.NativeKernel.rle 0 c.inverse.lo) then false
    else DiskCovering.N27.Lower.NativeKernel.homogeneousCheckLoop n
      (DiskCovering.N27.Lower.NativeKernel.rbScale
        (DiskCovering.N27.Lower.NativeKernel.rbPow ⟨c.mass.hi⁻¹, c.mass.lo⁻¹⟩ 2)
        (Rat.sub c.polynomial.constant c.target)).lo
      ⟨c.mass.hi⁻¹, c.mass.lo⁻¹⟩
      (Array.ofFn c.polynomial.linear)
      (flatMatrix c.polynomial.quadratic)
      (flatMatrix c.matrix) 0) = true ↔ _
  rw [rle_eq]
  by_cases h0 : 0 < c.mass.lo ∧ 0 ≤ c.inverse.lo
  · simp only [h0.1, h0.2, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, true_and]
    rw [homogeneousCheckLoop_iff]
    constructor
    · intro h a b; exact h a (Nat.zero_le _) b
    · intro h a _ b; exact h a b
  · have hf : (decide (0 < c.mass.lo) && decide (0 ≤ c.inverse.lo)) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
      exact h0 h
    simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨h1, h2, _⟩
    exact h0 ⟨h1, h2⟩

@[csimp] theorem check_csimp : @check = @checkFast := by
  funext n c
  exact (checkFast_eq c).symm

end Certificate

end DiskCovering.N27.Lower.Residual.HomogeneousPhaseBatch
