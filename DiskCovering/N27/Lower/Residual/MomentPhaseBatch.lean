module

public import DiskCovering.N27.Lower.Residual.PhaseBatch
public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.N27.Lower.NativeKernel

@[expose] public section

/-! The rational moment LP used by the original B17 prefix and six wheels.
Rows are actual nonnegative products or squares on a capped simplex. Every
residual coefficient is paid on its whole interval; no floating optimizer
or sampled angle is accepted. The separate angular-minorant obligation is
stated explicitly below and is not inferred from a source key. -/
namespace DiskCovering.N27.Lower.Residual.MomentPhaseBatch
open scoped BigOperators

structure Affine (n : ℕ) where
  constant : ℚ
  linear : Fin n → ℚ

structure Polynomial (n : ℕ) where
  constant : ℚ
  linear : Fin n → ℚ
  quadratic : Fin n → Fin n → ℚ

namespace Affine

noncomputable def eval {n : ℕ} (a : Affine n) (y : Fin n → ℝ) : ℝ :=
  (a.constant : ℝ) + ∑ i, (a.linear i : ℝ)*y i

def one (n : ℕ) : Affine n := ⟨1, fun _ => 0⟩
def coordinate {n : ℕ} (i : Fin n) : Affine n := ⟨0, fun j => if j=i then 1 else 0⟩
def complement {n : ℕ} (H : ℚ) (i : Fin n) : Affine n :=
  ⟨H, fun j => if j=i then -1 else 0⟩
def mass (n : ℕ) : Affine n := ⟨-1, fun _ => 1⟩

theorem eval_one {n : ℕ} (y : Fin n → ℝ) : (one n).eval y = 1 := by
  simp [eval, one]
theorem eval_coordinate {n : ℕ} (i : Fin n) (y : Fin n → ℝ) :
    (coordinate i).eval y = y i := by
  simp [eval, coordinate, apply_ite, ite_mul]
theorem eval_complement {n : ℕ} (H : ℚ) (i : Fin n) (y : Fin n → ℝ) :
    (complement H i).eval y = (H : ℝ)-y i := by
  simp [eval, complement, sub_eq_add_neg, apply_ite, ite_mul]
theorem eval_mass {n : ℕ} (y : Fin n → ℝ) :
    (mass n).eval y = (∑ i, y i)-1 := by
  simp only [eval, mass, Rat.cast_neg, Rat.cast_one, one_mul]
  ring
end Affine

namespace Polynomial

noncomputable def eval {n : ℕ} (p : Polynomial n) (y : Fin n → ℝ) : ℝ :=
  (p.constant : ℝ) + (∑ i, (p.linear i : ℝ)*y i) +
    ∑ i, ∑ j, (p.quadratic i j : ℝ)*y i*y j

def product {n : ℕ} (a b : Affine n) : Polynomial n where
  constant := a.constant*b.constant
  linear := fun i => a.constant*b.linear i+b.constant*a.linear i
  quadratic := fun i j => a.linear i*b.linear j

def matrix {n : ℕ} (A : Fin n → Fin n → ℚ) : Polynomial n := ⟨0, fun _ => 0, A⟩
def sub {n : ℕ} (p q : Polynomial n) : Polynomial n :=
  ⟨p.constant-q.constant, fun i => p.linear i-q.linear i,
    fun i j => p.quadratic i j-q.quadratic i j⟩
def weightedSum {n r : ℕ} (w : Fin r → ℚ) (p : Fin r → Polynomial n) : Polynomial n :=
  ⟨∑ k, w k*(p k).constant, fun i => ∑ k, w k*(p k).linear i,
    fun i j => ∑ k, w k*(p k).quadratic i j⟩

/-- Antisymmetric coefficients cancel at the same physical vector y. -/
def symmetrize {n : ℕ} (p : Polynomial n) : Polynomial n :=
  { p with quadratic := fun i j => (p.quadratic i j+p.quadratic j i)/2 }

theorem eval_product {n : ℕ} (a b : Affine n) (y : Fin n → ℝ) :
    (product a b).eval y = a.eval y*b.eval y := by
  have hquad : (∑ i, ∑ j, (a.linear i : ℝ)*(b.linear j : ℝ)*y i*y j) =
      (∑ i, (a.linear i : ℝ)*y i)*(∑ j, (b.linear j : ℝ)*y j) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hlin : (∑ i, ((a.constant : ℝ)*(b.linear i : ℝ)+
      (b.constant : ℝ)*(a.linear i : ℝ))*y i) =
      (a.constant : ℝ)*(∑ i, (b.linear i : ℝ)*y i)+
      (b.constant : ℝ)*(∑ i, (a.linear i : ℝ)*y i) := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  simp only [eval, product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.eval, Rat.cast_mul, Rat.cast_add]
  rw [hlin, hquad]
  ring

theorem eval_sub {n : ℕ} (p q : Polynomial n) (y : Fin n → ℝ) :
    (p.sub q).eval y = p.eval y-q.eval y := by
  simp only [eval, sub, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  ring

theorem eval_weightedSum {n r : ℕ} (w : Fin r → ℚ)
    (p : Fin r → Polynomial n) (y : Fin n → ℝ) :
    (weightedSum w p).eval y = ∑ k, (w k : ℝ)*(p k).eval y := by
  simp only [eval, weightedSum, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul,
    mul_add, Finset.sum_add_distrib]
  have hlin : (∑ i, ∑ k, (w k : ℝ)*((p k).linear i : ℝ)*y i) =
      ∑ k, (w k : ℝ)*(∑ i, ((p k).linear i : ℝ)*y i) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, mul_assoc]
  have hquad : (∑ i, ∑ j, ∑ k, (w k : ℝ)*((p k).quadratic i j : ℝ)*y i*y j) =
      ∑ k, (w k : ℝ)*(∑ i, ∑ j, ((p k).quadratic i j : ℝ)*y i*y j) := by
    calc
      _ = ∑ i, ∑ k, ∑ j, (w k : ℝ)*((p k).quadratic i j : ℝ)*y i*y j := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, (w k : ℝ)*((p k).quadratic i j : ℝ)*y i*y j := Finset.sum_comm
      _ = _ := by simp only [Finset.mul_sum, mul_assoc]
  rw [hlin, hquad]

theorem eval_symmetrize {n : ℕ} (p : Polynomial n) (y : Fin n → ℝ) :
    p.symmetrize.eval y = p.eval y := by
  have hswap : (∑ i, ∑ j, (p.quadratic j i : ℝ)*y i*y j) =
      ∑ i, ∑ j, (p.quadratic i j : ℝ)*y i*y j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [eval, symmetrize, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat,
    add_div, add_mul, Finset.sum_add_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hswap]
  ring

def lower {n : ℕ} (p : Polynomial n) (H : ℚ) : ℚ :=
  p.constant + (∑ i, min 0 (p.linear i*H)) +
    ∑ i, ∑ j, min 0 (p.quadratic i j*H^2)

private theorem coefficient_lower (a T x : ℝ) (hx : 0 ≤ x) (hxT : x ≤ T) :
    min 0 (a*T) ≤ a*x := by
  by_cases ha : 0 ≤ a
  · exact (min_le_left _ _).trans (mul_nonneg ha hx)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hxT (le_of_not_ge ha))

theorem lower_sound {n : ℕ} (p : Polynomial n) (H : ℚ) (y : Fin n → ℝ)
    (hH : 0 ≤ H) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ (H : ℝ)) :
    (p.lower H : ℝ) ≤ p.eval y := by
  have hHR : (0 : ℝ) ≤ H := Rat.cast_nonneg.mpr hH
  have hlin : (∑ i, ((min 0 (p.linear i*H) : ℚ) : ℝ)) ≤
      ∑ i, (p.linear i : ℝ)*y i := by
    apply Finset.sum_le_sum
    intro i _
    simpa only [Rat.cast_min, Rat.cast_zero, Rat.cast_mul] using
      coefficient_lower (p.linear i : ℝ) (H : ℝ) (y i) (hy i).1 (hy i).2
  have hquad : (∑ i, ∑ j, ((min 0 (p.quadratic i j*H^2) : ℚ) : ℝ)) ≤
      ∑ i, ∑ j, (p.quadratic i j : ℝ)*y i*y j := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have hprod : y i*y j ≤ (H : ℝ)^2 := by
      simpa only [pow_two] using mul_le_mul (hy i).2 (hy j).2 (hy j).1 hHR
    simpa only [Rat.cast_min, Rat.cast_zero, Rat.cast_mul, Rat.cast_pow, mul_assoc] using
      coefficient_lower (p.quadratic i j : ℝ) ((H : ℝ)^2) (y i*y j)
        (mul_nonneg (hy i).1 (hy j).1) hprod
  simpa only [lower, eval, Rat.cast_add, Rat.cast_sum] using
    add_le_add (add_le_add (le_refl (p.constant : ℝ)) hlin) hquad
end Polynomial

inductive Row (n paths : ℕ) where
  | coordinate (i : Fin n)
  | complement (i : Fin n)
  | product (i j : Fin n)
  | leftCap (i j : Fin n)
  | rightCap (i j : Fin n)
  | bothCaps (i j : Fin n)
  | square (a : Affine n)
  | path (p : Fin paths)
  | pathProduct (p : Fin paths) (i : Fin n)
  | pathComplement (p : Fin paths) (i : Fin n)

namespace Row
def pathIndex {n paths : ℕ} : Row n paths → Option (Fin paths)
  | .path p => some p
  | .pathProduct p _ => some p
  | .pathComplement p _ => some p
  | _ => none

def polynomial {n paths : ℕ} (H : ℚ) (path : Fin paths → Affine n) : Row n paths → Polynomial n
  | .coordinate i => .product (.coordinate i) (.one n)
  | .complement i => .product (.complement H i) (.one n)
  | .product i j => .product (.coordinate i) (.coordinate j)
  | .leftCap i j => .product (.coordinate i) (.complement H j)
  | .rightCap i j => .product (.coordinate j) (.complement H i)
  | .bothCaps i j => .product (.complement H i) (.complement H j)
  | .square a => .product a a
  | .path p => .product (path p) (.one n)
  | .pathProduct p i => .product (path p) (.coordinate i)
  | .pathComplement p i => .product (path p) (.complement H i)

theorem polynomial_nonnegative {n paths : ℕ} (H : ℚ) (path : Fin paths → Affine n)
    (r : Row n paths) (y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ (H : ℝ))
    (hp : ∀ p, r.pathIndex = some p → 0 ≤ (path p).eval y) :
    0 ≤ (r.polynomial H path).eval y := by
  have hcap (i : Fin n) : 0 ≤ (H : ℝ)-y i := sub_nonneg.mpr (hy i).2
  cases r with
  | coordinate i => simpa [polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.eval_product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.eval_coordinate, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.eval_one] using (hy i).1
  | complement i => simpa [polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.eval_product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.eval_complement, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.eval_one] using hcap i
  | product i j => simpa [polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.eval_product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.eval_coordinate] using mul_nonneg (hy i).1 (hy j).1
  | leftCap i j => simpa [polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.eval_product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.eval_coordinate, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.eval_complement] using mul_nonneg (hy i).1 (hcap j)
  | rightCap i j => simpa [polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.eval_product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.eval_coordinate, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.eval_complement] using mul_nonneg (hy j).1 (hcap i)
  | bothCaps i j => simpa [polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.eval_product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.eval_complement] using mul_nonneg (hcap i) (hcap j)
  | square a => simpa only [polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.eval_product, ← pow_two] using sq_nonneg (a.eval y)
  | path p => simpa [polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.eval_product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.eval_one] using hp p rfl
  | pathProduct p i => simpa [polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.eval_product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.eval_coordinate] using mul_nonneg (hp p rfl) (hy i).1
  | pathComplement p i => simpa [polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.eval_product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.eval_complement] using mul_nonneg (hp p rfl) (hcap i)
end Row

def equality {n : ℕ} (i : Fin (n+1)) : Polynomial n :=
  Fin.cases (Polynomial.product (Affine.mass n) (Affine.one n))
    (fun j => Polynomial.product (Affine.coordinate j) (Affine.mass n)) i

theorem equality_zero {n : ℕ} (i : Fin (n+1)) (y : Fin n → ℝ) (hy : ∑ j, y j = 1) :
    (equality i).eval y = 0 := by
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [equality, Polynomial.eval_product, Affine.eval_mass, hy]

structure Certificate (n paths rows : ℕ) where
  matrix : Fin n → Fin n → ℚ
  cap : ℚ
  path : Fin paths → Affine n
  row : Fin rows → Row n paths
  price : Fin rows → ℚ
  equalityPrice : Fin (n+1) → ℚ

namespace Certificate

def residue {n p r : ℕ} (c : Certificate n p r) : Polynomial n :=
  ((DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.matrix c.matrix).sub
    (DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.weightedSum c.price (fun i => (c.row i).polynomial c.cap c.path))).sub
      (DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.weightedSum c.equalityPrice equality)
def lower {n p r : ℕ} (c : Certificate n p r) : ℚ := c.residue.symmetrize.lower c.cap
def check {n p r : ℕ} (c : Certificate n p r) : Bool :=
  decide ((∀ i, 0 ≤ c.price i) ∧ 0 ≤ c.cap ∧ 0 < c.lower)

/-- `priced_free` maps need exactly these original positive-price paths.
Every original zero-price row is retained in the data and contributes zero. -/
def ActivePath {n p r : ℕ} (c : Certificate n p r) (path : Fin p) : Prop :=
  ∃ i, 0 < c.price i ∧ (c.row i).pathIndex = some path

noncomputable def Domain {n p r : ℕ} (c : Certificate n p r) (y : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ y i ∧ y i ≤ (c.cap : ℝ)) ∧ (∑ i, y i = 1) ∧
    ∀ i, c.ActivePath i → 0 ≤ (c.path i).eval y

/-- The full original LP, including every equality price and residual,
gives a strict bound over the entire closed capped simplex. -/
theorem check_sound {n p r : ℕ} (c : Certificate n p r) (hc : c.check = true)
    (y : Fin n → ℝ) (hy : c.Domain y) :
    0 < Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) y := by
  have hv : (∀ i, 0 ≤ c.price i) ∧ 0 ≤ c.cap ∧ 0 < c.lower := of_decide_eq_true hc
  have hpositive : 0 ≤ ∑ i, (c.price i : ℝ)*((c.row i).polynomial c.cap c.path).eval y := by
    apply Finset.sum_nonneg
    intro i _
    by_cases hz : c.price i = 0
    · simp only [hz, Rat.cast_zero, zero_mul, le_refl]
    · have hprice : 0 < c.price i := by
        rcases (hv.1 i).eq_or_lt with he | hlt
        · exact (hz he.symm).elim
        · exact hlt
      apply mul_nonneg (Rat.cast_nonneg.mpr (hv.1 i))
      apply DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial_nonnegative c.cap c.path (c.row i) y hy.1
      intro path hpath
      exact hy.2.2 path ⟨i, hprice, hpath⟩
  have hequality : (∑ i, (c.equalityPrice i : ℝ)*(equality i).eval y) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [equality_zero i y hy.2.1, mul_zero]
  have hr := DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.lower_sound c.residue.symmetrize c.cap y hv.2.1 hy.1
  rw [DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.eval_symmetrize] at hr
  simp only [residue, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.eval_sub, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.eval_weightedSum, hequality, sub_zero] at hr
  have hstrict : (0 : ℝ) < c.lower := Rat.cast_pos.mpr hv.2.2
  have hmatrix : (DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.matrix c.matrix).eval y =
      Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) y := by
    simp [DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.eval, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.matrix, Energy.Graph.GramDomination.quad]
  rw [hmatrix] at hr
  change (c.lower : ℝ) ≤ _ at hr
  linarith

/-- A real positive deficit mass cannot erase the strict LP margin. -/
theorem scaled_positive {n p r : ℕ} (c : Certificate n p r) (hc : c.check = true)
    (y : Fin n → ℝ) (hy : c.Domain y) (D : ℝ) (hD : 0 < D) :
    0 < D^2*Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) y :=
  mul_pos (sq_pos_of_pos hD) (c.check_sound hc y hy)

/-- A same-placement consumer of the LP. The hypothesis `minorant` is
exactly the remaining angle-reference, scalar remainder and homogenization
bridge; it is NOT supplied by the LP checker and is never silently assumed. -/
theorem excludes_of_same_placement_minorant {n p r actualCount : ℕ}
    (c : Certificate n p r) (hc : c.check = true)
    (data : Data) (hd : data.check = true) (C : Fin actualCount → Point)
    (placement : Placement actualCount) (radius target D : ℝ)
    (hp : placement.Premises data C radius) (hbound : radius^2 ≤ target)
    (y : Fin n → ℝ) (hy : c.Domain y) (hD : 0 < D)
    (minorant : target+D^2*Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) y ≤
      placement.energy data C) : False := by
  have hupper := DiskCovering.N27.Lower.Residual.Placement.energy_le_sq (DiskCovering.N27.Lower.Residual.Data.check_sound hd) hp
  have hstrict := c.scaled_positive hc y hy D hD
  linarith

/-! ## Soundness bridge to `NativeKernel.momentCheckCore` -/

private theorem rle_eq (a b : ℚ) : DiskCovering.N27.Lower.NativeKernel.rle a b = decide (a ≤ b) := by
  unfold DiskCovering.N27.Lower.NativeKernel.rle
  by_cases h : b < a
  · have h1 : ¬(a ≤ b) := not_le.mpr h
    have h2 : Rat.blt b a = true := by change decide (b < a) = true; simp [h]
    simp [h1, h2]
  · have h1 : a ≤ b := not_lt.mp h
    have h2 : Rat.blt b a = false := by change decide (b < a) = false; simp [h]
    simp [h1, h2]

private theorem rlt_eq (a b : ℚ) : DiskCovering.N27.Lower.NativeKernel.rlt a b = decide (a < b) := rfl

private def flatMat {n : ℕ} (M : Fin n → Fin n → ℚ) : Array ℚ :=
  Array.ofFn (fun k : Fin (n * n) =>
    if hn : 0 < n then
      M ⟨k.val / n, Nat.div_lt_of_lt_mul k.isLt⟩
        ⟨k.val % n, Nat.mod_lt _ hn⟩
    else 0)

private theorem flatMat_size {n : ℕ} (M : Fin n → Fin n → ℚ) : (flatMat M).size = n * n := by
  simp [flatMat]

private theorem flatMat_get {n : ℕ} (M : Fin n → Fin n → ℚ) (i j : Fin n) :
    (flatMat M)[i.val * n + j.val]! = M i j := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hlt : i.val * n + j.val < n * n := by
    calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
  rw [flatMat, getElem!_pos _ _ (by simp [hlt]), Array.getElem_ofFn]
  simp only [hn, ↓reduceDIte]
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * n + j.val) % n = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1 <;> apply Fin.ext <;> assumption

private theorem array_set_get {α : Type} [Inhabited α] (arr : Array α) (idx k : Nat)
    (v : α) (hk : k < arr.size) :
    (arr.set! idx v)[k]! = if idx = k then v else arr[k]! := by
  rw [Array.set!_eq_setIfInBounds]
  have hk' : k < (arr.setIfInBounds idx v).size := by simp [hk]
  rw [getElem!_pos (arr.setIfInBounds idx v) k hk', getElem!_pos arr k hk,
    Array.getElem_setIfInBounds]

private theorem idx_lt {n : ℕ} (i j : Fin n) : i.val * n + j.val < n * n := by
  calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
    _ = (i.val + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right n i.isLt

private theorem idx_eq_iff {n : ℕ} (i1 j1 i2 j2 : Fin n) :
    i1.val * n + j1.val = i2.val * n + j2.val ↔ i1 = i2 ∧ j1 = j2 := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i1.isLt
  constructor
  · intro h
    have hdiv : (i1.val * n + j1.val) / n = (i2.val * n + j2.val) / n := congrArg (· / n) h
    have hmod : (i1.val * n + j1.val) % n = (i2.val * n + j2.val) % n := congrArg (· % n) h
    rw [Nat.mul_comm i1.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j1.isLt, Nat.add_zero,
        Nat.mul_comm i2.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j2.isLt, Nat.add_zero] at hdiv
    rw [Nat.mul_comm i1.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j1.isLt,
        Nat.mul_comm i2.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j2.isLt] at hmod
    exact ⟨Fin.ext hdiv, Fin.ext hmod⟩
  · rintro ⟨rfl, rfl⟩; rfl

private def compileAffine {n : ℕ} (a : Affine n) : DiskCovering.N27.Lower.NativeKernel.NativeAffine :=
  ⟨a.constant, Array.ofFn a.linear⟩

private def compileRow {n p : ℕ} : Row n p → DiskCovering.N27.Lower.NativeKernel.NativeRow
  | .coordinate i => .coordinate i.val
  | .complement i => .complement i.val
  | .product i j => .product i.val j.val
  | .leftCap i j => .leftCap i.val j.val
  | .rightCap i j => .rightCap i.val j.val
  | .bothCaps i j => .bothCaps i.val j.val
  | .square a => .square (compileAffine a)
  | .path q => .path q.val
  | .pathProduct q i => .pathProduct q.val i.val
  | .pathComplement q i => .pathComplement q.val i.val

private theorem momentSubSquareRow_spec {n : ℕ} (wai : ℚ) (a : Affine n) (i : Fin n) (j : Nat)
    (quad : Array ℚ) (hq : quad.size = n * n) :
    let q' := DiskCovering.N27.Lower.NativeKernel.momentSubSquareRow n wai (Array.ofFn a.linear)
      (i.val * n) j quad
    q'.size = n * n ∧
    ∀ r c : Fin n, q'[r.val * n + c.val]! =
      quad[r.val * n + c.val]! - (if r = i ∧ j ≤ c.val then wai * a.linear c else 0) := by
  unfold DiskCovering.N27.Lower.NativeKernel.momentSubSquareRow
  split
  · rename_i hj
    let jf : Fin n := ⟨j, hj⟩
    have haj : (Array.ofFn a.linear)[j]! = a.linear jf := by
      rw [getElem!_pos _ _ (by simp [hj]), Array.getElem_ofFn]
    dsimp only
    rw [haj]
    have hq1 : (if a.linear jf == 0 then quad
        else quad.set! (i.val * n + j) (Rat.sub quad[i.val * n + j]! (Rat.mul wai (a.linear jf)))).size = n * n := by
      split <;> simp [hq]
    have ih := momentSubSquareRow_spec wai a i (j + 1) _ hq1
    refine ⟨ih.1, fun r c => ?_⟩
    rw [ih.2 r c]
    have hstep :
        (if a.linear jf == 0 then quad
         else quad.set! (i.val * n + j) (Rat.sub quad[i.val * n + j]! (Rat.mul wai (a.linear jf))))[r.val * n + c.val]! =
        quad[r.val * n + c.val]! - (if r = i ∧ c = jf then wai * a.linear jf else 0) := by
      by_cases hz : a.linear jf = 0
      · simp [hz]
      · simp only [beq_iff_eq, hz, ↓reduceIte]
        rw [array_set_get quad (i.val * n + j) (r.val * n + c.val) _ (by rw [hq]; exact idx_lt r c)]
        by_cases hrc : r = i ∧ c = jf
        · rcases hrc with ⟨rfl, rfl⟩
          simp [jf]; rfl
        · have hne : i.val * n + j ≠ r.val * n + c.val := by
            intro h
            have h' := (idx_eq_iff i jf r c).mp h
            exact hrc ⟨h'.1.symm, h'.2.symm⟩
          simp [hne, hrc]
    rw [hstep]
    by_cases hr : r = i
    · subst hr
      by_cases hc : c = jf
      · subst hc; simp [jf]
      · have hne : c.val ≠ j := fun h => hc (Fin.ext h)
        by_cases hle : j ≤ c.val
        · simp [hc, hle, show j + 1 ≤ c.val by omega]
        · simp [hc, hle, show ¬(j + 1 ≤ c.val) by omega]
    · simp [hr]
  · rename_i hj
    refine ⟨hq, fun r c => ?_⟩
    have hle : ¬(j ≤ c.val) := by omega
    simp [hle]
termination_by n - j

private theorem momentSubSquare_spec {n : ℕ} (w w2ac : ℚ) (a : Affine n) (i : Nat)
    (lin quad : Array ℚ) (hl : lin.size = n) (hq : quad.size = n * n) :
    let res := DiskCovering.N27.Lower.NativeKernel.momentSubSquare n w w2ac (Array.ofFn a.linear) i lin quad
    res.1.size = n ∧ res.2.size = n * n ∧
    (∀ r : Fin n, res.1[r.val]! = lin[r.val]! - (if i ≤ r.val then w2ac * a.linear r else 0)) ∧
    (∀ r c : Fin n, res.2[r.val * n + c.val]! =
      quad[r.val * n + c.val]! - (if i ≤ r.val then w * a.linear r * a.linear c else 0)) := by
  unfold DiskCovering.N27.Lower.NativeKernel.momentSubSquare
  split
  · rename_i hi
    let if_ : Fin n := ⟨i, hi⟩
    have hai : (Array.ofFn a.linear)[i]! = a.linear if_ := by
      rw [getElem!_pos _ _ (by simp [hi]), Array.getElem_ofFn]
    dsimp only
    rw [hai]
    by_cases hz : a.linear if_ = 0
    · simp only [beq_iff_eq, hz, ↓reduceIte]
      have ih := momentSubSquare_spec w w2ac a (i + 1) lin quad hl hq
      refine ⟨ih.1, ih.2.1, fun r => ?_, fun r c => ?_⟩
      · rw [ih.2.2.1 r]
        by_cases hr : r = if_
        · subst hr; simp [if_, hz]
        · have hne : r.val ≠ i := fun h => hr (Fin.ext h)
          by_cases hle : i ≤ r.val
          · simp [hle, show i + 1 ≤ r.val by omega]
          · simp [hle, show ¬(i + 1 ≤ r.val) by omega]
      · rw [ih.2.2.2 r c]
        by_cases hr : r = if_
        · subst hr; simp [if_, hz]
        · have hne : r.val ≠ i := fun h => hr (Fin.ext h)
          by_cases hle : i ≤ r.val
          · simp [hle, show i + 1 ≤ r.val by omega]
          · simp [hle, show ¬(i + 1 ≤ r.val) by omega]
    · simp only [beq_iff_eq, hz, ↓reduceIte]
      have hl1 : (lin.set! i (Rat.sub lin[i]! (Rat.mul w2ac (a.linear if_)))).size = n := by
        simp [hl]
      have hrow := momentSubSquareRow_spec (Rat.mul w (a.linear if_)) a if_ 0 quad hq
      have ih := momentSubSquare_spec w w2ac a (i + 1) _ _ hl1 hrow.1
      refine ⟨ih.1, ih.2.1, fun r => ?_, fun r c => ?_⟩
      · rw [ih.2.2.1 r, array_set_get lin i r.val _ (by rw [hl]; exact r.isLt)]
        by_cases hr : r = if_
        · subst hr; simp [if_]; rfl
        · have hne : i ≠ r.val := fun h => hr (Fin.ext h.symm)
          by_cases hle : i ≤ r.val
          · simp [hne, hle, show i + 1 ≤ r.val by omega]
          · simp [hne, hle, show ¬(i + 1 ≤ r.val) by omega]
      · rw [ih.2.2.2 r c, hrow.2 r c]
        by_cases hr : r = if_
        · subst hr
          simp only [if_, le_rfl, ↓reduceIte, Nat.zero_le, true_and,
            show ¬(i + 1 ≤ i) by omega, sub_zero]
          rfl
        · have hne : r.val ≠ i := fun h => hr (Fin.ext h)
          by_cases hle : i ≤ r.val
          · simp [hr, hle, show i + 1 ≤ r.val by omega]
          · simp [hr, hle, show ¬(i + 1 ≤ r.val) by omega]
  · rename_i hi
    refine ⟨hl, hq, fun r => ?_, fun r c => ?_⟩
    · have : ¬(i ≤ r.val) := by omega
      simp [this]
    · have : ¬(i ≤ r.val) := by omega
      simp [this]
termination_by n - i

private theorem momentSubPathLin_spec {n : ℕ} (w : ℚ) (a : Affine n) (i : Nat)
    (lin : Array ℚ) (hl : lin.size = n) :
    let l' := DiskCovering.N27.Lower.NativeKernel.momentSubPathLin n w (Array.ofFn a.linear) i lin
    l'.size = n ∧
    ∀ r : Fin n, l'[r.val]! = lin[r.val]! - (if i ≤ r.val then w * a.linear r else 0) := by
  unfold DiskCovering.N27.Lower.NativeKernel.momentSubPathLin
  split
  · rename_i hi
    let if_ : Fin n := ⟨i, hi⟩
    have hai : (Array.ofFn a.linear)[i]! = a.linear if_ := by
      rw [getElem!_pos _ _ (by simp [hi]), Array.getElem_ofFn]
    dsimp only
    rw [hai]
    have hl1 : (if a.linear if_ == 0 then lin
        else lin.set! i (Rat.sub lin[i]! (Rat.mul w (a.linear if_)))).size = n := by
      split <;> simp [hl]
    have ih := momentSubPathLin_spec w a (i + 1) _ hl1
    refine ⟨ih.1, fun r => ?_⟩
    rw [ih.2 r]
    by_cases hr : r = if_
    · subst hr
      by_cases hz : a.linear if_ = 0
      · simp [if_, hz]
      · simp only [beq_iff_eq, hz, ↓reduceIte, if_, array_set_get lin i i _ (by rw [hl]; exact hi),
          show ¬(i + 1 ≤ i) by omega, sub_zero, le_rfl]
        rfl
    · have hne : i ≠ r.val := fun h => hr (Fin.ext h.symm)
      have hstep : (if a.linear if_ == 0 then lin
          else lin.set! i (Rat.sub lin[i]! (Rat.mul w (a.linear if_))))[r.val]! = lin[r.val]! := by
        split
        · rfl
        · rw [array_set_get lin i r.val _ (by rw [hl]; exact r.isLt)]; simp [hne]
      rw [hstep]
      by_cases hle : i ≤ r.val
      · simp [hle, show i + 1 ≤ r.val by omega]
      · simp [hle, show ¬(i + 1 ≤ r.val) by omega]
  · rename_i hi
    refine ⟨hl, fun r => ?_⟩
    have : ¬(i ≤ r.val) := by omega
    simp [this]
termination_by n - i

private theorem momentSubPathProd_spec {n : ℕ} (w : ℚ) (a : Affine n) (i : Fin n) (j : Nat)
    (quad : Array ℚ) (hq : quad.size = n * n) :
    let q' := DiskCovering.N27.Lower.NativeKernel.momentSubPathProd n w (Array.ofFn a.linear) i.val j quad
    q'.size = n * n ∧
    ∀ r c : Fin n, q'[r.val * n + c.val]! =
      quad[r.val * n + c.val]! - (if j ≤ r.val ∧ c = i then w * a.linear r else 0) := by
  unfold DiskCovering.N27.Lower.NativeKernel.momentSubPathProd
  split
  · rename_i hj
    let jf : Fin n := ⟨j, hj⟩
    have haj : (Array.ofFn a.linear)[j]! = a.linear jf := by
      rw [getElem!_pos _ _ (by simp [hj]), Array.getElem_ofFn]
    dsimp only
    rw [haj]
    have hq1 : (if a.linear jf == 0 then quad
        else quad.set! (j * n + i.val) (Rat.sub quad[j * n + i.val]! (Rat.mul w (a.linear jf)))).size = n * n := by
      split <;> simp [hq]
    have ih := momentSubPathProd_spec w a i (j + 1) _ hq1
    refine ⟨ih.1, fun r c => ?_⟩
    rw [ih.2 r c]
    have hstep : (if a.linear jf == 0 then quad
        else quad.set! (j * n + i.val) (Rat.sub quad[j * n + i.val]! (Rat.mul w (a.linear jf))))[r.val * n + c.val]! =
        quad[r.val * n + c.val]! - (if r = jf ∧ c = i then w * a.linear jf else 0) := by
      by_cases hz : a.linear jf = 0
      · simp [hz]
      · simp only [beq_iff_eq, hz, ↓reduceIte]
        rw [array_set_get quad (j * n + i.val) (r.val * n + c.val) _ (by rw [hq]; exact idx_lt r c)]
        by_cases hrc : r = jf ∧ c = i
        · rcases hrc with ⟨rfl, rfl⟩; simp [jf]; rfl
        · have hne : j * n + i.val ≠ r.val * n + c.val := by
            intro h
            have h' := (idx_eq_iff jf i r c).mp h
            exact hrc ⟨h'.1.symm, h'.2.symm⟩
          simp [hne, hrc]
    rw [hstep]
    by_cases hc : c = i
    · subst hc
      by_cases hr : r = jf
      · subst hr; simp [jf]
      · have hne : r.val ≠ j := fun h => hr (Fin.ext h)
        by_cases hle : j ≤ r.val
        · simp [hr, hle, show j + 1 ≤ r.val by omega]
        · simp [hr, hle, show ¬(j + 1 ≤ r.val) by omega]
    · simp [hc]
  · rename_i hj
    refine ⟨hq, fun r c => ?_⟩
    have : ¬(j ≤ r.val) := by omega
    simp [this]
termination_by n - j

private theorem momentSubPathComp_spec {n : ℕ} (w wCap : ℚ) (a : Affine n) (i : Fin n) (j : Nat)
    (lin quad : Array ℚ) (hl : lin.size = n) (hq : quad.size = n * n) :
    let res := DiskCovering.N27.Lower.NativeKernel.momentSubPathComp n w wCap (Array.ofFn a.linear) i.val j lin quad
    res.1.size = n ∧ res.2.size = n * n ∧
    (∀ r : Fin n, res.1[r.val]! = lin[r.val]! - (if j ≤ r.val then wCap * a.linear r else 0)) ∧
    (∀ r c : Fin n, res.2[r.val * n + c.val]! =
      quad[r.val * n + c.val]! + (if j ≤ r.val ∧ c = i then w * a.linear r else 0)) := by
  unfold DiskCovering.N27.Lower.NativeKernel.momentSubPathComp
  split
  · rename_i hj
    let jf : Fin n := ⟨j, hj⟩
    have haj : (Array.ofFn a.linear)[j]! = a.linear jf := by
      rw [getElem!_pos _ _ (by simp [hj]), Array.getElem_ofFn]
    dsimp only
    rw [haj]
    by_cases hz : a.linear jf = 0
    · simp only [beq_iff_eq, hz, ↓reduceIte]
      have ih := momentSubPathComp_spec w wCap a i (j + 1) lin quad hl hq
      refine ⟨ih.1, ih.2.1, fun r => ?_, fun r c => ?_⟩
      · rw [ih.2.2.1 r]
        by_cases hr : r = jf
        · subst hr; simp [jf, hz]
        · have hne : r.val ≠ j := fun h => hr (Fin.ext h)
          by_cases hle : j ≤ r.val
          · simp [hle, show j + 1 ≤ r.val by omega]
          · simp [hle, show ¬(j + 1 ≤ r.val) by omega]
      · rw [ih.2.2.2 r c]
        by_cases hr : r = jf
        · subst hr; simp [jf, hz]
        · have hne : r.val ≠ j := fun h => hr (Fin.ext h)
          by_cases hle : j ≤ r.val
          · simp [hle, show j + 1 ≤ r.val by omega]
          · simp [hle, show ¬(j + 1 ≤ r.val) by omega]
    · simp only [beq_iff_eq, hz, ↓reduceIte]
      have hl1 : (lin.set! j (Rat.sub lin[j]! (Rat.mul wCap (a.linear jf)))).size = n := by
        simp [hl]
      have hq1 : (quad.set! (j * n + i.val) (Rat.add quad[j * n + i.val]! (Rat.mul w (a.linear jf)))).size = n * n := by
        simp [hq]
      have ih := momentSubPathComp_spec w wCap a i (j + 1) _ _ hl1 hq1
      refine ⟨ih.1, ih.2.1, fun r => ?_, fun r c => ?_⟩
      · rw [ih.2.2.1 r, array_set_get lin j r.val _ (by rw [hl]; exact r.isLt)]
        by_cases hr : r = jf
        · subst hr; simp [jf]; rfl
        · have hne : j ≠ r.val := fun h => hr (Fin.ext h.symm)
          by_cases hle : j ≤ r.val
          · simp [hne, hle, show j + 1 ≤ r.val by omega]
          · simp [hne, hle, show ¬(j + 1 ≤ r.val) by omega]
      · rw [ih.2.2.2 r c, array_set_get quad (j * n + i.val) (r.val * n + c.val) _ (by rw [hq]; exact idx_lt r c)]
        by_cases hc : c = i
        · subst hc
          by_cases hr : r = jf
          · subst hr; simp [jf]; rfl
          · have hne : j * n + c.val ≠ r.val * n + c.val := by
              intro h
              have h' := (idx_eq_iff jf c r c).mp h
              exact hr h'.1.symm
            have hne' : r.val ≠ j := fun h => hr (Fin.ext h)
            rw [ite_eq_right hne]
            by_cases hle : j ≤ r.val
            · simp [hle, show j + 1 ≤ r.val by omega]
            · simp [hle, show ¬(j + 1 ≤ r.val) by omega]
        · have hne : j * n + i.val ≠ r.val * n + c.val := by
            intro h
            have h' := (idx_eq_iff jf i r c).mp h
            exact hc h'.2.symm
          simp [hne, hc]
  · rename_i hj
    refine ⟨hl, hq, fun r => ?_, fun r c => ?_⟩
    · have : ¬(j ≤ r.val) := by omega
      simp [this]
    · have : ¬(j ≤ r.val) := by omega
      simp [this]
termination_by n - j

private theorem momentAccumRow_spec {n p : ℕ} (cap : ℚ) (path : Fin p → Affine n)
    (w : ℚ) (row : Row n p) (const : ℚ) (lin quad : Array ℚ)
    (hl : lin.size = n) (hq : quad.size = n * n) :
    let res := DiskCovering.N27.Lower.NativeKernel.momentAccumRow n cap
      (Array.ofFn (fun q : Fin p => compileAffine (path q))) w (compileRow row) const lin quad
    res.2.1.size = n ∧ res.2.2.size = n * n ∧
    res.1 = const - w * (row.polynomial cap path).constant ∧
    (∀ r : Fin n, res.2.1[r.val]! = lin[r.val]! - w * (row.polynomial cap path).linear r) ∧
    (∀ r c : Fin n, res.2.2[r.val * n + c.val]! =
      quad[r.val * n + c.val]! - w * (row.polynomial cap path).quadratic r c) := by
  unfold DiskCovering.N27.Lower.NativeKernel.momentAccumRow
  by_cases hw : w = 0
  · simp [hw, hl, hq]
  · simp only [beq_iff_eq, hw, ↓reduceIte]
    cases row with
    | coordinate i =>
      refine ⟨by simp [compileRow, hl], hq, by simp [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product,
        DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.one], fun r => ?_, fun r c => ?_⟩
      · simp only [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.one]
        rw [array_set_get lin i.val r.val _ (by rw [hl]; exact r.isLt)]
        by_cases hr : r = i
        · subst hr; simp; rfl
        · have hne : i.val ≠ r.val := fun h => hr (Fin.ext h.symm)
          simp [hne, hr]
      · simp [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.one]
    | complement i =>
      refine ⟨by simp [compileRow, hl], hq, ?_, fun r => ?_, fun r c => ?_⟩
      · simp [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.complement, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.one]; rfl
      · simp only [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.complement, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.one]
        rw [array_set_get lin i.val r.val _ (by rw [hl]; exact r.isLt)]
        by_cases hr : r = i
        · subst hr; simp; change lin[r.val]! + w = _; ring
        · have hne : i.val ≠ r.val := fun h => hr (Fin.ext h.symm)
          simp [hne, hr]
      · simp [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.complement, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.one]
    | product i j =>
      refine ⟨hl, by simp [compileRow, hq], by simp [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product,
        DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate], fun r => by simp [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product,
        DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate], fun r c => ?_⟩
      simp only [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate]
      rw [array_set_get quad (i.val * n + j.val) (r.val * n + c.val) _ (by rw [hq]; exact idx_lt r c)]
      by_cases hrc : r = i ∧ c = j
      · rcases hrc with ⟨rfl, rfl⟩; simp; rfl
      · have hne : i.val * n + j.val ≠ r.val * n + c.val := by
          intro h; have h' := (idx_eq_iff i j r c).mp h; exact hrc ⟨h'.1.symm, h'.2.symm⟩
        by_cases hr : r = i <;> by_cases hc : c = j <;> simp_all
    | leftCap i j =>
      refine ⟨by simp [compileRow, hl], by simp [compileRow, hq],
        by simp [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.complement],
        fun r => ?_, fun r c => ?_⟩
      · simp only [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.complement]
        rw [array_set_get lin i.val r.val _ (by rw [hl]; exact r.isLt)]
        by_cases hr : r = i
        · subst hr; simp; change lin[r.val]! - w * cap = _; ring
        · have hne : i.val ≠ r.val := fun h => hr (Fin.ext h.symm)
          simp [hne, hr]
      · simp only [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.complement]
        rw [array_set_get quad (i.val * n + j.val) (r.val * n + c.val) _ (by rw [hq]; exact idx_lt r c)]
        by_cases hrc : r = i ∧ c = j
        · rcases hrc with ⟨rfl, rfl⟩; simp; change quad[r.val * n + c.val]! + w = _; ring
        · have hne : i.val * n + j.val ≠ r.val * n + c.val := by
            intro h; have h' := (idx_eq_iff i j r c).mp h; exact hrc ⟨h'.1.symm, h'.2.symm⟩
          by_cases hr : r = i <;> by_cases hc : c = j <;> simp_all
    | rightCap i j =>
      refine ⟨by simp [compileRow, hl], by simp [compileRow, hq],
        by simp [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.complement],
        fun r => ?_, fun r c => ?_⟩
      · simp only [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.complement]
        rw [array_set_get lin j.val r.val _ (by rw [hl]; exact r.isLt)]
        by_cases hr : r = j
        · subst hr; simp; change lin[r.val]! - w * cap = _; ring
        · have hne : j.val ≠ r.val := fun h => hr (Fin.ext h.symm)
          simp [hne, hr]
      · simp only [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.complement]
        rw [array_set_get quad (j.val * n + i.val) (r.val * n + c.val) _ (by rw [hq]; exact idx_lt r c)]
        by_cases hrc : r = j ∧ c = i
        · rcases hrc with ⟨rfl, rfl⟩; simp; change quad[r.val * n + c.val]! + w = _; ring
        · have hne : j.val * n + i.val ≠ r.val * n + c.val := by
            intro h; have h' := (idx_eq_iff j i r c).mp h; exact hrc ⟨h'.1.symm, h'.2.symm⟩
          by_cases hr : r = j <;> by_cases hc : c = i <;> simp_all
    | bothCaps i j =>
      have hl1 : (lin.set! i.val (Rat.add lin[i.val]! (Rat.mul w cap))).size = n := by simp [hl]
      refine ⟨by simp [compileRow, hl], by simp [compileRow, hq],
        by simp [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.complement]; rfl,
        fun r => ?_, fun r c => ?_⟩
      · simp only [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.complement]
        rw [array_set_get _ j.val r.val _ (by rw [hl1]; exact r.isLt),
            array_set_get lin i.val r.val _ (by rw [hl]; exact r.isLt)]
        by_cases hrj : r = j
        · subst hrj
          by_cases hri : r = i
          · subst hri
            rw [array_set_get lin r.val r.val _ (by rw [hl]; exact r.isLt)]
            simp; change lin[r.val]! + w * cap + w * cap = _; ring
          · have hne : i.val ≠ r.val := fun h => hri (Fin.ext h.symm)
            rw [array_set_get lin i.val r.val _ (by rw [hl]; exact r.isLt)]
            simp [hne, hri]; change lin[r.val]! + w * cap = _; ring
        · have hnej : j.val ≠ r.val := fun h => hrj (Fin.ext h.symm)
          by_cases hri : r = i
          · subst hri; simp [hnej, hrj]; change lin[r.val]! + w * cap = _; ring
          · have hnei : i.val ≠ r.val := fun h => hri (Fin.ext h.symm)
            simp [hnej, hnei, hrj, hri]
      · simp only [compileRow, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.complement]
        rw [array_set_get quad (i.val * n + j.val) (r.val * n + c.val) _ (by rw [hq]; exact idx_lt r c)]
        by_cases hrc : r = i ∧ c = j
        · rcases hrc with ⟨rfl, rfl⟩; simp; change quad[r.val * n + c.val]! - w = _; ring
        · have hne : i.val * n + j.val ≠ r.val * n + c.val := by
            intro h; have h' := (idx_eq_iff i j r c).mp h; exact hrc ⟨h'.1.symm, h'.2.symm⟩
          by_cases hr : r = i <;> by_cases hc : c = j <;> simp_all
    | square a =>
      dsimp only [compileRow, compileAffine]
      have hs := momentSubSquare_spec w (Rat.add (Rat.mul w a.constant) (Rat.mul w a.constant))
        a 0 lin quad hl hq
      refine ⟨hs.1, hs.2.1, ?_, fun r => ?_, fun r c => ?_⟩
      · simp [DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product]; change const - w * a.constant * a.constant = _; ring
      · rw [hs.2.2.1 r]; simp [DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product]
        change (w * a.constant + w * a.constant) * a.linear r = _; ring
      · rw [hs.2.2.2 r c]; simp [DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product]; ring
    | path q =>
      have hpq : (Array.ofFn (fun q : Fin p => compileAffine (path q)))[q.val]! = compileAffine (path q) := by
        rw [getElem!_pos _ _ (by simp [q.isLt]), Array.getElem_ofFn]
      dsimp only [compileRow]
      rw [hpq]
      dsimp only [compileAffine]
      have hs := momentSubPathLin_spec w (path q) 0 lin hl
      refine ⟨hs.1, hq, ?_, fun r => ?_, fun r c => ?_⟩
      · simp [DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.one]; rfl
      · rw [hs.2 r]; simp [DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.one]
      · simp [DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.one]
    | pathProduct q i =>
      have hpq : (Array.ofFn (fun q : Fin p => compileAffine (path q)))[q.val]! = compileAffine (path q) := by
        rw [getElem!_pos _ _ (by simp [q.isLt]), Array.getElem_ofFn]
      dsimp only [compileRow]
      rw [hpq]
      dsimp only [compileAffine]
      have hs := momentSubPathProd_spec w (path q) i 0 quad hq
      refine ⟨by simp [hl], hs.1, by simp [DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate],
        fun r => ?_, fun r c => ?_⟩
      · simp only [DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate]
        rw [array_set_get lin i.val r.val _ (by rw [hl]; exact r.isLt)]
        by_cases hr : r = i
        · subst hr; simp; rfl
        · have hne : i.val ≠ r.val := fun h => hr (Fin.ext h.symm)
          simp [hne, hr]
      · rw [hs.2 r c]; simp only [DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate, Nat.zero_le, true_and]
        by_cases hc : c = i <;> simp [hc]
    | pathComplement q i =>
      have hpq : (Array.ofFn (fun q : Fin p => compileAffine (path q)))[q.val]! = compileAffine (path q) := by
        rw [getElem!_pos _ _ (by simp [q.isLt]), Array.getElem_ofFn]
      dsimp only [compileRow]
      rw [hpq]
      dsimp only [compileAffine]
      have hl0 : (lin.set! i.val (Rat.add lin[i.val]! (Rat.mul w (path q).constant))).size = n := by
        simp [hl]
      have hs := momentSubPathComp_spec w (Rat.mul w cap) (path q) i 0 _ quad hl0 hq
      refine ⟨hs.1, hs.2.1, ?_, fun r => ?_, fun r c => ?_⟩
      · simp [DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.complement]
        change const - w * cap * (path q).constant = _; ring
      · rw [hs.2.2.1 r, array_set_get lin i.val r.val _ (by rw [hl]; exact r.isLt)]
        simp only [DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.complement, Nat.zero_le, ↓reduceIte]
        by_cases hr : r = i
        · subst hr; simp; change lin[r.val]! + w * (path q).constant - w * cap * (path q).linear r = _; ring
        · have hne : i.val ≠ r.val := fun h => hr (Fin.ext h.symm)
          simp [hne, hr]; change w * cap * (path q).linear r = _; ring
      · rw [hs.2.2.2 r c]; simp only [DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.polynomial, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.complement, Nat.zero_le, true_and]
        by_cases hc : c = i <;> simp [hc]

private theorem momentAccumRows_spec {n p r : ℕ} (c : Certificate n p r) (k : Nat)
    (const : ℚ) (lin quad : Array ℚ) (hl : lin.size = n) (hq : quad.size = n * n) :
    let res := DiskCovering.N27.Lower.NativeKernel.momentAccumRows n c.cap
      (Array.ofFn (fun q : Fin p => compileAffine (c.path q)))
      (Array.ofFn (fun t : Fin r => compileRow (c.row t)))
      (Array.ofFn c.price) k const lin quad
    res.2.1.size = n ∧ res.2.2.size = n * n ∧
    (res.1 = const - ∑ t : Fin r, if k ≤ t.val then c.price t * ((c.row t).polynomial c.cap c.path).constant else 0) ∧
    (∀ i : Fin n, res.2.1[i.val]! = lin[i.val]! -
      ∑ t : Fin r, if k ≤ t.val then c.price t * ((c.row t).polynomial c.cap c.path).linear i else 0) ∧
    (∀ i j : Fin n, res.2.2[i.val * n + j.val]! = quad[i.val * n + j.val]! -
      ∑ t : Fin r, if k ≤ t.val then c.price t * ((c.row t).polynomial c.cap c.path).quadratic i j else 0) := by
  unfold DiskCovering.N27.Lower.NativeKernel.momentAccumRows
  split
  · rename_i hk
    have hkr : k < r := by simpa using hk
    let kf : Fin r := ⟨k, hkr⟩
    have hp : (Array.ofFn c.price)[k]! = c.price kf := by
      rw [getElem!_pos _ _ (by simp [hkr]), Array.getElem_ofFn]
    have hr : (Array.ofFn (fun t : Fin r => compileRow (c.row t)))[k]'hk = compileRow (c.row kf) := by
      rw [Array.getElem_ofFn]
    dsimp only
    rw [hp, hr]
    have hstep := momentAccumRow_spec c.cap c.path (c.price kf) (c.row kf) const lin quad hl hq
    set step := DiskCovering.N27.Lower.NativeKernel.momentAccumRow n c.cap
      (Array.ofFn (fun q : Fin p => compileAffine (c.path q))) (c.price kf) (compileRow (c.row kf))
      const lin quad
    have ih := momentAccumRows_spec c (k + 1) step.1 step.2.1 step.2.2 hstep.1 hstep.2.1
    have hsplit {f : Fin r → ℚ} :
        (∑ t : Fin r, if k ≤ t.val then f t else 0) =
        f kf + ∑ t : Fin r, if k + 1 ≤ t.val then f t else 0 := by
      have hfun : (fun t : Fin r => if k ≤ t.val then f t else 0) =
          fun t : Fin r => (if t = kf then f t else 0) + (if k + 1 ≤ t.val then f t else 0) := by
        funext t
        by_cases ht : t = kf
        · subst ht; simp [kf]
        · have hne : t.val ≠ k := fun h => ht (Fin.ext h)
          by_cases hle : k ≤ t.val
          · simp [ht, hle, show k + 1 ≤ t.val by omega]
          · simp [ht, hle, show ¬(k + 1 ≤ t.val) by omega]
      rw [hfun, Finset.sum_add_distrib]
      simp
    refine ⟨ih.1, ih.2.1, ?_, fun i => ?_, fun i j => ?_⟩
    · rw [ih.2.2.1, hstep.2.2.1, hsplit]; ring
    · rw [ih.2.2.2.1 i, hstep.2.2.2.1 i, hsplit]; ring
    · rw [ih.2.2.2.2 i j, hstep.2.2.2.2 i j, hsplit]; ring
  · rename_i hk
    have hkr : ¬(k < r) := by simpa using hk
    have hzero {f : Fin r → ℚ} : (∑ t : Fin r, if k ≤ t.val then f t else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have hnot : ¬(k ≤ t.val) := by omega
      simp [hnot]
    refine ⟨hl, hq, by simp [hzero], fun i => by simp [hzero], fun i j => by simp [hzero]⟩
termination_by (Array.ofFn (fun t : Fin r => compileRow (c.row t))).size - k

private theorem momentSubEq0Lin_spec {n : ℕ} (e0 : ℚ) (i : Nat) (lin : Array ℚ) (hl : lin.size = n) :
    let l' := DiskCovering.N27.Lower.NativeKernel.momentSubEq0Lin n e0 i lin
    l'.size = n ∧ ∀ r : Fin n, l'[r.val]! = lin[r.val]! - (if i ≤ r.val then e0 else 0) := by
  unfold DiskCovering.N27.Lower.NativeKernel.momentSubEq0Lin
  split
  · rename_i hi
    have hl1 : (lin.set! i (Rat.sub lin[i]! e0)).size = n := by simp [hl]
    have ih := momentSubEq0Lin_spec e0 (i + 1) _ hl1
    refine ⟨ih.1, fun r => ?_⟩
    rw [ih.2 r, array_set_get lin i r.val _ (by rw [hl]; exact r.isLt)]
    by_cases hr : i = r.val
    · subst hr; simp; rfl
    · by_cases hle : i ≤ r.val
      · simp [hr, hle, show i + 1 ≤ r.val by omega]
      · simp [hr, hle, show ¬(i + 1 ≤ r.val) by omega]
  · rename_i hi
    refine ⟨hl, fun r => ?_⟩
    have : ¬(i ≤ r.val) := by omega
    simp [this]
termination_by n - i

private theorem momentSubEqRowQuad_spec {n : ℕ} (ej : ℚ) (j : Fin n) (l : Nat)
    (quad : Array ℚ) (hq : quad.size = n * n) :
    let q' := DiskCovering.N27.Lower.NativeKernel.momentSubEqRowQuad n ej (j.val * n) l quad
    q'.size = n * n ∧ ∀ r c : Fin n, q'[r.val * n + c.val]! =
      quad[r.val * n + c.val]! - (if r = j ∧ l ≤ c.val then ej else 0) := by
  unfold DiskCovering.N27.Lower.NativeKernel.momentSubEqRowQuad
  split
  · rename_i hl
    let lf : Fin n := ⟨l, hl⟩
    have hq1 : (quad.set! (j.val * n + l) (Rat.sub quad[j.val * n + l]! ej)).size = n * n := by
      simp [hq]
    have ih := momentSubEqRowQuad_spec ej j (l + 1) _ hq1
    refine ⟨ih.1, fun r c => ?_⟩
    rw [ih.2 r c, array_set_get quad (j.val * n + l) (r.val * n + c.val) _ (by rw [hq]; exact idx_lt r c)]
    by_cases hr : r = j
    · subst hr
      by_cases hc : c = lf
      · subst hc; simp [lf]; rfl
      · have hne : r.val * n + l ≠ r.val * n + c.val := by
          intro h; have h' := (idx_eq_iff r lf r c).mp h; exact hc h'.2.symm
        have hne' : c.val ≠ l := fun h => hc (Fin.ext h)
        rw [ite_eq_right hne]
        by_cases hle : l ≤ c.val
        · simp [hle, show l + 1 ≤ c.val by omega]
        · simp [hle, show ¬(l + 1 ≤ c.val) by omega]
    · have hne : j.val * n + l ≠ r.val * n + c.val := by
        intro h; have h' := (idx_eq_iff j lf r c).mp h; exact hr h'.1.symm
      simp [hne, hr]
  · rename_i hl
    refine ⟨hq, fun r c => ?_⟩
    have : ¬(l ≤ c.val) := by omega
    simp [this]
termination_by n - l

private theorem momentAccumEqRows_spec {n : ℕ} (eqP : Fin (n + 1) → ℚ) (j : Nat)
    (lin quad : Array ℚ) (hl : lin.size = n) (hq : quad.size = n * n) :
    let res := DiskCovering.N27.Lower.NativeKernel.momentAccumEqRows n (Array.ofFn eqP) j lin quad
    res.1.size = n ∧ res.2.size = n * n ∧
    (∀ r : Fin n, res.1[r.val]! = lin[r.val]! + (if j ≤ r.val then eqP r.succ else 0)) ∧
    (∀ r c : Fin n, res.2[r.val * n + c.val]! =
      quad[r.val * n + c.val]! - (if j ≤ r.val then eqP r.succ else 0)) := by
  unfold DiskCovering.N27.Lower.NativeKernel.momentAccumEqRows
  split
  · rename_i hj
    let jf : Fin n := ⟨j, hj⟩
    have hej : (Array.ofFn eqP)[j + 1]! = eqP jf.succ := by
      rw [getElem!_pos _ _ (by simp; omega), Array.getElem_ofFn]; rfl
    dsimp only
    rw [hej]
    by_cases hz : eqP jf.succ = 0
    · simp only [beq_iff_eq, hz, ↓reduceIte]
      have ih := momentAccumEqRows_spec eqP (j + 1) lin quad hl hq
      refine ⟨ih.1, ih.2.1, fun r => ?_, fun r c => ?_⟩
      · rw [ih.2.2.1 r]
        by_cases hr : r = jf
        · subst hr
          simp only [hz, ite_self]
        · have hne : r.val ≠ j := fun h => hr (Fin.ext h)
          by_cases hle : j ≤ r.val
          · simp [hle, show j + 1 ≤ r.val by omega]
          · simp [hle, show ¬(j + 1 ≤ r.val) by omega]
      · rw [ih.2.2.2 r c]
        by_cases hr : r = jf
        · subst hr
          simp only [hz, ite_self]
        · have hne : r.val ≠ j := fun h => hr (Fin.ext h)
          by_cases hle : j ≤ r.val
          · simp [hle, show j + 1 ≤ r.val by omega]
          · simp [hle, show ¬(j + 1 ≤ r.val) by omega]
    · simp only [beq_iff_eq, hz, ↓reduceIte]
      have hl1 : (lin.set! j (Rat.add lin[j]! (eqP jf.succ))).size = n := by simp [hl]
      have hrow := momentSubEqRowQuad_spec (eqP jf.succ) jf 0 quad hq
      have ih := momentAccumEqRows_spec eqP (j + 1) _ _ hl1 hrow.1
      refine ⟨ih.1, ih.2.1, fun r => ?_, fun r c => ?_⟩
      · rw [ih.2.2.1 r, array_set_get lin j r.val _ (by rw [hl]; exact r.isLt)]
        by_cases hr : r = jf
        · subst hr; simp [jf]; rfl
        · have hne : j ≠ r.val := fun h => hr (Fin.ext h.symm)
          by_cases hle : j ≤ r.val
          · simp [hne, hle, show j + 1 ≤ r.val by omega]
          · simp [hne, hle, show ¬(j + 1 ≤ r.val) by omega]
      · rw [ih.2.2.2 r c, hrow.2 r c]
        by_cases hr : r = jf
        · subst hr
          simp only [jf, le_rfl, ↓reduceIte, Nat.zero_le, true_and,
            show ¬(j + 1 ≤ j) by omega, sub_zero]
        · have hne : r.val ≠ j := fun h => hr (Fin.ext h)
          by_cases hle : j ≤ r.val
          · simp [hr, hle, show j + 1 ≤ r.val by omega]
          · simp [hr, hle, show ¬(j + 1 ≤ r.val) by omega]
  · rename_i hj
    refine ⟨hl, hq, fun r => ?_, fun r c => ?_⟩
    · have : ¬(j ≤ r.val) := by omega
      simp [this]
    · have : ¬(j ≤ r.val) := by omega
      simp [this]
termination_by n - j

private theorem momentSumLin_eq {n : ℕ} (cap : ℚ) (lin : Array ℚ) (f : Fin n → ℚ)
    (hf : ∀ i : Fin n, lin[i.val]! = f i) (i : Nat) (acc : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.momentSumLin n cap lin i acc =
      acc + ∑ k : Fin n, if i ≤ k.val then min 0 (f k * cap) else 0 := by
  unfold DiskCovering.N27.Lower.NativeKernel.momentSumLin
  split
  · rename_i hi
    let if_ : Fin n := ⟨i, hi⟩
    dsimp only
    rw [hf if_, rlt_eq]
    have hterm : (if decide (Rat.mul (f if_) cap < 0) = true then
        Rat.add acc (Rat.mul (f if_) cap) else acc) = acc + min 0 (f if_ * cap) := by
      by_cases h : f if_ * cap < 0
      · have h' : Rat.mul (f if_) cap < 0 := h
        have hm : min 0 (f if_ * cap) = f if_ * cap := min_eq_right h.le
        simp [h', hm]; rfl
      · have h' : ¬(Rat.mul (f if_) cap < 0) := h
        have hm : min 0 (f if_ * cap) = 0 := min_eq_left (not_lt.mp h)
        simp [h', hm]
    rw [hterm, momentSumLin_eq cap lin f hf (i + 1)]
    have hsplit : (∑ k : Fin n, if i ≤ k.val then min 0 (f k * cap) else 0) =
        min 0 (f if_ * cap) + ∑ k : Fin n, if i + 1 ≤ k.val then min 0 (f k * cap) else 0 := by
      have hfun : (fun k : Fin n => if i ≤ k.val then min 0 (f k * cap) else 0) =
          fun k : Fin n => (if k = if_ then min 0 (f k * cap) else 0) +
            (if i + 1 ≤ k.val then min 0 (f k * cap) else 0) := by
        funext k
        by_cases hk : k = if_
        · subst hk; simp [if_]
        · have hne : k.val ≠ i := fun h => hk (Fin.ext h)
          by_cases hle : i ≤ k.val
          · simp [hk, hle, show i + 1 ≤ k.val by omega]
          · simp [hk, hle, show ¬(i + 1 ≤ k.val) by omega]
      rw [hfun, Finset.sum_add_distrib]; simp
    rw [hsplit, add_assoc]
  · rename_i hi
    have hzero : (∑ k : Fin n, if i ≤ k.val then min 0 (f k * cap) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hnot : ¬(i ≤ k.val) := by omega
      simp [hnot]
    rw [hzero, add_zero]
termination_by n - i

private theorem momentSumQuadRow_eq {n : ℕ} (cap : ℚ) (quad : Array ℚ) (M : Fin n → Fin n → ℚ)
    (hM : ∀ i j : Fin n, quad[i.val * n + j.val]! = M i j) (i : Fin n) (j : Nat) (acc : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.momentSumQuadRow n (Rat.mul cap cap) quad i.val j acc =
      acc + ∑ k : Fin n, if j ≤ k.val then min 0 (((M i k + M k i) / 2) * cap ^ 2) else 0 := by
  unfold DiskCovering.N27.Lower.NativeKernel.momentSumQuadRow
  split
  · rename_i hj
    let jf : Fin n := ⟨j, hj⟩
    dsimp only
    rw [hM i jf, hM jf i, rlt_eq]
    have hq : Rat.mul (Rat.div (Rat.add (M i jf) (M jf i)) (DiskCovering.N27.Lower.NativeKernel.rnat 2))
        (Rat.mul cap cap) = ((M i jf + M jf i) / 2) * cap ^ 2 := by
      unfold DiskCovering.N27.Lower.NativeKernel.rnat; change ((M i jf + M jf i) / 2) * (cap * cap) = _; ring
    rw [hq]
    have hterm : (if decide (((M i jf + M jf i) / 2) * cap ^ 2 < 0) = true then
        Rat.add acc (((M i jf + M jf i) / 2) * cap ^ 2) else acc) =
        acc + min 0 (((M i jf + M jf i) / 2) * cap ^ 2) := by
      by_cases h : ((M i jf + M jf i) / 2) * cap ^ 2 < 0
      · have hm : min 0 (((M i jf + M jf i) / 2) * cap ^ 2) = ((M i jf + M jf i) / 2) * cap ^ 2 :=
          min_eq_right h.le
        simp [h, hm]; rfl
      · have hm : min 0 (((M i jf + M jf i) / 2) * cap ^ 2) = 0 := min_eq_left (not_lt.mp h)
        simp [h, hm]
    rw [hterm, momentSumQuadRow_eq cap quad M hM i (j + 1)]
    have hsplit : (∑ k : Fin n, if j ≤ k.val then min 0 (((M i k + M k i) / 2) * cap ^ 2) else 0) =
        min 0 (((M i jf + M jf i) / 2) * cap ^ 2) +
        ∑ k : Fin n, if j + 1 ≤ k.val then min 0 (((M i k + M k i) / 2) * cap ^ 2) else 0 := by
      have hfun : (fun k : Fin n => if j ≤ k.val then min 0 (((M i k + M k i) / 2) * cap ^ 2) else 0) =
          fun k : Fin n => (if k = jf then min 0 (((M i k + M k i) / 2) * cap ^ 2) else 0) +
            (if j + 1 ≤ k.val then min 0 (((M i k + M k i) / 2) * cap ^ 2) else 0) := by
        funext k
        by_cases hk : k = jf
        · subst hk; simp [jf]
        · have hne : k.val ≠ j := fun h => hk (Fin.ext h)
          by_cases hle : j ≤ k.val
          · simp [hk, hle, show j + 1 ≤ k.val by omega]
          · simp [hk, hle, show ¬(j + 1 ≤ k.val) by omega]
      rw [hfun, Finset.sum_add_distrib]; simp
    rw [hsplit, add_assoc]
  · rename_i hj
    have hzero : (∑ k : Fin n, if j ≤ k.val then min 0 (((M i k + M k i) / 2) * cap ^ 2) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hnot : ¬(j ≤ k.val) := by omega
      simp [hnot]
    rw [hzero, add_zero]
termination_by n - j

private theorem momentSumQuad_eq {n : ℕ} (cap : ℚ) (quad : Array ℚ) (M : Fin n → Fin n → ℚ)
    (hM : ∀ i j : Fin n, quad[i.val * n + j.val]! = M i j) (i : Nat) (acc : ℚ) :
    DiskCovering.N27.Lower.NativeKernel.momentSumQuad n (Rat.mul cap cap) quad i acc =
      acc + ∑ r : Fin n, if i ≤ r.val then
        ∑ c : Fin n, min 0 (((M r c + M c r) / 2) * cap ^ 2) else 0 := by
  unfold DiskCovering.N27.Lower.NativeKernel.momentSumQuad
  split
  · rename_i hi
    let if_ : Fin n := ⟨i, hi⟩
    dsimp only
    rw [momentSumQuadRow_eq cap quad M hM if_ 0 acc]
    simp only [Nat.zero_le, ↓reduceIte]
    rw [momentSumQuad_eq cap quad M hM (i + 1)]
    have hsplit : (∑ r : Fin n, if i ≤ r.val then
          ∑ c : Fin n, min 0 (((M r c + M c r) / 2) * cap ^ 2) else 0) =
        (∑ c : Fin n, min 0 (((M if_ c + M c if_) / 2) * cap ^ 2)) +
        ∑ r : Fin n, if i + 1 ≤ r.val then
          ∑ c : Fin n, min 0 (((M r c + M c r) / 2) * cap ^ 2) else 0 := by
      have hfun : (fun r : Fin n => if i ≤ r.val then
            ∑ c : Fin n, min 0 (((M r c + M c r) / 2) * cap ^ 2) else 0) =
          fun r : Fin n =>
            (if r = if_ then ∑ c : Fin n, min 0 (((M r c + M c r) / 2) * cap ^ 2) else 0) +
            (if i + 1 ≤ r.val then ∑ c : Fin n, min 0 (((M r c + M c r) / 2) * cap ^ 2) else 0) := by
        funext r
        by_cases hr : r = if_
        · subst hr; simp [if_]
        · have hne : r.val ≠ i := fun h => hr (Fin.ext h)
          by_cases hle : i ≤ r.val
          · simp [hr, hle, show i + 1 ≤ r.val by omega]
          · simp [hr, hle, show ¬(i + 1 ≤ r.val) by omega]
      rw [hfun, Finset.sum_add_distrib]; simp
    rw [hsplit, add_assoc]
  · rename_i hi
    have hzero : (∑ r : Fin n, if i ≤ r.val then
          ∑ c : Fin n, min 0 (((M r c + M c r) / 2) * cap ^ 2) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      have hnot : ¬(i ≤ r.val) := by omega
      simp [hnot]
    rw [hzero, add_zero]
termination_by n - i

private theorem momentCheckPrices_iff {r : ℕ} (prices : Fin r → ℚ) (k : Nat) :
    DiskCovering.N27.Lower.NativeKernel.momentCheckPrices (Array.ofFn prices) k = true ↔
      ∀ i : Fin r, k ≤ i.val → 0 ≤ prices i := by
  unfold DiskCovering.N27.Lower.NativeKernel.momentCheckPrices
  split
  · rename_i hk
    have hkr : k < r := by simpa using hk
    rw [Array.getElem_ofFn, rle_eq]
    have ih := momentCheckPrices_iff prices (k + 1)
    split
    · rename_i hcond
      have h0 : 0 ≤ prices ⟨k, hkr⟩ := of_decide_eq_true hcond
      rw [ih]
      constructor
      · intro hrest i hle
        rcases Nat.eq_or_lt_of_le hle with rfl | hgt
        · exact h0
        · exact hrest i hgt
      · intro hall i hgt
        exact hall i (by omega)
    · rename_i hcond
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hcond (decide_eq_true (hall ⟨k, hkr⟩ le_rfl))
  · rename_i hk
    have hkr : ¬(k < r) := by simpa using hk
    simp only [true_iff]
    intro i hle; omega
termination_by (Array.ofFn prices).size - k

private theorem momentLowerCore_eq {n p r : ℕ} (c : Certificate n p r) :
    DiskCovering.N27.Lower.NativeKernel.momentLowerCore n c.cap (flatMat c.matrix)
      (Array.ofFn (fun q : Fin p => compileAffine (c.path q)))
      (Array.ofFn (fun t : Fin r => compileRow (c.row t)))
      (Array.ofFn c.price) (Array.ofFn c.equalityPrice) = c.lower := by
  unfold DiskCovering.N27.Lower.NativeKernel.momentLowerCore
  have hrows := momentAccumRows_spec c 0 0 (Array.replicate n (0 : ℚ)) (flatMat c.matrix)
    (by simp) (flatMat_size c.matrix)
  set acc := DiskCovering.N27.Lower.NativeKernel.momentAccumRows n c.cap
    (Array.ofFn (fun q : Fin p => compileAffine (c.path q)))
    (Array.ofFn (fun t : Fin r => compileRow (c.row t)))
    (Array.ofFn c.price) 0 0 (Array.replicate n 0) (flatMat c.matrix)
  dsimp only
  have he0 : (Array.ofFn c.equalityPrice)[0]! = c.equalityPrice 0 := by
    rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]; rfl
  rw [he0]
  set lin2 := if c.equalityPrice 0 == 0 then acc.2.1
    else DiskCovering.N27.Lower.NativeKernel.momentSubEq0Lin n (c.equalityPrice 0) 0 acc.2.1
  have hlin2_sz : lin2.size = n := by
    dsimp only [lin2]
    split
    · exact hrows.1
    · exact (momentSubEq0Lin_spec (c.equalityPrice 0) 0 acc.2.1 hrows.1).1
  have heqRows := momentAccumEqRows_spec c.equalityPrice 0 lin2 acc.2.2 hlin2_sz hrows.2.1
  have hconst_eq : (if c.equalityPrice 0 == 0 then acc.1
      else Rat.add acc.1 (c.equalityPrice 0)) = c.residue.constant := by
    have hsum_eq : (∑ k : Fin (n + 1), c.equalityPrice k * (equality k).constant) =
        -c.equalityPrice 0 := by
      rw [Fin.sum_univ_succ]
      have htail : (∑ j : Fin n, c.equalityPrice j.succ * (equality j.succ).constant) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        simp [equality, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.mass]
      rw [htail, add_zero]
      simp [equality, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.mass, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.one]
    have h0 : acc.1 = 0 - ∑ t : Fin r, c.price t * ((c.row t).polynomial c.cap c.path).constant := by
      simpa using hrows.2.2.1
    rw [h0]
    simp only [residue, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.sub, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.matrix, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.weightedSum, hsum_eq]
    by_cases hz : c.equalityPrice 0 = 0
    · simp [hz]
    · simp only [beq_iff_eq, hz, ↓reduceIte]
      change (0 - ∑ t : Fin r, c.price t * ((c.row t).polynomial c.cap c.path).constant) +
        c.equalityPrice 0 = _
      ring
  have hlin_eq (i : Fin n) : (DiskCovering.N27.Lower.NativeKernel.momentAccumEqRows n
      (Array.ofFn c.equalityPrice) 0 lin2 acc.2.2).1[i.val]! = c.residue.linear i := by
    rw [heqRows.2.2.1 i]
    have hlin2 : lin2[i.val]! =
        (0 - ∑ t : Fin r, c.price t * ((c.row t).polynomial c.cap c.path).linear i) -
          c.equalityPrice 0 := by
      have hrep : (Array.replicate n (0 : ℚ))[i.val]! = 0 := by
        rw [getElem!_pos _ _ (by simp [i.isLt]), Array.getElem_replicate]
      have h1 : acc.2.1[i.val]! =
          0 - ∑ t : Fin r, c.price t * ((c.row t).polynomial c.cap c.path).linear i := by
        simpa [hrep] using hrows.2.2.2.1 i
      dsimp only [lin2]
      by_cases hz : c.equalityPrice 0 = 0
      · simp [hz, h1]
      · simp only [beq_iff_eq, hz, ↓reduceIte]
        rw [(momentSubEq0Lin_spec (c.equalityPrice 0) 0 acc.2.1 hrows.1).2 i, h1]
        simp
    rw [hlin2]
    have hsum_eq : (∑ k : Fin (n + 1), c.equalityPrice k * (equality k).linear i) =
        c.equalityPrice 0 - c.equalityPrice i.succ := by
      rw [Fin.sum_univ_succ]
      have htail : (∑ j : Fin n, c.equalityPrice j.succ * (equality j.succ).linear i) =
          -c.equalityPrice i.succ := by
        have hfun : (fun j : Fin n => c.equalityPrice j.succ * (equality j.succ).linear i) =
            fun j : Fin n => if i = j then -c.equalityPrice j.succ else 0 := by
          funext j
          simp only [equality, Fin.cases_succ, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.mass]
          by_cases h : i = j <;> simp [h]
        rw [hfun]
        simp
      rw [htail]
      simp [equality, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.mass, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.one]
      ring
    simp only [residue, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.sub, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.matrix, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.weightedSum, hsum_eq,
      Nat.zero_le, ↓reduceIte]
    ring
  have hquad_eq (i j : Fin n) : (DiskCovering.N27.Lower.NativeKernel.momentAccumEqRows n
      (Array.ofFn c.equalityPrice) 0 lin2 acc.2.2).2[i.val * n + j.val]! = c.residue.quadratic i j := by
    rw [heqRows.2.2.2 i j]
    have h1 : acc.2.2[i.val * n + j.val]! =
        c.matrix i j - ∑ t : Fin r, c.price t * ((c.row t).polynomial c.cap c.path).quadratic i j := by
      simpa [flatMat_get] using hrows.2.2.2.2 i j
    rw [h1]
    have hsum_eq : (∑ k : Fin (n + 1), c.equalityPrice k * (equality k).quadratic i j) =
        c.equalityPrice i.succ := by
      rw [Fin.sum_univ_succ]
      have h0 : c.equalityPrice 0 * (equality 0).quadratic i j = 0 := by
        simp [equality, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.mass, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.one]
      have htail : (∑ k : Fin n, c.equalityPrice k.succ * (equality k.succ).quadratic i j) =
          c.equalityPrice i.succ := by
        have hfun : (fun k : Fin n => c.equalityPrice k.succ * (equality k.succ).quadratic i j) =
            fun k : Fin n => if i = k then c.equalityPrice k.succ else 0 := by
          funext k
          simp only [equality, Fin.cases_succ, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.product, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.coordinate, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine.mass]
          by_cases h : i = k <;> simp [h]
        rw [hfun]
        simp
      rw [h0, zero_add, htail]
    simp only [residue, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.sub, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.matrix, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.weightedSum, hsum_eq,
      Nat.zero_le, ↓reduceIte]
  rw [hconst_eq, momentSumLin_eq c.cap _ c.residue.linear hlin_eq 0 0,
      momentSumQuad_eq c.cap _ c.residue.quadratic hquad_eq 0 0]
  simp only [Nat.zero_le, ↓reduceIte, zero_add, lower, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.lower, DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.symmetrize]
  rfl

@[no_expose, noinline] def checkFast {n p r : ℕ} (c : Certificate n p r) : Bool :=
  DiskCovering.N27.Lower.NativeKernel.momentCheckCore n c.cap (flatMat c.matrix)
    (Array.ofFn (fun q : Fin p => compileAffine (c.path q)))
    (Array.ofFn (fun t : Fin r => compileRow (c.row t)))
    (Array.ofFn c.price) (Array.ofFn c.equalityPrice)

theorem checkFast_eq {n p r : ℕ} (c : Certificate n p r) : c.checkFast = c.check := by
  rw [Bool.eq_iff_iff]
  unfold checkFast DiskCovering.N27.Lower.NativeKernel.momentCheckCore check
  rw [decide_eq_true_eq, rle_eq, rlt_eq, momentLowerCore_eq c]
  by_cases hcap : 0 ≤ c.cap
  · simp only [hcap, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hp : ∀ i : Fin r, 0 ≤ c.price i
    · have hpb : DiskCovering.N27.Lower.NativeKernel.momentCheckPrices (Array.ofFn c.price) 0 = true :=
        (momentCheckPrices_iff c.price 0).mpr (fun i _ => hp i)
      simp [hpb, hp]
    · have hpb : DiskCovering.N27.Lower.NativeKernel.momentCheckPrices (Array.ofFn c.price) 0 = false :=
        Bool.eq_false_iff.mpr (fun h => hp (fun i => (momentCheckPrices_iff c.price 0).mp h i (Nat.zero_le _)))
      simp [hpb, hp]
  · simp [hcap]

@[csimp] theorem check_csimp : @check = @checkFast := by
  funext n p r c
  exact (checkFast_eq c).symm

end Certificate

end DiskCovering.N27.Lower.Residual.MomentPhaseBatch
