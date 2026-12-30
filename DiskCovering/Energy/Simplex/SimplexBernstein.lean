module

public import DiskCovering.Exact.Matrix.RationalMatrix
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! Parameterized Bernstein lemmas for simplex estimates. -/

namespace DiskCovering.Energy.Simplex.SimplexBernstein
open Exact.Matrix (rational_ldl_posDef)
open scoped BigOperators
noncomputable section

def quadraticForm {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (v : n → ℝ) : ℝ :=
  dotProduct v (Matrix.mulVec M v)

/-! The index type used by the multivariate Bernstein basis.  An element is
an unordered `d`-tuple of variables, exactly the finite index convention used
by the external coefficient generator. -/
abbrev SimplexIndex (ι : Type*) (d : ℕ) [Fintype ι] [DecidableEq ι] :=
  ↥((Finset.univ : Finset ι).sym d)

def simplexBernsteinWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (x : ι → ℝ) (k : Sym ι d) : ℝ :=
  (k.val.countPerms : ℝ) * (k.val.map x).prod

def simplexBernsteinBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (x : ι → ℝ) (k : SimplexIndex ι d) : ℝ :=
  simplexBernsteinWeight d x k.1

theorem simplexBernsteinBasis_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (k : SimplexIndex ι d) :
    0 ≤ simplexBernsteinBasis d x k := by
  unfold simplexBernsteinBasis simplexBernsteinWeight
  apply mul_nonneg
  · positivity
  · apply Multiset.prod_nonneg
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hy
    exact hx i

theorem simplexBernsteinBasis_sum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {x : ι → ℝ} (hx : ∑ i, x i = 1) :
    ∑ k : SimplexIndex ι d, simplexBernsteinBasis d x k = 1 := by
  have h := Finset.sum_pow (s := (Finset.univ : Finset ι)) x d
  change ∑ k : (Finset.univ : Finset ι).sym d,
      simplexBernsteinBasis d x k = 1
  simp only [simplexBernsteinBasis]
  rw [Finset.sum_coe_sort]
  simpa [simplexBernsteinWeight, hx] using h.symm

theorem quadraticForm_sub_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (γ : ℝ) (v : n → ℝ) :
    quadraticForm (M - γ • (1 : Matrix n n ℝ)) v =
      quadraticForm M v - γ * ∑ i, v i ^ 2 := by
  simp only [quadraticForm, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul]
  simp only [dotProduct, Finset.mul_sum]
  simp only [smul_eq_mul]
  have hsq : (∑ i, γ * v i ^ 2) = γ * ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum]
  rw [hsq]
  ring_nf

theorem bernstein_hessian_quadratic_lower
    {ι n X : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (basis : ι → X → ℝ)
    (coeff : ι → Matrix n n ℝ)
    (hessian : X → Matrix n n ℝ)
    (γ : ℝ) (x : X) (v : n → ℝ)
    (hbasis_nonneg : ∀ i, 0 ≤ basis i x)
    (hbasis_sum : ∑ i, basis i x = 1)
    (hcoeff : ∀ i, (coeff i - γ • (1 : Matrix n n ℝ)).PosSemidef)
    (hrepresentation : hessian x = ∑ i, basis i x • coeff i) :
    γ * ∑ j, v j ^ 2 ≤ quadraticForm (hessian x) v := by
  have hterm (i : ι) :
      0 ≤ basis i x *
        (quadraticForm (coeff i) v - γ * ∑ j, v j ^ 2) := by
    rw [← quadraticForm_sub_smul_one (coeff i) γ v]
    exact mul_nonneg (hbasis_nonneg i)
      (by simpa [quadraticForm] using (hcoeff i).dotProduct_mulVec_nonneg v)
  have hsum :
      0 ≤ ∑ i, basis i x *
        (quadraticForm (coeff i) v - γ * ∑ j, v j ^ 2) :=
    Finset.sum_nonneg (fun i _ => hterm i)
  have hqsum :
      ∑ i, basis i x * quadraticForm (coeff i) v =
        quadraticForm (∑ i, basis i x • coeff i) v := by
    simp [quadraticForm, Matrix.sum_mulVec, Matrix.smul_mulVec,
      dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hrepresentation]
  simp_rw [mul_sub] at hsum
  rw [Finset.sum_sub_distrib] at hsum
  rw [← Finset.sum_mul] at hsum
  rw [hbasis_sum] at hsum
  rw [hqsum] at hsum
  linarith

theorem simplex_bernstein_hessian_quadratic_lower
    {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n]
    {d : ℕ} {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (coeff : SimplexIndex ι d → Matrix n n ℝ)
    (hessian : Matrix n n ℝ)
    (γ : ℝ) (v : n → ℝ)
    (hcoeff : ∀ k, (coeff k - γ • (1 : Matrix n n ℝ)).PosSemidef)
    (hrepresentation : hessian =
      ∑ k, simplexBernsteinBasis d x k • coeff k) :
    γ * ∑ j, v j ^ 2 ≤ quadraticForm hessian v := by
  apply bernstein_hessian_quadratic_lower
    (ι := SimplexIndex ι d) (n := n) (X := ι → ℝ)
    (fun k y => simplexBernsteinBasis d y k) coeff
    (fun _ => hessian) γ x v
    (fun k => simplexBernsteinBasis_nonneg hx k)
    (simplexBernsteinBasis_sum hsum) hcoeff
  simpa using hrepresentation

/-- A uniform lower bound on the approximation error consumes an equal amount
of the Bernstein curvature margin. This is the semantic endpoint needed
when coefficient matrices describe a Taylor polynomial rather than the
actual Hessian. -/
theorem bernstein_hessian_quadratic_lower_with_error
    {ι n X : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (basis : ι → X → ℝ)
    (coeff : ι → Matrix n n ℝ)
    (hessian error : X → Matrix n n ℝ)
    (γ ε : ℝ) (x : X) (v : n → ℝ)
    (hbasis_nonneg : ∀ i, 0 ≤ basis i x)
    (hbasis_sum : ∑ i, basis i x = 1)
    (hcoeff : ∀ i,
      (coeff i - (γ + ε) • (1 : Matrix n n ℝ)).PosSemidef)
    (hrepresentation : hessian x =
      (∑ i, basis i x • coeff i) + error x)
    (herror : -ε * ∑ j, v j ^ 2 ≤ quadraticForm (error x) v) :
    γ * ∑ j, v j ^ 2 ≤ quadraticForm (hessian x) v := by
  let polynomial : Matrix n n ℝ := ∑ i, basis i x • coeff i
  have hpoly : (γ + ε) * ∑ j, v j ^ 2 ≤ quadraticForm polynomial v := by
    apply bernstein_hessian_quadratic_lower
      basis coeff (fun _ : X => polynomial) (γ + ε) x v
      hbasis_nonneg hbasis_sum hcoeff
    simp [polynomial]
  have hq : quadraticForm (hessian x) v =
      quadraticForm polynomial v + quadraticForm (error x) v := by
    rw [hrepresentation]
    simp [quadraticForm, Matrix.add_mulVec, dotProduct_add, polynomial]
  rw [hq]
  nlinarith [hpoly, herror]

/-! A calculus endpoint after a proved Hessian bridge. Convexity is a
semantic premise to be discharged by analysis, never an external finite
certificate field. For a segment endpoint, use CosinePolynomial.line_minimum. -/
theorem convex_line_min_of_deriv_zero
    {D : Set ℝ} {f : ℝ → ℝ} {x₀ x : ℝ}
    (hx₀ : x₀ ∈ interior D)
    (hconv : ConvexOn ℝ D f)
    (hderiv : derivWithin f (Set.Ioi x₀) x₀ = 0) (hx : x ∈ D) :
    f x₀ ≤ f x := by
  exact hconv.isMinOn_of_rightDeriv_eq_zero hx₀ hderiv hx

theorem bernstein_hessian_quadratic_lower_of_ldl
    {ι n X : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (basis : ι → X → ℝ)
    (hessian : X → Matrix n n ℝ)
    (γ : ℚ) (x : X) (v : n → ℝ)
    (coeff l linv : ι → Matrix n n ℚ)
    (pivots : ι → n → ℚ)
    (hbasis_nonneg : ∀ i, 0 ≤ basis i x)
    (hbasis_sum : ∑ i, basis i x = 1)
    (hfactor : ∀ i,
      coeff i - γ • (1 : Matrix n n ℚ) =
        l i * Matrix.diagonal (pivots i) * (l i).transpose)
    (hinverse : ∀ i, l i * linv i = 1)
    (hpivots : ∀ i j, 0 < pivots i j)
    (hrepresentation : hessian x = ∑ i, basis i x • (coeff i).map
      ((↑) : ℚ → ℝ)) :
    (γ : ℝ) * ∑ j, v j ^ 2 ≤ quadraticForm (hessian x) v := by
  apply bernstein_hessian_quadratic_lower basis
    (fun i => (coeff i).map ((↑) : ℚ → ℝ)) hessian (γ : ℝ) x v
    hbasis_nonneg hbasis_sum
  · intro i
    have hpos :
        ((coeff i - γ • (1 : Matrix n n ℚ)).map
          ((↑) : ℚ → ℝ)).PosDef :=
      rational_ldl_posDef (coeff i - γ • (1 : Matrix n n ℚ))
        (l i) (linv i) (pivots i) (hfactor i) (hinverse i)
        (hpivots i)
    have hmap :
        ((coeff i - γ • (1 : Matrix n n ℚ)).map ((↑) : ℚ → ℝ)) =
          (coeff i).map ((↑) : ℚ → ℝ) -
            (γ : ℝ) • (1 : Matrix n n ℝ) := by
      ext a b
      by_cases hab : a = b
      · subst b
        simp [Matrix.map_apply]
      · simp [Matrix.map_apply, hab]
    rw [hmap] at hpos
    exact hpos.posSemidef
  · exact hrepresentation

/-- The exact rational LDL interface with an explicit Taylor or rounding
remainder. The coefficient matrices certify curvature `γ+ε`; the proved
quadratic remainder bound spends `ε` and leaves curvature `γ` for the actual
Hessian. -/
theorem bernstein_hessian_quadratic_lower_with_error_of_ldl
    {ι n X : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (basis : ι → X → ℝ)
    (hessian error : X → Matrix n n ℝ)
    (γ ε : ℚ) (x : X) (v : n → ℝ)
    (coeff l linv : ι → Matrix n n ℚ)
    (pivots : ι → n → ℚ)
    (hbasis_nonneg : ∀ i, 0 ≤ basis i x)
    (hbasis_sum : ∑ i, basis i x = 1)
    (hfactor : ∀ i,
      coeff i - (γ+ε) • (1 : Matrix n n ℚ) =
        l i * Matrix.diagonal (pivots i) * (l i).transpose)
    (hinverse : ∀ i, l i * linv i = 1)
    (hpivots : ∀ i j, 0 < pivots i j)
    (hrepresentation : hessian x =
      (∑ i, basis i x • (coeff i).map ((↑) : ℚ → ℝ)) + error x)
    (herror : -(ε : ℝ) * ∑ j, v j ^ 2 ≤ quadraticForm (error x) v) :
    (γ : ℝ) * ∑ j, v j ^ 2 ≤ quadraticForm (hessian x) v := by
  let coeffR : ι → Matrix n n ℝ := fun i => (coeff i).map ((↑) : ℚ → ℝ)
  have hcoeff : ∀ i,
      (coeffR i - ((γ+ε : ℚ) : ℝ) • (1 : Matrix n n ℝ)).PosSemidef := by
    intro i
    have hpos :
        ((coeff i - (γ+ε) • (1 : Matrix n n ℚ)).map
          ((↑) : ℚ → ℝ)).PosDef :=
      rational_ldl_posDef (coeff i - (γ+ε) • (1 : Matrix n n ℚ))
        (l i) (linv i) (pivots i) (hfactor i) (hinverse i) (hpivots i)
    have hmap :
        ((coeff i - (γ+ε) • (1 : Matrix n n ℚ)).map
          ((↑) : ℚ → ℝ)) =
          coeffR i - ((γ+ε : ℚ) : ℝ) • (1 : Matrix n n ℝ) := by
      ext a b
      by_cases hab : a=b
      · subst b
        simp [coeffR, Matrix.map_apply]
      · simp [coeffR, Matrix.map_apply, hab]
    rw [hmap] at hpos
    exact hpos.posSemidef
  have hcoeff' : ∀ i,
      (coeffR i - ((γ : ℝ) + (ε : ℝ)) • (1 : Matrix n n ℝ)).PosSemidef := by
    intro i
    simpa only [Rat.cast_add] using hcoeff i
  apply bernstein_hessian_quadratic_lower_with_error
    basis coeffR hessian error (γ : ℝ) (ε : ℝ) x v
    hbasis_nonneg hbasis_sum hcoeff'
  · simpa [coeffR] using hrepresentation
  · exact herror

end

def tupleSimplexIndex {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (v : Fin d → ι) : SimplexIndex ι d :=
  ⟨Sym.ofVector ⟨List.ofFn v, by simp⟩, by
    rw [Finset.mem_sym_iff]
    intro a _
    exact Finset.mem_univ a⟩

private theorem tupleSimplexIndex_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (v : Fin d → ι) (t : SimplexIndex ι d)
    (h : ((List.ofFn v : List ι) : Multiset ι) = t.1.val) :
    tupleSimplexIndex v = t := by
  apply Subtype.ext
  apply Sym.ext
  simpa [tupleSimplexIndex, Sym.ofVector] using h

theorem forall_simplexIndex_iff_sorted {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {d : ℕ} {P : SimplexIndex ι d → Prop} :
    (∀ t : SimplexIndex ι d, P t) ↔
      ∀ v : Fin d → ι, (∀ i j : Fin d, i ≤ j → v i ≤ v j) → P (tupleSimplexIndex v) := by
  constructor
  · intro h v _
    exact h _
  · intro h t
    set l := t.1.val.sort (· ≤ ·)
    have hlen : l.length = d := (Multiset.length_sort (r := (· ≤ ·))).trans t.1.property
    have hsort : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort (r := (· ≤ ·)) t.1.val
    have heq : (l : Multiset ι) = t.1.val := Multiset.sort_eq (r := (· ≤ ·)) t.1.val
    let v : Fin d → ι := fun i => l.get (i.cast hlen.symm)
    have hv_mono : ∀ i j : Fin d, i ≤ j → v i ≤ v j := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (List.pairwise_iff_get.mp hsort) (i.cast hlen.symm) (j.cast hlen.symm) hlt
    have hv_list : List.ofFn v = l := by
      apply List.ext_get (by simp [hlen])
      intro k hk1 hk2
      simp [v]
    rw [← tupleSimplexIndex_eq v t (by simpa only [hv_list] using heq)]
    exact h v hv_mono

theorem forall_simplexIndex_five_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {P : SimplexIndex ι 5 → Prop} :
    (∀ t : SimplexIndex ι 5, P t) ↔
      ∀ a0 a1 a2 a3 a4 : ι,
        a0 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
        P (tupleSimplexIndex ![a0, a1, a2, a3, a4]) := by
  constructor
  · intro h a0 a1 a2 a3 a4 _ _ _ _
    exact h _
  · intro h t
    set l := t.1.val.sort (· ≤ ·)
    have hlen : l.length = 5 := (Multiset.length_sort (r := (· ≤ ·))).trans t.1.property
    have hsort : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort (r := (· ≤ ·)) t.1.val
    have heq : (l : Multiset ι) = t.1.val := Multiset.sort_eq (r := (· ≤ ·)) t.1.val
    rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩
    all_goals cases hlen
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true, List.Pairwise.nil] at hsort
    rw [← tupleSimplexIndex_eq ![a0, a1, a2, a3, a4] t (by
      simpa [List.ofFn_succ, List.ofFn_zero] using heq)]
    exact h a0 a1 a2 a3 a4 hsort.1.1 hsort.2.1.1 hsort.2.2.1.1 hsort.2.2.2

theorem forall_simplexIndex_six_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {P : SimplexIndex ι 6 → Prop} :
    (∀ t : SimplexIndex ι 6, P t) ↔
      ∀ a0 a1 a2 a3 a4 a5 : ι,
        a0 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
        P (tupleSimplexIndex ![a0, a1, a2, a3, a4, a5]) := by
  constructor
  · intro h a0 a1 a2 a3 a4 a5 _ _ _ _ _
    exact h _
  · intro h t
    set l := t.1.val.sort (· ≤ ·)
    have hlen : l.length = 6 := (Multiset.length_sort (r := (· ≤ ·))).trans t.1.property
    have hsort : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort (r := (· ≤ ·)) t.1.val
    have heq : (l : Multiset ι) = t.1.val := Multiset.sort_eq (r := (· ≤ ·)) t.1.val
    rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩
    all_goals cases hlen
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true, List.Pairwise.nil] at hsort
    rw [← tupleSimplexIndex_eq ![a0, a1, a2, a3, a4, a5] t (by
      simpa [List.ofFn_succ, List.ofFn_zero] using heq)]
    exact h a0 a1 a2 a3 a4 a5 hsort.1.1 hsort.2.1.1 hsort.2.2.1.1 hsort.2.2.2.1.1 hsort.2.2.2.2

end DiskCovering.Energy.Simplex.SimplexBernstein
