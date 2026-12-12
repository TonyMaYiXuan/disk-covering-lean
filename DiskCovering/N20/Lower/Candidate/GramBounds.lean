module

public import DiskCovering.N20.Lower.Candidate.IntervalPositive
public import DiskCovering.N20.Lower.Candidate.AnchorIsolation

@[expose] public section

/-! Exact Gram-form arithmetic and its rational interval interpretation.
Weights may be negative: the stress includes the signed anchor multipliers.
Only the separate positivity certificate asserts positivity of the result.
-/

namespace DiskCovering.N20.Lower.Candidate.GramBounds
open Geometry.Basic (sqNorm vsub)

open scoped BigOperators Matrix
open Exact.Interval
open DiskCovering.N20.Lower.Candidate.IntervalPositive
open Energy.Graph.IntervalMatrixPositive (sumBounds sumBounds_contains)

noncomputable def gram {E C : Type*} [Fintype E]
    (w : E → ℝ) (rows : E → C → ℝ) : Matrix C C ℝ :=
  fun i j => ∑ e, w e * rows e i * rows e j

def gramBounds {E C : Type*} [Fintype E]
    (w : E → Bounds) (rows : E → C → Bounds) : Matrix C C Bounds :=
  fun i j => sumBounds (fun e =>
    mulBounds (mulBounds (w e) (rows e i)) (rows e j))

theorem gramBounds_contains {E C : Type*} [Fintype E]
    {wb : E → Bounds} {rb : E → C → Bounds}
    {w : E → ℝ} {r : E → C → ℝ}
    (hw : ∀ e, Contains (wb e) (w e))
    (hr : ∀ e i, Contains (rb e i) (r e i)) :
    ∀ i j, Contains (gramBounds wb rb i j) (gram w r i j) := by
  intro i j
  exact sumBounds_contains (fun e =>
    mulBounds_contains (mulBounds_contains (hw e) (hr e i)) (hr e j))

theorem quadratic_add {C : Type*} [Fintype C]
    (A B : Matrix C C ℝ) (x : C → ℝ) :
    quadratic (A + B) x = quadratic A x + quadratic B x := by
  simp only [quadratic, Energy.Graph.GramDomination.quad, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem quadratic_sub {C : Type*} [Fintype C]
    (A B : Matrix C C ℝ) (x : C → ℝ) :
    quadratic (A - B) x = quadratic A x - quadratic B x :=
  Energy.Graph.GramDomination.quad_sub A B x

theorem quadratic_smul {C : Type*} [Fintype C]
    (s : ℝ) (A : Matrix C C ℝ) (x : C → ℝ) :
    quadratic (s • A) x = s * quadratic A x := by
  simp only [quadratic, Energy.Graph.GramDomination.quad, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

theorem quadratic_gram {E C : Type*} [Fintype E] [Fintype C]
    (w : E → ℝ) (rows : E → C → ℝ) (x : C → ℝ) :
    quadratic (gram w rows) x = ∑ e, w e * (∑ i, rows e i * x i) ^ 2 :=
  Energy.Graph.GramDomination.quad_gram_identity _ rows w (fun _ _ => rfl) x

section Augmented

variable {E A C V : Type*} [Fintype E] [Fintype A] [Fintype C]

noncomputable def augmentedMatrix (lx ly : E → C → ℝ) (kx ky : A → C → ℝ)
    (rodJac : E → C → ℝ) (anchorJac : A → C → ℝ)
    (w : E → ℝ) (mu : A → ℝ) (nu gamma lam : ℝ) : Matrix C C ℝ :=
  (gram w lx + gram w ly + gram mu kx + gram mu ky) +
    gamma • (gram (fun e => (w e) ^ 2) rodJac +
      gram (fun _ : A => nu ^ 2) anchorJac) -
    lam • (gram (fun _ : A => 1) kx + gram (fun _ : A => 1) ky)

/-- Bind the matrix form to the literal rod/anchor geometry.  The six
linear-action equalities are the entire coordinate obligation; no inequality
or isolation conclusion is assumed in this representation theorem. -/
theorem augmentedMatrix_represents
    (tail head : E → V) (anchor : A → V) (zStar d : V → Point)
    (lx ly : E → C → ℝ) (kx ky : A → C → ℝ)
    (rodJac : E → C → ℝ) (anchorJac : A → C → ℝ)
    (w : E → ℝ) (mu : A → ℝ) (nu gamma lam : ℝ) (x : C → ℝ)
    (hlx : ∀ e, (∑ i, lx e i * x i) = (d (tail e)).1 - (d (head e)).1)
    (hly : ∀ e, (∑ i, ly e i * x i) = (d (tail e)).2 - (d (head e)).2)
    (hkx : ∀ a, (∑ i, kx a i * x i) = (d (anchor a)).1)
    (hky : ∀ a, (∑ i, ky a i * x i) = (d (anchor a)).2)
    (hr : ∀ e, (∑ i, rodJac e i * x i) =
      DiskCovering.N20.Lower.Candidate.AnchorIsolation.rodDerivative tail head zStar d e)
    (ha : ∀ a, (∑ i, anchorJac a i * x i) =
      DiskCovering.N20.Lower.Candidate.AnchorIsolation.anchorDerivative anchor zStar d a) :
    quadratic (augmentedMatrix lx ly kx ky rodJac anchorJac w mu nu gamma lam) x =
      DiskCovering.N20.Lower.Candidate.AnchorIsolation.augmentedForm tail head anchor zStar w mu nu gamma lam d := by
  simp only [augmentedMatrix, quadratic_add, quadratic_sub, quadratic_smul,
    quadratic_gram, hlx, hly, hkx, hky, hr, ha]
  simp only [DiskCovering.N20.Lower.Candidate.AnchorIsolation.augmentedForm, DiskCovering.N20.Lower.Candidate.AnchorIsolation.stressForm,
    DiskCovering.N20.Lower.Candidate.AnchorIsolation.jacobianForm, DiskCovering.N20.Lower.Candidate.AnchorIsolation.anchorSquare, sqNorm, vsub]
  simp only [mul_pow, mul_add, Finset.sum_add_distrib, Finset.mul_sum, one_mul]
  ring

def addMatrix {D C : Type*} (X Y : Matrix D C Bounds) : Matrix D C Bounds :=
  fun i j => addBounds (X i j) (Y i j)

def subMatrix {D C : Type*} (X Y : Matrix D C Bounds) : Matrix D C Bounds :=
  fun i j => subBounds (X i j) (Y i j)

def scaleMatrix {D C : Type*} (q : ℚ) (X : Matrix D C Bounds) : Matrix D C Bounds :=
  fun i j => scaleBounds (X i j) q

theorem addMatrix_contains {D C : Type*}
    {X Y : Matrix D C Bounds} {x y : Matrix D C ℝ}
    (hx : ∀ i j, Contains (X i j) (x i j))
    (hy : ∀ i j, Contains (Y i j) (y i j)) :
    ∀ i j, Contains (addMatrix X Y i j) ((x+y) i j) := by
  intro i j; exact addBounds_contains (hx i j) (hy i j)

theorem subMatrix_contains {D C : Type*}
    {X Y : Matrix D C Bounds} {x y : Matrix D C ℝ}
    (hx : ∀ i j, Contains (X i j) (x i j))
    (hy : ∀ i j, Contains (Y i j) (y i j)) :
    ∀ i j, Contains (subMatrix X Y i j) ((x-y) i j) := by
  intro i j; exact subBounds_contains (hx i j) (hy i j)

theorem scaleMatrix_contains {D C : Type*}
    (q : ℚ) {X : Matrix D C Bounds} {x : Matrix D C ℝ}
    (hx : ∀ i j, Contains (X i j) (x i j)) :
    ∀ i j, Contains (scaleMatrix q X i j) (((q : ℝ) • x) i j) := by
  intro i j
  simpa only [scaleMatrix, Matrix.smul_apply, smul_eq_mul, mul_comm] using scaleBounds_contains (hx i j) q

def augmentedBounds (lx ly : E → C → Bounds) (kx ky : A → C → Bounds)
    (rodJac : E → C → Bounds) (anchorJac : A → C → Bounds)
    (w : E → Bounds) (mu : A → Bounds) (nu gamma lam : ℚ) : Matrix C C Bounds :=
  subMatrix
    (addMatrix
      (addMatrix (addMatrix (addMatrix (gramBounds w lx) (gramBounds w ly))
        (gramBounds mu kx)) (gramBounds mu ky))
      (scaleMatrix gamma (addMatrix
        (gramBounds (fun e => mulBounds (w e) (w e)) rodJac)
        (gramBounds (fun _ : A => pointBounds (nu^2)) anchorJac))))
    (scaleMatrix lam (addMatrix (gramBounds (fun _ : A => pointBounds 1) kx)
      (gramBounds (fun _ : A => pointBounds 1) ky)))

omit [Fintype C] in
theorem augmentedBounds_contains
    (lx ly : E → C → Bounds) (kx ky : A → C → Bounds)
    (rodJac : E → C → Bounds) (anchorJac : A → C → Bounds)
    (w : E → Bounds) (mu : A → Bounds) (nu gamma lam : ℚ)
    (LX LY : E → C → ℝ) (KX KY : A → C → ℝ)
    (RJ : E → C → ℝ) (AJ : A → C → ℝ) (W : E → ℝ) (MU : A → ℝ)
    (hlx : ∀ e i, Contains (lx e i) (LX e i))
    (hly : ∀ e i, Contains (ly e i) (LY e i))
    (hkx : ∀ a i, Contains (kx a i) (KX a i))
    (hky : ∀ a i, Contains (ky a i) (KY a i))
    (hr : ∀ e i, Contains (rodJac e i) (RJ e i))
    (ha : ∀ a i, Contains (anchorJac a i) (AJ a i))
    (hw : ∀ e, Contains (w e) (W e)) (hmu : ∀ a, Contains (mu a) (MU a)) :
    ∀ i j, Contains (augmentedBounds lx ly kx ky rodJac anchorJac w mu nu gamma lam i j)
      (augmentedMatrix LX LY KX KY RJ AJ W MU nu gamma lam i j) := by
  have hw2 : ∀ e, Contains (mulBounds (w e) (w e)) ((W e)^2) := by
    intro e; simpa only [pow_two] using mulBounds_contains (hw e) (hw e)
  have hn2 : ∀ _a : A, Contains (pointBounds (nu^2)) ((nu : ℝ)^2) := by
    intro _
    rw [← Rat.cast_pow nu 2]
    exact pointBounds_contains (nu^2)
  have hOne : Contains (pointBounds 1) (1 : ℝ) := by
    simpa only [Rat.cast_one] using pointBounds_contains 1
  exact subMatrix_contains
    (addMatrix_contains
      (addMatrix_contains (addMatrix_contains (addMatrix_contains
        (gramBounds_contains hw hlx) (gramBounds_contains hw hly))
        (gramBounds_contains hmu hkx)) (gramBounds_contains hmu hky))
      (scaleMatrix_contains gamma (addMatrix_contains
        (gramBounds_contains hw2 hr) (gramBounds_contains hn2 ha))))
    (scaleMatrix_contains lam (addMatrix_contains
      (gramBounds_contains (fun _ => hOne) hkx)
      (gramBounds_contains (fun _ => hOne) hky)))

end Augmented
end DiskCovering.N20.Lower.Candidate.GramBounds
