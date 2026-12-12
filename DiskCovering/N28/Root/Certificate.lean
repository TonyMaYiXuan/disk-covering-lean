module

public import DiskCovering.N28.Root.Model
public import DiskCovering.N28.Root.MatrixData
public import DiskCovering.Exact.Root.RationalContractionBounds
public import DiskCovering.Energy.Graph.IntervalMatrixPositive
public import DiskCovering.Exact.Root.BoxContraction
public import DiskCovering.Exact.Root.BoxCoordinateMeanValue
meta import DiskCovering.N28.Root.Model
meta import DiskCovering.N28.Root.MatrixData
meta import DiskCovering.Exact.Root.RationalContractionBounds
meta import DiskCovering.Energy.Graph.IntervalMatrixPositive
meta import DiskCovering.Exact.Root.BoxContraction
meta import DiskCovering.Exact.Root.BoxCoordinateMeanValue

@[expose] public section

set_option maxRecDepth 8192

namespace DiskCovering.N28.Root
open Expr Exact.Interval Energy.Graph.IntervalMatrixPositive
open scoped BigOperators

def midpointBox (i : Fin 52) := pointBounds (midpointQ i)
noncomputable def midpoint : Vector := fun i => (midpointQ i : ℝ)
def fBound : Bounds := ⟨-1/10^70,1/10^70⟩
def jBound (i j : Fin 52) : Bounds :=
  ⟨jacobianQ i j - 2/10^10, jacobianQ i j + 2/10^10⟩

def fits (b : Fin 52 → Bounds) (e : Expr) (target : Bounds) : Bool :=
  match e.bounds b with
  | none => false
  | some w => decide (CheckSubset w target)

theorem fits_sound {b : Fin 52 → Bounds} {x : Vector} (hx : ∀ i, Contains (b i) (x i))
    {e : Expr} {w : Bounds} (h : fits b e w = true) : Regular x e ∧ Contains w (eval x e) := by
  cases he : e.bounds b with
  | none => simp [fits,he] at h
  | some v =>
    have hw : CheckSubset v w := of_decide_eq_true (by simpa only [fits,he] using h)
    obtain ⟨hr,hv⟩ := bounds_sound hx e he
    exact ⟨hr, Exact.Interval.subset hw hv⟩

theorem regular_of_checked {b : Fin 52 → Bounds} {x : Vector} (hx : ∀ i, Contains (b i) (x i))
    {e : Expr} (h : (e.bounds b).isSome = true) : Regular x e := by
  cases he : e.bounds b with
  | none => simp [he] at h
  | some w => exact (bounds_sound hx e he).1

/-- Directional derivative and center-value gates are performed on the actual
52 coordinate expressions. The rational Jacobian proposal has a much coarser
scale than the root. Independent small residuals suffice for this contraction. -/
abbrev ArithmeticRows : Prop :=
  ∀ i : Fin 52, fits midpointBox (equation i) fBound = true ∧
    ((equation i).bounds inputBox).isSome = true ∧
    ∀ j : Fin 52, fits inputBox (partialE j (equation i)) (jBound i j) = true

def arithmeticGate : Bool := decide ArithmeticRows

private theorem arithmetic_rows_checked : ArithmeticRows := by native_decide

theorem arithmetic_checked : arithmeticGate = true :=
  @decide_eq_true ArithmeticRows _ arithmetic_rows_checked

private theorem arithmetic_rows (i : Fin 52) :
    fits midpointBox (equation i) fBound = true ∧ ((equation i).bounds inputBox).isSome = true ∧
      ∀ j : Fin 52, fits inputBox (partialE j (equation i)) (jBound i j) = true :=
  arithmetic_rows_checked i

private theorem valid_level_domains : ∀ k : Fin 23,
    ((level k).bounds inputBox).isSome = true := by native_decide

theorem stationary_derivative {x : Vector} (hx : InBox x) (k : Fin 23) (j : Fin 28) :
    deriv (fun t => eval (Function.update x (qIndex j) t) (level k)) (x (qIndex j)) =
      eval x (partialE (qIndex j) (level k)) :=
  (partial_correct x _ _ (regular_of_checked hx (valid_level_domains k))).deriv

/-- On the isolated box the stationarity rows are literal sums of derivatives
of the 23 real contact functions, with their original normalized weights. -/
theorem IsRoot.stationary {x : Vector} (hx : IsRoot x) (j : Fin 28) :
    (∑ k : Fin 23, x (muIndex k) *
      deriv (fun t => eval (Function.update x (qIndex j) t) (level k)) (x (qIndex j))) = 0 := by
  let i : Fin 52 := ⟨23+j.val,by omega⟩
  have h := congrFun hx.2 i
  change eval x (equation i) = 0 at h
  have hrow : equation i = stationarity j := by
    simp [equation,i,show ¬23+j.val<23 by omega,show 23+j.val<51 by omega]
  rw [hrow] at h
  simp only [stationarity,eval_sumE,List.map_ofFn,Function.comp_def,Fin.sum_ofFn,eval_prod,eval] at h
  simpa only [stationary_derivative hx.1] using h

noncomputable def Y : Matrix (Fin 52) (Fin 52) ℝ := fun i j => preconditionerQ i j
noncomputable def J : Matrix (Fin 52) (Fin 52) ℝ := fun i j => jacobianQ i j
noncomputable def newton (x : Vector) : Vector := x - Y.mulVec (system x)

def residualBound (i j : Fin 52) : Bounds :=
  subBounds (pointBounds (if i = j then 1 else 0))
    (sumBounds (fun k => mulBounds (pointBounds (preconditionerQ i k)) (jBound k j)))

def centerBound (i : Fin 52) := sumBounds (fun k =>
  mulBounds (pointBounds (preconditionerQ i k)) fBound)

private theorem numeric_estimates :
    (∀ i : Fin 52, ∑ j, |((1 : Matrix (Fin 52) (Fin 52) ℚ) - jacobianQ * preconditionerQ) i j|
      ≤ 1/4) ∧ (∀ i j : Fin 52, absUpper (residualBound i j) ≤ 1/104) ∧
      (∀ i : Fin 52, absUpper (centerBound i) ≤ halfWidthQ/4) := by native_decide

theorem Y_injective : Function.Injective Y.mulVec := by
  apply Exact.Root.PolynomialContraction.preconditioner_injective Y J
  have hcast := Exact.Root.RationalContractionBounds.residual_cast J Y jacobianQ preconditionerQ
    (fun _ _ => rfl) (fun _ _ => rfl)
  have h := Exact.Root.RationalContractionBounds.row_norm_le _ _ hcast (1/4) (by norm_num) numeric_estimates.1
  simpa using h

noncomputable def jac (x : Vector) (i j : Fin 52) := eval x (partialE j (equation i))
noncomputable def newtonJac (x : Vector) (i j : Fin 52) : ℝ :=
  (if i = j then 1 else 0) - ∑ k, Y i k * jac x k j

theorem jac_range {x : Vector} (hx : InBox x) (i j : Fin 52) :
    Contains (jBound i j) (jac x i j) :=
  (fits_sound hx ((arithmetic_rows i).2.2 j)).2

theorem newtonJac_range {x : Vector} (hx : InBox x) (i j : Fin 52) :
    |newtonJac x i j| ≤ 1/104 := by
  have hid : Contains (pointBounds (if i = j then 1 else 0 : ℚ)) (if i = j then 1 else 0 : ℝ) := by
    by_cases he : i = j <;> simp [he,Contains,pointBounds]
  have hprod := sumBounds_contains (fun k => mulBounds_contains
    (pointBounds_contains (preconditionerQ i k)) (jac_range hx k j))
  have h := absUpper_sound (subBounds_contains hid hprod)
  have hq : (absUpper (residualBound i j) : ℝ) ≤ 1/104 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (numeric_estimates.2.1 i j)
  exact h.trans hq

theorem newton_partial {x : Vector} (hx : InBox x) (i j : Fin 52) :
    HasDerivAt (fun t => newton (Function.update x j t) i) (newtonJac x i j) (x j) := by
  have hcoord : HasDerivAt (fun t => Function.update x j t i)
      (if i = j then 1 else 0) (x j) := by
    by_cases he : i = j
    · subst i
      simpa only [Function.update_self] using! hasDerivAt_id' (x j)
    · simpa [Function.update_of_ne he,he] using hasDerivAt_const (x j) (x i)
  have hrow (k : Fin 52) : HasDerivAt (fun t => Y i k * system (Function.update x j t) k)
      (Y i k * jac x k j) (x j) :=
    (partial_correct x j (equation k) (regular_of_checked hx (arithmetic_rows k).2.1)).const_mul _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hrow k)
  simpa only [newton, Pi.sub_apply, Matrix.mulVec, dotProduct, newtonJac] using! hcoord.sub hsum

private theorem box_iff {x : Vector} :
    x ∈ Exact.Root.BoxContraction.box midpoint (halfWidthQ : ℝ) ↔ InBox x := by
  change (∀ i, |x i - (midpointQ i : ℝ)| ≤ _) ↔ ∀ i, _
  apply forall_congr'
  intro i
  simp only [Exact.Interval.Contains, inputBox, Rat.cast_sub, Rat.cast_add, _root_.abs_le]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

private theorem coord_lipschitz {x y : Vector} (hx : InBox x) (hy : InBox y) (i : Fin 52) :
    |newton x i - newton y i| ≤ (1/2) * ‖x - y‖ := by
  let lo : Vector := fun i => (inputBox i).lo
  let hi : Vector := fun i => (inputBox i).hi
  have h := Exact.Root.BoxCoordinateMeanValue.abs_sub_le (fun x => newton x i) (fun j x => newtonJac x i j)
    (lo := lo) (hi := hi) (M := (1:ℝ)/104) (by norm_num)
    (fun z h j => newton_partial h i j) (fun z h j => newtonJac_range h i j) hx hy
  convert h using 1
  norm_num

theorem exists_unique : ∃! x : Vector, IsRoot x := by
  have hcenter (i : Fin 52) : |Y.mulVec (system midpoint) i| ≤ (halfWidthQ : ℝ)/4 := by
    have hprod := sumBounds_contains (fun k => mulBounds_contains
      (pointBounds_contains (preconditionerQ i k))
      (fits_sound (fun j => pointBounds_contains (midpointQ j)) (arithmetic_rows k).1).2)
    have h := absUpper_sound hprod
    have hq : (absUpper (centerBound i) : ℝ) ≤ (halfWidthQ : ℝ)/4 := by
      exact_mod_cast numeric_estimates.2.2 i
    exact h.trans hq
  have hρ : (0 : ℝ) ≤ (halfWidthQ : ℝ) := by norm_num [halfWidthQ]
  obtain ⟨x,hx,hzero,hunique⟩ := Exact.Root.BoxContraction.exists_zero_and_unique system Y midpoint
    (halfWidthQ : ℝ) ((halfWidthQ : ℝ)/4) (1/2) hρ (by positivity)
    (by norm_num) (by norm_num) (by linarith) Y_injective hcenter
    (fun x hx y hy i => coord_lipschitz (box_iff.mp hx) (box_iff.mp hy) i)
  exact ⟨x,⟨box_iff.mp hx,hzero⟩,fun y hy => hunique y (box_iff.mpr hy.1) hy.2⟩

noncomputable def exactRoot : Vector := Classical.choose exists_unique
theorem exactRoot_isRoot : IsRoot exactRoot := (Classical.choose_spec exists_unique).1
theorem eq_exactRoot {x : Vector} (hx : IsRoot x) : x = exactRoot :=
  (Classical.choose_spec exists_unique).2 x hx

end DiskCovering.N28.Root
