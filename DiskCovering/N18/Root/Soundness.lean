module

public import DiskCovering.N18.Root.Check
public import DiskCovering.N18.Root.QuadraticBounds
public import DiskCovering.Exact.Root.RootIsolation
public import DiskCovering.Exact.Matrix.HarmonicResponse

@[expose] public section

/-! From the actual rational inequalities to a unique real zero.

The proof uses the sup norm on the 174 coordinates and an exact quadratic
difference formula.  In particular, no claim about an external numerical
solver is used, and invertibility of the preconditioner is proved separately
from existence of a fixed point.
-/

namespace DiskCovering.N18.Root
open Exact.Root (exists_unique_zero_of_contraction preconditioned)
open scoped BigOperators Matrix NNReal
noncomputable section

def inverseMatrix : Matrix Dim Dim ℝ := Y

def J : Matrix Dim Dim ℝ := fun i j => (jacobianQ x0Q i j : ℝ)
def E : Matrix Dim Dim ℝ := 1 - inverseMatrix * J

def A : Vector →ₗ[ℝ] Vector where
  toFun := Matrix.mulVec inverseMatrix
  map_add' := by intro x y; exact Matrix.mulVec_add inverseMatrix x y
  map_smul' := by
    intro a x
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

def T (x : Vector) : Vector := preconditioned F A x

theorem E_entry (i j : Dim) : E i j = (residualQ i j : ℝ) := by
  rw [E, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply]
  simp [residualQ,inverseMatrix,Y,J,apply_ite]

theorem E_row (i : Dim) : (∑ j : Dim, |E i j|) = (residualRowQ i : ℝ) := by
  simp [E_entry,residualRowQ]

theorem A_F_x0 (i : Dim) : A (F x0) i = (correctionQ i : ℝ) := by
  simp only [A,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mulVec,dotProduct,correctionQ,
    F,Fq,inverseMatrix,Y,Rat.cast_sum,Rat.cast_mul,systemCached_eq]
  apply Finset.sum_congr rfl
  intro k _
  rw [show (system k).eval x0 = ((system k).evalQ x0Q : ℝ) from
    (system k).eval_cast x0Q]

theorem curvatureQ_nonneg (i : Dim) : 0 ≤ curvatureQ i :=
  (system i).curvature_nonneg

theorem transformedCurvatureQ_nonneg (i : Dim) : 0 ≤ transformedCurvatureQ i := by
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (abs_nonneg _) (curvatureQ_nonneg k))

theorem sum_abs_mul_bound (M : Matrix Dim Dim ℝ) (v : Vector) (i : Dim) :
    |M.mulVec v i| ≤ (∑ j : Dim, |M i j|)*‖v‖ := by
  calc
    |∑ j : Dim, M i j*v j| ≤ ∑ j : Dim, |M i j*v j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Dim, |M i j| * |v j| := by simp only [abs_mul]
    _ ≤ ∑ j : Dim, |M i j| * ‖v‖ :=
      Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (abs_apply_le_norm v j) (abs_nonneg _))
    _ = _ := by rw [Finset.sum_mul]

theorem residual_row_le {r : ℚ} (hc : boxCheck r = true) (i : Dim) :
    (∑ j : Dim, |E i j|) ≤ (lipschitzBound : ℝ) := by
  obtain ⟨hr,_,_,hrows,_⟩ := boxCheck_sound hc
  rw [E_row]
  exact_mod_cast (le_trans (le_add_of_nonneg_right
    (mul_nonneg hr.le (transformedCurvatureQ_nonneg i))) (hrows i))

/-- `I - YJ` having norm below one proves `YJ` invertible, and hence `Y`
invertible. This prevents a fixed point of the preconditioned map from
being mistaken for a zero when a singular preconditioner is supplied. -/
theorem A_injective {r : ℚ} (hc : boxCheck r = true) : Function.Injective A := by
  obtain ⟨_,hq0,hq1,_,_⟩ := boxCheck_sound hc
  have hres : Exact.Matrix.HarmonicResponse.rowNorm E ≤ (lipschitzBound : ℝ) :=
    Exact.Matrix.HarmonicResponse.rowNorm_le _ (by exact_mod_cast hq0) (residual_row_le hc)
  have hp : IsUnit (inverseMatrix*J) := Exact.Matrix.HarmonicResponse.isUnit_of_inverse_residual
    (inverseMatrix*J) 1 (by simpa only [E,Matrix.one_mul] using hres) (by exact_mod_cast hq1)
  have hdet : (inverseMatrix*J).det ≠ 0 := ((inverseMatrix*J).isUnit_iff_isUnit_det.mp hp).ne_zero
  have hy : inverseMatrix.det ≠ 0 := by
    intro hz
    apply hdet
    rw [Matrix.det_mul,hz,zero_mul]
  have hunit : IsUnit inverseMatrix := inverseMatrix.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr hy)
  exact Matrix.mulVec_injective_iff_isUnit.mpr hunit

def R (x y : Vector) : Vector := fun k => (system k).remainder x0 x y

theorem F_difference (x y : Vector) : F x-F y = J.mulVec (x-y)+R x y := by
  ext k
  have h := (system k).difference_identity x0 x y
  rw [(system k).linearAt_eq_sum_derivative] at h
  simp_rw [show ∀ j : Dim, (system k).derivative x0 j =
    ((system k).derivativeQ x0Q j : ℝ) from (system k).derivative_cast x0Q] at h
  simpa [F,J,R,jacobianQ,Matrix.mulVec,dotProduct] using h

theorem T_difference (x y : Vector) :
    T x-T y = E.mulVec (x-y)-inverseMatrix.mulVec (R x y) := by
  have h : T x-T y = (x-y)-inverseMatrix.mulVec (F x-F y) := by
    simp only [T,preconditioned,A,LinearMap.coe_mk,AddHom.coe_mk,
      Matrix.mulVec_sub]
    abel
  rw [h,F_difference,Matrix.mulVec_add]
  simp only [E,Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec]
  abel

theorem R_bound {r : ℝ} (hr : 0 ≤ r) {x y : Vector}
    (hx : x ∈ Box x0 r) (hy : y ∈ Box x0 r) (k : Dim) :
    |R x y k| ≤ (curvatureQ k : ℝ)*r*‖x-y‖ :=
  (system k).remainder_bound x0 x y r ‖x-y‖ hr (norm_nonneg _) hx hy
    (abs_sub_apply_le_norm x y)

theorem transformed_R_bound {r : ℝ} (hr : 0 ≤ r) {x y : Vector}
    (hx : x ∈ Box x0 r) (hy : y ∈ Box x0 r) (i : Dim) :
    |inverseMatrix.mulVec (R x y) i| ≤ (transformedCurvatureQ i : ℝ)*r*‖x-y‖ := by
  calc
    |∑ k : Dim, inverseMatrix i k*R x y k| ≤ ∑ k : Dim, |inverseMatrix i k*R x y k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Dim, |inverseMatrix i k| * |R x y k| := by simp only [abs_mul]
    _ ≤ ∑ k : Dim, |inverseMatrix i k| * ((curvatureQ k : ℝ)*r*‖x-y‖) := by
      exact Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (R_bound hr hx hy k) (abs_nonneg _))
    _ = (∑ k : Dim, |inverseMatrix i k| * (curvatureQ k : ℝ))*r*‖x-y‖ := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by simp [transformedCurvatureQ,inverseMatrix,Y]

theorem T_coordinate_lipschitz {r : ℚ} (hc : boxCheck r = true)
    {x y : Vector} (hx : x ∈ Box x0 (r : ℝ)) (hy : y ∈ Box x0 (r : ℝ))
    (i : Dim) : |T x i-T y i| ≤ (lipschitzBound : ℝ)*‖x-y‖ := by
  obtain ⟨hr,_,_,hrows,_⟩ := boxCheck_sound hc
  have hid := congrFun (T_difference x y) i
  change T x i-T y i = E.mulVec (x-y) i-inverseMatrix.mulVec (R x y) i at hid
  rw [hid]
  calc
    _ ≤ |E.mulVec (x-y) i| + |inverseMatrix.mulVec (R x y) i| := by
      simpa using abs_sub_le (E.mulVec (x-y) i) 0 (inverseMatrix.mulVec (R x y) i)
    _ ≤ (residualRowQ i : ℝ)*‖x-y‖+
        (transformedCurvatureQ i : ℝ)*(r : ℝ)*‖x-y‖ := by
      exact add_le_add (by simpa only [E_row] using sum_abs_mul_bound E (x-y) i)
        (transformed_R_bound (by exact_mod_cast hr.le) hx hy i)
    _ = ((residualRowQ i : ℝ)+(r : ℝ)*(transformedCurvatureQ i : ℝ))*‖x-y‖ := by ring
    _ ≤ (lipschitzBound : ℝ)*‖x-y‖ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hrows i) (norm_nonneg _)

theorem T_lipschitz {r : ℚ} (hc : boxCheck r = true)
    {x y : Vector} (hx : x ∈ Box x0 (r : ℝ)) (hy : y ∈ Box x0 (r : ℝ)) :
    ‖T x-T y‖ ≤ (lipschitzBound : ℝ)*‖x-y‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg
    (by exact_mod_cast (boxCheck_sound hc).2.1) (norm_nonneg _))).mpr
  intro i
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using T_coordinate_lipschitz hc hx hy i

theorem T_mapsTo {r : ℚ} (hc : boxCheck r = true) :
    Set.MapsTo T (Box x0 (r : ℝ)) (Box x0 (r : ℝ)) := by
  obtain ⟨hr,hq0,_,_,hself⟩ := boxCheck_sound hc
  have hq0R : 0 ≤ (lipschitzBound : ℝ) := by exact_mod_cast hq0
  have hc0 : x0 ∈ Box x0 (r : ℝ) := by
    intro i
    simpa using (show (0 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr.le)
  intro x hx i
  have hn : ‖x-x0‖ ≤ (r : ℝ) := (box_iff_norm (by exact_mod_cast hr.le)).mp hx
  have hid : T x0 i-x0 i = -(correctionQ i : ℝ) := by
    change x0 i-A (F x0) i-x0 i = _
    rw [A_F_x0]
    ring
  calc
    |T x i-x0 i| ≤ |T x i-T x0 i| + |T x0 i-x0 i| := abs_sub_le _ _ _
    _ ≤ (lipschitzBound : ℝ)*‖x-x0‖ + |(correctionQ i : ℝ)| := by
      rw [hid,abs_neg]
      exact add_le_add (T_coordinate_lipschitz hc hx hc0 i) le_rfl
    _ ≤ (lipschitzBound : ℝ)*(r : ℝ) + |(correctionQ i : ℝ)| := by
      exact add_le_add (mul_le_mul_of_nonneg_left hn hq0R) le_rfl
    _ ≤ (r : ℝ) := by exact_mod_cast (by linarith [hself i] :
      lipschitzBound*r + |correctionQ i| ≤ r)

theorem exists_unique_zero_in_box {r : ℚ} (hc : boxCheck r = true) :
    ∃! z : Box x0 (r : ℝ), F z = 0 := by
  obtain ⟨hr,hq0,hq1,_,_⟩ := boxCheck_sound hc
  let q : ℝ≥0 := ⟨(lipschitzBound : ℝ),by exact_mod_cast hq0⟩
  have hmap : Set.MapsTo (preconditioned F A) (Box x0 (r : ℝ))
      (Box x0 (r : ℝ)) := T_mapsTo hc
  have hcon : ContractingWith q (hmap.restrict (preconditioned F A)
      (Box x0 (r : ℝ)) (Box x0 (r : ℝ))) := by
    refine ⟨?_, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    · change (lipschitzBound : ℝ) < 1
      exact_mod_cast hq1
    · intro x y
      simp only [Subtype.dist_eq, dist_eq_norm]
      exact T_lipschitz hc x.property y.property
  apply exists_unique_zero_of_contraction F A (A_injective hc)
    (Box x0 (r : ℝ)) q (box_complete x0 (r : ℝ)) hmap hcon
  refine ⟨x0,?_⟩
  intro i
  simpa using (show (0 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr.le)

/-- The fourth certificate slot: the checked actual integer data imply an
isolated zero of the actual 174 equations, without a geometric premise. -/
theorem sound (hc : check actual = true) :
    ∃! z : Box x0 (innerRadius : ℝ), F z = 0 := by
  simp only [check,Bool.and_eq_true] at hc
  exact exists_unique_zero_in_box hc.1.2

end
end DiskCovering.N18.Root
