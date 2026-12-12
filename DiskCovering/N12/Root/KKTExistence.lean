module

public import DiskCovering.N12.Root.KKTExpressions

@[expose] public section

/-! Existence and uniqueness of a zero of the actual fourteen equations in
the original rational box.  This file uses only the three checked rational
gates and the algebraic divided-difference theorem; it does not use the
global covering theorem or the 37-degree polynomial. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N12.Root
open Exact.Root (exists_unique_zero_of_contraction preconditioned)

open DiskCovering.N12.Root.PolynomialBox
open scoped BigOperators Matrix NNReal

noncomputable def kktApproxInverseReal : Matrix (Fin 14) (Fin 14) ℝ :=
  kktApproxInverse.map ((↑) : ℚ → ℝ)

noncomputable def kktDiagonalSlopesReal : Matrix (Fin 14) (Fin 14) ℝ :=
  kktDiagonalSlopes.map ((↑) : ℚ → ℝ)

theorem kkt_inverse_defect_cast :
    (1-kktDiagonalSlopes*kktApproxInverse).map ((↑) : ℚ → ℝ) =
      1-kktDiagonalSlopesReal*kktApproxInverseReal := by
  ext i j
  by_cases hij : i = j
  all_goals
  simp [kktApproxInverseReal, kktDiagonalSlopesReal, Matrix.map_apply,
    Matrix.sub_apply, Matrix.mul_apply, hij]

theorem kktApproxInverseReal_isUnit : IsUnit kktApproxInverseReal := by
  have hentry (i j : Fin 14) :
      |(1-kktDiagonalSlopesReal*kktApproxInverseReal) i j| ≤ (1 : ℝ)/1000 := by
    have hq : |(((1-kktDiagonalSlopes*kktApproxInverse) i j : ℚ) : ℝ)| ≤
        (1 : ℝ)/1000 := by
      have hcast : ((|(1-kktDiagonalSlopes*kktApproxInverse) i j| : ℚ) : ℝ) ≤
          ((1/1000 : ℚ) : ℝ) := Rat.cast_le.mpr (kkt_inverse_bound i j)
      simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hcast
    have he := congrArg (fun A : Matrix (Fin 14) (Fin 14) ℝ => A i j)
      kkt_inverse_defect_cast
    change (((1-kktDiagonalSlopes*kktApproxInverse) i j : ℚ) : ℝ) = _ at he
    rwa [he] at hq
  have hrow (i : Fin 14) :
      ∑ j, |(1-kktDiagonalSlopesReal*kktApproxInverseReal) i j| ≤ (1 : ℝ)/50 := by
    calc
      _ ≤ ∑ _ : Fin 14, (1 : ℝ)/1000 := Finset.sum_le_sum (fun j _ => hentry i j)
      _ ≤ (1 : ℝ)/50 := by norm_num
  exact Exact.Matrix.HarmonicResponse.isUnit_of_inverse_residual
    kktApproxInverseReal kktDiagonalSlopesReal
    (Exact.Matrix.HarmonicResponse.rowNorm_le _ (by norm_num) hrow) (by norm_num)

noncomputable def kktPreconditioner : Params →ₗ[ℝ] Params where
  toFun := kktApproxInverseReal.mulVec
  map_add' x y := Matrix.mulVec_add _ _ _
  map_smul' t x := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem kktPreconditioner_injective : Function.Injective kktPreconditioner := by
  change Function.Injective kktApproxInverseReal.mulVec
  exact Matrix.mulVec_injective_iff_isUnit.mpr kktApproxInverseReal_isUnit

theorem kktMap_eq_preconditioned :
    kktMap = preconditioned kktResidual kktPreconditioner := by
  funext x i
  rw [kktMap_formula]
  rfl

theorem kktMap_lipschitz {x y : Params} (hx : RootBox x) (hy : RootBox y) :
    ‖kktMap x-kktMap y‖ ≤ (1 : ℝ)/50*‖x-y‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))).mpr
  intro i
  have h := PolynomialBox.Expr.difference_bound (kktMapExpr i) kktBounds hx hy
    (by norm_num : (0 : ℚ) ≤ 1/1000) (kkt_slope_bound i)
  change |kktMap x i-kktMap y i| ≤ (1 : ℝ)/50*‖x-y‖
  change |kktMap x i-kktMap y i| ≤ (14 : ℝ)*((1/1000 : ℚ) : ℝ)*‖x-y‖ at h
  norm_num at h
  nlinarith only [h, norm_nonneg (x-y)]

noncomputable def kktCenterReal : Params := fun i => (kktCenter i : ℝ)

theorem kktMap_center :
    ‖kktMap kktCenterReal-kktCenterReal‖ ≤ (kktBoxRadius : ℝ)/100 := by
  have he : (0 : ℝ) ≤ (kktBoxRadius : ℝ)/100 := by norm_num [kktBoxRadius]
  apply (pi_norm_le_iff_of_nonneg he).mpr
  intro i
  have hq : |(PolynomialBox.Expr.evalRat (kktMapExpr i) kktCenter : ℝ)-(kktCenter i : ℝ)| ≤
      (kktBoxRadius : ℝ)/100 := by exact_mod_cast kkt_center_bound i
  rw [PolynomialBox.Expr.evalRat_cast] at hq
  change |kktMap kktCenterReal i-kktCenterReal i| ≤ (kktBoxRadius : ℝ)/100
  exact hq

theorem kktMap_maps :
    Set.MapsTo kktMap (PolynomialBox.Box kktBounds) (PolynomialBox.Box kktBounds) := by
  intro x hx
  have hc : RootBox kktCenterReal := kktCenter_in_box
  have hdist : ‖x-kktCenterReal‖ ≤ (kktBoxRadius : ℝ) :=
    PolynomialBox.norm_le_of_box kktCenter kktBoxRadius hx (by norm_num [kktBoxRadius])
  have hl := kktMap_lipschitz hx hc
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (kktMap x) (kktMap kktCenterReal) kktCenterReal
  have hrad : (0 : ℝ) ≤ kktBoxRadius := by norm_num [kktBoxRadius]
  have hnorm : ‖kktMap x-kktCenterReal‖ ≤ (kktBoxRadius : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hdist (by norm_num : (0 : ℝ) ≤ 1/50)
    linarith [kktMap_center]
  exact PolynomialBox.box_of_norm_le kktCenter kktBoxRadius hnorm

theorem kktPreconditioned_maps : Set.MapsTo
    (preconditioned kktResidual kktPreconditioner)
    (PolynomialBox.Box kktBounds) (PolynomialBox.Box kktBounds) := by
  rw [← kktMap_eq_preconditioned]
  exact kktMap_maps

theorem kktPreconditioned_contracting :
    ContractingWith (1/50 : ℝ≥0)
      (kktPreconditioned_maps.restrict
        (preconditioned kktResidual kktPreconditioner) _ _) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  change dist (preconditioned kktResidual kktPreconditioner x.val)
      (preconditioned kktResidual kktPreconditioner y.val) ≤
    (↑(1/50 : ℝ≥0))*dist x.val y.val
  rw [← kktMap_eq_preconditioned]
  simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    using kktMap_lipschitz x.property y.property

theorem kkt_root_exists_unique : ∃! x : Params, RootBox x ∧ KKT x := by
  obtain ⟨x, hx, hunique⟩ := exists_unique_zero_of_contraction
    kktResidual kktPreconditioner kktPreconditioner_injective
    (PolynomialBox.Box kktBounds) (1/50)
    (PolynomialBox.box_complete kktBounds)
    kktPreconditioned_maps kktPreconditioned_contracting
    ⟨kktCenterReal, kktCenter_in_box⟩
  have hk : KKT x.val := fun i => congrFun hx i
  refine ⟨x.val, ⟨x.property, hk⟩, ?_⟩
  intro y hy
  have hz : kktResidual y = 0 := funext hy.2
  exact congrArg Subtype.val (hunique ⟨y, hy.1⟩ hz)

noncomputable def kktRoot : Params := Classical.choose kkt_root_exists_unique

theorem kktRoot_in_box : RootBox kktRoot :=
  (Classical.choose_spec kkt_root_exists_unique).1.1

theorem kktRoot_equations : KKT kktRoot :=
  (Classical.choose_spec kkt_root_exists_unique).1.2

theorem kktRoot_unique {x : Params} (hx : RootBox x) (hk : KKT x) : x = kktRoot :=
  (Classical.choose_spec kkt_root_exists_unique).2 x ⟨hx, hk⟩

theorem kktRoot_positive (i : Fin 14) : 0 < kktRoot i :=
  rootBox_positive kktRoot_in_box i

end DiskCovering.N12.Root
