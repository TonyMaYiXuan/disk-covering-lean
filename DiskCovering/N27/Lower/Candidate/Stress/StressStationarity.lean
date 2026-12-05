module

public import DiskCovering.N27.Lower.Candidate.Stress.StressRank
public import DiskCovering.N27.Lower.Candidate.Stress.StressLift

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart
noncomputable section
open scoped BigOperators Matrix

private theorem scaled_zero_derivative {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x)
    (hid : ∀ t, g t*f t = 0) (hg0 : g x ≠ 0) (hf0 : f x = 0) : f' = 0 := by
  have hd : HasDerivAt (fun _ => (0 : ℝ)) (g' * f x + g x * f') x :=
    (hg.mul hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hid t).symm)
  have hv := hd.unique (hasDerivAt_const x (0 : ℝ))
  rw [hf0,mul_zero,zero_add] at hv
  exact (mul_eq_zero.mp hv).resolve_left hg0

theorem source_hasDerivAt (z : Root.Vector) (hz : Root.InBox z)
    (k : Fin 3) (j : Fin 5) :
    HasDerivAt (fun t => Chart.levels (Function.update z (Chart.chartIndex j) t) k)
      (Chart.partialDerivative z k j) (z (Chart.chartIndex j)) := by
  fin_cases k <;> fin_cases j
  · simpa only [Chart.chartIndex,Chart.levels,Root.Circuit.node_level0_binding,
      Root.Circuit.partial00_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.Circuit.drv77_0 z hz
  · simpa only [Chart.chartIndex,Chart.levels,Root.Circuit.node_level0_binding,
      Root.Circuit.partial01_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.Circuit.drv77_1 z hz
  · simpa only [Chart.chartIndex,Chart.levels,Root.Circuit.node_level0_binding,
      Root.Circuit.partial02_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.Circuit.drv77_2 z hz
  · simpa only [Chart.chartIndex,Chart.levels,Root.Circuit.node_level0_binding,
      Root.Circuit.partial03_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.Circuit.drv77_3 z hz
  · simpa only [Chart.chartIndex,Chart.levels,Root.Circuit.node_level0_binding,
      Root.Circuit.partial04_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.Circuit.drv77_4 z hz
  · simpa only [Chart.chartIndex,Chart.levels,Root.Circuit.node_level1_binding,
      Root.Circuit.partial10_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.Circuit.drv95_0 z hz
  · simpa only [Chart.chartIndex,Chart.levels,Root.Circuit.node_level1_binding,
      Root.Circuit.partial11_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.Circuit.drv95_1 z hz
  · simpa only [Chart.chartIndex,Chart.levels,Root.Circuit.node_level1_binding,
      Root.Circuit.partial12_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.Circuit.drv95_2 z hz
  · simpa only [Chart.chartIndex,Chart.levels,Root.Circuit.node_level1_binding,
      Root.Circuit.partial13_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.Circuit.drv95_3 z hz
  · simpa only [Chart.chartIndex,Chart.levels,Root.Circuit.node_level1_binding,
      Root.Circuit.partial14_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.Circuit.drv95_4 z hz
  · simpa only [Chart.chartIndex,Chart.levels,Root.Circuit.node_level2_binding,
      Root.Circuit.partial20_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.Circuit.drv146_0 z hz
  · simpa only [Chart.chartIndex,Chart.levels,Root.Circuit.node_level2_binding,
      Root.Circuit.partial21_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.Circuit.drv146_1 z hz
  · simpa only [Chart.chartIndex,Chart.levels,Root.Circuit.node_level2_binding,
      Root.Circuit.partial22_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.Circuit.drv146_2 z hz
  · simpa only [Chart.chartIndex,Chart.levels,Root.Circuit.node_level2_binding,
      Root.Circuit.partial23_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.Circuit.drv146_3 z hz
  · simpa only [Chart.chartIndex,Chart.levels,Root.Circuit.node_level2_binding,
      Root.Circuit.partial24_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.Circuit.drv146_4 z hz

theorem structural_hasDerivAt (v : ℝ → Ambient) (d : Ambient) (t : ℝ)
    (hd : ∀ i, HasDerivAt (fun s => v s i) (d i) t) (i : Fin 16) :
    HasDerivAt (fun s => structural (v s) i)
      (∑ j, (structuralMatrix*gradient (v t)) i j*d j) t := by
  have hs : HasDerivAt
      (fun s => ∑ e, structuralMatrix i e*constraints (v s) e)
      (∑ e, structuralMatrix i e*(∑ j, gradient (v t) e j*d j)) t := by
    apply HasDerivAt.fun_sum
    intro e he
    exact (constraints_hasDerivAt v d t hd e).const_mul _
  have hf : (fun s => structural (v s) i) =
      (fun s => ∑ e, structuralMatrix i e*constraints (v s) e) := by
    funext s
    exact congrFun (structural_linear (v s)) i
  rw [hf]
  refine hs.congr_deriv (Eq.symm ?_)
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro j hj
  ring

def chainDerivative (z : Root.Vector) (e : Equation) (j : Fin 5) : ℝ :=
  (gradient (chartMap z)*Circuit.tangent z) e j

theorem constraints_chain (z : Root.Vector) (hz : Root.InBox z)
    (e : Equation) (j : Fin 5) :
    HasDerivAt (fun t => constraints
      (chartMap (Function.update z (Chart.chartIndex j) t)) e)
      (chainDerivative z e j) (z (Chart.chartIndex j)) := by
  unfold chainDerivative
  rw [Matrix.mul_apply]
  have h := constraints_hasDerivAt
    (fun t => chartMap (Function.update z (Chart.chartIndex j) t))
    (fun i => Circuit.tangent z i j) (z (Chart.chartIndex j))
    (fun i => Circuit.chartMap_hasDerivAt z hz i j) e
  rw [Function.update_eq_self] at h
  exact h

theorem structural_tangent_zero {z : Root.Vector} (hz : Root.IsRoot z) :
    (structuralMatrix*gradient (chartMap z))*Circuit.tangent z = 0 := by
  ext i j
  have hf : HasDerivAt
      (fun t => structural (chartMap (Function.update z (Chart.chartIndex j) t)) i)
      (((structuralMatrix*gradient (chartMap z))*Circuit.tangent z) i j)
      (z (Chart.chartIndex j)) := by
    rw [Matrix.mul_apply]
    have h := structural_hasDerivAt
      (fun t => chartMap (Function.update z (Chart.chartIndex j) t))
      (fun k => Circuit.tangent z k j) (z (Chart.chartIndex j))
      (fun k => Circuit.chartMap_hasDerivAt z hz.mem k j) i
    rw [Function.update_eq_self] at h
    exact h
  exact scaled_zero_derivative hf
    (Circuit.scale_differentiable z hz.mem j).hasDerivAt
    (fun t => structural_chart_scaled _ i)
    (by simpa only [Function.update_eq_self] using scale_ne_zero hz)
    (by
      rw [Function.update_eq_self]
      exact congrFun (structural_chart_regular (regular_of_root hz)) i)

theorem first_level_chain {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 5) :
    chainDerivative z 0 j = (z 4)^2*Chart.partialDerivative z 0 j := by
  have hr := Circuit.chartMap_hasDerivAt z hz.mem 20 j
  change HasDerivAt (fun t => (Function.update z (Chart.chartIndex j) t) 4)
    (Circuit.tangent z 20 j) (z (Chart.chartIndex j)) at hr
  have hf1 : Chart.f1 z = 0 := hz.levels_zero 0
  have he : (fun t => constraints (chartMap (Function.update z (Chart.chartIndex j) t)) 0) =
      (fun t => ((Function.update z (Chart.chartIndex j) t) 4)^2*
        Chart.levels (Function.update z (Chart.chartIndex j) t) 0) := by
    funext t
    rw [constraints_chart,actualResidual_zero]
    rfl
  have hh := (hr.fun_pow 2).fun_mul (source_hasDerivAt z hz.mem 0 j)
  have hg : HasDerivAt
      (fun t => constraints (chartMap (Function.update z (Chart.chartIndex j) t)) 0)
      ((z 4)^2*Chart.partialDerivative z 0 j) (z (Chart.chartIndex j)) := by
    rw [he]
    simpa only [Function.update_eq_self,Chart.levels,Matrix.cons_val,
      hf1,mul_zero,zero_add] using hh
  exact (constraints_chain z hz.mem 0 j).unique hg

theorem second_level_chain {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 5) :
    chainDerivative z 1 j = Chart.partialDerivative z 1 j := by
  have hh := source_hasDerivAt z hz.mem 1 j
  have hg : HasDerivAt
      (fun t => constraints (chartMap (Function.update z (Chart.chartIndex j) t)) 1)
      (Chart.partialDerivative z 1 j) (z (Chart.chartIndex j)) := by
    simpa only [constraints_chart,actualResidual_one,Chart.levels,
      Matrix.cons_val] using hh
  exact (constraints_chain z hz.mem 1 j).unique hg

theorem third_level_chain {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 5) :
    scale z*chainDerivative z 16 j - n0 z*closureFactor z*chainDerivative z 0 j =
      Chart.partialDerivative z 2 j := by
  let along : ℝ → Root.Vector := fun t => Function.update z (Chart.chartIndex j) t
  let p : ℝ → ℝ := fun t => scale (along t)*constraints (chartMap (along t)) 16 -
    n0 (along t)*closureFactor (along t)*constraints (chartMap (along t)) 0 -
      Chart.f3 (along t)
  have hs := (Circuit.scale_differentiable z hz.mem j).hasDerivAt
  have hc := (Circuit.coefficient_differentiable z hz.mem j).hasDerivAt
  have h0 : constraints (chartMap z) 0 = 0 := congrFun (constraints_zero_of_root hz) 0
  have h16 : constraints (chartMap z) 16 = 0 := congrFun (constraints_zero_of_root hz) 16
  have hf3 : Chart.f3 z = 0 := hz.levels_zero 2
  have hp : HasDerivAt p
      (scale z*chainDerivative z 16 j - n0 z*closureFactor z*chainDerivative z 0 j -
        Chart.partialDerivative z 2 j) (z (Chart.chartIndex j)) := by
    have he := ((hs.fun_mul (constraints_chain z hz.mem 16 j)).fun_sub
      (hc.fun_mul (constraints_chain z hz.mem 0 j))).fun_sub (source_hasDerivAt z hz.mem 2 j)
    simpa only [p,along,Function.update_eq_self,h0,h16,mul_zero,zero_add,
      Chart.levels,Matrix.cons_val] using he
  have he := scaled_zero_derivative hp hs (fun t => third_constraint_scaled (along t))
    (by simpa only [along,Function.update_eq_self] using scale_ne_zero hz)
    (by simp only [p,along,Function.update_eq_self,h0,h16,hf3,mul_zero,sub_self])
  exact sub_eq_zero.mp he

theorem levels_tangent {z : Root.Vector} (hz : Root.IsRoot z) :
    (levelMatrix z*gradient (chartMap z))*Circuit.tangent z = Chart.partialDerivative z := by
  rw [Matrix.mul_assoc]
  ext i j
  fin_cases i
  · change (∑ k, levelMatrix z 0 k * chainDerivative z k j) = Chart.partialDerivative z 0 j
    simp only [levelMatrix, Matrix.cons_val, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [first_level_chain hz]
    field_simp [ne_of_gt (Root.radius_pos_of_mem hz.mem)]
  · change (∑ k, levelMatrix z 1 k * chainDerivative z k j) = Chart.partialDerivative z 1 j
    simpa only [levelMatrix, Matrix.cons_val, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using second_level_chain hz j
  · change (∑ k, levelMatrix z 2 k * chainDerivative z k j) = Chart.partialDerivative z 2 j
    simpa only [levelMatrix, Matrix.cons_val, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using third_level_chain hz j

theorem tangent_radius (z : Root.Vector) (hz : Root.InBox z) (j : Fin 5) :
    Circuit.tangent z 20 j = if j = 4 then 1 else 0 := by
  have hd := Circuit.chartMap_hasDerivAt z hz 20 j
  change HasDerivAt (fun t => (Function.update z (Chart.chartIndex j) t) 4)
    (Circuit.tangent z 20 j) (z (Chart.chartIndex j)) at hd
  fin_cases j <;>
    simpa [Chart.chartIndex,Function.update_of_ne,Function.update_self]
      using hd.deriv.symm

def splitGradient (z : Root.Vector) : Matrix Equation (Fin 5 ⊕ Fin 16) ℝ :=
  (gradient (chartMap z)).submatrix id coordinateEquiv

def splitTangent (z : Root.Vector) : Matrix (Fin 5 ⊕ Fin 16) (Fin 5) ℝ :=
  (Circuit.tangent z).submatrix coordinateEquiv id

def objective : Fin 21 → ℝ := fun i => if i = 20 then 1 else 0

theorem exact_chart_stress_exists {z : Root.Vector} (hz : Root.IsRoot z) :
    ∃ lam : Equation → ℝ, (gradient (chartMap z)).transpose *ᵥ lam = objective := by
  have hS : (structuralMatrix*splitGradient z)*splitTangent z = 0 := by
    ext i j
    change (∑ k, (structuralMatrix*gradient (chartMap z)) i (coordinateEquiv k)*
      Circuit.tangent z (coordinateEquiv k) j) = 0
    rw [Equiv.sum_comp coordinateEquiv
      (fun k => (structuralMatrix*gradient (chartMap z)) i k*Circuit.tangent z k j)]
    exact congrFun (congrFun (structural_tangent_zero hz) i) j
  have hT : (levelMatrix z*splitGradient z)*splitTangent z = Chart.partialDerivative z := by
    ext i j
    change (∑ k, (levelMatrix z*gradient (chartMap z)) i (coordinateEquiv k)*
      Circuit.tangent z (coordinateEquiv k) j) = Chart.partialDerivative z i j
    rw [Equiv.sum_comp coordinateEquiv
      (fun k => (levelMatrix z*gradient (chartMap z)) i k*Circuit.tangent z k j)]
    exact congrFun (congrFun (levels_tangent hz) i) j
  have hSunit : IsUnit ((structuralMatrix*splitGradient z).submatrix id Sum.inr) := by
    change IsUnit (structuralBlock z)
    exact structuralBlock_isUnit z hz.mem
  have hHunit : IsUnit ((splitTangent z).submatrix Sum.inl id) := by
    change IsUnit (tangentBlock z)
    exact tangentBlock_isUnit z hz.mem
  have hstat : Matrix.transpose (Chart.partialDerivative z) *ᵥ
      (fun k => z (Chart.multiplierIndex k)) =
      (splitTangent z).transpose *ᵥ (fun k => objective (coordinateEquiv k)) := by
    ext j
    change (∑ k, Chart.partialDerivative z k j*z (Chart.multiplierIndex k)) =
      ∑ k, Circuit.tangent z (coordinateEquiv k) j*objective (coordinateEquiv k)
    rw [Equiv.sum_comp coordinateEquiv (fun k => Circuit.tangent z k j*objective k)]
    simp only [objective,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [tangent_radius z hz.mem j]
    have he := hz.stationary_zero j
    change (∑ k, z (Chart.multiplierIndex k)*Chart.partialDerivative z k j) -
      (if j = 4 then 1 else 0) = 0 at he
    simpa only [mul_comm] using sub_eq_zero.mp he
  obtain ⟨lam,hlam⟩ := StressLift.stationarity_lift
    (splitGradient z) structuralMatrix (levelMatrix z) (splitTangent z)
    (Chart.partialDerivative z) (fun k => objective (coordinateEquiv k))
    (fun k => z (Chart.multiplierIndex k)) hS hT hSunit hHunit hstat
  refine ⟨lam,?_⟩
  ext i
  obtain ⟨k,hk⟩ := coordinateEquiv.surjective i
  have he := congrFun hlam k
  simpa only [splitGradient,Matrix.mulVec,Matrix.transpose_apply,
    Matrix.submatrix_apply,id_eq,hk] using he

/-- A specific exact lift, used only after its unconditional existence
has been proved from the retained root equations. -/
def multipliers (z : Root.Vector) (hz : Root.IsRoot z) : Equation → ℝ :=
  Classical.choose (exact_chart_stress_exists hz)

theorem multipliers_balance (z : Root.Vector) (hz : Root.IsRoot z) :
    (gradient (chartMap z)).transpose *ᵥ multipliers z hz = objective :=
  Classical.choose_spec (exact_chart_stress_exists hz)

def orbitWeight (z : Root.Vector) (hz : Root.IsRoot z) (i : Fin 17) : ℝ :=
  -2*z 4*multipliers z hz ⟨i.val,by omega⟩

theorem orbitWeight_sum (z : Root.Vector) (hz : Root.IsRoot z) :
    ∑ i, orbitWeight z hz i = 1 := by
  have radius_column (i : Equation) :
      gradient (chartMap z) i 20 = if i.val < 17 then -(2*z 4) else 0 := by
    fin_cases i <;> rfl
  calc
    _ = ((gradient (chartMap z)).transpose *ᵥ multipliers z hz) 20 := by
      change _ = ∑ i : Fin 19, gradient (chartMap z) i 20 * multipliers z hz i
      conv_rhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [radius_column, Fin.val_castSucc, Fin.val_last, show ¬ (18 < (17 : ℕ)) by decide,
        lt_self_iff_false, ite_false, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      change -2*z 4*multipliers z hz i.castSucc.castSucc =
        (if i.val < 17 then -(2*z 4) else 0) * multipliers z hz i.castSucc.castSucc
      rw [ite_eq_left i.isLt]
      ring
    _ = 1 := by rw [multipliers_balance]; norm_num [objective]

end
end DiskCovering.N27.Upper.StressChart
