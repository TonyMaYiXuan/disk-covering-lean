module

public import DiskCovering.N24.Root.Isolation

@[expose] public section

namespace DiskCovering.N24.Root
noncomputable section
open scoped BigOperators

def orbitWeight (k : Fin 18) : ℝ :=
  exactRoot (multiplierIndex k) * (gradientExpr k 23).eval exactRoot

private theorem fold_equations (z : Vector) (j : Fin 24) (ks : List (Fin 18)) (e : Expr 42) :
    Expr.eval (ks.foldr (fun k p => kktTerm j k + p) e) z =
    (ks.map (fun k => z (multiplierIndex k) * (gradientExpr k j).eval z)).sum + e.eval z := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    change (kktTerm j k).eval z + _ = _
    rw [ih]
    simp only [kktTerm,Expr.clean_eval,Expr.eval,List.map_cons,List.sum_cons]
    ring

private theorem sum_eighteen (f : Fin 18 → ℝ) : ((List.finRange 18).map f).sum = ∑ k, f k := by
  have hh : (List.finRange 18).map f = [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,
    f 9,f 10,f 11,f 12,f 13,f 14,f 15,f 16,f 17] := rfl
  rw [hh]
  simp [Fin.sum_univ_succ]

theorem stationarity_components (j : Fin 24) :
    (∑ k : Fin 18, exactRoot (multiplierIndex k) * (gradientExpr k j).eval exactRoot) =
      if j.val = 23 then 1 else 0 := by
  have h := stationary_exactRoot j
  rw [stationarity,fold_equations,sum_eighteen] at h
  by_cases hj : j.val = 23 <;> simp [hj,Expr.eval] at h ⊢ <;> linarith

theorem orbitWeight_sum : ∑ k : Fin 18, orbitWeight k = 1 := by
  simpa [orbitWeight] using stationarity_components 23

private def signTest (k : Fin 18) : Prop :=
  seed (multiplierIndex k) + boxRadius < 0 ∧
  (gradientExpr k 23).eval seed + Exact.Root.PolynomialExpr.Expr.slope (gradientExpr k 23)*boxRadius < 0

private instance (k : Fin 18) : Decidable (signTest k) := by unfold signTest; infer_instance

private theorem signChecked (k : Fin 18) : signTest k := by
  fin_cases k <;> decide +kernel

theorem multiplier_negative (k : Fin 18) : exactRoot (multiplierIndex k) < 0 := by
  have h : (seed (multiplierIndex k) : ℝ) + (boxRadius : ℝ) < 0 := by exact_mod_cast (signChecked k).1
  exact ((coordinate_bounds (multiplierIndex k)).2).trans_lt h

theorem radius_gradient_negative (k : Fin 18) : (gradientExpr k 23).eval exactRoot < 0 := by
  let c : Vector := fun i => (seed i : ℝ)
  let g := gradientExpr k 23
  have bound : ‖exactRoot-c‖ ≤ (boxRadius : ℝ) := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using exactRoot_isRoot.1
  have hc (i : Fin 42) : |c i| ≤ 3 := by
    change |(seed i : ℝ)| ≤ 3
    exact_mod_cast (all_rows i).2.1
  have hz (i : Fin 42) : |exactRoot i| ≤ 4 := by
    have he := coordinate_bounds i
    have h1 : (boxRadius : ℝ) ≤ 1 := by norm_num [boxRadius]
    obtain ⟨hcl,hcu⟩ := abs_le.mp (hc i)
    dsimp [c] at hcl hcu
    exact abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩
  have e := (Exact.Root.PolynomialExpr.Expr.eval_lipschitz g exactRoot c hz (fun i => (hc i).trans (by norm_num))).trans
    (mul_le_mul_of_nonneg_left bound (Exact.Root.PolynomialExpr.Expr.slope_nonneg g))
  have slope : ((g.eval seed : ℚ) : ℝ) + (Exact.Root.PolynomialExpr.Expr.slope g : ℝ) * (boxRadius : ℝ) < 0 := by
    exact_mod_cast (signChecked k).2
  have hi := (abs_le.mp e).2
  dsimp only [c] at hi
  rw [Expr.eval_cast] at hi
  change g.eval exactRoot < 0
  linarith

theorem orbitWeight_pos (k : Fin 18) : 0 < orbitWeight k :=
  mul_pos_of_neg_of_neg (multiplier_negative k) (radius_gradient_negative k)

end
end DiskCovering.N24.Root
