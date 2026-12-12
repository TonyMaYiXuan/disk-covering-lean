module

public import DiskCovering.N29.Root.ContractionStationarity
meta import DiskCovering.N29.Root.ContractionStationarity

@[expose] public section

/-! Full 52 × 52 Jacobian of the original contact KKT system. A slightly
larger box is used only for local identification of the symbolic first
derivatives at boundary points. All second-derivative estimates used by the
contraction are evaluated on the original closed box. -/
namespace DiskCovering.N29.Root.Contraction.Jets

open Exact.Interval
open scoped BigOperators Topology

def total : List Expr → Expr
  | [] => .lit 0
  | a::as => Expr.plus a (total as)

private theorem total_val (l : List Expr) (x : State) :
    (total l).val x = (l.map (fun e => e.val x)).sum := by
  induction l with
  | nil => simp [total,Expr.val]
  | cons a l ih => simp [total,ih]

def sum22 (f : Fin 22 → Expr) := total ((List.finRange 22).map f)

private theorem sum22_val (f : Fin 22 → Expr) (x : State) :
    (sum22 f).val x = ∑ k, (f k).val x := by
  simp only [sum22,total_val,List.map_map,Fin.sum_univ_def,Function.comp_def]

/-- Symbolic KKT residual with zero variation terms removed. Source order is
contact residual, multiplier-weighted position balance, then normalization. -/
def equationExpr (i : Ix) : Expr :=
  if h : i.val < 22 then active ⟨i.val,h⟩ - (.input 29 : Expr)*(.input 29 : Expr)
  else if h' : i.val < 51 then
    let j : Fin 29 := ⟨i.val-22,by omega⟩
    sum22 (fun k => Expr.times (.input (weightIndex k)) (Expr.diff (paramIndex j) (active k)))
  else sum22 (fun k => .input (weightIndex k)) - 1

def expanded (i : Ix) : Bounds := ⟨midpoint i-2*halfWidth, midpoint i+2*halfWidth⟩

def InteriorCheck : Prop := ∀ (k : Fin 22) (j : Fin 29),
  ((active k).replay expanded (paramIndex j)).isSome = true
instance : Decidable InteriorCheck := by unfold InteriorCheck; infer_instance
theorem actual_neighborhoods : decide InteriorCheck = true := by native_decide

private theorem expanded_eventually (x : State) (hx : InBox x) :
    ∀ᶠ y in 𝓝 x, ∀ i, Contains (expanded i) (y i) := by
  apply Filter.eventually_all.mpr
  intro i
  have hw : 0 < (halfWidth : ℝ) := by norm_num [halfWidth]
  obtain ⟨hl,hu⟩ := hx i
  change ((midpoint i-halfWidth : ℚ) : ℝ) ≤ x i at hl
  change x i ≤ ((midpoint i+halfWidth : ℚ) : ℝ) at hu
  push_cast at hl hu
  have l : ((expanded i).lo : ℝ) < x i := by
    change ((midpoint i-2*halfWidth : ℚ) : ℝ) < x i
    push_cast
    linarith
  have u : x i < ((expanded i).hi : ℝ) := by
    change x i < ((midpoint i+2*halfWidth : ℚ) : ℝ)
    push_cast
    linarith
  have hh : ∀ᶠ y : State in 𝓝 x, y i ∈ Set.Ioo ((expanded i).lo : ℝ) ((expanded i).hi : ℝ) :=
    (continuous_apply i).continuousAt.tendsto (Ioo_mem_nhds l u)
  exact hh.mono (fun _ hy => ⟨hy.1.le,hy.2.le⟩)

private theorem physical_partial (x : State) (hx : ∀ i, Contains (expanded i) (x i))
    (k : Fin 22) (j : Fin 29) :
    partialValue k x j = (Expr.diff (paramIndex j) (active k)).val x := by
  have good := (of_decide_eq_true actual_neighborhoods) k j
  cases h : Expr.replay expanded (paramIndex j) (active k) with
  | none => simp [h] at good
  | some s =>
    simpa only [partialValue,active_eval] using Expr.symbolic_deriv expanded hx _ _ h

private theorem expanded_equations (x : State) (hx : ∀ i, Contains (expanded i) (x i)) (i : Ix) :
    equations x i = (equationExpr i).val x := by
  by_cases h1 : i.val < 22
  · simp only [equations, equationExpr, dite_eq_left h1, val_sub, Expr.val, active_eval, pow_two]
  · by_cases h2 : i.val < 51
    · simp only [equations, equationExpr, dite_eq_right h1, dite_eq_left h2, sum22_val,
        Expr.times_val, Expr.val, physical_partial x hx]
    · simp only [equations, equationExpr, dite_eq_right h1, dite_eq_right h2, val_sub, sum22_val, Expr.val]
      norm_num

def jacCell (i j : Ix) : Bool :=
  match (equationExpr i).replay coordBox j with
  | none => false
  | some s => decide (absUpper (subBounds s.d (pointBounds (jQ i j))) ≤ jacError)

def checkJacobian : Bool := decide (∀ i j : Ix, jacCell i j = true)
theorem actual_jacobian : checkJacobian = true := by native_decide

theorem physical_jacobian : JacobianGoal := by
  intro x hx i j
  have checked := actual_jacobian
  unfold checkJacobian at checked
  have hc := of_decide_eq_true checked
  have hcij := hc i j
  cases h : Expr.replay coordBox j (equationExpr i) with
  | none => simp [jacCell,h] at hcij
  | some s =>
    have hq : absUpper (subBounds s.d (pointBounds (jQ i j))) ≤ jacError := by
      simpa [jacCell,h] using hcij
    obtain ⟨d,hd,hs⟩ := Expr.slope_on_update coordBox hx j (equationExpr i) h
    have heq : (fun y : State => equations y i) =ᶠ[𝓝 x] (equationExpr i).val :=
      (expanded_eventually x hx).mono (fun y hy => expanded_equations y hy i)
    have ht : Filter.Tendsto (Function.update x j) (𝓝 (x j)) (𝓝 x) := by
      simpa using (DiskCovering.N29.Root.AffineDirectionalDerivative.update_hasDerivAt x j).continuousAt.tendsto
    have hactual : HasDerivAt (fun t => equations (Function.update x j t) i) d (x j) :=
      hd.congr_of_eventuallyEq (heq.comp_tendsto ht)
    have hd' : jacEntry x i j = d := hactual.deriv
    rw [hd']
    exact ⟨hactual, (absUpper_sound (subBounds_contains hs (pointBounds_contains (jQ i j)))).trans
      (Rat.cast_le.mpr hq)⟩

theorem isolated_root : ∃! z : State, InBox z ∧ IsKKT z :=
  isolated_of_jacobian physical_jacobian

end DiskCovering.N29.Root.Contraction.Jets
