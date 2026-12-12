module

public import DiskCovering.N21.Lower.Candidate.CenterStationarityPolynomial
public import DiskCovering.N21.Lower.Candidate.StationarityBase

@[expose] public section

/-!
The actual center KKT gate.  There is no duplicated role table: both sides are
built from the original `rodExpr`, `rodCenterIndex`, and
`centerStationarityExpr`.  All 68 rods and both components at all 20 centers
are included.  The semantic theorem first proves an identity for arbitrary
real inputs; only Stationarity then substitutes the certified root.
-/

namespace DiskCovering.N21.Lower.Candidate.CenterStationarityCertificate

open scoped BigOperators
open Root DiskCovering.N21.Lower.Candidate.Stationarity DiskCovering.N21.Lower.Candidate.CenterStationarityPolynomial

/-- `false` is x, `true` is y; both are checked below. -/
def component (p : EPoint) (y : Bool) : Expr 36 := if y then p.2 else p.1

def centerForceExpr (i : Fin 20) (y : Bool) : Expr 36 :=
  (List.finRange 68).foldr (fun k acc =>
    (if DiskCovering.N21.Lower.Candidate.Data.rodCenterIndex k = i then component (rodExpr k) y else 0) + acc) 0

def componentCheck (i : Fin 20) (y : Bool) : Bool :=
  equalCheck (centerForceExpr i y) (component (centerStationarityExpr i) y)

def centerAccept (i : Fin 20) : Bool :=
  componentCheck i false && componentCheck i true

/-- One pure gate over the whole physical-center obligation. -/
def check : Bool := (List.finRange 20).all centerAccept

private theorem eval_foldr {α : Type} (xs : List α) (f : α → Expr 36)
    (z : Vector) :
    (xs.foldr (fun k acc => f k + acc) 0).eval z =
      (xs.map (fun k => (f k).eval z)).sum := by
  induction xs with
  | nil => simp
  | cons k xs ih =>
      simp only [List.foldr_cons, Expr.eval, ih, List.map_cons, List.sum_cons]

theorem centerForceExpr_eval (i : Fin 20) (y : Bool) (z : Vector) :
    (centerForceExpr i y).eval z =
      ∑ k : Fin 68, if DiskCovering.N21.Lower.Candidate.Data.rodCenterIndex k = i then
        (component (rodExpr k) y).eval z else 0 := by
  unfold centerForceExpr
  rw [eval_foldr]
  simp only [List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : DiskCovering.N21.Lower.Candidate.Data.rodCenterIndex k = i
  · simp only [ite_eq_left h]
  · norm_num [h, Expr.eval]

/-- The Bool hypothesis is discharged by `actual_check`, never by an external
report.  This theorem is uniform in the real input and in the physical label. -/
theorem check_sound (h : check = true) (z : Vector) (i : Fin 20) :
    ((∑ k : Fin 68, if DiskCovering.N21.Lower.Candidate.Data.rodCenterIndex k = i then (rodExpr k).1.eval z else 0),
     (∑ k : Fin 68, if DiskCovering.N21.Lower.Candidate.Data.rodCenterIndex k = i then (rodExpr k).2.eval z else 0)) =
    ((centerStationarityExpr i).1.eval z, (centerStationarityExpr i).2.eval z) := by
  have accepted : centerAccept i = true :=
    List.all_eq_true.mp h i (List.mem_finRange i)
  have hc : componentCheck i false = true ∧ componentCheck i true = true :=
    Bool.and_eq_true_iff.mp accepted
  have component_sound (y : Bool) (hy : componentCheck i y = true) :
      (centerForceExpr i y).eval z = (component (centerStationarityExpr i) y).eval z := by
    unfold componentCheck at hy
    exact equalCheck_sound (p := centerForceExpr i y)
      (q := component (centerStationarityExpr i) y) hy z
  apply Prod.ext
  · have he := component_sound false hc.1
    rw [centerForceExpr_eval] at he
    simpa only [component, Bool.false_eq_true, ite_false] using he
  · have he := component_sound true hc.2
    rw [centerForceExpr_eval] at he
    simpa only [component, ite_true] using he

end DiskCovering.N21.Lower.Candidate.CenterStationarityCertificate
