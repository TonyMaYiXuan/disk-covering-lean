module

public import DiskCovering.N14.Root.PolynomialSemantics
public import DiskCovering.N14.Root.Chart
public import DiskCovering.Exact.Interval.IntervalPolynomial

@[expose] public section

namespace DiskCovering.N14.Root.PolynomialSemantics
open Exact.Interval

/-- An exact interval interpretation of the same division-free program. -/
def Expr.enclose (box : Bounds) : Expr → Bounds
  | .atom p => Exact.Interval.IntervalPolynomial.enclose (p.map pointBounds) box
  | .const q => pointBounds q
  | .add a b => addBounds (a.enclose box) (b.enclose box)
  | .neg a => negBounds (a.enclose box)
  | .mul a b => mulBounds (a.enclose box) (b.enclose box)

private theorem pointList_sound (p : List ℚ) :
    List.Forall₂ Contains (p.map pointBounds) (p.map (fun c => (c : ℝ))) := by
  induction p with
  | nil => exact List.Forall₂.nil
  | cons c cs ih => exact List.Forall₂.cons (pointBounds_contains c) ih

private theorem evaluate_real_map (p : List ℚ) (x : ℝ) :
    Exact.Interval.IntervalPolynomial.evaluate (p.map (fun c => (c : ℝ))) x = evaluate p x := by
  simp [Exact.Interval.IntervalPolynomial.evaluate, evaluate]

theorem Expr.enclose_sound (e : Expr) {box : Bounds} {x : ℝ} (hx : Contains box x) :
    Contains (e.enclose box) (e.eval x) := by
  induction e with
  | atom p =>
    have h := Exact.Interval.IntervalPolynomial.enclose_sound (pointList_sound p) hx
    rw [evaluate_real_map] at h
    exact h
  | const q => exact pointBounds_contains q
  | add a b ha hb => exact addBounds_contains ha hb
  | neg a ha => exact negBounds_contains ha
  | mul a b ha hb => exact mulBounds_contains ha hb

/-- Chart endpoints reverse the original radius endpoints. -/
def chartBox : Bounds :=
  ⟨(1-Input.radiusHi)/(1+Input.radiusHi), (1-Input.radiusLo)/(1+Input.radiusLo)⟩

private theorem mobius_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (1-y)/(1+y) ≤ (1-x)/(1+x) := by
  have hd1 : 0 < 1+x := by linarith
  have hd2 : 0 < 1+y := by linarith
  apply (div_le_div_iff₀ hd2 hd1).mpr
  nlinarith

theorem chartBox_contains : Contains chartBox chartVariable := by
  have hr := radius_isRadius
  have hl : (0 : ℝ) ≤ Input.radiusLo := by norm_num [Input.radiusLo]
  have hp := radius_pos.le
  constructor
  · simpa only [chartBox, chartVariable, Rat.cast_div, Rat.cast_sub,
      Rat.cast_add, Rat.cast_one] using mobius_antitone hp hr.2.1.le
  · simpa only [chartBox, chartVariable, Rat.cast_div, Rat.cast_sub,
      Rat.cast_add, Rat.cast_one] using mobius_antitone hl hr.1.le

def checkLower (margin : ℚ) (expressions : List Expr) : Bool :=
  expressions.all (fun e => decide (margin < (e.enclose chartBox).lo))

theorem checkLower_sound (margin : ℚ) (expressions : List Expr)
    (hc : checkLower margin expressions = true) :
    ∀ e ∈ expressions, (margin : ℝ) < e.eval chartVariable := by
  intro e he
  have hl : margin < (e.enclose chartBox).lo := by
    exact of_decide_eq_true ((List.all_eq_true.mp hc) e he)
  have hlR : (margin : ℝ) < ((e.enclose chartBox).lo : ℝ) := by exact_mod_cast hl
  exact hlR.trans_le (e.enclose_sound chartBox_contains).1

end DiskCovering.N14.Root.PolynomialSemantics
