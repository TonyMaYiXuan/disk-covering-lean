module

public import DiskCovering.N29.Root.ContractionJets
public import DiskCovering.Energy.Graph.IntervalMatrixPositive
meta import DiskCovering.N29.Root.ContractionJets
meta import DiskCovering.Energy.Graph.IntervalMatrixPositive

@[expose] public section

/-! Replay of the first variations of the 22 original contact orbits with
respect to all 29 position coordinates, including their signed mirror slots. -/
namespace DiskCovering.N29.Root.Contraction.Jets
open Geometry.Basic (cross sqNorm vsub)

open Exact.Interval
open scoped BigOperators

theorem val_add (a b : Expr) (x : State) : (a+b).val x = a.val x+b.val x := rfl
theorem val_mul (a b : Expr) (x : State) : (a*b).val x = a.val x*b.val x := rfl
theorem val_sub (a b : Expr) (x : State) : (a-b).val x = a.val x-b.val x := by
  change a.val x + -b.val x = a.val x-b.val x
  ring
theorem val_div (a b : Expr) (x : State) : (a/b).val x = a.val x/b.val x := by
  change a.val x*(b.val x)⁻¹ = a.val x/b.val x
  rw [div_eq_mul_inv]
theorem val_nat (n : Nat) (x : State) : (ofNat(n) : Expr).val x = n := by
  change ((n : ℚ) : ℝ) = n
  norm_cast

def slotExpr : Slot → Expr
  | .zero => 0
  | .pos j => .input (paramIndex j)
  | .neg j => -(.input (paramIndex j) : Expr)

private theorem slot_eval (s : Slot) (x : State) : (slotExpr s).val x = s.eval x := by
  cases s <;> simp [slotExpr, Slot.eval, val_nat, Expr.val]

abbrev P := Expr × Expr
def pt (i : Fin 29) : P := (slotExpr (slots i).1,slotExpr (slots i).2)
def sub (a b : P) : P := (a.1-b.1,a.2-b.2)
def norm (a : P) : Expr := a.1*a.1+a.2*a.2
def dist (a b : P) : Expr := norm (sub a b)
def det (a b : P) : Expr := a.1*b.2-a.2*b.1

def contactExpr : Contact → Expr
  | .triangle a b d =>
    let p := pt a
    let q := pt b
    let u := pt d
    let v := det (sub q p) (sub u p)
    dist p q*dist p u*dist q u/(4*(v*v))
  | .seam a b =>
    let p := pt a
    let q := pt b
    let d := dist p q
    let h := (norm q-norm p)/2
    1+(norm p+norm q)/2-2*h*h/d-2*det p q*(d-h*h).sqrt/d

private theorem sqrt_eval (a : Expr) (z : State) :
    a.sqrt.val z = Real.sqrt (a.val z) := rfl

theorem contactExpr_eval (t : Contact) (z : State) : (contactExpr t).val z = t.value z := by
  cases t <;>
    simp only [contactExpr, Contact.value, triangle, seam, pt, sub, norm, dist, det, center,
      sqDist,sqNorm,cross,vsub,pow_two,val_add,val_sub,val_mul,val_div,val_nat,Nat.cast_ofNat,Nat.cast_one,sqrt_eval,slot_eval]

def active (k : Fin 22) : Expr := contactExpr (contact (representative k))

theorem active_eval (k : Fin 22) : (active k).val = value k := by
  funext z
  exact contactExpr_eval _ z

def midpointJet (k : Fin 22) (j : Fin 29) : Option Expr.Jet :=
  Expr.replay (fun i => pointBounds (midpoint i)) (paramIndex j) (active k)

def slopeBox (k : Fin 22) (j : Fin 29) : Bounds :=
  ((midpointJet k j).map Expr.Jet.d).getD (pointBounds 0)

def balance (j : Fin 29) : Bounds :=
  Energy.Graph.IntervalMatrixPositive.sumBounds (fun k =>
    mulBounds (pointBounds (midpoint (weightIndex k))) (slopeBox k j))

def BalanceChecks : Prop :=
  (∀ k j, (midpointJet k j).isSome = true) ∧ ∀ j, absUpper (balance j) ≤ centerError
instance : Decidable BalanceChecks := by unfold BalanceChecks; infer_instance

theorem actual_balance_rows : decide BalanceChecks = true := by native_decide

private theorem slope_contains (k : Fin 22) (j : Fin 29) :
    Contains (slopeBox k j) (partialValue k c j) := by
  have checks : BalanceChecks := of_decide_eq_true actual_balance_rows
  unfold BalanceChecks at checks
  have hek := checks.1 k j
  cases h : midpointJet k j with
  | none => simp [h] at hek
  | some jet =>
    have hh := (Expr.replay_sound (fun i => pointBounds (midpoint i))
      (x := c) (fun i => pointBounds_contains (midpoint i)) (paramIndex j) (active k) h).2
    simpa only [partialValue, slopeBox,h,Option.map_some,Option.getD_some, active_eval] using hh

theorem stationarity_center : StationarityCenterGoal := by
  intro j
  have h : Contains (balance j) (∑ k, c (weightIndex k) * partialValue k c j) :=
    Energy.Graph.IntervalMatrixPositive.sumBounds_contains (fun k =>
      mulBounds_contains (pointBounds_contains (midpoint (weightIndex k))) (slope_contains k j))
  have checks : BalanceChecks := of_decide_eq_true actual_balance_rows
  unfold BalanceChecks at checks
  exact (absUpper_sound h).trans (Rat.cast_le.mpr (checks.2 j))

theorem true_midpoint_residual : CenterGoal := center_of_stationarity stationarity_center

theorem isolated_of_jacobian (hd : JacobianGoal) : ∃! z : State, InBox z ∧ IsKKT z :=
  isolated_of_enclosures true_midpoint_residual hd

end DiskCovering.N29.Root.Contraction.Jets
