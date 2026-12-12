module

public import DiskCovering.Exact.Interval.Interval

@[expose] public section

/-! Discrete interval obligations, separated from their real interpretation.
The rows reuse the original `Interval.Check*` predicates. A checked row can
therefore be consumed by the existing interval theorems without changing
rounding, strictness, or the real-valued arithmetic DAG. -/

namespace DiskCovering.Exact.Interval.IntervalCheckRow


inductive Row where
  | subset (source target : Bounds)
  | add (left right target : Bounds)
  | neg (source target : Bounds)
  | mul (left right target : Bounds)
  | inv (source target : Bounds)
  | sqrt (source target : Bounds)
  deriving Repr

def Condition : Row → Prop
  | .subset a b => CheckSubset a b
  | .add a b c => CheckAdd a b c
  | .neg a b => CheckNeg a b
  | .mul a b c => CheckMul a b c
  | .inv a b => CheckInv a b
  | .sqrt a b => CheckSqrt a b

def check : Row → Bool
  | .subset a b => decide (CheckSubset a b)
  | .add a b c => decide (CheckAdd a b c)
  | .neg a b => decide (CheckNeg a b)
  | .mul a b c => decide (CheckMul a b c)
  | .inv a b => decide (CheckInv a b)
  | .sqrt a b => decide (CheckSqrt a b)

theorem check_eq_true (row : Row) : check row = true ↔ Condition row := by
  cases row <;> simp only [check, Condition, decide_eq_true_eq]

theorem sound {row : Row} (h : check row = true) : Condition row :=
  (check_eq_true row).mp h

end DiskCovering.Exact.Interval.IntervalCheckRow
