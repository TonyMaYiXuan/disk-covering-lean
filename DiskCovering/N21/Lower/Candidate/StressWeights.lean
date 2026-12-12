module

public import DiskCovering.N21.Lower.Candidate.Bridge
meta import DiskCovering.N21.Lower.Candidate.Bridge
public import DiskCovering.N21.Root.Contacts
meta import DiskCovering.N21.Root.Contacts

@[expose] public section

/-! Original 68 stress expressions and their actual positivity gate. -/

namespace DiskCovering.N21.Lower.Candidate.Stress

open scoped BigOperators
open Root

/-- This check prevents the root contact construction and the physical network
from silently using different labels or different anchor orders. -/
theorem root_label_binding :
    DiskCovering.N21.Lower.Candidate.Data.activeFace = Root.Upper.activeFace ∧ DiskCovering.N21.Lower.Candidate.Data.boundaryPair = Root.Upper.contactPair := by
  native_decide

def multiplier (h : Fin 15) : Expr 36 := .var ⟨21 + h.val, by omega⟩

def triangleNumerator (a b : EPoint) : EPoint :=
  (Root.dot a a * b.2 - Root.dot b b * a.2,
    a.1 * Root.dot b b - b.1 * Root.dot a a)

def triangleWeightExpr (f : Fin 14) : Fin 3 → Expr 36 :=
  let a := centerExpr (DiskCovering.N21.Lower.Candidate.Data.activeFace f 0)
  let b := centerExpr (DiskCovering.N21.Lower.Candidate.Data.activeFace f 1)
  let c := centerExpr (DiskCovering.N21.Lower.Candidate.Data.activeFace f 2)
  let u := pointSub b a
  let v := pointSub c a
  let d := Root.cross u v
  let m := triangleNumerator u v
  let bb := Root.cross m v
  let bc := Root.cross u m
  let orbit : ℚ := if f = 10 ∨ f = 11 then 1 else 2
  let factor := Expr.const (4 / orbit) * radiusExpr * multiplier (Root.Upper.faceConstraint f)
  ![factor * (2 * Expr.sq d - bb - bc), factor * bb, factor * bc]

def boundaryWeightExpr (j : Fin 13) : Fin 2 → Expr 36 :=
  if j = 0 then ![radiusExpr * multiplier 0, radiusExpr * multiplier 0] else
  let a := centerExpr (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 0)
  let b := centerExpr (DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 1)
  let aa := Expr.const (1 / 2) * (1 + Root.dot a a - Expr.sq radiusExpr)
  let bb := Expr.const (1 / 2) * (1 + Root.dot b b - Expr.sq radiusExpr)
  let m := (aa * b.2 - bb * a.2, a.1 * bb - b.1 * aa)
  -- Every nonaxis boundary contact has a two-element reflection orbit.
  let factor := radiusExpr * multiplier (Root.Upper.pairConstraint j)
  ![factor * Root.cross m b, factor * Root.cross a m]

def weightExpr (k : Fin 68) : Expr 36 :=
  let c := DiskCovering.N21.Lower.Candidate.Data.supportedCenter (DiskCovering.N21.Lower.Candidate.Data.rodCenterIndex k)
  let e := DiskCovering.N21.Lower.Candidate.Data.rodEndpoint k
  if h : e.val < 13 then
    let j : Fin 13 := ⟨e.val, h⟩
    boundaryWeightExpr j (if c = DiskCovering.N21.Lower.Candidate.Data.boundaryPair j 0 then 0 else 1)
  else
    let f : Fin 14 := ⟨e.val - 13, by omega⟩
    triangleWeightExpr f (if c = DiskCovering.N21.Lower.Candidate.Data.activeFace f 0 then 0 else
      if c = DiskCovering.N21.Lower.Candidate.Data.activeFace f 1 then 1 else 2)

noncomputable def weight (k : Fin 68) : ℝ := (weightExpr k).eval exactRoot

def positivityCheck : Bool := decide (∀ k : Fin 68, 0 < (weightExpr k).enclose.lo)

theorem actual_positivityCheck : positivityCheck = true := by native_decide

theorem weight_positive (k : Fin 68) : 0 < weight k := by
  have h : ∀ k : Fin 68, 0 < (weightExpr k).enclose.lo :=
    of_decide_eq_true actual_positivityCheck
  exact Expr.eval_positive (h k)


end DiskCovering.N21.Lower.Candidate.Stress
