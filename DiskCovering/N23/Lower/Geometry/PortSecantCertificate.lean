module

public import DiskCovering.N23.Lower.Geometry.VariableShadowCertificate
public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

/-! Nine fixed sine-phase nodes and eight supporting phase tangents.
Each node pays its complete original-arc rectangle. The secant lines
then bound every intervening sine value by convexity in shadow span. -/
namespace DiskCovering.N23.Lower.Geometry.PortSecantCertificate

open Energy.SupportCapacity Exact.Interval Energy.SupportCapacity.TangentCertificate

structure Node where
  wide : DiskCovering.N23.Lower.Geometry.VariableShadowCertificate.Certificate
  narrow : DiskCovering.N23.Lower.Geometry.VariableShadowCertificate.Certificate
  sine : Bounds
  bound : ℚ
  deriving DecidableEq, Repr

structure Segment where
  slope : ℚ
  intercept : ℚ
  anchor : ℚ
  sine : Bounds
  cosine : Bounds
  deriving DecidableEq, Repr

structure Certificate where
  coefficient : ℚ
  narrow : ℚ
  constant : ℚ
  sineTerm : ℚ
  price : ℚ
  eta : ℚ
  bound : ℚ
  nodes : Fin 9 → Node
  segments : Fin 8 → Segment
  deriving DecidableEq

def knot (i : ℕ) : ℚ := i/16
def sineUpper (n : Node) : ℚ := min 1 n.sine.hi

def nodeFacts (d : Certificate) (i : Fin 9) : Prop :=
  1+sineUpper (d.nodes i) ≤ (d.nodes i).wide.span ∧
    (d.nodes i).narrow.span = 1 ∧
    d.coefficient*(d.nodes i).wide.price+d.narrow*(d.nodes i).narrow.price = 4*d.price ∧
    (d.coefficient*(d.nodes i).wide.intercept+d.narrow*(d.nodes i).narrow.intercept)/4+
      d.constant+d.sineTerm*sineUpper (d.nodes i) ≤ (d.nodes i).bound

instance (d : Certificate) (i : Fin 9) : Decidable (nodeFacts d i) := by
  unfold nodeFacts
  infer_instance

def nodeCheck (d : Certificate) (i : Fin 9) : Bool :=
  DiskCovering.N23.Lower.Geometry.VariableShadowCertificate.check (d.nodes i).wide &&
    (DiskCovering.N23.Lower.Geometry.VariableShadowCertificate.check (d.nodes i).narrow &&
      (checkSinPi (knot i.val) (d.nodes i).sine && decide (nodeFacts d i)))

def phaseSlope (d : Certificate) (s : Segment) : Bounds :=
  subBounds (scaleBounds (mulBounds Exact.Interval.ScalarTrigInterval.piBounds s.cosine) s.slope)
    (pointBounds (d.eta/2))

def phaseValue (d : Certificate) (s : Segment) : Bounds :=
  subBounds (addBounds (pointBounds s.intercept) (scaleBounds s.sine s.slope))
    (pointBounds (d.eta*s.anchor/2))

def phaseError (d : Certificate) (i : Fin 8) : Bounds :=
  mulBounds (phaseSlope d (d.segments i))
    ⟨knot i.val-(d.segments i).anchor,knot (i.val+1)-(d.segments i).anchor⟩

def segmentFacts (d : Certificate) (i : Fin 8) : Prop :=
  0 ≤ (d.segments i).slope ∧
    knot i.val ≤ (d.segments i).anchor ∧ (d.segments i).anchor ≤ knot (i.val+1) ∧
    (d.nodes i.castSucc).sine.hi < (d.nodes i.succ).sine.lo ∧
    (d.nodes i.castSucc).bound ≤ (d.segments i).intercept+
      (d.segments i).slope*(d.nodes i.castSucc).sine.lo ∧
    (d.nodes i.succ).bound ≤ (d.segments i).intercept+
      (d.segments i).slope*(d.nodes i.succ).sine.lo ∧
    (phaseValue d (d.segments i)).hi+(phaseError d i).hi ≤ d.bound

instance (d : Certificate) (i : Fin 8) : Decidable (segmentFacts d i) := by
  unfold segmentFacts
  infer_instance

def segmentCheck (d : Certificate) (i : Fin 8) : Bool :=
  decide (segmentFacts d i) &&
    (checkSinPi (d.segments i).anchor (d.segments i).sine &&
      checkCosPi (d.segments i).anchor (d.segments i).cosine)

def check (d : Certificate) : Bool :=
  decide (0 ≤ d.coefficient ∧ 0 ≤ d.narrow ∧ 0 ≤ d.sineTerm) &&
    ((Finset.univ : Finset (Fin 9)).checkAll (nodeCheck d) &&
      (Finset.univ : Finset (Fin 8)).checkAll (segmentCheck d))

theorem node_checked {d : Certificate} (h : check d = true) (i : Fin 9) : nodeCheck d i = true :=
  (Finset.checkAll_eq_true _ _).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1 i
    (Finset.mem_univ i)

theorem segment_checked {d : Certificate} (h : check d = true) (i : Fin 8) : segmentCheck d i = true :=
  (Finset.checkAll_eq_true _ _).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2 i
    (Finset.mem_univ i)

end DiskCovering.N23.Lower.Geometry.PortSecantCertificate
