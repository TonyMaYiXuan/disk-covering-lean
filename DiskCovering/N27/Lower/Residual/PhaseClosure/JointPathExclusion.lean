module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport
public import DiskCovering.N27.Lower.Residual.PhaseClosure.B16WordFarkas
public import DiskCovering.N27.Lower.Residual.RoutedMomentPhaseBatch

@[expose] public section

/-! A single actual negative-cycle interpreter for all N27 phase networks.
The auxiliary network is arbitrary. Every route is a checked path of its
literal rods, and every inequality is evaluated at one common actual angle
vector. The original radian caps, wrap bounds and strict budget are retained.
This file contains no actual-to-finite classification premise in a certificate.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.JointPathExclusion
open DiskCovering.N27.Root (upperRadius)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Residual.CompetitorGeometry
open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport
open DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.N27.Lower.Residual.PhaseClosure.B17PrefixTransport
open scoped BigOperators

inductive Rule (B : ℕ) (auxiliary : Data) where
  | path (route : DiskCovering.N27.Lower.Residual.RoutedMomentPhaseBatch.Route B auxiliary)
  | gap (index : Fin B)
  | nonnegative (index : Fin B)

def Rule.Valid {B : ℕ} {auxiliary : Data} : Rule B auxiliary → Prop
  | .path p => p.check = true
  | .gap _ => True
  | .nonnegative _ => True

instance {B : ℕ} {auxiliary : Data} (r : Rule B auxiliary) : Decidable r.Valid := by
  cases r <;> unfold Rule.Valid <;> infer_instance

structure Edge (B : ℕ) where
  source : Fin B
  target : Fin B
  upper : ℚ

def upperEdge {B : ℕ} (a b : Fin B) (cap : ℚ) : Edge B :=
  ⟨a,b,cap-(if b.val < a.val then circumferenceLower else 0)⟩

def Rule.edge {B : ℕ} {auxiliary : Data} : Rule B auxiliary → Edge B
  | .path p => upperEdge p.left p.right (radianPathCap p.centerEdges)
  | .gap i => upperEdge i (SourcePathDomain.Cyclic.next i) radianGapCap
  | .nonnegative i =>
      ⟨SourcePathDomain.Cyclic.next i,i,if (SourcePathDomain.Cyclic.next i).val < i.val then
        DiskCovering.N27.Lower.Residual.PhaseClosure.B16WordFarkas.circumferenceUpper else 0⟩

def Valid {B : ℕ} (auxiliary : Data) (rules : List (Rule B auxiliary)) : Prop :=
  auxiliary.check = true ∧ SourcePathDomain.Cyclic.check B = true ∧
  (∀ i : Fin rules.length, (rules.get i).Valid) ∧
  (∀ j : Fin B,
    (∑ i : Fin rules.length, SourcePathDomain.Cyclic.coefficient (rules.get i).edge.source
      (rules.get i).edge.target j) = 0) ∧
  (∑ i : Fin rules.length, (rules.get i).edge.upper) < 0

instance {B : ℕ} (auxiliary : Data) (rules : List (Rule B auxiliary)) :
    Decidable (Valid auxiliary rules) := by unfold Valid; infer_instance

def check {B : ℕ} (auxiliary : Data) (rules : List (Rule B auxiliary)) : Bool :=
  decide (Valid auxiliary rules)

noncomputable section

def Edge.Holds {B : ℕ} (e : Edge B) (turn : Fin B → ℝ) : Prop :=
  2*Real.pi*(turn e.target-turn e.source) ≤ (e.upper : ℝ)

theorem upperEdge_holds {B : ℕ} (turn : Fin B → ℝ) (a b : Fin B) (cap : ℚ)
    (h : 2*Real.pi*forwardSpan turn a b ≤ (cap : ℝ)) :
    (upperEdge a b cap).Holds turn := by
  have hc := DiskCovering.N27.Lower.Residual.PhaseClosure.B16WordFarkas.circumference_bounds.1
  unfold Edge.Holds upperEdge
  by_cases hab : b.val < a.val
  · simp only [forwardSpan,wrap,hab,ite_true,Rat.cast_one] at h
    simp only [hab,ite_true,Rat.cast_sub]
    linarith
  · simp only [forwardSpan,wrap,hab,ite_false,Rat.cast_zero,add_zero] at h
    simpa only [hab,ite_false,sub_zero] using h

theorem rule_holds {B : ℕ} {auxiliary : Data} (r : Rule B auxiliary)
    (hrule : r.Valid) (hcyclic : SourcePathDomain.Cyclic.check B = true)
    {m : ℕ} (place : Placement m) (centers : Fin m → Point) (radius : ℝ)
    (hr : 0 ≤ radius) (hrU : radius ≤ upperRadius)
    (hrods : place.Premises auxiliary centers radius)
    (turn : Fin B → ℝ) (hturn : SourcePathDomain.Cyclic.Domain turn)
    (hanchor : ∀ i : Fin B, place.anchors i.val = unitPoint (2*Real.pi*turn i)) :
    r.edge.Holds turn := by
  cases r with
  | path p =>
    exact upperEdge_holds turn p.left p.right _
      (p.actual_span hrule hcyclic place centers radius hr hrU hrods turn hturn hanchor)
  | gap i =>
    apply upperEdge_holds turn i (SourcePathDomain.Cyclic.next i) radianGapCap
    exact (mul_le_mul_of_nonneg_left (hturn i).2
      (show 0 ≤ 2*Real.pi by positivity)).trans DiskCovering.N27.Lower.Residual.PhaseClosure.B16WordFarkas.radian_gap_cap
  | nonnegative i =>
    have hgap := mul_nonneg (show 0 ≤ 2*Real.pi by positivity) (hturn i).1
    have hc := DiskCovering.N27.Lower.Residual.PhaseClosure.B16WordFarkas.circumference_bounds.2
    change 2*Real.pi*(turn i-turn (SourcePathDomain.Cyclic.next i)) ≤
      ((if (SourcePathDomain.Cyclic.next i).val < i.val then DiskCovering.N27.Lower.Residual.PhaseClosure.B16WordFarkas.circumferenceUpper else 0 : ℚ) : ℝ)
    by_cases hi : (SourcePathDomain.Cyclic.next i).val < i.val
    · simp only [forwardSpan,wrap,hi,ite_true,Rat.cast_one] at hgap
      simp only [hi,ite_true]
      linarith
    · simp only [forwardSpan,wrap,hi,ite_false,Rat.cast_zero,add_zero] at hgap
      simp only [hi,ite_false,Rat.cast_zero]
      linarith

/-- The cancellation gate is interpreted at one and the same actual vector.
No path premise, angular inequality or negative real budget is supplied by
the user of this theorem: they follow from the rods and exact finite gate. -/
theorem excludes {B : ℕ} (auxiliary : Data) (rules : List (Rule B auxiliary))
    (hc : check auxiliary rules = true)
    {m : ℕ} (place : Placement m) (centers : Fin m → Point) (radius : ℝ)
    (hr : 0 ≤ radius) (hrU : radius ≤ upperRadius)
    (hrods : place.Premises auxiliary centers radius)
    (turn : Fin B → ℝ) (hturn : SourcePathDomain.Cyclic.Domain turn)
    (hanchor : ∀ i : Fin B, place.anchors i.val = unitPoint (2*Real.pi*turn i)) : False := by
  have hv : Valid auxiliary rules := of_decide_eq_true hc
  have hall (i : Fin rules.length) := rule_holds (rules.get i) (hv.2.2.1 i)
    hv.2.1 place centers radius hr hrU hrods turn hturn hanchor
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hall i)
  change (∑ i : Fin rules.length,2*Real.pi*(turn (rules.get i).edge.target-
    turn (rules.get i).edge.source)) ≤ ∑ i : Fin rules.length,((rules.get i).edge.upper : ℝ) at hs
  have hzero : (∑ i : Fin rules.length, (turn (rules.get i).edge.target-
      turn (rules.get i).edge.source)) = 0 := by
    calc
      _ = ∑ i : Fin rules.length,∑ j : Fin B,
          (SourcePathDomain.Cyclic.coefficient (rules.get i).edge.source (rules.get i).edge.target j : ℝ)*turn j := by
        apply Finset.sum_congr rfl
        intro i _
        exact (SourcePathDomain.Cyclic.coefficient_action turn _ _).symm
      _ = ∑ j : Fin B,((∑ i : Fin rules.length,
          SourcePathDomain.Cyclic.coefficient (rules.get i).edge.source (rules.get i).edge.target j : ℚ) : ℝ)*turn j := by
        rw [Finset.sum_comm]
        simp only [Rat.cast_sum,Finset.sum_mul]
      _ = 0 := by simp only [hv.2.2.2.1,Rat.cast_zero,zero_mul,Finset.sum_const_zero]
  rw [← Finset.mul_sum,hzero,mul_zero] at hs
  have hnegative : (∑ i : Fin rules.length,((rules.get i).edge.upper : ℝ)) < 0 := by
    exact_mod_cast hv.2.2.2.2
  linarith

/-- The common framed actual interface used by all source and path exits. -/
theorem framed_excluded {n : ℕ} (auxiliary : Data)
    (rules : List (Rule (n+1) auxiliary)) (hc : check auxiliary rules = true) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily.Excluded n auxiliary := by
  intro R C hcount frame hframe I
  exact excludes auxiliary rules hc I.normalizedPlacement
    (CompetitorGeometry.FramedIncidence.centers C hcount frame) C.coveringRadius
    C.radius_nonneg C.below_upper.le I.normalizedPremises
    (DiskCovering.N27.Lower.Residual.SourcePhysical.turns (CompetitorGeometry.FramedIncidence.coordinates C hcount frame))
    (CompetitorGeometry.FramedIncidence.normalizedDomain (C:=C) (hcount:=hcount) hframe)
    (I.normalizedAnchor hframe)

theorem actual_excluded {n m l : ℕ} {g : Target (n+1) m} {actual : Target (n+1) l}
    (hB : n+1=16 ∨ n+1=17) (auxiliary : Data)
    (rules : List (Rule (n+1) auxiliary)) (hc : check auxiliary rules = true)
    {outer inner : Fin (n+1)} {ro ri : Bool}
    (t : DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport.Certificate auxiliary g (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame inner ri))
    (ht : t.check=true) (r : DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport.Relabel g actual outer ro)
    {R : ℝ} {C : ActualCompetitor R} {hcount : C.ownerCycle.count=n+1}
    (I : Realization C hcount actual) : False :=
  r.excludes hB t ht (framed_excluded auxiliary rules hc) I

end





end DiskCovering.N27.Lower.Residual.PhaseClosure.JointPathExclusion
