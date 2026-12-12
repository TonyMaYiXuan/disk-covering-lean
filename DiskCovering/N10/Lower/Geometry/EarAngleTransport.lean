module

public import DiskCovering.N10.Lower.Geometry.RadialFanAngles
public import DiskCovering.N10.Lower.Energy.FiniteEarArea

@[expose] public section

/-!
Actual central-cell membership and actual boundary arc
data generate the complete EarGeometry interface. The input has no angle,
Gram, central-radius or central-angle-sum field; those are consequences of
the same genuine central Voronoi fan and normalized covering.
-/

namespace DiskCovering.N10.Lower.Geometry.EarAngleTransport
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N10.Lower.Geometry.UnitDiskVoronoi.RadialFanAngles
open DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.Wheel.FiniteWheelArea DiskCovering.N10.Lower.Energy.FiniteEarArea DiskCovering.Geometry.Wheel.WheelTriangleGeometry
open scoped BigOperators
noncomputable section

structure EarBoundaryData (q : ℕ) where
  left : Fin q → Point
  right : Fin q → Point
  arcMid : Fin q → Point
  gapMid : Fin q → Point
  halfArc : Fin q → ℝ
  gapHalfArc : Fin q → ℝ
  ears : Finset (Fin q)

def toEarData {n q : ℕ} {centers : Fin n → Point} {central : Fin n} {hq : 0 < q}
    (F : CentralFan centers central q hq) (B : EarBoundaryData q) : EarData q where
  central := centers central
  inner := F.vertex
  ring := fun i => centers (F.ring i)
  left := B.left
  right := B.right
  arcMid := B.arcMid
  gapMid := B.gapMid
  epsilon := F.epsilon
  halfArc := B.halfArc
  gapHalfArc := B.gapHalfArc
  ears := B.ears

structure BoundaryGeometry {n q : ℕ} {centers : Fin n → Point} {central : Fin n}
    {hq : 0 < q} (F : CentralFan centers central q hq) (B : EarBoundaryData q)
    (R : ℝ) (e : ℕ) : Prop where
  ear_count : B.ears.card = e
  arcMid_unit : ∀ i, sqNorm (B.arcMid i) = 1
  gapMid_unit : ∀ i, sqNorm (B.gapMid i) = 1
  own_left : ∀ i, B.left i = arcPlus (B.arcMid i) (B.halfArc i)
  own_right : ∀ i, B.right i = arcMinus (B.arcMid i) (B.halfArc i)
  gap_left : ∀ i, B.right i = arcPlus (B.gapMid i) (B.gapHalfArc i)
  gap_right : ∀ i, B.left (nextIndex hq i) = arcMinus (B.gapMid i) (B.gapHalfArc i)
  halfArc_mem : ∀ i, B.halfArc i ∈ Set.Icc (0 : ℝ) (Real.arcsin R)
  gapHalfArc_mem : ∀ i, B.gapHalfArc i ∈ Set.Icc (0 : ℝ) (Real.arcsin R)
  gap_zero : ∀ i, i ∉ B.ears → B.gapHalfArc i = 0
  arc_sum : (∑ i, B.halfArc i) + (∑ i, B.gapHalfArc i) = Real.pi
  left_ring : ∀ i, sqDist (B.left i) (centers (F.ring i)) ≤ R ^ 2
  right_ring : ∀ i, sqDist (B.right i) (centers (F.ring i)) ≤ R ^ 2

theorem toEarGeometry {n q e : ℕ} {centers : Fin n → Point} {central : Fin n}
    {hq : 0 < q} {R : ℝ} (F : CentralFan centers central q hq)
    (B : EarBoundaryData q) (h : NormalizedCover centers R) (hq3 : 3 ≤ q)
    (G : BoundaryGeometry F B R e) : EarGeometry (toEarData F B) hq R e := by
  refine {
    ear_count := G.ear_count
    epsilon_mem := F.epsilon_mem
    epsilon_sum_le := F.epsilon_sum_le h hq3
    inner_gram := F.epsilon_gram
    inner_central := ?_
    shared_left := ?_
    shared_next := ?_
    arcMid_unit := G.arcMid_unit
    gapMid_unit := G.gapMid_unit
    own_left := G.own_left
    own_right := G.own_right
    gap_left := G.gap_left
    gap_right := G.gap_right
    halfArc_mem := G.halfArc_mem
    gapHalfArc_mem := G.gapHalfArc_mem
    gap_zero := G.gap_zero
    arc_sum := G.arc_sum
    left_ring := G.left_ring
    right_ring := G.right_ring }
  · intro i
    exact cell_distance_le h.covering (F.vertex_cells i).1
  · intro i
    have hc := F.vertex_cells i
    exact le_antisymm (hc.1.2 _) (hc.2.1.2 _)
  · intro i
    have hc := F.vertex_cells i
    exact le_antisymm (hc.1.2 _) (hc.2.2.2 _)

end
end DiskCovering.N10.Lower.Geometry.EarAngleTransport
