module

public import DiskCovering.N20.Lower.Classification.NormalForms.OriginLensRounds

meta import DiskCovering.Basic
meta import DiskCovering.Energy.Graph.Force
meta import DiskCovering.Geometry.Wheel.DirectArcArea
meta import DiskCovering.Geometry.Wheel.TwoDiskArcCalculus
meta import DiskCovering.Geometry.Wheel.TwoDiskViewCalculus
meta import DiskCovering.Geometry.Wheel.WheelAnchor
meta import DiskCovering.Geometry.Wheel.WheelArcCalculus
meta import DiskCovering.Geometry.Wheel.WheelAreaCalculus
meta import DiskCovering.Geometry.Wheel.WheelPriceSupport
meta import DiskCovering.Geometry.Wheel.WheelScalarAlgebra
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.IntervalHorner
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Geometry.Basic.CoverStability
meta import DiskCovering.Geometry.Basic.GeneralPosition
meta import DiskCovering.Geometry.Basic.Irredundant
meta import DiskCovering.Geometry.Basic.Normalization
meta import DiskCovering.Geometry.Basic.Planar
meta import DiskCovering.Geometry.Basic.Plane
meta import DiskCovering.Geometry.Basic.PreparedCover
meta import DiskCovering.Geometry.Basic.Projection
meta import DiskCovering.Geometry.Basic.Rotation
meta import DiskCovering.Geometry.Basic.VectorAngle
meta import DiskCovering.Geometry.CentralPatch.StarBoundaryCover
meta import DiskCovering.Geometry.Circle.CircleArcConvexity
meta import DiskCovering.Geometry.Circle.CircleCenterBranch
meta import DiskCovering.Geometry.Circle.CircleSampleCount
meta import DiskCovering.Geometry.Circle.CircleTriangleSine
meta import DiskCovering.Geometry.Circle.CircularCap
meta import DiskCovering.Geometry.Circle.ClippedChord
meta import DiskCovering.Geometry.Circle.ThreeNeighborDisks
meta import DiskCovering.Geometry.FiniteComplex.FiniteConvexEuler
meta import DiskCovering.Geometry.FiniteComplex.FiniteConvexValuation
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.Geometry.FiniteComplex.FiniteIntervalPacking
meta import DiskCovering.Geometry.Radial.BoundaryArcCapacity
meta import DiskCovering.Geometry.Radial.BoundaryDirectionCap
meta import DiskCovering.Geometry.Radial.RadialArcCapacity
meta import DiskCovering.Geometry.Radial.RadialBoundaryArc
meta import DiskCovering.Geometry.Radial.RadialBoundaryCycle
meta import DiskCovering.Geometry.Radial.RadialBoundaryPartition
meta import DiskCovering.Geometry.Radial.RadialBoundaryRegularity
meta import DiskCovering.Geometry.Radial.RadialBoundaryVertices
meta import DiskCovering.Geometry.Radial.RadialCapCore
meta import DiskCovering.Geometry.Radial.RadialCycleNeighbors
meta import DiskCovering.Geometry.Radial.RadialFaceExtension
meta import DiskCovering.Geometry.Radial.RadialNormalization
meta import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
meta import DiskCovering.Geometry.UnitDiskVoronoi.Boundary
meta import DiskCovering.Geometry.UnitDiskVoronoi.Cells
meta import DiskCovering.Geometry.UnitDiskVoronoi.Circle
meta import DiskCovering.Geometry.UnitDiskVoronoi.Edges
meta import DiskCovering.Geometry.UnitDiskVoronoi.Euler
meta import DiskCovering.Geometry.UnitDiskVoronoi.Faces
meta import DiskCovering.Geometry.UnitDiskVoronoi.Graph
meta import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
meta import DiskCovering.Geometry.UnitDiskVoronoi.OwnerIntervals
meta import DiskCovering.Geometry.UnitDiskVoronoi.Voronoi
meta import DiskCovering.Geometry.Wheel.PolarChordDistance
meta import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
meta import DiskCovering.Geometry.Wheel.TouchingTwoDiskArc
meta import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
meta import DiskCovering.Geometry.Wheel.UnitArcView
meta import DiskCovering.Geometry.Wheel.WheelTriangleGeometry
meta import DiskCovering.N20.Lower.Classification.ActualEntrance
meta import DiskCovering.N20.Lower.Classification.CentralSix
meta import DiskCovering.N20.Lower.Classification.LiteralTransport
meta import DiskCovering.N20.Lower.Classification.NormalForms.OriginLens
meta import DiskCovering.N20.Lower.Classification.NormalForms.OriginLensPropagation
meta import DiskCovering.N20.Lower.Classification.NormalForms.OriginLensRounds
meta import DiskCovering.N20.Lower.Forest.ArcCaps
meta import DiskCovering.N20.Lower.Forest.Domain
meta import DiskCovering.N20.Lower.Forest.ForceBuilder
meta import DiskCovering.N20.Lower.Forest.ForceCertificate
meta import DiskCovering.N20.Lower.Forest.ForceSoundness
meta import DiskCovering.N20.Lower.Forest.Network
meta import DiskCovering.N20.Lower.Forest.RawData
meta import DiskCovering.N20.Lower.Forest.RawTreeAdapter
meta import DiskCovering.N20.Lower.Forest.Transport
meta import DiskCovering.N20.Lower.Forest.Tree
meta import DiskCovering.N20.Lower.Forest.WeightedForce

@[expose] public section

/-! Assembly of the original common-origin filter. All cuts below are
proved necessary for the same physical phase vector. The geometric input
is stated as explicit cone, arc, common-phase transport and counting facts;
OriginLensGeometry constructs these from actual root-neighbor rods. -/

namespace DiskCovering.N20.Classification.NormalForms.OriginLens

open Forest
noncomputable section

def PairBound (B : ℕ) (theta : ℕ → ℝ) (oi oj : ℕ) : Prop :=
  let idx := pairIndices B oi oj
  let a := liftedAngle B theta idx.1
  let b := liftedAngle B theta idx.2.1
  let c := liftedAngle B theta idx.2.2.1
  let d := liftedAngle B theta idx.2.2.2
  ∀ pi ∈ prices,∀ pj ∈ prices,
    (pi.2 : ℝ)*(b-a)+(pj.2 : ℝ)*(d-c)+2*(D : ℝ)*(d-a) ≤ (pi.1 : ℝ)+(pj.1 : ℝ)

theorem price_slopes_nonnegative : prices.all (fun p => decide (0 ≤ p.2))=true := by
  native_decide

theorem pairAllowed_of_bound {B : ℕ} (hB : 0 < B) (M : RawMatrix)
    (theta : ℕ → ℝ) (hM : Realizes B M theta) (oi oj : ℕ)
    (hbound : PairBound B theta oi oj) : pairAllowed B M oi oj=true := by
  let idx := pairIndices B oi oj
  have haa := liftedLower_sound B hB M theta hM idx.1 idx.2.1
  have hab := liftedLower_sound B hB M theta hM idx.1 idx.2.2.2
  have hba := liftedLower_sound B hB M theta hM idx.2.2.1 idx.2.1
  have hbb := liftedLower_sound B hB M theta hM idx.2.2.1 idx.2.2.2
  unfold pairAllowed
  apply List.all_eq_true.mpr
  intro pi hpi
  apply List.all_eq_true.mpr
  intro pj hpj
  apply decide_eq_true
  have hqi : 0 ≤ pi.2 := of_decide_eq_true
    (List.all_eq_true.mp price_slopes_nonnegative pi hpi)
  have hqj : 0 ≤ pj.2 := of_decide_eq_true
    (List.all_eq_true.mp price_slopes_nonnegative pj hpj)
  exact transport_endpoints_sound _ _ _ _ _ _ _ _
    (liftedAngle B theta idx.1) (liftedAngle B theta idx.2.1)
    (liftedAngle B theta idx.2.2.1) (liftedAngle B theta idx.2.2.2)
    hqi hqj haa hab hba hbb (hbound pi hpi pj hpj)

theorem neighborList_pairwise (B : ℕ) (neighbors : List ℕ) :
    (neighborList B neighbors).Pairwise (· < ·) :=
  (List.pairwise_lt_range (n := B)).filter _

theorem pairsAllowed_of_bounds {B : ℕ} (hB : 0 < B) (M : RawMatrix)
    (theta : ℕ → ℝ) (hM : Realizes B M theta) (ns : List ℕ)
    (hsorted : ns.Pairwise (· < ·))
    (hbound : ∀ oi ∈ ns,∀ oj ∈ ns,oi < oj → PairBound B theta oi oj) :
    pairsAllowed B M ns=true := by
  unfold pairsAllowed
  apply List.all_eq_true.mpr
  intro p hp
  have hh := tighteningPairs_mem hsorted hp
  exact pairAllowed_of_bound hB M theta hM p.1 p.2
    (hbound p.1 hh.1 p.2 hh.2.1 hh.2.2)

theorem initial_edges_sound {B : ℕ} (hB : 0 < B) {ns : List ℕ}
    {theta : ℕ → ℝ} (G : RoundGeometry B ns theta)
    (harc : ∀ o ∈ ns,(D : ℝ)*width B theta o ≤ (AO : ℝ)) :
    ∀ e ∈ ns.map (fun o => (previous B o,o,AO-(if o=0 then D else 0))),
      EdgeSound B theta e := by
  intro e he
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp he
  refine ⟨previous_lt hB o,G.owner_lt o ho,?_⟩
  have h := harc o ho
  unfold width at h
  by_cases hz : o=0
  · simp only [hz,ite_true]
    simp only [hz,ite_true] at h
    push_cast
    linarith
  · simp only [hz,ite_false,sub_zero]
    simpa [hz] using h

/-- Every stage of the literal originChoice function preserves a real
geometric witness, including all twelve rounds and both transport endpoints. -/
theorem originChoice_of_geometry (B : ℕ) (hB : 0 < B) (neighbors : List ℕ)
    (base : RawMatrix) (theta : ℕ → ℝ) (hbase : Realizes B base theta)
    (G : RoundGeometry B (neighborList B neighbors) theta)
    (harc : ∀ o ∈ neighborList B neighbors,(D : ℝ)*width B theta o ≤ (AO : ℝ))
    (hgap : B-longestGap B (neighborList B neighbors)+1 ≤ B-9)
    (hbudget : D ≤ (B : ℤ)*A-((neighborList B neighbors).length : ℤ)*(A-AO))
    (hpair : ∀ oi ∈ neighborList B neighbors,∀ oj ∈ neighborList B neighbors,
      oi < oj → PairBound B theta oi oj) :
    originChoice B neighbors base=true := by
  let ns := neighborList B neighbors
  by_cases hempty : ns.isEmpty=true
  · simp [originChoice,ns,hempty]
  · have hgap' : ¬ (B-longestGap B ns+1 > B-9) := by dsimp [ns]; omega
    have hbudget' : ¬ ((B : ℤ)*A-(ns.length : ℤ)*(A-AO)<D) := by dsimp [ns]; omega
    obtain ⟨M,hM,hreal⟩ := addEdges_sound B base
      (ns.map (fun o => (previous B o,o,AO-(if o=0 then D else 0))))
      theta hbase (initial_edges_sound hB G harc)
    obtain ⟨final,hfinal,hfinalReal⟩ := tightenRounds_sound hB G 12 M hreal
    have hp := pairsAllowed_of_bounds hB final theta hfinalReal ns
      (neighborList_pairwise B neighbors) hpair
    simpa [originChoice,ns,hempty,hgap',hbudget',hM,hfinal] using hp

/-- All array/range checks and the existential origin-center choice are
kept literal. A single real origin-serving inner center suffices. -/
theorem originAccept_of_choice (B : ℕ) (neighbors : Array (List ℕ)) (base : RawMatrix)
    (hB : 12 ≤ B ∧ B ≤ 14) (hshape : MatrixShape B base)
    (hrange : ∀ ns ∈ neighbors,∀ i ∈ ns,i < B)
    (ns : List ℕ) (hns : ns ∈ neighbors)
    (hchoice : originChoice B ns base=true) : originAccept B neighbors base=true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ⟨hB.1,hB.2,hshape.1,hshape.2⟩,?_⟩
    rw [Array.all_eq_true]
    intro i hi
    simpa only [List.all_eq_true, decide_eq_true_eq] using
      hrange neighbors[i] (Array.mem_iff_getElem.mpr ⟨i,hi,rfl⟩)
  · obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp hns
    exact Array.any_eq_true.mpr ⟨i,hi,he ▸ hchoice⟩

end
end DiskCovering.N20.Classification.NormalForms.OriginLens
