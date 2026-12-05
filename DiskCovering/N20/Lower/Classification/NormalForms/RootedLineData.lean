module

public import DiskCovering.N20.Lower.Classification.NormalForms.RootedLines
public import DiskCovering.N20.Lower.Classification.NormalForms.OriginLens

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
meta import DiskCovering.N20.Lower.Classification.NormalForms.RootedLines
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

namespace DiskCovering.N20.Classification.NormalForms.RootedLines

/-- Exact stationary-box certificates for the original ten prices. -/
def actual : Fin 10 → Certificate := ![
  ⟨(11533/50000), (48923/200000), (2317465015869/3125000000000), (74158880507809/100000000000000), (2999998944017/100000000000000), (9666041136381/50000000000000)⟩,
  ⟨(126891/500000), (899387/1000000), (75200988727947/100000000000000), (18800247181987/25000000000000), (499999886141/12500000000000), (17780589706957/100000000000000)⟩,
  ⟨(18871/62500), (1957983/1000000), (76658430642631/100000000000000), (9582303830329/12500000000000), (4999999998157/100000000000000), (385091682631/2500000000000)⟩,
  ⟨(13949/40000), (2846131/1000000), (19395673121537/25000000000000), (77582692486149/100000000000000), (1374999903063/25000000000000), (2743748913861/20000000000000)⟩,
  ⟨(87179/200000), (1088817/250000), (39335944984971/50000000000000), (78671889969943/100000000000000), (5999999868727/100000000000000), (572893709757/5000000000000)⟩,
  ⟨(537867/1000000), (187797/31250), (79421140035721/100000000000000), (39710570017861/50000000000000), (1259999997203/20000000000000), (9626775209001/100000000000000)⟩,
  ⟨(662819/1000000), (7959017/1000000), (79967880779989/100000000000000), (7996788077999/10000000000000), (6499999966333/100000000000000), (4024137705489/50000000000000)⟩,
  ⟨(467723/500000), (6039963/500000), (40278965955209/50000000000000), (80557931910419/100000000000000), (6699999983129/100000000000000), (1477258487293/25000000000000)⟩,
  ⟨(1288151/1000000), (17299391/1000000), (8087103553797/10000000000000), (80871035537971/100000000000000), (6799999989797/100000000000000), (2189588808833/50000000000000)⟩,
  ⟨(3417387/1000000), (24141359/500000), (1623947212583/2000000000000), (81197360629151/100000000000000), (6899999999543/100000000000000), (843930439593/50000000000000)⟩
]

theorem actual_checked : ∀ i, check (actual i) = true := by native_decide

theorem actual_prices : ∀ i : Fin 10,
    (actual i).price = (OriginLens.intercepts.getD i.val 0 : ℚ)/1000000 ∧
    (actual i).slope = (OriginLens.slopes.getD i.val 0 : ℚ)/1000000 := by
  native_decide

theorem actual_global_line (i : Fin 10) {r : ℝ} (hr : r ∈ Set.Icc (1-U) (3*U)) :
    weighted ((OriginLens.slopes.getD i.val 0 : ℚ)/1000000 : ℝ) r ≤
      Real.pi*((OriginLens.intercepts.getD i.val 0 : ℚ)/1000000 : ℝ) := by
  simpa only [(actual_prices i).1,(actual_prices i).2,Rat.cast_div,Rat.cast_ofNat] using
    check_sound (actual i) (actual_checked i) r hr

end DiskCovering.N20.Classification.NormalForms.RootedLines
