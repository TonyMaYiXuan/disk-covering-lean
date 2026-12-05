module

public import DiskCovering.N20.Lower.Classification.CapacityPoints

meta import DiskCovering.Basic
meta import DiskCovering.Geometry.Wheel.DirectArcArea
meta import DiskCovering.Geometry.Wheel.TwoDiskArcCalculus
meta import DiskCovering.Geometry.Wheel.TwoDiskViewCalculus
meta import DiskCovering.Geometry.Wheel.WheelAnchor
meta import DiskCovering.Geometry.Wheel.WheelArcCalculus
meta import DiskCovering.Geometry.Wheel.WheelAreaCalculus
meta import DiskCovering.Geometry.Wheel.WheelPriceSupport
meta import DiskCovering.Geometry.Wheel.WheelScalarAlgebra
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
meta import DiskCovering.N20.Lower.Classification.CapacityPoints
meta import DiskCovering.N20.Lower.Classification.CentralSix
meta import DiskCovering.N20.Lower.Classification.RepeatGap

@[expose] public section

/-!
Complete finite responsibility ledger.  The numerical elimination has a
real-capacity soundness theorem, and its only remaining continuous premises
are written as explicit inequalities in F and G.  No graph classification
or origin exclusion is assumed in a pure certificate field.
-/

namespace DiskCovering.N20.Classification.CapacityLedger

open CapacityPoints

def average (B K : ℕ) : ℚ :=
  max 0 ((1-((B-K : ℕ) : ℚ)*arcUpperQ)/(K : ℚ))

def excluded (B k K : ℕ) : Bool :=
  if K ≤ 2 then decide ((K : ℚ)*gZeroUpper < 1)
  else actual.any fun c =>
    decide (c.argument ≤ average B K ∧ (K : ℚ)*c.upper+((k-K : ℕ) : ℚ)/15 < 1)

/-- These are necessary alternatives, not claims that the alternatives are
geometrically realizable.  In particular both short circles have no repeat. -/
def Shape (B k K : ℕ) : Prop :=
  (B=12 ∧ ((k=7 ∧ K=7) ∨ (k=8 ∧ 6≤K))) ∨
  (B=13 ∧ ((k=6 ∧ K=6) ∨ (k=7 ∧ 5≤K))) ∨
  (B=14 ∧ k=6 ∧ 5≤K)

instance (B k K : ℕ) : Decidable (Shape B k K) := by
  unfold Shape
  infer_instance

def tableCheck : Bool := decide (∀ B k K : Fin 21,
  12 ≤ B.val → B.val ≤ 14 → 3 ≤ k.val → B.val+k.val ≤ 20 →
  1 ≤ K.val → K.val ≤ k.val → K.val ≤ B.val →
  excluded B.val k.val K.val = false → Shape B.val k.val K.val)

theorem actual_table_check : tableCheck = true := by native_decide

/-- The only scalar hypotheses needed from the continuous capacity argument.
The small-K inequality is the merged G bound.  The large-K inequalities
come from the same owners' responsibility sum, concavity, monotonicity and
the all-real repeat charge.  This theorem proves every finite elimination. -/
theorem exclusion_sound {B k K : ℕ} (hK : 1 ≤ K)
    (hsmall : K ≤ 2 → 1 ≤ (K : ℝ)*G radiusUpper 0)
    (hpoint : 2 < K → ∀ c ∈ actual, c.argument ≤ average B K →
      1 ≤ (K : ℝ)*F radiusUpper c.argument+((k-K : ℕ) : ℝ)/15) :
    excluded B k K = false := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  by_cases htwo : K ≤ 2
  · have hbudget := hsmall htwo
    have hstrict := mul_lt_mul_of_pos_left actual_zeroG hKR
    have hnot : ¬(K : ℚ)*gZeroUpper < 1 := by
      intro he
      have heR : (K : ℝ)*(gZeroUpper : ℝ) < 1 := by exact_mod_cast he
      linarith
    simp [excluded,htwo,hnot]
  · have hlarge : 2 < K := by omega
    apply Bool.eq_false_iff.mpr
    intro htrue
    have hany : actual.any (fun c => decide
        (c.argument ≤ average B K ∧ (K : ℚ)*c.upper+((k-K : ℕ) : ℚ)/15 < 1)) = true := by
      simpa [excluded,htwo] using htrue
    obtain ⟨c,hc,hchecked⟩ := List.any_eq_true.mp hany
    obtain ⟨ha,hnum⟩ := of_decide_eq_true hchecked
    have hbudget := hpoint hlarge c hc ha
    have hstrict := mul_lt_mul_of_pos_left (actual_sound c hc).2.2 hKR
    have hnumR : (K : ℝ)*(c.upper : ℝ)+((k-K : ℕ) : ℝ)/15 < 1 := by
      have hh := Rat.cast_lt (K := ℝ).mpr hnum
      push_cast at hh
      exact hh
    linarith

theorem table_sound {B k K : ℕ}
    (hB0 : 12 ≤ B) (hB1 : B ≤ 14) (hk : 3 ≤ k) (hbudget : B+k ≤ 20)
    (hK0 : 1 ≤ K) (hKk : K ≤ k) (hKB : K ≤ B)
    (hnot : excluded B k K = false) : Shape B k K := by
  have hc := actual_table_check
  unfold tableCheck at hc
  have h := of_decide_eq_true hc
  exact h ⟨B,by omega⟩ ⟨k,by omega⟩ ⟨K,by omega⟩
    hB0 hB1 hk hbudget hK0 hKk hKB hnot

theorem necessary_shape {B k K : ℕ}
    (hB0 : 12 ≤ B) (hB1 : B ≤ 14) (hk : 3 ≤ k) (hbudget : B+k ≤ 20)
    (hK0 : 1 ≤ K) (hKk : K ≤ k) (hKB : K ≤ B)
    (hsmall : K ≤ 2 → 1 ≤ (K : ℝ)*G radiusUpper 0)
    (hpoint : 2 < K → ∀ c ∈ actual, c.argument ≤ average B K →
      1 ≤ (K : ℝ)*F radiusUpper c.argument+((k-K : ℕ) : ℝ)/15) :
    Shape B k K :=
  table_sound hB0 hB1 hk hbudget hK0 hKk hKB (exclusion_sound hK0 hsmall hpoint)

/-- Once the same physical origin disk is excluded from either short
circle, counting alone forces all twenty actual sites.  The positioning of
the remaining site inside the circle remains a geometric statement. -/
theorem count_twenty {m B I k K : ℕ}
    (hm : m ≤ 20) (hcount : B+I=m) (hkI : k ≤ I)
    (hshape : Shape B k K)
    (hshort12 : B=12 → k=7 → k+1 ≤ I)
    (hshort13 : B=13 → k=6 → k+1 ≤ I) :
    m=20 ∧
      ((B=12 ∧ I=8 ∧ k=8 ∧ 6≤K) ∨
       (B=12 ∧ I=8 ∧ k=7 ∧ K=7) ∨
       (B=13 ∧ I=7 ∧ k=7 ∧ 5≤K) ∨
       (B=13 ∧ I=7 ∧ k=6 ∧ K=6) ∨
       (B=14 ∧ I=6 ∧ k=6 ∧ 5≤K)) := by
  rcases hshape with ⟨hB,hshort | hlong⟩ | ⟨hB,hshort | hlong⟩ | ⟨hB,hk,hK⟩
  · obtain ⟨hk,hK⟩ := hshort
    have hi := hshort12 hB hk
    constructor
    · omega
    · exact Or.inr (Or.inl ⟨hB,by omega,hk,hK⟩)
  · obtain ⟨hk,hK⟩ := hlong
    constructor
    · omega
    · exact Or.inl ⟨hB,by omega,hk,hK⟩
  · obtain ⟨hk,hK⟩ := hshort
    have hi := hshort13 hB hk
    constructor
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hB,by omega,hk,hK⟩)))
  · obtain ⟨hk,hK⟩ := hlong
    constructor
    · omega
    · exact Or.inr (Or.inr (Or.inl ⟨hB,by omega,hk,hK⟩))
  · constructor
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hB,by omega,hk,hK⟩)))

end DiskCovering.N20.Classification.CapacityLedger
