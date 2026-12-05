module

public import DiskCovering.N20.Upper.Interval
public import DiskCovering.N20.Upper.MeshData
public import DiskCovering.N20.Upper.FaceData

meta import DiskCovering.Basic
meta import DiskCovering.Exact.Matrix.HarmonicResponse
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.IntervalHorner
meta import DiskCovering.Exact.Matrix.SparseAccum
meta import DiskCovering.Exact.Root.BoxContraction
meta import DiskCovering.Exact.Root.RootIsolation
meta import DiskCovering.Geometry.Basic.Planar
meta import DiskCovering.Geometry.Basic.Plane
meta import DiskCovering.Geometry.Basic.TriangleCoverage
meta import DiskCovering.Geometry.Circle.CircleIntersection
meta import DiskCovering.Geometry.Circle.CircularCap
meta import DiskCovering.Geometry.Rod.MeshCertificate
meta import DiskCovering.Geometry.Rod.Triangulation
meta import DiskCovering.N20.Root.Certificate
meta import DiskCovering.N20.Root.Checker
meta import DiskCovering.N20.Root.CheckerCore
meta import DiskCovering.N20.Root.Data
meta import DiskCovering.N20.Root.DataSample
meta import DiskCovering.N20.Root.Input
meta import DiskCovering.N20.Root.IntegerArithmetic
meta import DiskCovering.N20.Root.IntegerBlockAssembly
meta import DiskCovering.N20.Root.IntegerBlockRuntime
meta import DiskCovering.N20.Root.IntegerBlockSample
meta import DiskCovering.N20.Root.IntegerBoth
meta import DiskCovering.N20.Root.IntegerBounds
meta import DiskCovering.N20.Root.IntegerCertificate
meta import DiskCovering.N20.Root.IntegerCertificate.Block000
meta import DiskCovering.N20.Root.IntegerCertificate.Block001
meta import DiskCovering.N20.Root.IntegerCertificate.Block002
meta import DiskCovering.N20.Root.IntegerCertificate.Block003
meta import DiskCovering.N20.Root.IntegerCertificate.Block004
meta import DiskCovering.N20.Root.IntegerCertificate.Block005
meta import DiskCovering.N20.Root.IntegerCertificate.Block006
meta import DiskCovering.N20.Root.IntegerCertificate.Block007
meta import DiskCovering.N20.Root.IntegerCheckerBridge
meta import DiskCovering.N20.Root.IntegerCurvature
meta import DiskCovering.N20.Root.IntegerFoldRows
meta import DiskCovering.N20.Root.IntegerLogicalRows
meta import DiskCovering.N20.Root.IntegerRowValues
meta import DiskCovering.N20.Root.IntegerRuntime
meta import DiskCovering.N20.Root.IntegerSampleThree
meta import DiskCovering.N20.Root.IntegerScaling
meta import DiskCovering.N20.Root.IntegerSparse
meta import DiskCovering.N20.Root.IntegralCoefficients
meta import DiskCovering.N20.Root.Inverse.Block000
meta import DiskCovering.N20.Root.Inverse.Block001
meta import DiskCovering.N20.Root.Inverse.Block002
meta import DiskCovering.N20.Root.Inverse.Block003
meta import DiskCovering.N20.Root.Isolated
meta import DiskCovering.N20.Root.PolynomialCoefficients
meta import DiskCovering.N20.Root.PolynomialData
meta import DiskCovering.N20.Root.PolynomialEquations
meta import DiskCovering.N20.Root.PolynomialEvaluation
meta import DiskCovering.N20.Root.PolynomialModel
meta import DiskCovering.N20.Root.Quadratic
meta import DiskCovering.N20.Root.QuadraticInput
meta import DiskCovering.N20.Root.RadiusBounds
meta import DiskCovering.N20.Root.System
meta import DiskCovering.N20.Upper.FaceData
meta import DiskCovering.N20.Upper.Interval
meta import DiskCovering.N20.Upper.MeshData

@[expose] public section

/-! All finite arithmetic and incidence gates used by the upper covering.
The two numerical face families are kept separate: active faces use the root's
own witness coordinates and exact rods; the other six use exact rational
witnesses and a strict X80 interval inequality. -/

namespace DiskCovering.N20.Upper.FiniteChecks

open DiskCovering.Interval
open IntervalMesh
open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mesh_checked : IntervalMesh.check MeshData.steps = true := by native_decide

theorem mesh_valid : ∀ s ∈ MeshData.steps, s.Valid IntervalMesh.vertices :=
  IntervalMesh.check_sound MeshData.steps mesh_checked

theorem edge_cross_checked : ∀ i : Fin 13,
    Positive (crossBounds (boxes i.val) (boxes ((i.val+1)%13))) = true := by
  native_decide

theorem fan_checked : ∀ i : Fin 11,
    Positive (orientBounds (boxes 0) (boxes (i.val+1)) (boxes (i.val+2))) = true := by
  native_decide

theorem edge_cross (i : ℕ) (hi : i < 13) :
    0 < cross (vertices i) (vertices ((i+1)%13)) :=
  positive_sound (edge_cross_checked ⟨i,hi⟩)
    (crossBounds_contains (boxes_contains i) (boxes_contains ((i+1)%13)))

theorem fan_orientation (i : ℕ) (hi : i < 11) :
    0 < orient (vertices 0) (vertices (i+1)) (vertices (i+2)) :=
  positive_sound (fan_checked ⟨i,hi⟩)
    (orientBounds_contains (boxes_contains 0) (boxes_contains (i+1)) (boxes_contains (i+2)))

def anchorVertex (i : Fin 13) : Root.Vertex := ⟨i.val, by omega⟩
def nextAnchor (i : Fin 13) : Fin 13 := ⟨(i.val+1)%13, by omega⟩
def currentCenter (i : Fin 13) : Fin 20 := ⟨i.val, by omega⟩
def nextCenter (i : Fin 13) : Fin 20 := currentCenter (nextAnchor i)

theorem vertices_anchor (i : Fin 13) :
    vertices i.val = Root.nodePos Root.actualRoot (anchorVertex i) := by
  simp [vertices, vertex, anchorVertex, show i.val < 52 by omega]

theorem anchor_unit (i : Fin 13) :
    sqNorm (Root.nodePos Root.actualRoot (anchorVertex i)) = 1 := by
  by_cases hz : i.val = 0
  · have he : anchorVertex i = 0 := Fin.ext hz
    simp [he, Root.nodePos_zero, sqNorm]
  · let a : Root.Anchor := ⟨i.val-1, by omega⟩
    have he : Root.anchor a = anchorVertex i := by
      apply Fin.ext
      dsimp [a, Root.anchor, anchorVertex]
      omega
    have h := Root.actual_unit a
    rw [he] at h
    simpa only [sqNorm, sqDist, sub_zero] using h

theorem unit_anchor (i : ℕ) (hi : i < 13) : sqNorm (vertices i) = 1 := by
  rw [vertices_anchor ⟨i,hi⟩]
  exact anchor_unit ⟨i,hi⟩

theorem boundary_rods_checked : ∀ i : Fin 13,
    (∃ e : Root.Rod, Root.edges e =
      (anchorVertex i, Root.centerVertex (currentCenter i))) ∧
    (∃ e : Root.Rod, Root.edges e =
      (anchorVertex i, Root.centerVertex (nextCenter i))) := by
  native_decide

theorem switch_contacts (i : Fin 13) :
    sqDist (vertices i.val) (Root.sourceCenters (currentCenter i)) = Root.radius^2 ∧
      sqDist (vertices i.val) (Root.sourceCenters (nextCenter i)) = Root.radius^2 := by
  rw [vertices_anchor]
  obtain ⟨⟨e, he⟩, ⟨f, hf⟩⟩ := boundary_rods_checked i
  have h₁ := Root.actual_contact e
  have h₂ := Root.actual_contact f
  rw [he] at h₁
  rw [hf] at h₂
  exact ⟨h₁, h₂⟩

theorem cap_contacts (i : Fin 13) :
    sqDist (vertices i.val) (Root.sourceCenters (nextCenter i)) = Root.radius^2 ∧
      sqDist (vertices ((i.val+1)%13)) (Root.sourceCenters (nextCenter i)) = Root.radius^2 :=
  ⟨(switch_contacts i).2, (switch_contacts (nextAnchor i)).1⟩

theorem radius_lt_one : Root.radius < 1 :=
  Root.radius_lt_searchBound.trans (by norm_num)

theorem radius_sq_lt_one : Root.radius^2 < 1 := by
  nlinarith [radius_lt_one, Root.radius_nonneg]

def slackPointBox (i : Fin 6) : PointBox :=
  pointBox (FaceData.slackWitness i).1 (FaceData.slackWitness i).2

noncomputable def slackPoint (i : Fin 6) : Point :=
  ((FaceData.slackWitness i).1, (FaceData.slackWitness i).2)

theorem slackPoint_contains (i : Fin 6) : ContainsPoint (slackPointBox i) (slackPoint i) :=
  pointBox_contains _ _

theorem slack_checked : ∀ i : Fin 6, ∀ j : Fin 3,
    (distBounds (slackPointBox i)
      (nodeBox (Root.centerVertex (FaceData.slackFaces i j)))).hi <
        (coordinateBox 102).lo := by native_decide

theorem slack_distance (i : Fin 6) (j : Fin 3) :
    sqDist (slackPoint i) (Root.sourceCenters (FaceData.slackFaces i j)) ≤ Root.radius^2 := by
  have h := distBounds_contains (slackPoint_contains i)
    (nodeBox_contains (Root.centerVertex (FaceData.slackFaces i j)))
  have hb : ((distBounds (slackPointBox i)
      (nodeBox (Root.centerVertex (FaceData.slackFaces i j)))).hi : ℝ) <
        ((coordinateBox 102).lo : ℝ) := by exact_mod_cast slack_checked i j
  have ht : ((coordinateBox 102).lo : ℝ) ≤ Root.radius^2 := by
    rw [Root.radius_sq]
    exact (coordinateBox_contains 102).1
  exact ((h.2.trans_lt hb).trans_le ht).le

theorem active_common (i : Fin 19) :
    ∃ w : Point, ∀ j : Fin 3,
      sqDist w (Root.sourceCenters (FaceData.activeFaces i j)) ≤ Root.radius^2 := by
  refine ⟨Root.nodePos Root.actualRoot (FaceData.activeWitness i), ?_⟩
  intro j
  obtain ⟨e, he⟩ := FaceData.active_rods i j
  have h := Root.actual_contact e
  rw [he] at h
  exact h.le

theorem slack_common (i : Fin 6) :
    ∃ w : Point, ∀ j : Fin 3,
      sqDist w (Root.sourceCenters (FaceData.slackFaces i j)) ≤ Root.radius^2 :=
  ⟨slackPoint i, slack_distance i⟩

theorem center_face_common (f : Fin 25) :
    ∃ w : Point, ∀ j : Fin 3,
      sqDist w (Root.sourceCenters (FaceData.allFaces f j)) ≤ Root.radius^2 := by
  rcases FaceData.allFaces_partition f with ⟨a,ha⟩ | ⟨a,ha⟩
  · rw [ha]
    exact active_common a
  · rw [ha]
    exact slack_common a

/-- Short consumer names used by the final covering module. -/
theorem mesh_steps_valid : ∀ s ∈ MeshData.steps, s.Valid IntervalMesh.vertices := mesh_valid

theorem cross13 (i : Fin 13) :
    0 < cross (vertices i.val) (vertices ((i.val+1)%13)) := edge_cross i.val i.isLt

theorem fan11 (i : Fin 11) :
    0 < orient (vertices 0) (vertices (i.val+1)) (vertices (i.val+2)) :=
  fan_orientation i.val i.isLt

theorem slack_witness_bound (i : Fin 6) (j : Fin 3) :
    sqDist (((FaceData.slackWitness i).1 : ℝ), ((FaceData.slackWitness i).2 : ℝ))
      (Root.sourceCenters (FaceData.slackFaces i j)) ≤ Root.radius^2 := slack_distance i j

end DiskCovering.N20.Upper.FiniteChecks
