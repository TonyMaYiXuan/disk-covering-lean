module

public import DiskCovering.N20.Configuration
public import DiskCovering.N20.Upper.Polygon
public import DiskCovering.N20.Upper.FiniteChecks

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
meta import DiskCovering.Geometry.Basic.Rotation
meta import DiskCovering.Geometry.Basic.TriangleCoverage
meta import DiskCovering.Geometry.Circle.CircleIntersection
meta import DiskCovering.Geometry.Circle.CircularCap
meta import DiskCovering.Geometry.Rod.MeshCertificate
meta import DiskCovering.Geometry.Rod.Triangulation
meta import DiskCovering.N20.Configuration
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
meta import DiskCovering.N20.Upper.FiniteChecks
meta import DiskCovering.N20.Upper.Interval
meta import DiskCovering.N20.Upper.MeshData
meta import DiskCovering.N20.Upper.Polygon

@[expose] public section

/-! Unconditional same-root upper covering.

The proof uses the literal 73-step mesh trace, all 51 actual final triangles,
all 25 centre faces (19 exact-root witnesses and six rational witnesses), and
all 13 circular caps.  There is no covering hypothesis in an input record.
-/

namespace DiskCovering.N20.Upper

open scoped BigOperators
open MeshCertificate IntervalMesh
open FiniteChecks

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem vertices_center (i : Fin 20) :
    vertices (13+i.val) = Root.sourceCenters i := by
  simp [vertices, vertex, Root.sourceCenters, Root.centerVertex,
    show 13+i.val < 52 by omega]

def OneDiskFace (f : Face) (i : Fin 20) : Prop :=
  ∀ j : Fin 3, f.vertex j = 13+i.val ∨
    ∃ e : Root.Rod, Root.edges e = (vertex (f.vertex j), Root.centerVertex i)

instance (f : Face) (i : Fin 20) : Decidable (OneDiskFace f i) := by
  unfold OneDiskFace
  infer_instance

def switchFace (i : Fin 13) : Face :=
  ⟨i.val, 13 + ((i.val+1)%13), 13+i.val⟩

def CenterFaceSlots (f : Face) (i : Fin 25) : Prop :=
  ∀ j : Fin 3, ∃ k : Fin 3, f.vertex j = 13 + (FaceData.allFaces i k).val

instance (f : Face) (i : Fin 25) : Decidable (CenterFaceSlots f i) := by
  unfold CenterFaceSlots
  infer_instance

/-- Exact incidence classification of every supplied oriented triangle.
It checks all vertices, including the slot order of transition triangles. -/
theorem source_face_kinds : ∀ f ∈ MeshData.sourceFaces,
    (∃ i : Fin 20, OneDiskFace f i) ∨
    (∃ i : Fin 13, f = switchFace i) ∨
    (∃ i : Fin 25, CenterFaceSlots f i) := by
  native_decide

theorem triangle_barycentric (v : Fin 3 → Point) (p : Point) :
    InTriangle (v 0) (v 1) (v 2) p ↔
      ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        (∑ i, w i * (v i).1) = p.1 ∧ (∑ i, w i * (v i).2) = p.2 := by
  have he : ![v 0,v 1,v 2] = v := by
    funext i
    fin_cases i <;> rfl
  simp only [InTriangle, he]

theorem face_barycentric (f : Face) (p : Point) (hp : f.Contains vertices p) :
    ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * (vertices (f.vertex i)).1) = p.1 ∧
      (∑ i, w i * (vertices (f.vertex i)).2) = p.2 := by
  exact (triangle_barycentric (fun i => vertices (f.vertex i)) p).mp hp

theorem one_disk_face_covered (f : Face) (i : Fin 20) (h : OneDiskFace f i)
    {p : Point} (hp : f.Contains vertices p) :
    sqDist p (Root.sourceCenters i) ≤ Root.radius^2 := by
  obtain ⟨w, hw, hs, hx, hy⟩ := face_barycentric f p hp
  apply disk_contains_barycentric w (fun j => vertices (f.vertex j)) p
    (Root.sourceCenters i) Root.radius hw hs hx hy
  intro j
  rcases h j with he | ⟨e,he⟩
  · rw [he, vertices_center]
    simpa [sqDist] using sq_nonneg Root.radius
  · have hc := Root.actual_contact e
    rw [he] at hc
    exact hc.le

theorem switching_face_covered (i : Fin 13) {p : Point}
    (hp : (switchFace i).Contains vertices p) :
    ∃ k : Fin 20, sqDist p (Root.sourceCenters k) ≤ Root.radius^2 := by
  have htriangle : InTriangle (vertices i.val)
      (Root.sourceCenters (nextCenter i)) (Root.sourceCenters (currentCenter i)) p := by
    simpa only [Face.Contains, switchFace, ← vertices_center,
      nextCenter, currentCenter, nextAnchor] using hp
  have h := triangle_cycle.mp htriangle
  rcases switching_triangle_covered (switch_contacts i).2.le
    (switch_contacts i).1.le h with hn | hc
  · exact ⟨nextCenter i, hn⟩
  · exact ⟨currentCenter i, hc⟩

theorem center_face_covered (f : Face) (i : Fin 25) (h : CenterFaceSlots f i)
    {p : Point} (hp : f.Contains vertices p) :
    ∃ k : Fin 20, sqDist p (Root.sourceCenters k) ≤ Root.radius^2 := by
  obtain ⟨q, hq⟩ := center_face_common i
  obtain ⟨w, hw, hs, hx, hy⟩ := face_barycentric f p hp
  have hd : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      sqDist q (vertices (f.vertex j)) ≤ Root.radius^2 := by
    intro j _
    obtain ⟨k,hk⟩ := h j
    rw [hk, vertices_center]
    exact hq k
  obtain ⟨j, _, hj⟩ := common_witness_covers Finset.univ w
    (fun j => vertices (f.vertex j)) q p Root.radius (fun j _ => hw j) hs hx hy hd
  obtain ⟨k,hk⟩ := h j
  rw [hk, vertices_center] at hj
  exact ⟨FaceData.allFaces i k, hj⟩

theorem source_mesh_covered {p : Point}
    (hp : MeshCertificate.Contains vertices MeshData.sourceFaces p) :
    ∃ i : Fin 20, sqDist p (Root.sourceCenters i) ≤ Root.radius^2 := by
  obtain ⟨f, hf, hp⟩ := hp
  rcases source_face_kinds f hf with ⟨i,hi⟩ | ⟨i,rfl⟩ | ⟨i,hi⟩
  · exact ⟨i, one_disk_face_covered f i hi hp⟩
  · exact switching_face_covered i hp
  · exact center_face_covered f i hi hp

theorem final_mesh_covered {p : Point}
    (hp : MeshCertificate.Contains vertices MeshData.finalFaces p) :
    ∃ i : Fin 20, sqDist p (Root.sourceCenters i) ≤ Root.radius^2 := by
  obtain ⟨f, hf, hp⟩ := hp
  have hmem : f ∈ MeshData.sourceFaces := by
    apply List.mem_toFinset.mp
    rw [← MeshData.same_source_faces]
    exact List.mem_toFinset.mpr hf
  exact source_mesh_covered ⟨f,hmem,hp⟩

theorem initial_mesh_covered {p : Point}
    (hp : MeshCertificate.Contains vertices MeshData.initial p) :
    ∃ i : Fin 20, sqDist p (Root.sourceCenters i) ≤ Root.radius^2 := by
  have h := MeshCertificate.run_sound MeshData.steps vertices mesh_steps_valid MeshData.initial hp
  rw [MeshData.trace_endpoint] at h
  exact final_mesh_covered h

/-- The source-frame coverage uses precisely the actual root used by lower
bound isolation.  All arithmetic premises are discharged above. -/
theorem source_centers_cover : covers 20 Root.sourceCenters Root.radius := by
  refine ⟨Root.radius_nonneg, ?_⟩
  intro p hp
  rcases Polygon.disk_partition 13 (by norm_num) vertices unit_anchor edge_cross
    fan_orientation p hp with htri | ⟨i,hcap⟩
  · apply initial_mesh_covered
    simpa only [MeshData.initial_is_fan, Polygon.fan] using htri
  · refine ⟨nextCenter i, ?_⟩
    exact CircularCap.distance_le (unit_anchor i.val i.isLt)
      (unit_anchor ((i.val+1)%13) (by omega)) radius_sq_lt_one
      (cap_contacts i).1.le (cap_contacts i).2.le hcap

/-- Public coordinates are the prescribed exact rotation of these centres. -/
theorem centers_cover : covers 20 DiskCovering.N20.centers DiskCovering.N20.radius :=
  DiskCovering.N20.formal_cover_iff_source.mpr source_centers_cover

theorem feasible_radius : feasible 20 DiskCovering.N20.radius :=
  ⟨DiskCovering.N20.centers, centers_cover⟩

end DiskCovering.N20.Upper


namespace DiskCovering.N20

/-- The twenty centers in the prescribed formal frame cover the closed unit disk. -/
theorem covers_optimal : covers 20 centers radius := Upper.centers_cover

end DiskCovering.N20
