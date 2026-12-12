module

public import DiskCovering.N16.Root.ConfigurationContacts
public import DiskCovering.N16.Upper.Input
public import DiskCovering.Geometry.Basic.Projection
public import DiskCovering.Geometry.Circle.CircleIntersection

@[expose] public section

namespace DiskCovering.N16.Upper
open Root (ImportRegular exactRoot import_B_contacts import_C_contacts import_I_contacts import_J_contacts import_Q_contacts import_outer_circles)
open Geometry.Basic (InTriangle cross disk_contains_barycentric sqNorm sqNorm_scale vsmul)
open Geometry.Circle (sqDist_scale)

open DiskCovering.N16.Root
open Geometry.Rod.MeshCertificate
noncomputable section

def rawVertices (root : ExactRoot) : Fin 11 → Point :=
  ![pointO,pointZ root,pointP root,pointT root,pointS root,pointU root,pointL root,
    pointA root,pointE root,pointW root,pointV root]

def vertices (i : ℕ) : Point :=
  if hi : i < 11 then vsmul radius (rawVertices exactRoot ⟨i,hi⟩) else (0,0)

def anchors (i : Fin 4) : Point := vertices (Input.quarterAnchors i)

/-- Each field is an actual real equality/inequality on the radius-defined
input. The external verifier uses exact rational enclosures of this same root.
There is no external success flag or continuous-coverage premise. -/
structure ExactUpperFacts : Prop where
  regular : ImportRegular exactRoot
  mesh : ∀ step ∈ Input.steps, step.Valid vertices
  fan : ∀ i : Fin 3, 0 < cross (anchors ⟨i.val,by omega⟩) (anchors ⟨i.val+1,by omega⟩)
  slack : ∀ k : Fin 2, sqDist (vertices (Input.slackVertices k)) (centers 8) ≤ radius^2

theorem vertex_origin : vertices 0 = (0,0) := by
  simp [vertices,rawVertices,pointO,vsmul]

theorem anchor_axis_A : anchors 0 = (1,0) := by
  have hr : radius*exactRoot.R = 1 := by simpa only [radius, Root.radius] using exactRoot.radius_mul_R
  simp [anchors,Input.quarterAnchors,vertices,rawVertices,pointA,vsmul,hr]

theorem anchor_axis_E : anchors 3 = (0,1) := by
  have hr : radius*exactRoot.R = 1 := by simpa only [radius, Root.radius] using exactRoot.radius_mul_R
  simp [anchors,Input.quarterAnchors,vertices,rawVertices,pointE,vsmul,hr]

private theorem normalized_bound {p q : Point} (hp : sqDist p q ≤ 1) :
    sqDist (vsmul radius p) (vsmul radius q) ≤ radius^2 := by
  rw [sqDist_scale]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (sq_nonneg radius)

theorem anchors_unit (h : ExactUpperFacts) (i : Fin 4) : sqNorm (anchors i) = 1 := by
  have hw := (import_outer_circles exactRoot h.regular).1
  have hv := (import_outer_circles exactRoot h.regular).2
  have hr : radius*exactRoot.R = 1 := by simpa only [radius, Root.radius] using exactRoot.radius_mul_R
  fin_cases i
  · change sqNorm (anchors 0) = 1
    rw [anchor_axis_A]; norm_num [sqNorm]
  · change sqNorm (vsmul radius (pointW exactRoot)) = 1
    rw [sqNorm_scale,hw,← mul_pow,hr]
    norm_num
  · change sqNorm (vsmul radius (pointV exactRoot)) = 1
    rw [sqNorm_scale,hv,← mul_pow,hr]
    norm_num
  · change sqNorm (anchors 3) = 1
    rw [anchor_axis_E]; norm_num [sqNorm]

theorem anchor_contacts (h : ExactUpperFacts) (i : Fin 3) (side : Fin 2) :
    sqDist (anchors ⟨i.val+side.val,by omega⟩) (centers (Input.capCenters i)) ≤ radius^2 := by
  have hB := import_B_contacts exactRoot h.regular
  have hQ := import_Q_contacts exactRoot h.regular
  have hC := import_C_contacts exactRoot h.regular
  fin_cases i <;> fin_cases side
  · simpa [anchors,Input.quarterAnchors,Input.capCenters,vertices,rawVertices,
      centers,normalizedCenters,rawCenters,pointA,outerB] using normalized_bound hB.2.1.le
  · simpa [anchors,Input.quarterAnchors,Input.capCenters,vertices,rawVertices,
      centers,normalizedCenters,rawCenters,pointW,outerB] using normalized_bound hB.2.2.1.le
  · simpa [anchors,Input.quarterAnchors,Input.capCenters,vertices,rawVertices,
      centers,normalizedCenters,rawCenters,pointW,centerQ] using normalized_bound hQ.2.1.le
  · simpa [anchors,Input.quarterAnchors,Input.capCenters,vertices,rawVertices,
      centers,normalizedCenters,rawCenters,pointV,centerQ] using normalized_bound hQ.2.2.le
  · simpa [anchors,Input.quarterAnchors,Input.capCenters,vertices,rawVertices,
      centers,normalizedCenters,rawCenters,pointV,outerC] using normalized_bound hC.2.2.1.le
  · simpa [anchors,Input.quarterAnchors,Input.capCenters,vertices,rawVertices,
      centers,normalizedCenters,rawCenters,pointE,outerC] using normalized_bound hC.2.2.2.le

theorem region_vertex_bounds (h : ExactUpperFacts) (k : Fin 12) (j : Fin 3) :
    sqDist (vertices ((Input.faces k).vertex j)) (centers (Input.owners k)) ≤ radius^2 := by
  have hI := import_I_contacts exactRoot h.regular
  have hJ := import_J_contacts exactRoot h.regular
  have hB := import_B_contacts exactRoot h.regular
  have hC := import_C_contacts exactRoot h.regular
  have hQ := import_Q_contacts exactRoot h.regular
  have hiT := normalized_bound hI.1.le
  have hiU := normalized_bound hI.2.1.le
  have hiP := normalized_bound hI.2.2.1.le
  have hiZ := normalized_bound hI.2.2.2.1.le
  have hiO := normalized_bound hI.2.2.2.2
  have hjZ := normalized_bound hJ.1.le
  have hjP := normalized_bound hJ.2.1.le
  have hjL := normalized_bound hJ.2.2.1.le
  have hjS := normalized_bound hJ.2.2.2.le
  have hbT := normalized_bound hB.1.le
  have hbA := normalized_bound hB.2.1.le
  have hbW := normalized_bound hB.2.2.1.le
  have hbU := normalized_bound hB.2.2.2.le
  have hcS := normalized_bound hC.1.le
  have hcL := normalized_bound hC.2.1.le
  have hcV := normalized_bound hC.2.2.1.le
  have hcE := normalized_bound hC.2.2.2.le
  have hqP := normalized_bound hQ.1.le
  have hqW := normalized_bound hQ.2.1.le
  have hqV := normalized_bound hQ.2.2.le
  have hqU := h.slack 0
  have hqL := h.slack 1
  simp only [Input.slackVertices] at hqU hqL
  fin_cases k <;> fin_cases j <;>
    simp [Input.faces,Input.owners,Geometry.Rod.MeshCertificate.Face.vertex,vertices,rawVertices,
      centers,rawCenters] at *
  all_goals first
    | simpa only [innerI] using hiT
    | simpa only [innerI] using hiU
    | simpa only [innerI] using hiP
    | simpa only [innerI] using hiZ
    | simpa only [innerI] using hiO
    | simpa only [innerJ] using hjZ
    | simpa only [innerJ] using hjP
    | simpa only [innerJ] using hjL
    | simpa only [innerJ] using hjS
    | simpa only [outerB] using hbT
    | simpa only [outerB] using hbA
    | simpa only [outerB] using hbW
    | simpa only [outerB] using hbU
    | simpa only [outerC] using hcS
    | simpa only [outerC] using hcL
    | simpa only [outerC] using hcV
    | simpa only [outerC] using hcE
    | simpa only [centerQ] using hqP
    | simpa only [centerQ] using hqW
    | simpa only [centerQ] using hqV
    | exact hqU
    | exact hqL

theorem final_regions_cover (h : ExactUpperFacts) {p : Point}
    (hp : Geometry.Rod.MeshCertificate.Contains vertices Input.final p) :
    ∃ i, sqDist p (centers i) ≤ radius^2 := by
  obtain ⟨f,hf,hp⟩ := hp
  rw [Input.final_faces] at hf
  obtain ⟨k,hk⟩ := List.mem_ofFn.mp hf
  subst f
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  refine ⟨Input.owners k,?_⟩
  apply disk_contains_barycentric w
    ![vertices (Input.faces k).a,vertices (Input.faces k).b,vertices (Input.faces k).c]
    p (centers (Input.owners k)) radius hw hs hx hy
  intro j
  have hh := region_vertex_bounds h k j
  fin_cases j <;> simpa [Geometry.Rod.MeshCertificate.Face.vertex] using hh

theorem fan_triangle_mem_initial (i : Fin 3) {p : Point}
    (hp : InTriangle (0,0) (anchors ⟨i.val,by omega⟩) (anchors ⟨i.val+1,by omega⟩) p) :
    Geometry.Rod.MeshCertificate.Contains vertices Input.initial p := by
  fin_cases i
  · exact ⟨⟨0,7,9⟩,by simp [Input.initial],by simpa [Geometry.Rod.MeshCertificate.Face.Contains,anchors,Input.quarterAnchors,vertex_origin] using hp⟩
  · exact ⟨⟨0,9,10⟩,by simp [Input.initial],by simpa [Geometry.Rod.MeshCertificate.Face.Contains,anchors,Input.quarterAnchors,vertex_origin] using hp⟩
  · exact ⟨⟨0,10,8⟩,by simp [Input.initial],by simpa [Geometry.Rod.MeshCertificate.Face.Contains,anchors,Input.quarterAnchors,vertex_origin] using hp⟩


end
end DiskCovering.N16.Upper
