module

public import DiskCovering.N11.Configuration
public import DiskCovering.N11.Upper.Input
public import DiskCovering.N11.Lower.Exact.QuadraticNorm

@[expose] public section

namespace DiskCovering.N11.Upper
open Root (active_face_contacts anchors boundaryOrder candidateParameters sourceEdges source_contacts triangleFaces vertex_origin vertices witnesses)
open Geometry.Basic (InTriangle common_witness_covers cross disk_contains_barycentric switching_triangle_covered)
open Geometry.Rod.MeshCertificate
noncomputable section

/-- The external exact verifier is responsible for these explicit statements
about the actual radius-defined vertices. No external PASS flag is a premise. -/
structure ExactUpperFacts : Prop where
  regular : candidateParameters.Regular
  closure_certificate : Lower.Exact.QuadraticNorm.ClosureCertificate candidateParameters.closure
  mesh : ∀ s ∈ UpperInput.steps, s.Valid vertices
  fan : ∀ i : Fin 9, 0 < cross (anchors i) (anchors (UpperInput.next i))
  first : 0 < (anchors 0).1 ∧ 0 < (anchors 0).2
  slack : ∀ k j, sqDist (UpperInput.slackWitnesses k)
    (centers (UpperInput.slackCenters k j)) ≤ radius^2

theorem ExactUpperFacts.closure (h : ExactUpperFacts) : candidateParameters.closure = 0 :=
  Lower.Exact.QuadraticNorm.closure_zero h.closure_certificate

private theorem common_face (f : Face) (ci : Fin 3 → Fin 11) (q p : Point)
    (hv : ∀ j, vertices (f.vertex j) = centers (ci j))
    (hc : ∀ j, sqDist q (centers (ci j)) ≤ radius^2)
    (hp : f.Contains vertices p) : ∃ i, sqDist p (centers i) ≤ radius^2 := by
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  have he : (![vertices f.a,vertices f.b,vertices f.c] : Fin 3 → Point) =
      fun j => centers (ci j) := by
    funext j
    have h := hv j
    fin_cases j <;> simpa [Geometry.Rod.MeshCertificate.Face.vertex] using h
  rw [he] at hx hy
  obtain ⟨j,_,hj⟩ := common_witness_covers Finset.univ w (fun j => centers (ci j))
    q p radius (fun j _ => hw j) hs hx hy (fun j _ => hc j)
  exact ⟨ci j,hj⟩

theorem active_face_cover (h : ExactUpperFacts) (k : Fin 9) {p : Point}
    (hp : (UpperInput.activeFaces k).Contains vertices p) :
    ∃ i, sqDist p (centers i) ≤ radius^2 := by
  apply common_face (UpperInput.activeFaces k)
    (fun j => triangleFaces k (UpperInput.activePermutation k j)) (witnesses k) p ?_ ?_ hp
  · intro j
    rw [UpperInput.active_indices]
    rfl
  · intro j
    exact (active_face_contacts h.regular h.closure k (UpperInput.activePermutation k j)).le

theorem slack_face_cover (h : ExactUpperFacts) (k : Fin 2) {p : Point}
    (hp : (UpperInput.slackFaces k).Contains vertices p) :
    ∃ i, sqDist p (centers i) ≤ radius^2 := by
  apply common_face (UpperInput.slackFaces k) (UpperInput.slackCenters k)
    (UpperInput.slackWitnesses k) p ?_ (h.slack k) hp
  intro j
  rw [UpperInput.slack_indices]
  rfl

def boundaryPair (i : Fin 9) (side : Fin 2) : Fin 11 :=
  if side.val = 0 then boundaryOrder i else boundaryOrder (UpperInput.next i)

theorem boundary_contacts (h : ExactUpperFacts) (i : Fin 9) (side : Fin 2) :
    sqDist (anchors i) (centers (boundaryPair i side)) = radius^2 := by
  have hh := source_contacts h.regular h.closure ⟨2*i.val+side.val,by omega⟩
  fin_cases i <;> fin_cases side <;>
    simpa [sourceEdges,anchors,centers,boundaryPair,boundaryOrder,UpperInput.next] using hh

theorem switch_face_cover (h : ExactUpperFacts) (i : Fin 9) {p : Point}
    (hp : (UpperInput.switchFaces i).Contains vertices p) :
    ∃ j, sqDist p (centers j) ≤ radius^2 := by
  rw [UpperInput.switch_shape,Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
  change InTriangle (anchors i) (centers (boundaryOrder (UpperInput.next i)))
    (centers (boundaryOrder i)) p at hp
  have hp' := triangle_reverse.mp hp
  have ha := boundary_contacts h i 0
  have hb := boundary_contacts h i 1
  simp only [boundaryPair,Fin.val_zero,Fin.val_one,ite_true] at ha hb
  obtain hc | hc := switching_triangle_covered ha.le hb.le hp'
  · exact ⟨boundaryOrder i,hc⟩
  · exact ⟨boundaryOrder (UpperInput.next i),hc⟩

theorem cap_face_cover (h : ExactUpperFacts) (i : Fin 9) {p : Point}
    (hp : (UpperInput.capFaces i).Contains vertices p) :
    ∃ j, sqDist p (centers j) ≤ radius^2 := by
  rw [UpperInput.cap_shape,Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
  change InTriangle (centers (boundaryOrder i)) (anchors (UpperInput.prev i)) (anchors i) p at hp
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  refine ⟨boundaryOrder i,?_⟩
  apply disk_contains_barycentric w
    ![centers (boundaryOrder i),anchors (UpperInput.prev i),anchors i] p
    (centers (boundaryOrder i)) radius hw hs hx hy
  intro j
  fin_cases j
  · simp [sqDist]; exact sq_nonneg radius
  · have hc := boundary_contacts h (UpperInput.prev i) 1
    have hi : UpperInput.next (UpperInput.prev i) = i := by fin_cases i <;> rfl
    simpa [boundaryPair,hi] using hc.le
  · simpa [boundaryPair] using (boundary_contacts h i 0).le

theorem final_regions_cover (h : ExactUpperFacts) {p : Point}
    (hp : Geometry.Rod.MeshCertificate.Contains vertices UpperInput.final p) :
    ∃ i, sqDist p (centers i) ≤ radius^2 := by
  obtain ⟨f,hf,hp⟩ := hp
  have hh := UpperInput.final_faces.mem_iff.mp hf
  simp only [List.mem_append,List.mem_ofFn] at hh
  rcases hh with ((⟨k,rfl⟩ | ⟨k,rfl⟩) | ⟨k,rfl⟩) | ⟨k,rfl⟩
  · exact active_face_cover h k hp
  · exact slack_face_cover h k hp
  · exact switch_face_cover h k hp
  · exact cap_face_cover h k hp

theorem fan_triangle_cover (h : ExactUpperFacts) (i : Fin 9) {p : Point}
    (hp : InTriangle (0,0) (anchors i) (anchors (UpperInput.next i)) p) :
    ∃ j, sqDist p (centers j) ≤ radius^2 := by
  have hinit : Geometry.Rod.MeshCertificate.Contains vertices UpperInput.initial p := by
    rw [UpperInput.initial_faces]
    refine ⟨(Geometry.Rod.MeshCertificate.Face.mk 29 (UpperInput.prev (UpperInput.next i)).val (UpperInput.next i).val).normalize,
      List.mem_ofFn.mpr ⟨UpperInput.next i,rfl⟩,?_⟩
    rw [Geometry.Rod.MeshCertificate.Face.contains_normalize,UpperInput.next_prev]
    change InTriangle (vertices 29) (anchors i) (anchors (UpperInput.next i)) p
    simpa [vertex_origin] using hp
  have hf := run_sound UpperInput.steps vertices h.mesh UpperInput.initial hinit
  rw [UpperInput.trace_endpoint] at hf
  exact final_regions_cover h hf


end
end DiskCovering.N11.Upper
