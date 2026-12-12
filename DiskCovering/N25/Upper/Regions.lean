module

public import DiskCovering.N25.Upper.Certificate

@[expose] public section

/-! Semantic coverage of all 64 final faces, followed by transport back along
the checked 56-step mesh trace.  In particular, filling the anchor polygon is
a conclusion of the trace soundness theorem, not an interface hypothesis. -/

namespace DiskCovering.N25.Upper
open Geometry.Basic (InTriangle common_witness_covers disk_contains_barycentric switching_triangle_covered)
open Geometry.Rod.MeshCertificate DiskCovering.N25.Upper.UpperCertificate
noncomputable section

private theorem center_face_cover (k : Fin 32) {p : Point}
    (hp : (UpperData.centerFaces k).Contains vertices p) :
    ∃ i, sqDist p (centers i) ≤ radius ^ 2 := by
  rw [UpperData.centerFaces, Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
  change InTriangle (vertices (UpperData.centerIndices k 0).val)
    (vertices (UpperData.centerIndices k 1).val)
    (vertices (UpperData.centerIndices k 2).val) p at hp
  simp only [vertices_center] at hp
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  have he : (![centers (UpperData.centerIndices k 0),
      centers (UpperData.centerIndices k 1),
      centers (UpperData.centerIndices k 2)] : Fin 3 → Point) =
      fun j => centers (UpperData.centerIndices k j) := by
    funext j
    fin_cases j <;> rfl
  rw [he] at hx hy
  obtain ⟨j, _, hj⟩ := common_witness_covers Finset.univ w
    (fun j => centers (UpperData.centerIndices k j)) (witnesses k) p radius
    (fun j _ => hw j) hs hx hy (fun j _ => (center_contacts k j).le)
  exact ⟨UpperData.centerIndices k j, hj⟩

private theorem switch_face_cover (i : Fin 16) {p : Point}
    (hp : (UpperData.switchFaces i).Contains vertices p) :
    ∃ j, sqDist p (centers j) ≤ radius ^ 2 := by
  rw [UpperData.switchFaces, Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
  change InTriangle (vertices (25+i.val))
    (vertices (UpperData.boundaryCenter (UpperData.next i)).val)
    (vertices (UpperData.boundaryCenter i).val) p at hp
  simp only [vertices_anchor, vertices_center] at hp
  have hp' := triangle_reverse.mp hp
  obtain hc | hc := switching_triangle_covered
    (boundary_contacts_left i).le (boundary_contacts_right i).le hp'
  · exact ⟨UpperData.boundaryCenter i, hc⟩
  · exact ⟨UpperData.boundaryCenter (UpperData.next i), hc⟩

private theorem cap_face_cover (i : Fin 16) {p : Point}
    (hp : (UpperData.capFaces i).Contains vertices p) :
    ∃ j, sqDist p (centers j) ≤ radius ^ 2 := by
  rw [UpperData.capFaces, Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
  change InTriangle (vertices (UpperData.boundaryCenter i).val)
    (vertices (25+(UpperData.prev i).val)) (vertices (25+i.val)) p at hp
  simp only [vertices_anchor, vertices_center] at hp
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  refine ⟨UpperData.boundaryCenter i, ?_⟩
  apply disk_contains_barycentric w
    ![centers (UpperData.boundaryCenter i), anchors (UpperData.prev i), anchors i]
    p (centers (UpperData.boundaryCenter i)) radius hw hs hx hy
  intro j
  fin_cases j
  · simpa [sqDist] using (sq_nonneg radius)
  · change sqDist (anchors (UpperData.prev i))
      (centers (UpperData.boundaryCenter i)) ≤ radius ^ 2
    simpa only [UpperData.next_prev] using (boundary_contacts_right (UpperData.prev i)).le
  · simpa using (boundary_contacts_left i).le

theorem final_regions_cover {p : Point}
    (hp : Geometry.Rod.MeshCertificate.Contains vertices UpperData.final p) :
    ∃ i, sqDist p (centers i) ≤ radius ^ 2 := by
  obtain ⟨f, hf, hp⟩ := hp
  have hh := UpperData.final_faces.mem_iff.mp hf
  simp only [List.mem_append, List.mem_ofFn] at hh
  rcases hh with (⟨k, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact center_face_cover k hp
  · exact cap_face_cover i hp
  · exact switch_face_cover i hp

theorem fan_triangle_cover (i : Fin 16) {p : Point}
    (hp : InTriangle (0, 0) (anchors i) (anchors (UpperData.next i)) p) :
    ∃ j, sqDist p (centers j) ≤ radius ^ 2 := by
  have hi : Geometry.Rod.MeshCertificate.Contains vertices UpperData.initial p := by
    refine ⟨UpperData.initialFace i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    rw [UpperData.initialFace, Geometry.Rod.MeshCertificate.Face.contains_normalize]
    change InTriangle (vertices 24) (vertices (25+i.val))
      (vertices (25+(UpperData.next i).val)) p
    simpa only [vertices_origin, vertices_anchor] using hp
  have hf := run_sound UpperData.steps vertices mesh_valid UpperData.initial hi
  rw [UpperData.trace_endpoint] at hf
  exact final_regions_cover hf

end
end DiskCovering.N25.Upper
