module

public import DiskCovering.N27.Upper.CoverFacts
public import DiskCovering.N27.Upper.ContactOrbits
public import DiskCovering.Geometry.Basic.TriangleCoverage

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace DiskCovering.N27.Upper
open Geometry.Basic (InTriangle common_witness_covers disk_contains_barycentric switching_triangle_covered)
noncomputable section
open DiskCovering.N27.Upper.Configuration Root.Chart Geometry.Rod.MeshCertificate

theorem center_face_cover {z : Root.Vector} (facts : CoverFacts z) (_hz : Root.IsRoot z)
    (k : Fin 37) {p : Point} (hp : (centerFace k).Contains (vertices z) p) :
    ∃ i : Fin 27, sqDist p (centersAt z i) ≤ (z 4)^2 := by
  change InTriangle (vertices z (centerIndices k 0).val)
    (vertices z (centerIndices k 1).val) (vertices z (centerIndices k 2).val) p at hp
  simp only [vertices_center] at hp
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  have he : (![centersAt z (centerIndices k 0),centersAt z (centerIndices k 1),
      centersAt z (centerIndices k 2)] : Fin 3 → Point) =
      fun j => centersAt z (centerIndices k j) := by
    funext j
    fin_cases j <;> rfl
  rw [he] at hx hy
  obtain ⟨j,_,hj⟩ := common_witness_covers Finset.univ w
    (fun j => centersAt z (centerIndices k j)) (witnessesAt z k) p (z 4)
    (fun j _ => hw j) hs hx hy (fun j _ => facts.center_contacts k j)
  exact ⟨centerIndices k j,hj⟩

theorem switch_face_cover {z : Root.Vector} (hz : Root.IsRoot z)
    (i : Fin 15) {p : Point} (hp : (switchFace i).Contains (vertices z) p) :
    ∃ j : Fin 27, sqDist p (centersAt z j) ≤ (z 4)^2 := by
  rw [switchFace,Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
  change InTriangle (vertices z (boundaryIndex i).val)
    (vertices z (27+i.val)) (vertices z (boundaryIndex (next i)).val) p at hp
  simp only [vertices_center,vertices_anchor] at hp
  have hp' := triangle_reverse.mp (triangle_cycle.mp hp)
  obtain hc | hc := switching_triangle_covered
    (boundary_contacts_left hz i).le (boundary_contacts_right hz i).le hp'
  · exact ⟨boundaryIndex i,hc⟩
  · exact ⟨boundaryIndex (next i),hc⟩

theorem cap_face_cover {z : Root.Vector} (hz : Root.IsRoot z)
    (i : Fin 15) {p : Point} (hp : (capFace i).Contains (vertices z) p) :
    ∃ j : Fin 27, sqDist p (centersAt z j) ≤ (z 4)^2 := by
  rw [capFace,Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
  change InTriangle (vertices z (boundaryIndex i).val)
    (vertices z (27+(prev i).val)) (vertices z (27+i.val)) p at hp
  simp only [vertices_center,vertices_anchor] at hp
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  refine ⟨boundaryIndex i,?_⟩
  apply disk_contains_barycentric w
    ![centersAt z (boundaryIndex i),anchorsAt z (prev i),anchorsAt z i]
    p (centersAt z (boundaryIndex i)) (z 4) hw hs hx hy
  intro j
  fin_cases j
  · simpa [sqDist] using sq_nonneg (z 4)
  · change sqDist (anchorsAt z (prev i)) (centersAt z (boundaryIndex i)) ≤ (z 4)^2
    simpa only [next_prev] using (boundary_contacts_right hz (prev i)).le
  · exact (boundary_contacts_left hz i).le

theorem final_regions_cover {z : Root.Vector} (facts : CoverFacts z) (hz : Root.IsRoot z) {p : Point}
    (hp : Geometry.Rod.MeshCertificate.Contains (vertices z) final p) :
    ∃ i : Fin 27, sqDist p (centersAt z i) ≤ (z 4)^2 := by
  obtain ⟨f,hf,hp⟩ := hp
  have hm : f ∈ allFaces.toFinset := by rw [← final_faces]; simpa using hf
  have hh : f ∈ allFaces := by simpa using hm
  simp only [allFaces,List.mem_append,List.mem_ofFn] at hh
  rcases hh with (⟨k,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩
  · exact center_face_cover facts hz k hp
  · exact switch_face_cover hz i hp
  · exact cap_face_cover hz i hp

theorem fan_triangle_mem (z : Root.Vector) (i : Fin 13)
    {p : Point} (hp : InTriangle (anchorsAt z 0) (anchorsAt z (fanA i))
      (anchorsAt z (fanB i)) p) :
    Geometry.Rod.MeshCertificate.Contains (vertices z) initial p := by
    refine ⟨initialFace i,initialFace_mem i,?_⟩
    change InTriangle (vertices z 27) (vertices z (28+i.val)) (vertices z (29+i.val)) p
    have hA : 28+i.val = 27+(fanA i).val := by dsimp [fanA]; omega
    have hB : 29+i.val = 27+(fanB i).val := by dsimp [fanB]; omega
    rw [hA,hB,vertices_anchor z (fanA i),vertices_anchor z (fanB i)]
    change InTriangle (anchorsAt z 0) (anchorsAt z (fanA i)) (anchorsAt z (fanB i)) p
    exact hp

theorem terminal_face_cover {z : Root.Vector} (facts : CoverFacts z) (hz : Root.IsRoot z)
    {f : Face} (hf : f ∈ run steps initial) {p : Point}
    (hp : f.Contains (vertices z) p) :
    ∃ j : Fin 27, sqDist p (centersAt z j) ≤ (z 4)^2 := by
  have hm : f ∈ final.toFinset := by rw [← trace_endpoint]; simpa using hf
  exact final_regions_cover facts hz ⟨f,by simpa using hm,hp⟩

theorem fan_triangle_cover {z : Root.Vector} (facts : CoverFacts z) (hz : Root.IsRoot z) (i : Fin 13)
    {p : Point} (hp : InTriangle (anchorsAt z 0) (anchorsAt z (fanA i))
      (anchorsAt z (fanB i)) p) :
    ∃ j : Fin 27, sqDist p (centersAt z j) ≤ (z 4)^2 :=
  run_elim facts.mesh_valid (fan_triangle_mem z i hp)
    (fun _ hf => terminal_face_cover facts hz hf)

end
end DiskCovering.N27.Upper
