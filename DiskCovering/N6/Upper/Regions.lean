module

public import DiskCovering.N6.Upper.Input

@[expose] public section

/-! Conditional coverage of the eight actual upper-half triangles. Each
premise is a finite orientation, endpoint, or explicit witness inequality. -/

namespace DiskCovering.N6.Upper
open Root (a actualCenters actual_contacts b point1 point2 point5 pointA pointB pointC pointD)
open Geometry.Basic (InTriangle common_witness_covers cross disk_contains_barycentric switching_triangle_covered)
open Geometry.Rod.MeshCertificate DiskCovering.N6.Upper.UpperInput
noncomputable section

structure Facts : Prop where
  mesh : ∀ s ∈ steps, s.Valid vertices
  fan : ∀ i : Fin 4, 0 < cross (anchors i.castSucc) (anchors i.succ)
  boundary : ∀ i : Fin 4,
    sqDist (anchors i.castSucc) (centers (arcCenters i)) ≤ radius^2 ∧
    sqDist (anchors i.succ) (centers (arcCenters i)) ≤ radius^2
  slackA : sqDist slackWitness (pointA a) ≤ radius^2
  slackC : sqDist slackWitness (pointC a b radius) ≤ radius^2
  slackD : sqDist slackWitness (pointD a radius) ≤ radius^2

private theorem one_triangle {v0 v1 v2 p c : Point}
    (h0 : sqDist v0 c ≤ radius^2) (h1 : sqDist v1 c ≤ radius^2)
    (h2 : sqDist v2 c ≤ radius^2) (hp : InTriangle v0 v1 v2 p) :
    sqDist p c ≤ radius^2 := by
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  apply disk_contains_barycentric w ![v0,v1,v2] p c radius hw hs hx hy
  intro i
  fin_cases i <;> simp_all

private theorem common_triangle {v0 v1 v2 p q : Point}
    (h0 : sqDist q v0 ≤ radius^2) (h1 : sqDist q v1 ≤ radius^2)
    (h2 : sqDist q v2 ≤ radius^2) (hp : InTriangle v0 v1 v2 p) :
    sqDist p v0 ≤ radius^2 ∨ sqDist p v1 ≤ radius^2 ∨ sqDist p v2 ≤ radius^2 := by
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  have hc : ∀ i ∈ (Finset.univ : Finset (Fin 3)), sqDist q (![v0,v1,v2] i) ≤ radius^2 := by
    intro i _
    fin_cases i <;> simp_all
  obtain ⟨i, _, hi⟩ := common_witness_covers Finset.univ w ![v0,v1,v2] q p radius
    (fun i _ => hw i) hs hx hy hc
  fin_cases i <;> simp_all

private theorem centerA {p : Point} (h : sqDist p (pointA a) ≤ radius^2) :
    ∃ i, sqDist p (centers i) ≤ radius^2 := by
  refine ⟨0, ?_⟩; simpa [centers,actualCenters] using h
private theorem centerB {p : Point} (h : sqDist p (pointB b) ≤ radius^2) :
    ∃ i, sqDist p (centers i) ≤ radius^2 := by
  refine ⟨1, ?_⟩; simpa [centers,actualCenters] using h
private theorem centerC {p : Point} (h : sqDist p (pointC a b radius) ≤ radius^2) :
    ∃ i, sqDist p (centers i) ≤ radius^2 := by
  refine ⟨2, ?_⟩; simpa [centers,actualCenters] using h
private theorem centerD {p : Point} (h : sqDist p (pointD a radius) ≤ radius^2) :
    ∃ i, sqDist p (centers i) ≤ radius^2 := by
  refine ⟨3, ?_⟩; simpa [centers,actualCenters] using h

theorem final_regions_cover (h : Facts) {p : Point}
    (hp : Geometry.Rod.MeshCertificate.Contains vertices final p) :
    ∃ i, sqDist p (centers i) ≤ radius^2 := by
  rcases actual_contacts with ⟨hp1, hp2, hp5, h1A, h1D, h2B, h2C,
    h3A, h3B, h3C, h5D, h5C⟩
  obtain ⟨f,hf,hp⟩ := hp
  simp only [final,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply centerB
    apply one_triangle ?_ h2B.le ?_ (by simpa [Geometry.Rod.MeshCertificate.Face.Contains,vertices] using hp)
    · simpa [anchors,arcCenters,centers,actualCenters] using (h.boundary 0).1
    · simp [sqDist]; exact sq_nonneg radius
  · apply centerA
    apply one_triangle h1A.le ?_ ?_ (by simpa [Geometry.Rod.MeshCertificate.Face.Contains,vertices] using hp)
    · simpa [anchors,arcCenters,centers,actualCenters] using (h.boundary 3).2
    · simp [sqDist]; exact sq_nonneg radius
  · apply centerC
    apply one_triangle h2C.le h5C.le ?_ (by simpa [Geometry.Rod.MeshCertificate.Face.Contains,vertices] using hp)
    simp [sqDist]; exact sq_nonneg radius
  · have ht : InTriangle (pointC a b radius) (pointB b) (point2 b radius) p :=
      triangle_cycle.mp (by simpa [Geometry.Rod.MeshCertificate.Face.Contains,vertices] using hp)
    rcases switching_triangle_covered h2C.le h2B.le ht with hc | hb
    · exact centerC hc
    · exact centerB hb
  · have ht : InTriangle (pointD a radius) (pointC a b radius) (point5 a radius) p :=
      triangle_cycle.mp (by simpa [Geometry.Rod.MeshCertificate.Face.Contains,vertices] using hp)
    rcases switching_triangle_covered h5D.le h5C.le ht with hd | hc
    · exact centerD hd
    · exact centerC hc
  · have ht : InTriangle (pointA a) (pointD a radius) (point1 a radius) p :=
      triangle_cycle.mp (by simpa [Geometry.Rod.MeshCertificate.Face.Contains,vertices] using hp)
    rcases switching_triangle_covered h1A.le h1D.le ht with ha | hd
    · exact centerA ha
    · exact centerD hd
  · have ht : InTriangle (pointA a) (pointC a b radius) (pointD a radius) p := by
      simpa [Geometry.Rod.MeshCertificate.Face.Contains,vertices] using hp
    rcases common_triangle h.slackA h.slackC h.slackD ht with ha | hc | hd
    · exact centerA ha
    · exact centerC hc
    · exact centerD hd
  · have ht : InTriangle (pointA a) (pointB b) (pointC a b radius) p := by
      simpa [Geometry.Rod.MeshCertificate.Face.Contains,vertices] using hp
    rcases common_triangle h3A.le h3B.le h3C.le ht with ha | hb | hc
    · exact centerA ha
    · exact centerB hb
    · exact centerC hc

theorem initial_regions_cover (h : Facts) {p : Point}
    (hp : Geometry.Rod.MeshCertificate.Contains vertices initial p) :
    ∃ i, sqDist p (centers i) ≤ radius^2 := by
  have hf := run_sound steps vertices h.mesh initial hp
  rw [trace_endpoint] at hf
  exact final_regions_cover h hf

end
end DiskCovering.N6.Upper
