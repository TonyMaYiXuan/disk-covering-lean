module

public import DiskCovering.N15.Upper.Geometry
public import DiskCovering.N15.Upper.FaceData

@[expose] public section

/-! Soundness of the finite face classifier.  The proof handles the three
geometric patterns once, then applies them to the actual mesh. -/
namespace DiskCovering.N15.Upper
open Root (rootRadius rootRadius_sq)
open Geometry.Rod.MeshCertificate

private theorem sqDist_swap (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

private theorem edge_radius (z : Root.Vector) (hz : Root.RootSpec z)
    (a b : ℕ) (h : (a, b) ∈ Root.dataEdges) :
    sqDist (Root.node z a) (Root.node z b) ≤ rootRadius z ^ 2 := by
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp h
  have hk' : k < 61 := by simpa [Root.dataEdges_length] using hk
  have hget : Root.dataEdges.getD k (0, 0) = (a, b) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, he]
  have hb := Root.bars_eq z hz ⟨k, hk'⟩
  rw [hget] at hb
  simpa only [rootRadius_sq z hz] using hb.le

theorem linked_sound (z : Root.Vector) (hz : Root.RootSpec z)
    (a b : ℕ) (h : linked a b = true) :
    sqDist (Root.node z a) (Root.node z b) ≤ rootRadius z ^ 2 := by
  have h' := of_decide_eq_true h
  rcases h' with hab | hab | hab
  · subst b
    simp only [sqDist, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
    exact sq_nonneg _
  · exact edge_radius z hz a b hab
  · rw [sqDist_swap]
    exact edge_radius z hz b a hab

private theorem center_of_node (z : Root.Vector) (n : ℕ) (h : isCenter n = true) :
    ∃ i : Fin 15, Root.center z i = Root.node z n := by
  have hn := of_decide_eq_true h
  let i : Fin 15 := ⟨n - 11, by omega⟩
  refine ⟨i, ?_⟩
  simp [Root.center, i, Nat.add_sub_of_le hn.1]

private theorem one_sound (z : Root.Vector) (hz : Root.RootSpec z) (f : Face)
    (h : oneCheck f = true) {p : Point} (hp : f.Contains (Root.node z) p) :
    ∃ i : Fin 15, sqDist p (Root.center z i) ≤ rootRadius z ^ 2 := by
  obtain ⟨i, hi, hc⟩ := List.any_eq_true.mp h
  have hi' : i < 15 := List.mem_range.mp hi
  simp only [Bool.and_eq_true] at hc
  have ha := linked_sound z hz f.a (11 + i) hc.1.1
  have hb := linked_sound z hz f.b (11 + i) hc.1.2
  have hd := linked_sound z hz f.c (11 + i) hc.2
  refine ⟨⟨i, hi'⟩, ?_⟩
  simpa [Root.center, Geometry.Rod.MeshCertificate.Face.Contains] using one_disk_triangle ha hb hd hp

private theorem two_sound (z : Root.Vector) (hz : Root.RootSpec z) (f : Face)
    (h : twoCheck f = true) {p : Point} (hp : f.Contains (Root.node z) p) :
    ∃ i : Fin 15, sqDist p (Root.center z i) ≤ rootRadius z ^ 2 := by
  simp only [twoCheck, Bool.and_eq_true] at h
  obtain ⟨i, hi⟩ := center_of_node z f.b h.1.1.1
  obtain ⟨j, hj⟩ := center_of_node z f.c h.1.1.2
  have ha := linked_sound z hz f.a f.b h.1.2
  have hb := linked_sound z hz f.a f.c h.2
  rcases two_disk_triangle ha hb hp with ha | hb
  · exact ⟨i, by simpa only [hi] using ha⟩
  · exact ⟨j, by simpa only [hj] using hb⟩

private theorem common_sound (z : Root.Vector) (f : Face) {p q : Point} {r : ℝ}
    (ha : isCenter f.a = true) (hb : isCenter f.b = true) (hc : isCenter f.c = true)
    (hqa : sqDist q (Root.node z f.a) ≤ r ^ 2)
    (hqb : sqDist q (Root.node z f.b) ≤ r ^ 2)
    (hqc : sqDist q (Root.node z f.c) ≤ r ^ 2)
    (hp : f.Contains (Root.node z) p) :
    ∃ i : Fin 15, sqDist p (Root.center z i) ≤ r ^ 2 := by
  obtain ⟨i, hi⟩ := center_of_node z f.a ha
  obtain ⟨j, hj⟩ := center_of_node z f.b hb
  obtain ⟨k, hk⟩ := center_of_node z f.c hc
  rcases three_disk_triangle hqa hqb hqc hp with h | h | h
  · exact ⟨i, by simpa only [hi] using h⟩
  · exact ⟨j, by simpa only [hj] using h⟩
  · exact ⟨k, by simpa only [hk] using h⟩

private theorem three_sound (z : Root.Vector) (hz : Root.RootSpec z) (f : Face)
    (h : threeCheck f = true) {p : Point} (hp : f.Contains (Root.node z) p) :
    ∃ i : Fin 15, sqDist p (Root.center z i) ≤ rootRadius z ^ 2 := by
  simp only [threeCheck, Bool.and_eq_true, Bool.or_eq_true] at h
  have ha := h.1.1.1
  have hb := h.1.1.2
  have hc := h.1.2
  rcases h.2 with hw | hw
  · obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hw
    simp only [Bool.and_eq_true] at hi
    exact common_sound z f ha hb hc
      (linked_sound z hz (26 + i) f.a hi.1.1)
      (linked_sound z hz (26 + i) f.b hi.1.2)
      (linked_sound z hz (26 + i) f.c hi.2) hp
  · obtain ⟨w, hw, he⟩ := List.any_eq_true.mp hw
    have he' := of_decide_eq_true he
    have hs := slack_distance z hz.2 w hw
    have hqa : sqDist (((w.2.1 : ℚ) : ℝ), ((w.2.2 : ℚ) : ℝ))
        (Root.node z f.a) ≤ rootRadius z ^ 2 := by
      rw [sqDist_swap, rootRadius_sq z hz, he'.1]
      exact hs.1.le
    have hqb : sqDist (((w.2.1 : ℚ) : ℝ), ((w.2.2 : ℚ) : ℝ))
        (Root.node z f.b) ≤ rootRadius z ^ 2 := by
      rw [sqDist_swap, rootRadius_sq z hz, he'.2.1]
      exact hs.2.1.le
    have hqc : sqDist (((w.2.1 : ℚ) : ℝ), ((w.2.2 : ℚ) : ℝ))
        (Root.node z f.c) ≤ rootRadius z ^ 2 := by
      rw [sqDist_swap, rootRadius_sq z hz, he'.2.2]
      exact hs.2.2.le
    exact common_sound z f ha hb hc hqa hqb hqc hp

theorem face_sound (z : Root.Vector) (hz : Root.RootSpec z) (f : Face)
    (h : faceCheck f = true) {p : Point} (hp : f.Contains (Root.node z) p) :
    ∃ i : Fin 15, sqDist p (Root.center z i) ≤ rootRadius z ^ 2 := by
  simp only [faceCheck, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact one_sound z hz f h hp
  · exact two_sound z hz f h hp
  · exact three_sound z hz f h hp

theorem finalFaces_covered (z : Root.Vector) (hz : Root.RootSpec z)
    {p : Point} (h : Geometry.Rod.MeshCertificate.Contains (Root.node z) finalFaces p) :
    ∃ i : Fin 15, sqDist p (Root.center z i) ≤ rootRadius z ^ 2 := by
  obtain ⟨f, hf, hp⟩ := h
  exact face_sound z hz f (List.all_eq_true.mp all_faces_checked f hf) hp

end DiskCovering.N15.Upper
