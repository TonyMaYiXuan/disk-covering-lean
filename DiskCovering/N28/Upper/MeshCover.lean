module

public import DiskCovering.N28.Configuration
public import DiskCovering.N28.Upper.Regions

@[expose] public section

namespace DiskCovering.N28.Upper
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (InTriangle common_witness_covers disk_contains_barycentric switching_triangle_covered)
open Geometry.Rod (triangle_of_halfplanes)
open Root Geometry.Rod.MeshCertificate
noncomputable section

theorem single_triangle_covered {x : Vector} (h : IsRoot x)
    (i : Fin 16) {p : Point}
    (hp : (sourceFace ⟨2*i.val, by omega⟩).Contains (vertex x) p) :
    ∃ j, sqDist p (centerAt x j) ≤ (x 28)^2 := by
  rw [single_face, Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
  change InTriangle (vertex x (prev i).val) (vertex x i.val)
    (vertex x (16+(owner i).val)) p at hp
  rw [vertex_anchor, vertex_anchor, vertex_center] at hp
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  refine ⟨owner i, ?_⟩
  apply disk_contains_barycentric w
    ![anchor x (prev i), anchor x i,
      centerAt x (owner i)] p
    (centerAt x (owner i)) (x 28) hw hs hx hy
  intro j
  fin_cases j
  · exact (anchors_contacts h i).1
  · exact (anchors_contacts h i).2
  · simpa [sqDist] using sq_nonneg (x 28)

theorem switching_triangle_covered' {x : Vector} (h : IsRoot x)
    (i : Fin 16) {p : Point}
    (hp : (sourceFace ⟨2*i.val+1, by omega⟩).Contains (vertex x) p) :
    ∃ j, sqDist p (centerAt x j) ≤ (x 28)^2 := by
  rw [switching_face, Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
  change InTriangle (vertex x i.val) (vertex x (16+(owner (next i)).val))
    (vertex x (16+(owner i).val)) p at hp
  rw [vertex_anchor, vertex_center, vertex_center] at hp
  have hnext := (anchors_contacts h (next i)).1
  rw [prev_next] at hnext
  have hcur := (anchors_contacts h i).2
  have hp' := triangle_cycle.mp hp
  obtain ha | hb := switching_triangle_covered hnext hcur hp'
  · exact ⟨owner (next i), ha⟩
  · exact ⟨owner i, hb⟩

theorem center_triangle_covered {x : Vector} (h : IsRoot x)
    (f : Fin 38) {p : Point}
    (hp : (sourceFace ⟨32+f.val, by omega⟩).Contains (vertex x) p) :
    ∃ j, sqDist p (centerAt x j) ≤ (x 28)^2 := by
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  have hv (j : Fin 3) :
      ![vertex x (sourceFace ⟨32+f.val, by omega⟩).a,
        vertex x (sourceFace ⟨32+f.val, by omega⟩).b,
        vertex x (sourceFace ⟨32+f.val, by omega⟩).c] j =
      centerAt x (coreCenter f j) := by
    have hb := center_face_binding f j
    have he : vertex x ((sourceFace ⟨32+f.val, by omega⟩).vertex j) =
        centerAt x (coreCenter f j) := by
      rw [hb, vertex_center]
    fin_cases j <;> simpa [Geometry.Rod.MeshCertificate.Face.vertex] using he
  simp_rw [hv] at hx hy
  obtain ⟨j, _, hj⟩ := common_witness_covers Finset.univ w
    (fun j => centerAt x (coreCenter f j)) (pointAt x (faceW f)) p (x 28)
    (fun j _ => hw j) hs hx hy (fun j _ => face_witness h f j)
  exact ⟨coreCenter f j, hj⟩

theorem source_triangle_covered {x : Vector} (h : IsRoot x)
    (k : Fin 70) {p : Point}
    (hp : (sourceFace k).Contains (vertex x) p) :
    ∃ j, sqDist p (centerAt x j) ≤ (x 28)^2 := by
  by_cases hk : k.val < 32
  · let i : Fin 16 := ⟨k.val/2, by omega⟩
    by_cases he : k.val%2 = 0
    · have heq : k = (⟨2*i.val, by omega⟩ : Fin 70) := by
        apply Fin.ext
        dsimp [i]
        omega
      rw [heq] at hp
      exact single_triangle_covered h i hp
    · have heq : k = (⟨2*i.val+1, by omega⟩ : Fin 70) := by
        apply Fin.ext
        dsimp [i]
        omega
      rw [heq] at hp
      exact switching_triangle_covered' h i hp
  · let f : Fin 38 := ⟨k.val-32, by omega⟩
    have heq : k = (⟨32+f.val, by omega⟩ : Fin 70) := by
      apply Fin.ext
      dsimp [f]
      omega
    rw [heq] at hp
    exact center_triangle_covered h f hp

theorem final_triangle_in_parent {x : Vector} (h : IsRoot x)
    (k : Fin 72) {p : Point}
    (hp : (finalFace k).Contains (vertex x) p) :
    (sourceFace (parent k)).Contains (vertex x) p := by
  apply triangle_of_halfplanes (source_positive h.1 (parent k))
  · exact (Geometry.Rod.InTriangle.orient_nonneg hp) (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using parent_sides h.1 k 0 0)
      (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using parent_sides h.1 k 0 1)
      (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using parent_sides h.1 k 0 2)
  · exact (Geometry.Rod.InTriangle.orient_nonneg hp) (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using parent_sides h.1 k 1 0)
      (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using parent_sides h.1 k 1 1)
      (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using parent_sides h.1 k 1 2)
  · exact (Geometry.Rod.InTriangle.orient_nonneg hp) (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using parent_sides h.1 k 2 0)
      (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using parent_sides h.1 k 2 1)
      (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using parent_sides h.1 k 2 2)

theorem fan_triangle_covered {x : Vector} (h : IsRoot x)
    (i : Fin 16) {p : Point}
    (hp : InTriangle (0,0) (anchor x i)
      (anchor x (next i)) p) :
    ∃ j, sqDist p (centerAt x j) ≤ (x 28)^2 := by
  have hinit : Geometry.Rod.MeshCertificate.Contains (vertex x) initial p := by
    refine ⟨(Geometry.Rod.MeshCertificate.Face.mk 44 i.val (next i).val).normalize, fan_initial i, ?_⟩
    rw [Geometry.Rod.MeshCertificate.Face.contains_normalize]
    simpa [Geometry.Rod.MeshCertificate.Face.Contains] using hp
  have hf := Geometry.Rod.MeshCertificate.run_sound steps (vertex x) (fun _ hs => step_valid h.1 hs) initial hinit
  rw [trace_endpoint] at hf
  obtain ⟨f, hf, hpf⟩ := hf
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp hf
  subst f
  exact source_triangle_covered h (parent k) (final_triangle_in_parent h k hpf)

/-- All 38 core faces, 16 switching triangles, 16 owner fans and 16 circular
caps are covered at the radius of the same exact KKT root. -/
theorem upper_cover : covers 28 centers radius := by
  let x := Root.exactRoot
  have h : IsRoot x := Root.exactRoot_isRoot
  have surround := fan_surround h.1
  have hsmall : radius^2 < 1 := by
    have hu : upperRadius < 1 := by norm_num [upperRadius, upperRadiusQ]
    have hl := radius_pos
    nlinarith [radius_lt_upperRadius.trans hu, sq_nonneg (1-radius),
      mul_pos (sub_pos.mpr (radius_lt_upperRadius.trans hu)) (show 0 < 1+radius by linarith)]
  apply Geometry.FiniteComplex.FiniteRadialFan.covers_of_fan (by norm_num : 0 < 16) (anchor x) (centerAt x)
    (fun i => owner (next i)) radius radius_pos.le hsmall 0 5 10
    surround.1 surround.2.1 surround.2.2.1 (anchor_unit h)
  · exact surround.2.2.2
  · intro i
    simpa only [prev_next, radius, x] using (anchors_contacts h (next i)).1
  · intro i
    exact (anchors_contacts h (next i)).2
  · exact fun i p hp => fan_triangle_covered h i hp

end
end DiskCovering.N28.Upper
