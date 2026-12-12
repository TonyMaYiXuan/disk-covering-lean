module

public import DiskCovering.N17.Upper.Input
public import DiskCovering.Geometry.FiniteComplex.FiniteRadialFan

@[expose] public section

namespace DiskCovering.N17.Upper
open Geometry.Basic (InTriangle common_witness_covers cross disk_contains_barycentric sqNorm switching_triangle_covered)
open Geometry.Rod (orient triangle_of_halfplanes)

open Geometry.Rod.MeshCertificate
open scoped BigOperators

noncomputable section

def vertex (x : Fin 157 → ℝ) (i : ℕ) : Point :=
  if hi : i < 29 then Root.OriginalData.node x ⟨i, by omega⟩ else (0,0)

def witness (x : Fin 157 → ℝ) (f : Fin 20) : Point :=
  match Input.witnessNode f with
  | some w => Root.OriginalData.node x w
  | none => ((Input.witnessConstant f).1, (Input.witnessConstant f).2)

def next3 (i : Fin 3) : Fin 3 := ⟨(i.val+1)%3, by omega⟩

@[simp] theorem vertex_origin (x : Fin 157 → ℝ) : vertex x 29 = (0,0) := by
  simp [vertex]

@[simp] theorem vertex_anchor (x : Fin 157 → ℝ) (i : Fin 12) :
    vertex x i.val = Root.OriginalData.anchors x i := by
  simp [vertex, Root.OriginalData.anchors, show i.val < 29 by omega]

@[simp] theorem vertex_center (x : Fin 157 → ℝ) (i : Fin 17) :
    vertex x (12+i.val) = Root.OriginalData.centers x i := by
  simp [vertex, Root.OriginalData.centers, show 12+i.val < 29 by omega]

@[simp] theorem vertex_outer (x : Fin 157 → ℝ) (i : Fin 12) :
    vertex x (12+i.val) = Root.OriginalData.centers x (Input.outerCenter i) := by
  exact vertex_center x (Input.outerCenter i)

/-- All fields name concrete geometric statements on the original source
coordinates.  `Checker.lean` produces the inequality fields from its pure
interval program; the actual same-root equations produce rods and units. -/
structure Facts (x : Fin 157 → ℝ) (r : ℝ) : Prop where
  radius_nonneg : 0 ≤ r
  radius_small : r^2 < 1
  rods : ∀ e, sqDist (Root.OriginalData.node x (Root.OriginalData.edges e).1)
    (Root.OriginalData.node x (Root.OriginalData.edges e).2) = r^2
  units : ∀ i, sqNorm (Root.OriginalData.anchors x i) = 1
  mesh : ∀ s ∈ Input.steps, s.Valid (vertex x)
  fan : ∀ i, 0 < cross (Root.OriginalData.anchors x i)
    (Root.OriginalData.anchors x (Input.next i))
  surround : 0 < cross (Root.OriginalData.anchors x 0) (Root.OriginalData.anchors x 4) ∧
    0 < cross (Root.OriginalData.anchors x 4) (Root.OriginalData.anchors x 8) ∧
    0 < cross (Root.OriginalData.anchors x 8) (Root.OriginalData.anchors x 0)
  source_positive : ∀ k, 0 < orient (vertex x (Input.sourceFace k).a)
    (vertex x (Input.sourceFace k).b) (vertex x (Input.sourceFace k).c)
  parent_sides : ∀ (k : Fin 46) (j l : Fin 3),
    0 ≤ orient (vertex x ((Input.sourceFace (Input.parent k)).vertex j))
      (vertex x ((Input.sourceFace (Input.parent k)).vertex (next3 j)))
      (vertex x ((Input.finalFace k).vertex l))
  witnesses : ∀ (f : Fin 20) (j : Fin 3),
    sqDist (witness x f) (Root.OriginalData.centers x (Input.centerFace f j)) ≤ r^2

theorem contacts {x : Fin 157 → ℝ} {r : ℝ} (h : Facts x r) (i : Fin 12) :
    sqDist (Root.OriginalData.anchors x (Input.prev i))
      (Root.OriginalData.centers x (Input.outerCenter i)) ≤ r^2 ∧
    sqDist (Root.OriginalData.anchors x i)
      (Root.OriginalData.centers x (Input.outerCenter i)) ≤ r^2 := by
  obtain ⟨⟨e, he⟩, ⟨f, hf⟩⟩ := Input.outer_contacts i
  have h1 := h.rods e
  have h2 := h.rods f
  rw [he] at h1
  rw [hf] at h2
  exact ⟨h1.le, h2.le⟩

theorem single_triangle_covered {x : Fin 157 → ℝ} {r : ℝ} (h : Facts x r)
    (i : Fin 12) {p : Point}
    (hp : (Input.sourceFace ⟨2*i.val, by omega⟩).Contains (vertex x) p) :
    ∃ j, sqDist p (Root.OriginalData.centers x j) ≤ r^2 := by
  rw [Input.single_face, Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
  change InTriangle (vertex x (Input.prev i).val) (vertex x i.val)
    (vertex x (12+i.val)) p at hp
  rw [vertex_anchor, vertex_anchor, vertex_outer] at hp
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  refine ⟨Input.outerCenter i, ?_⟩
  apply disk_contains_barycentric w
    ![Root.OriginalData.anchors x (Input.prev i), Root.OriginalData.anchors x i,
      Root.OriginalData.centers x (Input.outerCenter i)] p
    (Root.OriginalData.centers x (Input.outerCenter i)) r hw hs hx hy
  intro j
  fin_cases j
  · exact (contacts h i).1
  · exact (contacts h i).2
  · simpa [sqDist] using sq_nonneg r

theorem switching_triangle_covered' {x : Fin 157 → ℝ} {r : ℝ} (h : Facts x r)
    (i : Fin 12) {p : Point}
    (hp : (Input.sourceFace ⟨2*i.val+1, by omega⟩).Contains (vertex x) p) :
    ∃ j, sqDist p (Root.OriginalData.centers x j) ≤ r^2 := by
  rw [Input.switching_face, Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
  change InTriangle (vertex x i.val) (vertex x (12+(Input.next i).val))
    (vertex x (12+i.val)) p at hp
  rw [vertex_anchor, vertex_outer, vertex_outer] at hp
  have hnext := (contacts h (Input.next i)).1
  rw [Input.prev_next] at hnext
  have hcur := (contacts h i).2
  have hp' := triangle_cycle.mp hp
  obtain ha | hb := switching_triangle_covered hnext hcur hp'
  · exact ⟨Input.outerCenter (Input.next i), ha⟩
  · exact ⟨Input.outerCenter i, hb⟩

theorem center_triangle_covered {x : Fin 157 → ℝ} {r : ℝ} (h : Facts x r)
    (f : Fin 20) {p : Point}
    (hp : (Input.sourceFace ⟨24+f.val, by omega⟩).Contains (vertex x) p) :
    ∃ j, sqDist p (Root.OriginalData.centers x j) ≤ r^2 := by
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  have hv (j : Fin 3) :
      ![vertex x (Input.sourceFace ⟨24+f.val, by omega⟩).a,
        vertex x (Input.sourceFace ⟨24+f.val, by omega⟩).b,
        vertex x (Input.sourceFace ⟨24+f.val, by omega⟩).c] j =
      Root.OriginalData.centers x (Input.centerFace f j) := by
    have hb := Input.center_face_binding f j
    have he : vertex x ((Input.sourceFace ⟨24+f.val, by omega⟩).vertex j) =
        Root.OriginalData.centers x (Input.centerFace f j) := by
      rw [hb, vertex_center]
    fin_cases j <;> simpa [Geometry.Rod.MeshCertificate.Face.vertex] using he
  simp_rw [hv] at hx hy
  obtain ⟨j, _, hj⟩ := common_witness_covers Finset.univ w
    (fun j => Root.OriginalData.centers x (Input.centerFace f j)) (witness x f) p r
    (fun j _ => hw j) hs hx hy (fun j _ => h.witnesses f j)
  exact ⟨Input.centerFace f j, hj⟩

theorem source_triangle_covered {x : Fin 157 → ℝ} {r : ℝ} (h : Facts x r)
    (k : Fin 44) {p : Point}
    (hp : (Input.sourceFace k).Contains (vertex x) p) :
    ∃ j, sqDist p (Root.OriginalData.centers x j) ≤ r^2 := by
  by_cases hk : k.val < 24
  · let i : Fin 12 := ⟨k.val/2, by omega⟩
    by_cases he : k.val%2 = 0
    · have heq : k = (⟨2*i.val, by omega⟩ : Fin 44) := by
        apply Fin.ext
        dsimp [i]
        omega
      rw [heq] at hp
      exact single_triangle_covered h i hp
    · have heq : k = (⟨2*i.val+1, by omega⟩ : Fin 44) := by
        apply Fin.ext
        dsimp [i]
        omega
      rw [heq] at hp
      exact switching_triangle_covered' h i hp
  · let f : Fin 20 := ⟨k.val-24, by omega⟩
    have heq : k = (⟨24+f.val, by omega⟩ : Fin 44) := by
      apply Fin.ext
      dsimp [f]
      omega
    rw [heq] at hp
    exact center_triangle_covered h f hp

theorem final_triangle_in_parent {x : Fin 157 → ℝ} {r : ℝ} (h : Facts x r)
    (k : Fin 46) {p : Point}
    (hp : (Input.finalFace k).Contains (vertex x) p) :
    (Input.sourceFace (Input.parent k)).Contains (vertex x) p := by
  apply triangle_of_halfplanes (h.source_positive (Input.parent k))
  · exact (Geometry.Rod.InTriangle.orient_nonneg hp) (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using h.parent_sides k 0 0)
      (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using h.parent_sides k 0 1)
      (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using h.parent_sides k 0 2)
  · exact (Geometry.Rod.InTriangle.orient_nonneg hp) (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using h.parent_sides k 1 0)
      (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using h.parent_sides k 1 1)
      (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using h.parent_sides k 1 2)
  · exact (Geometry.Rod.InTriangle.orient_nonneg hp) (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using h.parent_sides k 2 0)
      (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using h.parent_sides k 2 1)
      (by simpa [Geometry.Rod.MeshCertificate.Face.vertex,next3] using h.parent_sides k 2 2)

theorem fan_triangle_covered {x : Fin 157 → ℝ} {r : ℝ} (h : Facts x r)
    (i : Fin 12) {p : Point}
    (hp : InTriangle (0,0) (Root.OriginalData.anchors x i)
      (Root.OriginalData.anchors x (Input.next i)) p) :
    ∃ j, sqDist p (Root.OriginalData.centers x j) ≤ r^2 := by
  have hinit : Geometry.Rod.MeshCertificate.Contains (vertex x) Input.initial p := by
    refine ⟨(Geometry.Rod.MeshCertificate.Face.mk 29 i.val (Input.next i).val).normalize, Input.fan_initial i, ?_⟩
    rw [Geometry.Rod.MeshCertificate.Face.contains_normalize]
    simpa [Geometry.Rod.MeshCertificate.Face.Contains] using hp
  have hf := Geometry.Rod.MeshCertificate.run_sound Input.steps (vertex x) h.mesh Input.initial hinit
  rw [Input.trace_endpoint] at hf
  obtain ⟨f, hf, hpf⟩ := hf
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp hf
  subst f
  exact source_triangle_covered h (Input.parent k) (final_triangle_in_parent h k hpf)

theorem source_cover_of_facts {x : Fin 157 → ℝ} {r : ℝ} (h : Facts x r) :
    covers 17 (Root.OriginalData.centers x) r := by
  apply Geometry.FiniteComplex.FiniteRadialFan.covers_of_fan (by norm_num : 0 < 12)
    (Root.OriginalData.anchors x) (Root.OriginalData.centers x)
    (fun i => Input.outerCenter (Input.next i)) r h.radius_nonneg h.radius_small
    0 4 8 h.surround.1 h.surround.2.1 h.surround.2.2 h.units
  · exact h.fan
  · intro i
    simpa only [Input.prev_next] using (contacts h (Input.next i)).1
  · intro i
    exact (contacts h (Input.next i)).2
  · intro i p hp
    exact fan_triangle_covered h i hp

end
end DiskCovering.N17.Upper
