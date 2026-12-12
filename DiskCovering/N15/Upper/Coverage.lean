module

public import DiskCovering.N15.Upper.FaceCoverage

@[expose] public section

/-! Same-root upper-bound assembly: nine fan triangles, the 58 verified
mesh moves, the 39 covered triangles, and eleven closed circular caps. -/
namespace DiskCovering.N15.Upper
open Root (covers_public_iff_source rootRadius rootRadius_nonneg rootRadius_sq_lt_one sourceCenters)
open Geometry.Basic (sqNorm)
open Geometry.Rod (orient)
open Geometry.Circle (CircularCap)
open Geometry.Rod.MeshCertificate

private theorem boundary_links (i : Fin 11) :
    linked i.val (11 + (i.val + 1) % 11) = true ∧
      linked ((i.val + 1) % 11) (11 + (i.val + 1) % 11) = true := by
  fin_cases i <;> decide

/-- The cap over chord qᵢ qᵢ₊₁ is owned by center cᵢ₊₁.
Both endpoint equations are original rows of the 61-bar system. -/
theorem boundary_endpoints (z : Root.Vector) (hz : Root.RootSpec z) (i : Fin 11) :
    let j : Fin 15 := ⟨(i.val + 1) % 11, by
      have h := Nat.mod_lt (i.val + 1) (by decide : 0 < 11); omega⟩
    sqDist (Root.node z i.val) (Root.center z j) ≤ rootRadius z ^ 2 ∧
    sqDist (Root.node z ((i.val + 1) % 11)) (Root.center z j) ≤ rootRadius z ^ 2 := by
  have hc := boundary_links i
  constructor
  · simpa [Root.center] using linked_sound z hz i.val (11 + (i.val + 1) % 11) hc.1
  · simpa [Root.center] using linked_sound z hz ((i.val + 1) % 11)
      (11 + (i.val + 1) % 11) hc.2

theorem boundary_unit (z : Root.Vector) (hz : Root.RootSpec z) (i : Fin 11) :
    sqNorm (Root.node z i.val) = 1 := by
  simpa [Root.anchor, sqNorm, sqDist] using Root.anchors_unit z hz i

theorem boundary_cap_covered (z : Root.Vector) (hz : Root.RootSpec z)
    (i : Fin 11) {p : Point}
    (hp : CircularCap (Root.node z i.val) (Root.node z ((i.val + 1) % 11)) p) :
    ∃ j : Fin 15, sqDist p (Root.center z j) ≤ rootRadius z ^ 2 := by
  let j : Fin 15 := ⟨(i.val + 1) % 11, by
    have h := Nat.mod_lt (i.val + 1) (by decide : 0 < 11); omega⟩
  let k : Fin 11 := ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩
  have h := boundary_endpoints z hz i
  refine ⟨j, Geometry.Circle.CircularCap.distance_le (boundary_unit z hz i)
    (boundary_unit z hz k) (rootRadius_sq_lt_one z hz) h.1 h.2 hp⟩

/-- Full source-frame cover, for every zero in the specified root box.
All 39 faces and 11 caps consume the same parameter vector `z`. -/
theorem covers_at_root (z : Root.Vector) (hz : Root.RootSpec z) :
    covers 15 (Root.center z) (rootRadius z) := by
  classical
  refine ⟨rootRadius_nonneg z, ?_⟩
  intro p hp
  by_cases hi : ∀ i : Fin 11,
      0 ≤ orient (Root.node z i.val) (Root.node z ((i.val + 1) % 11)) p
  · have hf := initial_fan_contains z hz.2 p hi
    have hm := Geometry.Rod.MeshCertificate.run_sound meshSteps (Root.node z) (mesh_valid z hz.2)
      initialFaces hf
    rw [mesh_run] at hm
    exact finalFaces_covered z hz hm
  · push Not at hi
    obtain ⟨i, hi⟩ := hi
    let k : Fin 11 := ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩
    have hcap := cap_of_right_halfplane (boundary_unit z hz i)
      (boundary_unit z hz k) (boundary_cross z hz.2 i) hp hi.le
    exact boundary_cap_covered z hz i hcap

theorem covers_sourceCenters : covers 15 sourceCenters radius :=
  covers_at_root Root.rootPoint Root.rootPoint_spec

theorem covers_centers : covers 15 centers radius :=
  (covers_public_iff_source Root.rootPoint Root.rootPoint_spec).2 covers_sourceCenters

theorem actual_cover : covers 15 centers radius := covers_centers

theorem feasible_radius : feasible 15 radius := ⟨centers, covers_centers⟩

end DiskCovering.N15.Upper
