module

public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiCarrier

@[expose] public section

namespace DiskCovering

open UnitDiskVoronoi FiniteDirectedCycles
open scoped BigOperators
noncomputable section

namespace RadialStrictVoronoiCover

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem faceCarrier_segment {f : D.Face} {i j : Fin D.m}
    (hi : i ∈ f.val) (hj : j ∈ f.val) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    blend t (D.center i) (D.center j) ∈ D.faceCarrier f := by
  have hiH : D.center i ∈ D.faceCarrier f :=
    subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  have hjH : D.center j ∈ D.faceCarrier f :=
    subset_convexHull ℝ _ ⟨j, hj, rfl⟩
  have h := (convex_iff_add_mem.mp (convex_convexHull ℝ
      (D.center '' (↑f.val : Set (Fin D.m)))))
    (x := D.center i) hiH (y := D.center j) hjH (a := t) (b := 1-t) ht0
    (by linarith) (by ring)
  have he : t • D.center i + (1-t) • D.center j =
      blend t (D.center i) (D.center j) := by
    apply Prod.ext <;> simp [blend]
  simpa only [faceCarrier, he] using h

namespace ActualIIISupport

variable {D : RadialStrictVoronoiCover n R} {e : Fin D.m × Fin D.m}
    (S : D.ActualIIISupport e)

theorem outside_not_III : S.outside ∉ D.IIIfaces := by
  intro hf
  have ho : D.boundary.owner S.owner ∈ S.outside.val := by
    rw [S.outside_eq]
    simp
  exact ((D.mem_IIIfaces S.outside).mp hf _ ho)
    ((D.owner_iff (D.boundary.owner S.owner)).mpr ⟨S.owner, rfl⟩)

theorem segment_in_outside {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    blend t (D.center e.1) (D.center e.2) ∈ D.faceCarrier S.outside := by
  apply D.faceCarrier_segment (f := S.outside) (t := t)
  · rw [S.outside_eq]; simp
  · rw [S.outside_eq]; simp
  · exact ht0
  · exact ht1

end ActualIIISupport

theorem IIIboundary_distance_lower (e : Fin D.m × Fin D.m)
    (he : e ∈ D.IIIboundary) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - 3*D.rho ≤ length (blend t (D.center e.1) (D.center e.2)) := by
  obtain ⟨S⟩ := D.IIIboundary_support e he
  by_contra! hlt
  exact S.outside_not_III (D.faceCarrier_is_III (by linarith)
    S.outside (S.segment_in_outside ht0 ht1))

theorem IIIboundary_segment_ne_origin_of_third (hthird : D.rho < 1 / 3)
    (e : Fin D.m × Fin D.m)
    (he : e ∈ D.IIIboundary) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    blend t (D.center e.1) (D.center e.2) ≠ (0,0) := by
  intro hz
  have h := D.IIIboundary_distance_lower e he ht0 ht1
  rw [hz] at h
  have hlen : length (0,0) = 0 := by simp [length, sqNorm]
  rw [hlen] at h
  linarith [hthird]

namespace ActualSupportedCycle

variable {D : RadialStrictVoronoiCover n R} (C : D.ActualSupportedCycle)

theorem edge_distance_lower (i : Fin C.cycle.length) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1-3*D.rho ≤ length (blend t (D.center (C.cycle.vertex i))
      (D.center (C.cycle.vertex (finRotate C.cycle.length i)))) :=
  D.IIIboundary_distance_lower _ (C.cycle.edge_mem i) ht0 ht1

theorem edge_ne_origin_of_third (hthird : D.rho < 1 / 3)
    (i : Fin C.cycle.length) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    blend t (D.center (C.cycle.vertex i))
      (D.center (C.cycle.vertex (finRotate C.cycle.length i))) ≠ (0,0) :=
  D.IIIboundary_segment_ne_origin_of_third hthird _ (C.cycle.edge_mem i) ht0 ht1

theorem vertex_ne_origin_of_third (hthird : D.rho < 1 / 3) (i : Fin C.cycle.length) :
    D.center (C.cycle.vertex i) ≠ (0,0) := by
  simpa [blend] using C.edge_ne_origin_of_third hthird i (t := 1) (by norm_num) (by norm_num)

end ActualSupportedCycle
end RadialStrictVoronoiCover

end
end DiskCovering
