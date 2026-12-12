module

public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiCarrier

@[expose] public section

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (blend length sqNorm)

open Rod.FiniteDirectedCycles FiniteComplex.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

namespace RadialStrictVoronoiCover
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Radial.RadialStrictVoronoiCover (Face boundary center m owner_iff)
open DiskCovering.Geometry.Basic (blend length sqNorm)

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem faceCarrier_segment {f : D.Face} {i j : Fin D.m}
    (hi : i ∈ f.val) (hj : j ∈ f.val) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    blend t (D.center i) (D.center j) ∈ (faceCarrier D) f := by
  have hiH : D.center i ∈ (faceCarrier D) f :=
    subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  have hjH : D.center j ∈ (faceCarrier D) f :=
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
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Radial.RadialStrictVoronoiCover (boundary center m owner_iff)
open DiskCovering.Geometry.Basic (blend)

variable {D : RadialStrictVoronoiCover n R} {e : Fin D.m × Fin D.m}
    (S : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualIIISupport D) e)

theorem outside_not_III : S.outside ∉ (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) := by
  intro hf
  have ho : D.boundary.owner S.owner ∈ S.outside.val := by
    rw [S.outside_eq]
    simp
  exact (((DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) S.outside).mp hf _ ho)
    ((D.owner_iff (D.boundary.owner S.owner)).mpr ⟨S.owner, rfl⟩)

theorem segment_in_outside {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    blend t (D.center e.1) (D.center e.2) ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.faceCarrier D) S.outside := by
  apply (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.faceCarrier_segment D (f := S.outside) (t := t))
  · rw [S.outside_eq]; simp
  · rw [S.outside_eq]; simp
  · exact ht0
  · exact ht1

end ActualIIISupport

theorem IIIboundary_distance_lower (e : Fin D.m × Fin D.m)
    (he : e ∈ (IIIboundary D)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - 3*D.rho ≤ length (blend t (D.center e.1) (D.center e.2)) := by
  obtain ⟨S⟩ := (IIIboundary_support D) e he
  by_contra! hlt
  exact S.outside_not_III ((faceCarrier_is_III D) (by linarith)
    S.outside (S.segment_in_outside ht0 ht1))

theorem IIIboundary_segment_ne_origin_of_third (hthird : D.rho < 1 / 3)
    (e : Fin D.m × Fin D.m)
    (he : e ∈ (IIIboundary D)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    blend t (D.center e.1) (D.center e.2) ≠ (0,0) := by
  intro hz
  have h := (IIIboundary_distance_lower D) e he ht0 ht1
  rw [hz] at h
  have hlen : length (0,0) = 0 := by simp [length, sqNorm]
  rw [hlen] at h
  linarith [hthird]

namespace ActualSupportedCycle
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Radial.RadialStrictVoronoiCover (center)
open DiskCovering.Geometry.Basic (blend length)

variable {D : RadialStrictVoronoiCover n R} (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualSupportedCycle D))

theorem edge_distance_lower (i : Fin C.cycle.length) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1-3*D.rho ≤ length (blend t (D.center (C.cycle.vertex i))
      (D.center (C.cycle.vertex (finRotate C.cycle.length i)))) :=
  (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_distance_lower D) _ (C.cycle.edge_mem i) ht0 ht1

theorem edge_ne_origin_of_third (hthird : D.rho < 1 / 3)
    (i : Fin C.cycle.length) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    blend t (D.center (C.cycle.vertex i))
      (D.center (C.cycle.vertex (finRotate C.cycle.length i))) ≠ (0,0) :=
  (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_segment_ne_origin_of_third D) hthird _ (C.cycle.edge_mem i) ht0 ht1

theorem vertex_ne_origin_of_third (hthird : D.rho < 1 / 3) (i : Fin C.cycle.length) :
    D.center (C.cycle.vertex i) ≠ (0,0) := by
  simpa [blend] using C.edge_ne_origin_of_third hthird i (t := 1) (by norm_num) (by norm_num)

end ActualSupportedCycle
end RadialStrictVoronoiCover

end
end DiskCovering.Geometry.UnitDiskVoronoi
