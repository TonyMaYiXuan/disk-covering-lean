module

public import DiskCovering.Geometry.Basic.PentagonArea
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar
public import DiskCovering.N28.Lower.B16.StarArea

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.FiveStarGeometry
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.Basic.VectorAngle
open Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiPositiveStar
open scoped BigOperators Classical

noncomputable section

/-- The five actual faces spend at most 5 × 1.245 units of area. This
bound uses their full angular sum and applies before comparing link lengths. -/
theorem angular_area {n : ℕ} {c : Fin n → Point} {r : ℝ} (h : NormalizedCover c r)
    {z : Fin n} (hz : z ∉ unitBoundaryCells c)
    (hdeg : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c z).card = 5) :
    (∑ f : IncidentFace c z, area f.val) ≤ 5 * (1245/1000) * r^2 := by
  have one (f : IncidentFace c z) : area f.val ≤ r^2 * (187327/100000 - faceAngle f / 2) :=
    ((area_at_site h f).trans (one_triangle h f)).trans (mul_le_mul_of_nonneg_left
      (B16.StarArea.angular_bound (angle_mem_Icc _ _)) (sq_nonneg r))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun f _ => one f)
  have hc := (incident_card_eq_neighbor_card h hz).trans hdeg
  have hturn := Geometry.UnitDiskVoronoi.VoronoiPositiveStar.angle_sum_eq_two_pi h hz
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, hturn,
    Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul] at hsum
  norm_num only [Nat.cast_ofNat] at hsum
  have cst : (187327/20000:ℝ) - 2 * Real.pi / 2 ≤ 5 * (1245/1000) := by
    linarith only [Real.pi_gt_d6]
  have hscale := mul_le_mul_of_nonneg_left cst (sq_nonneg r)
  calc
    _ ≤ r^2 * (5 * (1245/1000)) := hsum.trans hscale
    _ = _ := by ring

/-- Both upper bounds concern one complete star and its own five link
sides, independently of which sides touch the original owner polygon. -/
theorem bounds {n : ℕ} {c : Fin n → Point} {r : ℝ} (h : NormalizedCover c r)
    {z : Fin n} (hz : z ∉ unitBoundaryCells c)
    (hdeg : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c z).card = 5)
    (v : Fin 5 → Neighbor c z) (F : Fin 5 ≃ IncidentFace c z)
    (cycle : ∀ i, (step h hz (v i)).next = v (finRotate 5 i) ∧ F i = (step h hz (v i)).face) :
    (∀ i, sqDist (c (v i).val) (c (v (finRotate 5 i)).val) ≤ 4 * r^2) ∧
    (∑ f : IncidentFace c z, area f.val) ≤ 5 * (1245/1000) * r^2 ∧
    (∑ f : IncidentFace c z, area f.val) ≤
      (3441/10000) * ∑ i, sqDist (c (v i).val) (c (v (finRotate 5 i)).val) := by
  obtain ⟨hs, he⟩ := Geometry.UnitDiskVoronoi.VoronoiFullStar.link_area_of_cycle h hz v F cycle
  refine ⟨hs, angular_area h hz hdeg, ?_⟩
  have next₀ : finRotate 5 0 = 1 := by decide +kernel
  have next₁ : finRotate 5 1 = 2 := by decide +kernel
  have next₂ : finRotate 5 2 = 3 := by decide +kernel
  have next₃ : finRotate 5 3 = 4 := by decide +kernel
  have next₄ : finRotate 5 4 = 0 := by decide +kernel
  rw [he]
  simpa only [Fin.sum_univ_five, next₀, next₁, next₂, next₃, next₄] using
    Geometry.Basic.PentagonArea.area_le_uniform_edge_squares
      (c (v 0).val) (c (v 1).val) (c (v 2).val) (c (v 3).val) (c (v 4).val)

end
end DiskCovering.N28.Lower.Minimality.FiveStarGeometry
