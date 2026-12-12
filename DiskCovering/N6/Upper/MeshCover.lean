module

public import DiskCovering.N6.Upper.Regions

@[expose] public section

/-! The genuine full-disk upper bound follows from the explicit finite facts
in `Facts`; those facts are not asserted as premises of an optimality theorem. -/

namespace DiskCovering.N6.Upper
open Root (actualCenters actual_contacts pointA pointB pointC pointD radius_lt_one radius_pos)
open Geometry.Basic (InTriangle cross sector_triangle_or_cap sqNorm)
open Geometry.Circle (CircularCap mirror mirror_involutive sqDist_mirror)
open Geometry.Rod.MeshCertificate DiskCovering.N6.Upper.UpperInput
noncomputable section

private theorem anchor_unit (i : Fin 5) : sqNorm (anchors i) = 1 := by
  rcases actual_contacts with ⟨hp1,hp2,hp5,rest⟩
  fin_cases i
  · norm_num [anchors,sqNorm]
  · simpa [anchors,sqNorm,sqDist] using hp2
  · simpa [anchors,sqNorm,sqDist] using hp5
  · simpa [anchors,sqNorm,sqDist] using hp1
  · norm_num [anchors,sqNorm]

private theorem cross_swap (p q : Point) : cross p q = -cross q p := by
  dsimp [cross]; ring

private theorem upper_sector (p : Point) (hy : 0 ≤ p.2) :
    ∃ i : Fin 4, 0 ≤ cross (anchors i.castSucc) p ∧
      0 ≤ cross p (anchors i.succ) := by
  have h0 : 0 ≤ cross (anchors 0) p := by simpa [anchors,cross] using hy
  have h4 : cross (anchors 4) p ≤ 0 := by simp [anchors,cross]; linarith
  by_cases h1 : 0 ≤ cross (anchors 1) p
  · by_cases h2 : 0 ≤ cross (anchors 2) p
    · by_cases h3 : 0 ≤ cross (anchors 3) p
      · refine ⟨3, ?_, ?_⟩
        · simpa using h3
        · rw [cross_swap]; simpa using neg_nonneg.mpr h4
      · refine ⟨2, ?_, ?_⟩
        · simpa using h2
        · rw [cross_swap]; simpa using neg_nonneg.mpr (le_of_not_ge h3)
    · refine ⟨1, ?_, ?_⟩
      · simpa using h1
      · rw [cross_swap]; simpa using neg_nonneg.mpr (le_of_not_ge h2)
  · refine ⟨0, ?_, ?_⟩
    · simpa using h0
    · rw [cross_swap]; simpa using neg_nonneg.mpr (le_of_not_ge h1)

private theorem fan_in_initial (i : Fin 4) {p : Point}
    (hp : InTriangle (0,0) (anchors i.castSucc) (anchors i.succ) p) :
    Geometry.Rod.MeshCertificate.Contains vertices initial p := by
  fin_cases i
  · refine ⟨⟨0,1,2⟩, by simp [initial], ?_⟩
    simpa [Geometry.Rod.MeshCertificate.Face.Contains,vertices,anchors] using hp
  · refine ⟨⟨0,2,3⟩, by simp [initial], ?_⟩
    simpa [Geometry.Rod.MeshCertificate.Face.Contains,vertices,anchors] using hp
  · refine ⟨⟨0,3,4⟩, by simp [initial], ?_⟩
    simpa [Geometry.Rod.MeshCertificate.Face.Contains,vertices,anchors] using hp
  · refine ⟨⟨0,4,5⟩, by simp [initial], ?_⟩
    simpa [Geometry.Rod.MeshCertificate.Face.Contains,vertices,anchors] using hp

private theorem upper_half_covered (h : Facts) {p : Point}
    (hp : inUnitDisk p) (hy : 0 ≤ p.2) :
    ∃ i, sqDist p (centers i) ≤ radius^2 := by
  obtain ⟨i,hi,hj⟩ := upper_sector p hy
  have ha := anchor_unit i.castSucc
  have hb := anchor_unit i.succ
  rcases sector_triangle_or_cap ha hb hp (h.fan i) hi hj with ht | hc
  · exact initial_regions_cover h (fan_in_initial i ht)
  · refine ⟨arcCenters i, ?_⟩
    have hsq : radius^2 < 1 := by
      nlinarith [mul_pos (sub_pos.mpr radius_lt_one) (add_pos radius_pos (by norm_num : (0:ℝ)<1))]
    exact Geometry.Circle.CircularCap.distance_le ha hb hsq (h.boundary i).1 (h.boundary i).2 hc

private def reflected : Fin 6 → Fin 6 := ![0,1,4,5,2,3]

private theorem reflected_centers (i : Fin 6) : centers (reflected i) = mirror (centers i) := by
  fin_cases i <;> simp [reflected,centers,actualCenters,pointA,pointB,pointC,pointD,mirror]

/-- Conditional full-disk coverage with finite geometric and interval premises. -/
theorem centers_cover_of_facts (h : Facts) : covers 6 centers radius := by
  refine ⟨radius_pos.le, ?_⟩
  intro p hp
  by_cases hy : 0 ≤ p.2
  · exact upper_half_covered h hp hy
  · have hp' : inUnitDisk (mirror p) := by simpa [inUnitDisk,sqDist,mirror] using hp
    obtain ⟨i,hi⟩ := upper_half_covered h hp' (by simp [mirror]; linarith)
    refine ⟨reflected i, ?_⟩
    rw [reflected_centers]
    have hm := sqDist_mirror (mirror p) (centers i)
    rw [mirror_involutive] at hm
    linarith

end
end DiskCovering.N6.Upper
