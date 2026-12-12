module

public import DiskCovering.N25.Upper.Regions
public import DiskCovering.N25.Upper.Frame

@[expose] public section

/-! Closed-unit-disk coverage by the actual 25 centers.  The polygon part is
covered by the checked mesh trace; each remaining circular cap is covered by
the disk incident to its two endpoints. -/

namespace DiskCovering.N25.Upper

open Root (radius_nonneg radius_sq_lt_one)
open Geometry.Basic (cross sector_triangle_or_cap vsmul)
open Geometry.Circle (CircularCap)
open UpperCertificate
noncomputable section

private theorem cross_reversed (a b : Point) : cross a b = -cross b a := by
  dsimp [cross]
  ring

private theorem sector_from_signs (p : Point) (i : Fin 16)
    (hi : 0 ≤ cross (anchors i) p)
    (hj : cross (anchors (UpperData.next i)) p ≤ 0) :
    ∃ j : Fin 16, 0 ≤ cross (anchors j) p ∧
      0 ≤ cross p (anchors (UpperData.next j)) := by
  refine ⟨i, hi, ?_⟩
  rw [cross_reversed]
  exact neg_nonneg.mpr hj

/-- Finite sign bracketing proves that every direction belongs to an actual
anchor sector.  Antipodality supplies a sign change in either semicircle. -/
theorem sector_exists (p : Point) :
    ∃ i : Fin 16, 0 ≤ cross (anchors i) p ∧
      0 ≤ cross p (anchors (UpperData.next i)) := by
  have hanti : cross (anchors 8) p = -cross (anchors 0) p := by
    rw [anchor_antipodal]
    dsimp [vsmul, cross]
    ring
  by_cases h0 : 0 ≤ cross (anchors 0) p
  · have h8 : cross (anchors 8) p ≤ 0 := by rw [hanti]; linarith
    by_cases h1 : 0 ≤ cross (anchors 1) p
    · by_cases h2 : 0 ≤ cross (anchors 2) p
      · by_cases h3 : 0 ≤ cross (anchors 3) p
        · by_cases h4 : 0 ≤ cross (anchors 4) p
          · by_cases h5 : 0 ≤ cross (anchors 5) p
            · by_cases h6 : 0 ≤ cross (anchors 6) p
              · by_cases h7 : 0 ≤ cross (anchors 7) p
                · exact sector_from_signs p 7 h7 h8
                · exact sector_from_signs p 6 h6 (le_of_not_ge h7)
              · exact sector_from_signs p 5 h5 (le_of_not_ge h6)
            · exact sector_from_signs p 4 h4 (le_of_not_ge h5)
          · exact sector_from_signs p 3 h3 (le_of_not_ge h4)
        · exact sector_from_signs p 2 h2 (le_of_not_ge h3)
      · exact sector_from_signs p 1 h1 (le_of_not_ge h2)
    · exact sector_from_signs p 0 h0 (le_of_not_ge h1)
  · have h8 : 0 ≤ cross (anchors 8) p := by rw [hanti]; linarith
    have h0' : cross (anchors 0) p ≤ 0 := le_of_not_ge h0
    by_cases h9 : 0 ≤ cross (anchors 9) p
    · by_cases h10 : 0 ≤ cross (anchors 10) p
      · by_cases h11 : 0 ≤ cross (anchors 11) p
        · by_cases h12 : 0 ≤ cross (anchors 12) p
          · by_cases h13 : 0 ≤ cross (anchors 13) p
            · by_cases h14 : 0 ≤ cross (anchors 14) p
              · by_cases h15 : 0 ≤ cross (anchors 15) p
                · exact sector_from_signs p 15 h15 h0'
                · exact sector_from_signs p 14 h14 (le_of_not_ge h15)
              · exact sector_from_signs p 13 h13 (le_of_not_ge h14)
            · exact sector_from_signs p 12 h12 (le_of_not_ge h13)
          · exact sector_from_signs p 11 h11 (le_of_not_ge h12)
        · exact sector_from_signs p 10 h10 (le_of_not_ge h11)
      · exact sector_from_signs p 9 h9 (le_of_not_ge h10)
    · exact sector_from_signs p 8 h8 (le_of_not_ge h9)

/-- The full, unconditional upper-covering theorem for the exact construction. -/
theorem upper_cover : covers 25 centers radius := by
  refine ⟨radius_nonneg, ?_⟩
  intro p hp
  obtain ⟨i, hi, hj⟩ := sector_exists p
  have ha := anchors_unit i
  have hb := anchors_unit (UpperData.next i)
  obtain ht | hc := sector_triangle_or_cap ha hb hp (fan_positive i) hi hj
  · exact fan_triangle_cover i ht
  · refine ⟨UpperData.boundaryCenter (UpperData.next i), ?_⟩
    exact Geometry.Circle.CircularCap.distance_le ha hb radius_sq_lt_one
      (boundary_contacts_right i).le
      (boundary_contacts_left (UpperData.next i)).le hc

theorem upper_feasible : feasible 25 radius := ⟨centers, upper_cover⟩

end
end DiskCovering.N25.Upper
