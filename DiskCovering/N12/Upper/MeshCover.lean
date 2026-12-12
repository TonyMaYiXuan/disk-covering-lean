module

public import DiskCovering.N12.Upper.Regions

@[expose] public section

/-! Exact full-disk coverage for every solution in the ORIGINAL KKT root box.
The proof constructs each covered region and never treats an external PASS,
a degree-one PL map, or the conclusion itself as an assumption. -/

namespace DiskCovering.N12.Upper
open Root (KKT Params RootBox anchors anchors_unit boundaryCenter boundary_contacts_left boundary_contacts_right centersAt next9 rootBox_positive rootBox_radius_bounds)
open Geometry.Basic (cross sector_triangle_or_cap)
open Geometry.Circle (CircularCap)
noncomputable section

private theorem anchor_cross_sum (x : Params) (p : Point) :
    cross (anchors x 0) p + cross (anchors x 3) p + cross (anchors x 6) p = 0 := by
  dsimp [anchors,cross]
  ring

private theorem bracket (x : Params) (p : Point) (i : Fin 9)
    (hi : 0 ≤ cross (anchors x i) p)
    (hj : cross (anchors x (next9 i)) p ≤ 0) :
    ∃ j : Fin 9, 0 ≤ cross (anchors x j) p ∧
      0 ≤ cross p (anchors x (next9 j)) := by
  refine ⟨i,hi,?_⟩
  have he : cross p (anchors x (next9 i)) = -cross (anchors x (next9 i)) p := by
    dsimp [cross]
    ring
  rw [he]
  exact neg_nonneg.mpr hj

private theorem sector_from_0 (x : Params) (p : Point)
    (hstart : 0 ≤ cross (anchors x 0) p) :
    ∃ i : Fin 9, 0 ≤ cross (anchors x i) p ∧
      0 ≤ cross p (anchors x (next9 i)) := by
  have hsum := anchor_cross_sum x p
  by_cases h1 : cross (anchors x 1) p ≤ 0
  · exact bracket x p 0 hstart h1
  by_cases h2 : cross (anchors x 2) p ≤ 0
  · exact bracket x p 1 (lt_of_not_ge h1).le h2
  by_cases h3 : cross (anchors x 3) p ≤ 0
  · exact bracket x p 2 (lt_of_not_ge h2).le h3
  by_cases h4 : cross (anchors x 4) p ≤ 0
  · exact bracket x p 3 (lt_of_not_ge h3).le h4
  by_cases h5 : cross (anchors x 5) p ≤ 0
  · exact bracket x p 4 (lt_of_not_ge h4).le h5
  by_cases h6 : cross (anchors x 6) p ≤ 0
  · exact bracket x p 5 (lt_of_not_ge h5).le h6
  have h3pos := lt_of_not_ge h3
  have h6pos := lt_of_not_ge h6
  linarith only [hsum,hstart,h3pos,h6pos]

private theorem sector_from_3 (x : Params) (p : Point)
    (hstart : 0 ≤ cross (anchors x 3) p) :
    ∃ i : Fin 9, 0 ≤ cross (anchors x i) p ∧
      0 ≤ cross p (anchors x (next9 i)) := by
  have hsum := anchor_cross_sum x p
  by_cases h1 : cross (anchors x 4) p ≤ 0
  · exact bracket x p 3 hstart h1
  by_cases h2 : cross (anchors x 5) p ≤ 0
  · exact bracket x p 4 (lt_of_not_ge h1).le h2
  by_cases h3 : cross (anchors x 6) p ≤ 0
  · exact bracket x p 5 (lt_of_not_ge h2).le h3
  by_cases h4 : cross (anchors x 7) p ≤ 0
  · exact bracket x p 6 (lt_of_not_ge h3).le h4
  by_cases h5 : cross (anchors x 8) p ≤ 0
  · exact bracket x p 7 (lt_of_not_ge h4).le h5
  by_cases h6 : cross (anchors x 0) p ≤ 0
  · exact bracket x p 8 (lt_of_not_ge h5).le h6
  have h3pos := lt_of_not_ge h3
  have h6pos := lt_of_not_ge h6
  linarith only [hsum,hstart,h3pos,h6pos]

private theorem sector_from_6 (x : Params) (p : Point)
    (hstart : 0 ≤ cross (anchors x 6) p) :
    ∃ i : Fin 9, 0 ≤ cross (anchors x i) p ∧
      0 ≤ cross p (anchors x (next9 i)) := by
  have hsum := anchor_cross_sum x p
  by_cases h1 : cross (anchors x 7) p ≤ 0
  · exact bracket x p 6 hstart h1
  by_cases h2 : cross (anchors x 8) p ≤ 0
  · exact bracket x p 7 (lt_of_not_ge h1).le h2
  by_cases h3 : cross (anchors x 0) p ≤ 0
  · exact bracket x p 8 (lt_of_not_ge h2).le h3
  by_cases h4 : cross (anchors x 1) p ≤ 0
  · exact bracket x p 0 (lt_of_not_ge h3).le h4
  by_cases h5 : cross (anchors x 2) p ≤ 0
  · exact bracket x p 1 (lt_of_not_ge h4).le h5
  by_cases h6 : cross (anchors x 3) p ≤ 0
  · exact bracket x p 2 (lt_of_not_ge h5).le h6
  have h3pos := lt_of_not_ge h3
  have h6pos := lt_of_not_ge h6
  linarith only [hsum,hstart,h3pos,h6pos]

theorem sector_exists (x : Params) (p : Point) :
    ∃ i : Fin 9, 0 ≤ cross (anchors x i) p ∧
      0 ≤ cross p (anchors x (next9 i)) := by
  by_cases h0 : 0 ≤ cross (anchors x 0) p
  · exact sector_from_0 x p h0
  by_cases h3 : 0 ≤ cross (anchors x 3) p
  · exact sector_from_3 x p h3
  apply sector_from_6 x p
  have hsum := anchor_cross_sum x p
  linarith only [hsum,lt_of_not_ge h0,lt_of_not_ge h3]

/-- The real upper bound, with exactly the KKT equations and their original
isolating box as input. Root existence and the 37-degree identity are separate
providers; no symmetry premise is imposed on competing coverings. -/
theorem upper_cover_of_kkt_box (x : Params) (hk : KKT x) (hx : RootBox x) :
    covers 12 (centersAt x) (x 0) := by
  have hr := rootBox_positive hx 0
  have hb := rootBox_radius_bounds hx
  have hrone : x 0 < 1 := by linarith only [hb.2]
  have hproduct : 0 < (1-x 0)*(1+x 0) :=
    mul_pos (sub_pos.mpr hrone) (by linarith only [hr])
  have hsmall : (x 0)^2 < 1 := by nlinarith only [hproduct]
  refine ⟨hr.le,?_⟩
  intro p hp
  obtain ⟨i,hi,hj⟩ := sector_exists x p
  have ha := anchors_unit x hk i
  have hb := anchors_unit x hk (next9 i)
  rcases sector_triangle_or_cap ha hb hp (fan_positive x hx i) hi hj with ht | hc
  · exact fan_triangle_cover x hk hx i ht
  · refine ⟨boundaryCenter (next9 i),?_⟩
    exact Geometry.Circle.CircularCap.distance_le ha hb hsmall
      (boundary_contacts_right x hk i).le
      (boundary_contacts_left x hk (next9 i)).le hc

theorem upper_feasible_of_kkt_box (x : Params) (hk : KKT x) (hx : RootBox x) :
    feasible 12 (x 0) := ⟨centersAt x,upper_cover_of_kkt_box x hk hx⟩

end
end DiskCovering.N12.Upper
