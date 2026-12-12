module

public import DiskCovering.N11.Upper.Regions

@[expose] public section

namespace DiskCovering.N11.Upper
open Root (anchors anchors_reflection anchors_unit boundaryOrder candidateParameters lower radius_lt_one radius_positive)
open Geometry.Basic (cross sector_triangle_or_cap vsmul)
open Geometry.Circle (CircularCap mirror)
noncomputable section

private theorem anchor_left : anchors 4 = (-1,0) := by
  change vsmul radius (-candidateParameters.R,0) = (-1,0)
  apply Prod.ext
  · change radius * -(1/radius) = -1
    field_simp [radius_positive.ne']
  · simp [vsmul]

private theorem cross_swap (a b : Point) : cross a b = -cross b a := by
  dsimp [cross]; ring

private theorem sector_upper (h : ExactUpperFacts) (p : Point) (hy : 0 ≤ p.2) :
    ∃ i : Fin 9, 0 ≤ cross (anchors i) p ∧ 0 ≤ cross p (anchors (UpperInput.next i)) := by
  have hend : cross (anchors 4) p ≤ 0 := by rw [anchor_left]; dsimp [cross]; linarith
  by_cases h0 : 0 ≤ cross (anchors 0) p
  · by_cases h1 : 0 ≤ cross (anchors 1) p
    · by_cases h2 : 0 ≤ cross (anchors 2) p
      · by_cases h3 : 0 ≤ cross (anchors 3) p
        · exact ⟨3,h3,by rw [cross_swap]; exact neg_nonneg.mpr hend⟩
        · exact ⟨2,h2,by rw [cross_swap]; exact neg_nonneg.mpr (le_of_not_ge h3)⟩
      · exact ⟨1,h1,by rw [cross_swap]; exact neg_nonneg.mpr (le_of_not_ge h2)⟩
    · exact ⟨0,h0,by rw [cross_swap]; exact neg_nonneg.mpr (le_of_not_ge h1)⟩
  · have hn := lt_of_not_ge h0
    have hprod := mul_nonneg h.first.1.le hy
    have hxy : 0 < (anchors 0).2*p.1 := by
      dsimp [cross] at hn
      linarith only [hn,hprod]
    have he : anchors 8 = mirror (anchors 0) := (anchors_reflection 0).symm
    refine ⟨8,?_,?_⟩
    · rw [he]
      dsimp [mirror,cross]
      linarith only [hprod,hxy]
    · rw [cross_swap]
      exact neg_nonneg.mpr (le_of_not_ge h0)

private def reflectedSector : Fin 9 → Fin 9 := ![7,6,5,4,3,2,1,0,8]

private theorem reflected_sector_anchors (i : Fin 9) :
    anchors (reflectedSector i) = mirror (anchors (UpperInput.next i)) ∧
    anchors (UpperInput.next (reflectedSector i)) = mirror (anchors i) := by
  constructor
  · have hh := (anchors_reflection (UpperInput.next i)).symm
    fin_cases i <;> simpa [reflectedSector,UpperInput.next] using hh
  · have hh := (anchors_reflection i).symm
    fin_cases i <;> simpa [reflectedSector,UpperInput.next] using hh

theorem sector_exists (h : ExactUpperFacts) (p : Point) :
    ∃ i : Fin 9, 0 ≤ cross (anchors i) p ∧ 0 ≤ cross p (anchors (UpperInput.next i)) := by
  by_cases hy : 0 ≤ p.2
  · exact sector_upper h p hy
  · obtain ⟨i,hi,hj⟩ := sector_upper h (mirror p) (by dsimp [mirror]; linarith)
    have he := reflected_sector_anchors i
    refine ⟨reflectedSector i,?_,?_⟩
    · rw [he.1]
      have hid : cross (mirror (anchors (UpperInput.next i))) p =
          cross (mirror p) (anchors (UpperInput.next i)) := by dsimp [cross,mirror]; ring
      rwa [hid]
    · rw [he.2]
      have hid : cross p (mirror (anchors i)) = cross (anchors i) (mirror p) := by
        dsimp [cross,mirror]; ring
      rwa [hid]

/-- A complete closed-disk covering conclusion from the explicitly specified
exact interface facts. The external finite arithmetic remains a stated premise. -/
theorem centers_cover_of_exact_facts (h : ExactUpperFacts) : covers 11 centers radius := by
  refine ⟨radius_positive.le,?_⟩
  intro p hp
  obtain ⟨i,hi,hj⟩ := sector_exists h p
  have ha := anchors_unit h.regular i
  have hb := anchors_unit h.regular (UpperInput.next i)
  obtain ht | ht := sector_triangle_or_cap ha hb hp (h.fan i) hi hj
  · exact fan_triangle_cover h i ht
  · refine ⟨boundaryOrder (UpperInput.next i),?_⟩
    have hca := (boundary_contacts h i 1).le
    have hcb := (boundary_contacts h (UpperInput.next i) 0).le
    simp only [boundaryPair,Fin.val_zero,Fin.val_one,ite_true] at hca hcb
    exact Geometry.Circle.CircularCap.distance_le ha hb
      (by nlinarith only [radius_positive,radius_lt_one]) hca hcb ht

theorem radius_feasible_of_exact_facts (h : ExactUpperFacts) : feasible 11 radius :=
  ⟨centers,centers_cover_of_exact_facts h⟩

theorem optimalRadius_le_of_exact_facts (h : ExactUpperFacts) : optimalRadius 11 ≤ radius :=
  csInf_le (feasible_bddBelow 11) (radius_feasible_of_exact_facts h)

theorem optimalRadius_eq_of_exact_interface (h : ExactUpperFacts)
    (lower : ∀ r, feasible 11 r → radius ≤ r) : optimalRadius 11 = radius :=
  optimalRadius_eq_of_feasible_of_lower_bound (radius_feasible_of_exact_facts h) lower


end
end DiskCovering.N11.Upper
