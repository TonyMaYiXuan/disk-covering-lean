module

public import DiskCovering.N10.Lower.Ear.EarCaseCover
public import DiskCovering.N10.Lower.Ear.EarLower
public import DiskCovering.N10.Lower.Ear.ZeroEarLower

@[expose] public section

/-!
The 10-disk lower-bound assembly.

An arbitrary smaller cover is normalized while retaining a strict smaller
covering radius. The genuine eight-owner branch is excluded by its actual
physical intersections and the two-disk odd cycle. In the nine-owner branch
the entire actual outer-face family is classified. If it is empty, actual
Voronoi triples give the strict wheel. Otherwise its one through four ears
are deleted from the original unequal boundary cycle and generate the real
finite ear geometry. No classification, angle, area, distance-separation,
or analytic inequality is an extra hypothesis of `not_covers_of_lt`.

-/

namespace DiskCovering.N10

open DiskCovering.UnitDiskVoronoi.RadialWheelTransport
open ActualOuterFaces OuterFaceClassification ActualEarGeometry
open FiniteEarArea
noncomputable section

/-- Exhaustive numerical ear counts after the complete actual face-family
classification. These are the already proved geometric area exclusions. -/
theorem positive_ear_geometry_impossible {q e : ℕ} (hq : 0 < q)
    (hqe : q + e = 9) (he : 1 ≤ e) (he4 : e ≤ 4) (D : EarData q) :
    ¬ EarGeometry D hq radius e := by
  intro G
  have hcases : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · subst e
    have hq8 : q = 8 := by omega
    subst q
    exact EarLower.one_ear_impossible D G
  · subst e
    have hq7 : q = 7 := by omega
    subst q
    exact EarLower.two_ears_impossible D G
  · subst e
    have hq6 : q = 6 := by omega
    subst q
    exact EarLower.three_ears_impossible D G
  · subst e
    have hq5 : q = 5 := by omega
    subst q
    exact EarLower.four_ears_impossible D G

theorem no_strict_cover : NoStrictCover 10 radius := by
  apply actual_case_cover.no_strict_cover
  intro σ k model hσ hbranch
  cases k with
  | zero =>
      exact zero_ear_impossible model.boundary model.owner_count model.normalized
        model.covering hσ model.central model.boundary_labels hbranch
  | positive =>
      have hnonempty : (outerFaces model.boundary model.owner_count).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hbranch
      have he4 := outer_face_count_le_four
        (actual_outer_faces_geometry model.boundary model.owner_count model.normalized)
      obtain ⟨q, hq, D, hqe, hD⟩ := exists_ear_geometry model.boundary model.owner_count
        model.normalized model.central model.boundary_labels
      exact positive_ear_geometry_impossible hq hqe (Finset.card_pos.mpr hnonempty) he4 D hD

theorem not_covers_of_lt {r : ℝ} (hr : r < radius) (centers : Fin 10 → Point) :
    ¬ covers 10 centers r :=
  fun hc => no_strict_cover centers r hc hr

theorem radius_le_of_covers {centers : Fin 10 → Point} {r : ℝ}
    (hc : covers 10 centers r) : radius ≤ r := by
  by_contra! hr
  exact not_covers_of_lt hr centers hc

theorem radius_le_of_feasible {r : ℝ} (hr : feasible 10 r) : radius ≤ r := by
  exact lower_bound_of_no_strict_cover no_strict_cover hr

end
end DiskCovering.N10
