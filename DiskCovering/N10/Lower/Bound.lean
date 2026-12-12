module

public import DiskCovering.N10.Configuration
public import DiskCovering.Proof.StrictCompetitor
import DiskCovering.N10.Lower.Classification.Ear.EarCaseCover
import DiskCovering.N10.Lower.Classification.Ear.EarLower
import DiskCovering.N10.Lower.Classification.Ear.ZeroEarLower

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

namespace DiskCovering.N10.Lower
open Classification.Ear (actual_case_cover zero_ear_impossible)
open Root (radius)
open DiskCovering.Proof (NoStrictCover)

open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport
open Classification.ActualOuterFaces Classification.OuterFaceClassification Classification.ActualEarGeometry
open Energy.FiniteEarArea
noncomputable section

/-- Exhaustive numerical ear counts after the complete actual face-family
classification. These are the already proved geometric area exclusions. -/
private theorem positive_ear_geometry_impossible {q e : ℕ} (hq : 0 < q)
    (hqe : q + e = 9) (he : 1 ≤ e) (he4 : e ≤ 4) (D : EarData q) :
    ¬ EarGeometry D hq radius e := by
  intro G
  have hcases : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · subst e
    have hq8 : q = 8 := by omega
    subst q
    exact Classification.Ear.EarLower.one_ear_impossible D G
  · subst e
    have hq7 : q = 7 := by omega
    subst q
    exact Classification.Ear.EarLower.two_ears_impossible D G
  · subst e
    have hq6 : q = 6 := by omega
    subst q
    exact Classification.Ear.EarLower.three_ears_impossible D G
  · subst e
    have hq5 : q = 5 := by omega
    subst q
    exact Classification.Ear.EarLower.four_ears_impossible D G

public theorem no_strict_cover : NoStrictCover 10 radius := by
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

end
end DiskCovering.N10.Lower
