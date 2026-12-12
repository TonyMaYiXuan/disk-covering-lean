module

public import DiskCovering.N22.Lower.Classification.BoundaryBounds
public import DiskCovering.N22.Lower.Residual.IncidentOwnerBound

@[expose] public section

/-!
Two marked owners in the actual boundary partition of a strict competitor.
The physical-domain and radial conditions remain explicit until they are
derived from the incident vertex and its actual cover witnesses.
-/
namespace DiskCovering.N22.Lower.Classification
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

/-- Each original boundary owner's actual arc lies in the physical domain. -/
theorem physical_capacity_domain (D : StrictVoronoiCover) (k : Fin D.B) :
    0 ≤ (Energy.Analytic.RadialStrictVoronoiCover.arc D) k ∧ (Energy.Analytic.RadialStrictVoronoiCover.arc D) k ≤ Real.arcsin DiskCovering.N22.Lower.Residual.U / Real.pi :=
  ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) k).le, D.arc_le_arcsin_U k⟩

theorem thirteen_marked_owners_eq (D : StrictVoronoiCover) (hB : D.B = 13)
    (l r : Fin D.B)
    (hlphysical : (Energy.Analytic.RadialStrictVoronoiCover.arc D) l ∈ Residual.MarkedCalculus.physical DiskCovering.N22.Lower.Residual.U)
    (hrphysical : (Energy.Analytic.RadialStrictVoronoiCover.arc D) r ∈ Residual.MarkedCalculus.physical DiskCovering.N22.Lower.Residual.U)
    (hlT : Residual.RadialCalculus.radial DiskCovering.N22.Lower.Residual.U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) l) ≤ 3)
    (hrT : Residual.RadialCalculus.radial DiskCovering.N22.Lower.Residual.U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) r) ≤ 3) : l = r := by
  classical
  by_contra hdiff
  have hl : (Energy.Analytic.RadialStrictVoronoiCover.arc D) l < (29267 / 1000000 : ℝ) :=
    Residual.IncidentOwnerBound.incident_arc_lt hlphysical hlT
  have hr : (Energy.Analytic.RadialStrictVoronoiCover.arc D) r < (29267 / 1000000 : ℝ) :=
    Residual.IncidentOwnerBound.incident_arc_lt hrphysical hrT
  let S : Finset (Fin D.B) := {l, r}
  have hS : S.card = 2 := by simp [S, hdiff]
  have hsumS : (∑ o ∈ S, (Energy.Analytic.RadialStrictVoronoiCover.arc D) o) = (Energy.Analytic.RadialStrictVoronoiCover.arc D) l + (Energy.Analytic.RadialStrictVoronoiCover.arc D) r := by
    simp [S, hdiff]
  have hcomp : (Finset.univ \ S).card = 11 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [hS, hB]
  have hrest : (∑ o ∈ Finset.univ \ S, (Energy.Analytic.RadialStrictVoronoiCover.arc D) o) ≤
      11 * (boundaryArcCap : ℝ) := by
    calc
      _ ≤ ∑ _o ∈ Finset.univ \ S, (boundaryArcCap : ℝ) :=
        Finset.sum_le_sum (fun o _ => (D.arc_lt_cap o).le)
      _ = _ := by simp [hcomp]
  have hsplit : (∑ o ∈ Finset.univ \ S, (Energy.Analytic.RadialStrictVoronoiCover.arc D) o) =
      1 - ((Energy.Analytic.RadialStrictVoronoiCover.arc D) l + (Energy.Analytic.RadialStrictVoronoiCover.arc D) r) := by
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _), (Energy.Analytic.RadialStrictVoronoiCover.arc_sum D), hsumS]
  rw [hsplit] at hrest
  norm_num [boundaryArcCap] at hrest
  linarith

end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Classification
