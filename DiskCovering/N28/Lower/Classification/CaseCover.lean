module

public import DiskCovering.N28.Lower.Classification.ActualCompetitor
public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxSupport
public import DiskCovering.N28.Lower.Minimality.FiveStarExit
public import DiskCovering.N28.Configuration
public import DiskCovering.Proof.Optimality

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.CaseCover
open Root (upperRadius upperRadiusQ radius_lt_upperRadius)
open DiskCovering.Proof (NoStrictCover)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)


open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization

/-- An owner-count exclusion in the original diagram of an irredundant
comparison cover. The private points have its actual covering radius. -/
abbrev OwnerExclusion (n owners : ℕ) : Prop :=
  ∀ {c : Fin n → Point} {r : ℝ} (A : ActualCompetitor c r),
    PrivateWitnesses c r → A.diagram.cycle.count = owners → False

/-- On the sixteen-owner layer, the candidate supplies the lower bound and
the radial margin needed to transport it back through truncation. -/
abbrev SixteenOwners : Prop :=
  ∀ {c : Fin 28 → Point} {r : ℝ} (A : ActualCompetitor c r),
    PrivateWitnesses c r → A.diagram.cycle.count = 16 →
    radius ≤ r ∧ ∀ i, length (c i) < 24/25

theorem no_27_of_cases (b16 : OwnerExclusion 27 16) :
    NoStrictCover 27 upperRadius := by
  intro c r hc hr
  obtain ⟨s, d, _, hs, hcover, hnorm⟩ := strict_cover_has_fixed_radial_general_position
    hc hr (by norm_num [upperRadius, upperRadiusQ])
  obtain ⟨A⟩ := DiskCovering.N28.Lower.Classification.ActualCompetitor.exists_of_normalized hcover hs hnorm
  have hp := A.private_of_predecessor (Minimality.Scalar.no_small_cover (Nat.le_refl 26))
  have hlo := A.fifteen_le_owners (by decide)
  have hhi := A.owner_window.2
  have hcases : A.diagram.cycle.count = 15 ∨ A.diagram.cycle.count = 16 ∨
      A.diagram.cycle.count = 17 := by omega
  rcases hcases with h | h | h
  · exact Minimality.FiveStarExit.exclude A hp h
  · exact b16 A hp h
  · exact Minimality.OwnerEdgeTax.exclude A.diagram.cycle A.diagram.normalized le_rfl h

theorem no_strict_cover_of_cases (no27 : NoStrictCover 27 upperRadius)
    (b15 : OwnerExclusion 28 15) (b16 : SixteenOwners)
    (b17 : OwnerExclusion 28 17) (b18 : OwnerExclusion 28 18) :
    NoStrictCover 28 radius := by
  apply DiskCovering.N28.Lower.Classification.ActualCompetitor.no_strict_cover radius_lt_upperRadius.le
  intro c r A
  have hp := A.private_of_predecessor no27
  have hlo := A.fifteen_le_owners le_rfl
  have hhi := A.owner_window.2
  have hcases : A.diagram.cycle.count = 15 ∨ A.diagram.cycle.count = 16 ∨
      A.diagram.cycle.count = 17 ∨ A.diagram.cycle.count = 18 := by omega
  rcases hcases with h | h | h | h
  · exact (b15 A hp h).elim
  · exact b16 A hp h
  · exact (b17 A hp h).elim
  · exact (b18 A hp h).elim

end DiskCovering.N28.Lower.Classification.CaseCover
