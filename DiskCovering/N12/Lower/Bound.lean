module

public import DiskCovering.N12.Configuration
public import DiskCovering.Proof.StrictCompetitor
import DiskCovering.N12.Lower.Classification.Tables
import DiskCovering.N12.Lower.Classification.Complete

/-! Unified lower-bound entrypoint for 12 disks. -/
namespace DiskCovering.N12.Lower
open Classification (ActualCompetitor actualCompetitor_lower_of_classification no_strict_cover_of_census)
open DiskCovering.Proof (NoStrictCover lower_bound_of_no_strict_cover)

/-- The actual census selects a transported table representative and its
existing exclusion applies to that realization. -/
public theorem no_strict_cover : NoStrictCover 12 radius :=
  no_strict_cover_of_census Classification.six_family_complete

/-- All three actual table branches, after transporting the arbitrary
competitor's points and full boundary-angle data to its representative. -/
theorem actual_competitor_energy (D : ActualCompetitor) : radius ^ 2 ≤ D.ρ ^ 2 :=
  actualCompetitor_lower_of_classification Classification.six_family_complete D

/-- The original covering problem's lower bound. -/
theorem all_feasible_radius_lower : ∀ r : ℝ, feasible 12 r → radius ≤ r :=
  fun _ hs => lower_bound_of_no_strict_cover no_strict_cover hs

end DiskCovering.N12.Lower
