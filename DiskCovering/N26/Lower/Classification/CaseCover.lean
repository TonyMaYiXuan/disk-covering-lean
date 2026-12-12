module

public import DiskCovering.N26.Lower.Classification.BoundaryCount
public import DiskCovering.Proof.CaseCover

@[expose] public section

namespace DiskCovering.N26.Lower.Classification
open DiskCovering.N26.Lower.Exact (workingUpper_lt_half workingUpper)
open DiskCovering.Proof (NoStrictCover StrictCaseCover)
open Geometry.Radial (RadialStrictVoronoiCover reduce_strict_radial_voronoi_cover)

inductive BoundaryCase
  | fourteen | fifteen | sixteen | seventeen
  deriving DecidableEq, Repr

def BoundaryCase.count : BoundaryCase → ℕ
  | .fourteen => 14
  | .fifteen => 15
  | .sixteen => 16
  | .seventeen => 17

/-- Preserve the actual diagram, its boundary order, its centers and its working radius. -/
def Realizes (R ρ : ℝ) (k : BoundaryCase) (D : RadialStrictVoronoiCover 26 R) : Prop :=
  ρ = D.rho ∧ D.B = k.count ∧ D.m = 26

theorem boundary_le_seventeen {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (hR : R ≤ workingUpper) : D.B ≤ 17 := by
  have hi := DiskCovering.N26.Lower.Minimality.nine_le_interior_count D.covering (D.rho_lt.trans_le hR)
  have hi' : 9 ≤ D.interiorSites.card := hi
  have hb := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  have hm := D.within_budget
  omega

theorem case_cover {R : ℝ} (hR : R ≤ workingUpper)
    (small : NoStrictCover 25 workingUpper) :
    StrictCaseCover (Model := fun _ => RadialStrictVoronoiCover 26 R) 26 R (Realizes R) := by
  intro c r hc hr
  obtain ⟨D, hrρ⟩ := reduce_strict_radial_voronoi_cover hc hr (hR.trans_lt workingUpper_lt_half)
  have hmin := fourteen_le_boundary D hR
  have hmax := boundary_le_seventeen D hR
  have hm := sites_eq_twentySix D hR small
  have ways : D.B = 14 ∨ D.B = 15 ∨ D.B = 16 ∨ D.B = 17 := by omega
  rcases ways with hk | hk | hk | hk
  · exact ⟨D.rho, .fourteen, D, hrρ, D.rho_lt, rfl, hk, hm⟩
  · exact ⟨D.rho, .fifteen, D, hrρ, D.rho_lt, rfl, hk, hm⟩
  · exact ⟨D.rho, .sixteen, D, hrρ, D.rho_lt, rfl, hk, hm⟩
  · exact ⟨D.rho, .seventeen, D, hrρ, D.rho_lt, rfl, hk, hm⟩

end DiskCovering.N26.Lower.Classification
