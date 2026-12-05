module

public import DiskCovering.N13.Upper.Cover
import DiskCovering.N13.Lower.Bound
import DiskCovering.Proof.Optimality

@[expose] public section

namespace DiskCovering.N13

/-- The isolated radius is feasible for the original thirteen-disk problem. -/
theorem optimalRadius_le_radius : optimalRadius 13 ≤ radius :=
  csInf_le (feasible_bddBelow 13) (show feasible 13 radius from ⟨centers,covers_optimal⟩)

/-- A global exclusion may work on the stellar subdivisions of the real smaller
diagrams; the reduction supplies the actual boundary, face count and shared witnesses. -/
private theorem no_strict_cover_of_stellar_exclusion
    (excluded : ∀ (D : RadialStrictVoronoiCover 13 radius) (N : Reduction.RodMesh 13 D.B D.rho),
      (D.B = 9 ∨ D.B = 10 ∨ D.B = 11 ∨ D.B = 12) →
      N.anchor = D.boundary.switch → N.next = D.boundary.next →
      N.faces.length = 24-D.B → Reduction.StellarHistory (Reduction.actualMesh D) N → False) :
    NoStrictCover 13 radius := by
  intro c r hc hr
  obtain ⟨D,N,_,hfamily,ha,hn,hcount,hmesh⟩ := Reduction.thirteen_site_realization hc hr
  exact excluded D N hfamily ha hn hcount hmesh

/-- Exclusion for all configurations of thirteen centers, after reduction of a
strict competitor to its own padded and labeled Voronoi triangulation. -/
private theorem no_strict_cover : NoStrictCover 13 radius := by
  intro c r hc hr
  obtain ⟨b,s,P,hb,ht,base,top,_,hs⟩ := ActualTarget.actual_target_topology hc hr
  have checked : GlobalSearch.checkFamily b = true := by
    rcases hb with rfl | rfl | rfl | rfl
    · exact GlobalSearch.family9_checked
    · exact GlobalSearch.family10_checked
    · exact GlobalSearch.family11_checked
    · exact GlobalSearch.family12_checked
  exact GlobalSearch.family_sound hb checked ht top base P hs

theorem optimalRadius_13 : optimalRadius 13 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal no_strict_cover

end DiskCovering.N13
