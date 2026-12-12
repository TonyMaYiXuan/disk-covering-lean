module

public import DiskCovering.N23.Lower.Candidate.ActualWheel
public import DiskCovering.N23.Lower.Candidate.ActualWheelDiagram
public import DiskCovering.N23.Lower.Residual.Directory.Checked

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! The complete B15 cap-free seven-spoke branch.

The actual fans satisfy the physical counting and capacity restrictions.
The checked light quotient sends every noncandidate fan to a retained
annulus or wheel source. Its original rods are then realized by the same
physical centers, face witnesses and common circle frame. The remaining
fan pattern goes to the full-angle-domain 99-rod lower theorem.
-/
namespace DiskCovering.N23.Lower.Candidate
open Root (boundary)
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover
noncomputable section

namespace ActualWheelDiagram.Data
variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Candidate.ActualWheelDiagram.Data D)

include P in
theorem radius_le : radius ≤ D.rho := by
  rcases DiskCovering.N23.Lower.Candidate.WheelCatalogue.classification P.fan P.fan_admissible with hf | ⟨s,hs,M⟩
  · apply DiskCovering.N23.Lower.Candidate.ActualWheel.radius_le_of_m7 D P.boundary P.rim P.deep P.outside P.caps P.degree
    intro i
    have h := hf (Fin.cast P.rim i)
    have he : P.rimIndex (Fin.cast P.rim i) = i := Fin.ext rfl
    change 2 ≤ D.fanLength (P.rimIndex (Fin.cast P.rim i)) at h
    rw [he] at h
    exact h
  · obtain ⟨record,hchecked,hsource⟩ := Residual.Directory.all_sources_certified s hs
    have impossible : False := by
      apply DiskCovering.N23.Lower.Residual.excludes record hchecked D.radius_nonneg D.rho_lt.le
      rw [hsource]
      exact P.sourceGeometry M
    exact impossible.elim

end ActualWheelDiagram.Data

/-- No fan-pattern, graph-isomorphism, physical-source, RootFacts, or
DomainFacts premise remains in this outlet. The displayed conditions are
only the actual B=15, no-cap, degree-seven branch. -/
theorem radius_le_of_b15_m7 (D : StrictVoronoiCover)
    (hB : D.B=15) (hc : D.capCount=0) (hm : D.rootDegree=7) : radius ≤ D.rho := by
  have counts := D.fifteen_owner_central_counts hB
  have hS : D.centralBoundary.size=7 := D.centralBoundary_size.trans counts.1
  exact (ActualWheelDiagram.Data.mk hB hS counts.2.1 counts.2.2 hc hm).radius_le

theorem b15_m7_strict_impossible (D : StrictVoronoiCover)
    (hρ : D.rho<radius) (hB : D.B=15) (hc : D.capCount=0) (hm : D.rootDegree=7) : False :=
  (not_le_of_gt hρ) (radius_le_of_b15_m7 D hB hc hm)

end
end DiskCovering.N23.Lower.Candidate
