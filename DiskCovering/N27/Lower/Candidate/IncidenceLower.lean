module

public import DiskCovering.N27.Lower.Candidate.Lower
public import DiskCovering.N27.Lower.Candidate.Incidence

@[expose] public section

/-! Transporting the full-angle lower bound to an actual strict competitor
with the candidate incidence.  All input faces are actual common-witness
faces and all center occurrences use one physical map. -/
namespace DiskCovering.N27.Candidate

theorem actual_candidate_lower (C : Classification.ActualCompetitor radius)
    (I : CandidateIncidence C) : radius ≤ C.coveringRadius := by
  apply Lower.radius_le I.realization C.radius_nonneg I.admissible
    (actualGaps C I.owner_count) I.full_angle_domain
    (CompetitorAngles.phase C I.owner_count)
  intro i
  exact CompetitorAngles.actualAnchor_eq_circle C I.owner_count i

theorem actual_candidate_incidence_excluded
    (C : Classification.ActualCompetitor radius) (I : CandidateIncidence C) : False :=
  (not_le_of_gt C.below_candidate) (actual_candidate_lower C I)


end DiskCovering.N27.Candidate
