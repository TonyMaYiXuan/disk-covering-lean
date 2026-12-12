module

public import DiskCovering.N11.Root.Completion
public import DiskCovering.N11.Lower.Candidate.Completion
public import DiskCovering.N11.Lower.Residual.Compressed.Completion
public import DiskCovering.N11.Lower.Classification.GeometryExit
public import DiskCovering.N11.Lower.Classification.CensusExit

@[expose] public section

namespace DiskCovering.N11.Lower.Classification
open DiskCovering.Proof (NoStrictCover)

theorem no_strict_cover : NoStrictCover 11 radius := by
  obtain ⟨_, ⟨root⟩⟩ := Root.ProofTasks.rootGoal
  apply (WeakCensus11.case_cover_of_geometry_and_census
    ProofTasks.geometryGoal ProofTasks.censusGoal).no_strict_cover_of_candidate none
  · rintro ρ ⟨θ, z⟩ hρ hreal
    change Residual.ResidualGeometry.Realization Residual.ResidualGeometry.candidateCase θ z ρ at hreal
    obtain ⟨θc, zc, hθ, hz, hrods⟩ :=
      CandidateCaseBridge11.candidateCoreBridgeGoal θ z ρ hreal
    exact (not_lt_of_ge (Candidate.ProofTasks.candidateGoal root θc zc ρ hθ hz hreal.1 hrods)) hρ
  · rintro ρ (_ | k) ⟨θ, z⟩ hk hρ hreal
    · exact hk rfl
    · exact Residual.Compressed.ProofTasks.residualGoal k hreal.1 θ z ρ hρ hreal.2

end DiskCovering.N11.Lower.Classification
