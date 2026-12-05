module

public import DiskCovering.N27.Lower.Candidate.SurvivorData
public import DiskCovering.N27.Lower.Candidate.IncidenceLower
public import DiskCovering.N27.Lower.Candidate.FramedIncidence

@[expose] public section

/-! The retained graph is transported with one map of all physical centers.
Finite topology identities select actual faces; no fresh face witnesses or
independently selected center images are permitted.  The classification
theorem must still construct this incidence from a competing cover. -/
namespace DiskCovering.N27.Candidate

open Classification

structure SurvivorIncidence (C : ActualCompetitor radius) where
  owner_count : C.ownerCycle.count = 15
  center : Fin 27 → Fin C.siteCount
  owner_binding : ∀ i : Anchor, center (owner i) = actualOwner C owner_count i
  face : Fin 37 → C.Face
  face_binding : ∀ f j, center (SurvivorData.faces f j) ∈ (face f).val

namespace SurvivorIncidence

def toCandidate {C : ActualCompetitor radius} (I : SurvivorIncidence C) :
    CandidateIncidence C where
  owner_count := I.owner_count
  center := fun i => I.center (SurvivorData.fromCandidate i)
  owner_binding := by
    intro i
    rw [SurvivorData.owners_fixed]
    exact I.owner_binding i
  face := fun f => I.face (SurvivorData.tightFace f)
  face_binding := by
    intro f j
    rw [SurvivorData.tight_binding]
    exact I.face_binding (SurvivorData.tightFace f) (SurvivorData.tightCorner f j)

theorem lower {C : ActualCompetitor radius} (I : SurvivorIncidence C) :
    radius ≤ C.coveringRadius := actual_candidate_lower C I.toCandidate

theorem excluded {C : ActualCompetitor radius} (I : SurvivorIncidence C) : False :=
  (not_le_of_gt C.below_candidate) I.lower

end SurvivorIncidence

/-- The retained 37-face graph in the very same owner frame produced by
the actual support classification.  Shell/deep permutations are already
part of the one map `center`; they are never chosen separately per rod. -/
structure FramedSurvivorIncidence (C : ActualCompetitor radius)
    (r : OwnerFrame.Relabel) where
  owner_count : C.ownerCycle.count = 15
  center : Fin 27 → Fin C.siteCount
  owner_binding : ∀ i : Anchor,
    center (owner i) = actualOwner C owner_count (OwnerFrame.owner r i)
  face : Fin 37 → C.Face
  face_binding : ∀ f j, center (SurvivorData.faces f j) ∈ (face f).val

namespace FramedSurvivorIncidence

def toCandidate {C : ActualCompetitor radius} {r : OwnerFrame.Relabel}
    (I : FramedSurvivorIncidence C r) : FramedCandidateIncidence C r where
  owner_count := I.owner_count
  center := fun i => I.center (SurvivorData.fromCandidate i)
  owner_binding := by
    intro i
    rw [SurvivorData.owners_fixed]
    exact I.owner_binding i
  face := fun f => I.face (SurvivorData.tightFace f)
  face_binding := by
    intro f j
    rw [SurvivorData.tight_binding]
    exact I.face_binding (SurvivorData.tightFace f) (SurvivorData.tightCorner f j)

theorem lower {C : ActualCompetitor radius} {r : OwnerFrame.Relabel}
    (I : FramedSurvivorIncidence C r) : radius ≤ C.coveringRadius := I.toCandidate.lower

theorem excluded {C : ActualCompetitor radius} {r : OwnerFrame.Relabel}
    (I : FramedSurvivorIncidence C r) : False := I.toCandidate.excluded

end FramedSurvivorIncidence
end DiskCovering.N27.Candidate
