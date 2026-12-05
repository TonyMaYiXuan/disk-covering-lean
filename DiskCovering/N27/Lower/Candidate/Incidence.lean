module

public import DiskCovering.N27.Lower.Candidate.AngleTransport

@[expose] public section

namespace DiskCovering.N27.Candidate

open Classification

variable {R : ℝ}

/-- A literal incidence map into one actual strict competitor.  Each face
is an actual face of that competitor, hence has one common nearest witness.
The center map is used at every occurrence of the source label. -/
structure CandidateIncidence (C : ActualCompetitor R) where
  owner_count : C.ownerCycle.count = 15
  center : Fin 27 → Fin C.siteCount
  owner_binding : ∀ i : Fin 15,
    center (owner i) = actualOwner C owner_count i
  face : Face → C.Face
  face_binding : ∀ f j, center (faceCorner f j) ∈ (face f).val

namespace CandidateIncidence

noncomputable def realization {C : ActualCompetitor R} (I : CandidateIncidence C) :
    Realization where
  anchors := actualAnchor C I.owner_count
  centers := fun i => C.centers (I.center i)
  witnesses := fun f => C.faceWitness (I.face f)

theorem admissible {C : ActualCompetitor R} (I : CandidateIncidence C) :
    I.realization.Admissible C.coveringRadius := by
  constructor
  · intro i
    have h := actualAnchor_rods C I.owner_count i
    simpa only [realization, I.owner_binding] using h
  · intro f j
    exact C.faceWitness_rods (I.face f) (I.face_binding f j)

theorem full_angle_domain {C : ActualCompetitor R} (I : CandidateIncidence C) :
    FullAngle.FullDomain (actualGaps C I.owner_count) :=
  actualGaps_full_domain C I.owner_count

end CandidateIncidence

end DiskCovering.N27.Candidate
