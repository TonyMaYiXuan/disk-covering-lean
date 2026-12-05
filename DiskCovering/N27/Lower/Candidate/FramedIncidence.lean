module

public import DiskCovering.N27.Lower.Candidate.IncidenceLower
public import DiskCovering.N27.Lower.B15.Residual.B15SupportRelabel

@[expose] public section

/-!
The candidate network may be selected after one dihedral relabeling of the
actual owner cycle.  All centers and all common face witnesses are reflected
together.  The finite owner map selects the two actual rods at every switch,
while the same checked frame transports the entire closed gap domain.

No symmetry of a competing cover is assumed.  In particular, this does not
identify a relabeled owner with the owner having the same written index.
-/
namespace DiskCovering.N27.Candidate
open Classification
open Exact.CyclicAngleTransport

namespace OwnerFrame

abbrev Relabel := Residual.B15SupportRelabel.Data

abbrev owner := Residual.B15SupportRelabel.owner
abbrev anchor := Residual.B15SupportRelabel.anchor
abbrev frame := Residual.B15SupportRelabel.frame

theorem edge (r : Relabel) (i : Anchor) :
    (owner r i = anchor r i ∧ owner r (nextOwner i) = nextOwner (anchor r i)) ∨
    (owner r i = nextOwner (anchor r i) ∧ owner r (nextOwner i) = anchor r i) :=
  Residual.B15SupportRelabel.owner_edge r i

end OwnerFrame

structure FramedCandidateIncidence (C : ActualCompetitor radius)
    (r : OwnerFrame.Relabel) where
  owner_count : C.ownerCycle.count = 15
  center : Center → Fin C.siteCount
  owner_binding : ∀ i : Anchor,
    center (owner i) = actualOwner C owner_count (OwnerFrame.owner r i)
  face : Face → C.Face
  face_binding : ∀ f j, center (faceCorner f j) ∈ (face f).val

namespace FramedCandidateIncidence
noncomputable section

variable {C : ActualCompetitor radius} {r : OwnerFrame.Relabel}

/-- A single isometry acts on every point of the same physical network. -/
def realization (I : FramedCandidateIncidence C r) : Realization where
  anchors := fun i => reflect r.ownerReverse
    (actualAnchor C I.owner_count (OwnerFrame.anchor r i))
  centers := fun i => reflect r.ownerReverse (C.centers (I.center i))
  witnesses := fun f => reflect r.ownerReverse (C.faceWitness (I.face f))

theorem admissible (I : FramedCandidateIncidence C r) :
    I.realization.Admissible C.coveringRadius := by
  constructor
  · intro i
    have h := actualAnchor_rods C I.owner_count (OwnerFrame.anchor r i)
    have he := OwnerFrame.edge r i
    change sqDist (reflect r.ownerReverse _)
        (reflect r.ownerReverse (C.centers (I.center (owner i)))) ≤ _ ∧
      sqDist (reflect r.ownerReverse _)
        (reflect r.ownerReverse (C.centers (I.center (owner (nextOwner i))))) ≤ _
    rw [sqDist_reflect, sqDist_reflect, I.owner_binding, I.owner_binding]
    rcases he with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · simpa only [h₀,h₁] using h
    · simpa only [h₀,h₁] using And.intro h.2 h.1
  · intro f j
    change sqDist (reflect r.ownerReverse _) (reflect r.ownerReverse _) ≤ _
    rw [sqDist_reflect]
    exact C.faceWitness_rods (I.face f) (I.face_binding f j)

def gaps (I : FramedCandidateIncidence C r) : Anchor → ℝ :=
  fun i => actualGaps C I.owner_count ((OwnerFrame.frame r).gap i)

theorem full_domain (I : FramedCandidateIncidence C r) :
    FullAngle.FullDomain I.gaps :=
  (OwnerFrame.frame r).domain (Residual.B15SupportRelabel.frame_valid r)
    (actualGaps_full_domain C I.owner_count)

def phase (I : FramedCandidateIncidence C r) : ℝ :=
  ((OwnerFrame.frame r).sign : ℝ) *
    (CompetitorAngles.phase C I.owner_count +
      FullAngle.angles (actualGaps C I.owner_count) (OwnerFrame.frame r).base)

theorem anchors (I : FramedCandidateIncidence C r) (i : Anchor) :
    I.realization.anchors i =
      (Real.cos (I.phase+FullAngle.angles I.gaps i),
       Real.sin (I.phase+FullAngle.angles I.gaps i)) := by
  change reflect r.ownerReverse (actualAnchor C I.owner_count (OwnerFrame.anchor r i)) = _
  rw [CompetitorAngles.actualAnchor_eq_circle]
  exact circle_transport (OwnerFrame.frame r)
    (Residual.B15SupportRelabel.frame_valid r)
    (actualGaps C I.owner_count) (actualGaps_full_domain C I.owner_count).2
    (CompetitorAngles.phase C I.owner_count) i

theorem lower (I : FramedCandidateIncidence C r) : radius ≤ C.coveringRadius :=
  Lower.radius_le I.realization C.radius_nonneg I.admissible I.gaps
    I.full_domain I.phase I.anchors

theorem excluded (I : FramedCandidateIncidence C r) : False :=
  (not_le_of_gt C.below_candidate) I.lower


end
end FramedCandidateIncidence
end DiskCovering.N27.Candidate
