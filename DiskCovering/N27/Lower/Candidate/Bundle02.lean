module

public import DiskCovering.N27.Lower.Candidate.ResponseBounds
public import DiskCovering.N27.Lower.Candidate.Bundle01
public import DiskCovering.N27.Lower.B15.Elimination.SupportRelabel
public import DiskCovering.N27.Lower.Candidate.Bundle00

@[expose] public section

section
/-! The actual 93-rod candidate lower bound on the entire closed angle
domain.  The exact stress, actual root angles, Dirichlet response, rational
coefficient bounds and anchored Taylor certificate are all instantiated
here.  Competing centers and witnesses may be completely nonsymmetric.

This is a theorem for this incidence network.  Classification of an
arbitrary strict cover into this network or the residual libraries is a
separate obligation. -/
namespace DiskCovering.N27.Lower.Candidate.LowerPart
open Root (radius radius_pos)
open scoped BigOperators
open DiskCovering.N27.Lower.Candidate.ResponseBounds Blocks.ResponseBounds
noncomputable section

theorem root_pair_data :
    DiskCovering.Energy.Analytic.AnchoredTaylor.pairEnergy kappa
      (DiskCovering.N27.Lower.Candidate.FullAngle.pairAngles DiskCovering.N27.Lower.Candidate.MinorantData.pairs DiskCovering.N27.Lower.Candidate.RootAngles.thetaStar) = radius^2 ∧
    ∀ i, DiskCovering.N27.Lower.Candidate.FullAngle.angularGradient DiskCovering.N27.Lower.Candidate.MinorantData.pairs kappa
      (DiskCovering.N27.Lower.Candidate.FullAngle.pairAngles DiskCovering.N27.Lower.Candidate.MinorantData.pairs DiskCovering.N27.Lower.Candidate.RootAngles.thetaStar) i = 0 := by
  apply DiskCovering.N27.Lower.Candidate.Response.root_pair_data DiskCovering.N27.Lower.Candidate.MinorantData.pairs pair_binding weight matrix
    nonsingular equation weight_positive DiskCovering.N27.Lower.Candidate.RootAngles.thetaStar
    (rootRealization Root.exactRoot) radius DiskCovering.N27.Lower.Candidate.RootAngles.root_anchors
  · intro v
    exact DiskCovering.N27.Lower.Candidate.ActualStress.free_balance Root.exactRoot Root.exactRoot_isRoot v
  · intro i
    exact DiskCovering.N27.Lower.Candidate.ActualStress.anchor_tangential_balance Root.exactRoot Root.exactRoot_isRoot i
  · exact exact_root_energy weight weight_normalized

theorem root_energy : DiskCovering.Energy.Analytic.AnchoredTaylor.pairEnergy kappa
    (DiskCovering.N27.Lower.Candidate.FullAngle.pairAngles DiskCovering.N27.Lower.Candidate.MinorantData.pairs DiskCovering.N27.Lower.Candidate.RootAngles.thetaStar) = radius^2 :=
  root_pair_data.1

theorem root_gradient (i : Anchor) :
    DiskCovering.N27.Lower.Candidate.FullAngle.angularGradient DiskCovering.N27.Lower.Candidate.MinorantData.pairs kappa
      (DiskCovering.N27.Lower.Candidate.FullAngle.pairAngles DiskCovering.N27.Lower.Candidate.MinorantData.pairs DiskCovering.N27.Lower.Candidate.RootAngles.thetaStar) i = 0 :=
  root_pair_data.2 i

theorem pair_enclosed (e : Fin 105) :
    (DiskCovering.N27.Lower.Candidate.MinorantData.pairs e).Encloses (kappa e)
      (DiskCovering.N27.Lower.Candidate.FullAngle.pairAngles DiskCovering.N27.Lower.Candidate.MinorantData.pairs DiskCovering.N27.Lower.Candidate.RootAngles.thetaStar e) :=
  DiskCovering.N27.Lower.Candidate.MinorantData.encloses_of_alpha_kappa e
    (DiskCovering.N27.Lower.Candidate.RootAngles.pair_alpha_enclosed e) (actual_kappa_enclosed e)

/-- The exact same-root energy is a global support value on the full
polytope, with a positive 14-dimensional angular correction. -/
theorem full_angle_energy (g : Anchor → ℝ) (hg : DiskCovering.N27.Lower.Candidate.FullAngle.FullDomain g) :
    radius^2 + (1/100000 : ℝ)*
      ∑ i : Fin 14, (DiskCovering.N27.Lower.Candidate.FullAngle.angles g i.succ-DiskCovering.N27.Lower.Candidate.RootAngles.thetaStar i.succ)^2 ≤
    DiskCovering.Energy.Analytic.AnchoredTaylor.pairEnergy kappa
      (DiskCovering.N27.Lower.Candidate.FullAngle.pairAngles DiskCovering.N27.Lower.Candidate.MinorantData.pairs (DiskCovering.N27.Lower.Candidate.FullAngle.angles g)) := by
  have h := DiskCovering.N27.Lower.Candidate.FullAngle.full_angle_support DiskCovering.N27.Lower.Candidate.MinorantData.pairs DiskCovering.N27.Lower.Candidate.MinorantData.gram
    Blocks.MinorantData.actual_check kappa DiskCovering.N27.Lower.Candidate.RootAngles.thetaStar DiskCovering.N27.Lower.Candidate.RootAngles.thetaStar_zero
    pair_enclosed root_gradient g hg
  rwa [root_energy] at h

theorem pairAngles_add_constant (φ : ℝ) (θ : Anchor → ℝ) :
    DiskCovering.N27.Lower.Candidate.FullAngle.pairAngles DiskCovering.N27.Lower.Candidate.MinorantData.pairs (fun i => φ+θ i) =
      DiskCovering.N27.Lower.Candidate.FullAngle.pairAngles DiskCovering.N27.Lower.Candidate.MinorantData.pairs θ := by
  funext e
  unfold DiskCovering.N27.Lower.Candidate.FullAngle.pairAngles
  ring

/-- A single arbitrary rotation is allowed.  The physical rods keep
their original centers and their one shared witness per face. -/
theorem schur_lower (p : Realization) (g : Anchor → ℝ) (φ : ℝ)
    (ha : ∀ i, p.anchors i =
      (Real.cos (φ+DiskCovering.N27.Lower.Candidate.FullAngle.angles g i),Real.sin (φ+DiskCovering.N27.Lower.Candidate.FullAngle.angles g i))) :
    DiskCovering.Energy.Analytic.AnchoredTaylor.pairEnergy kappa
      (DiskCovering.N27.Lower.Candidate.FullAngle.pairAngles DiskCovering.N27.Lower.Candidate.MinorantData.pairs (DiskCovering.N27.Lower.Candidate.FullAngle.angles g)) ≤ p.energy weight := by
  have h := DiskCovering.N27.Lower.Candidate.Response.pairEnergy_le_actual weight matrix nonsingular equation
    (fun e => (weight_positive e).le) (fun i => φ+DiskCovering.N27.Lower.Candidate.FullAngle.angles g i) p ha
  rw [DiskCovering.N27.Lower.Candidate.Response.pairEnergy_matches DiskCovering.N27.Lower.Candidate.MinorantData.pairs pair_binding,
    pairAngles_add_constant] at h
  exact h

/-- Instantiated candidate lower bound; its only hypotheses are the
physical candidate incidence, nonnegative radius and actual angle domain. -/
theorem radius_le (p : Realization) {s : ℝ} (hs : 0 ≤ s)
    (hp : p.Admissible s) (g : Anchor → ℝ) (hg : DiskCovering.N27.Lower.Candidate.FullAngle.FullDomain g) (φ : ℝ)
    (ha : ∀ i, p.anchors i =
      (Real.cos (φ+DiskCovering.N27.Lower.Candidate.FullAngle.angles g i),Real.sin (φ+DiskCovering.N27.Lower.Candidate.FullAngle.angles g i))) :
    radius ≤ s :=
  DiskCovering.N27.Lower.Candidate.FullAngle.radius_lower_of_full_angle_support DiskCovering.N27.Lower.Candidate.MinorantData.pairs DiskCovering.N27.Lower.Candidate.MinorantData.gram
    Blocks.MinorantData.actual_check kappa DiskCovering.N27.Lower.Candidate.RootAngles.thetaStar DiskCovering.N27.Lower.Candidate.RootAngles.thetaStar_zero
    pair_enclosed root_gradient radius_pos.le hs root_energy p hp
    weight (fun e => (weight_positive e).le) weight_normalized g hg
    (schur_lower p g φ ha)



end
end DiskCovering.N27.Lower.Candidate.LowerPart
end

section
/-! Transporting the full-angle lower bound to an actual strict competitor
with the candidate incidence.  All input faces are actual common-witness
faces and all center occurrences use one physical map. -/
namespace DiskCovering.N27.Lower.Candidate
open Root (radius)

theorem actual_candidate_lower (C : DiskCovering.N27.Lower.Classification.ActualCompetitor radius)
    (I : CandidateIncidence C) : radius ≤ C.coveringRadius := by
  apply LowerPart.radius_le I.realization C.radius_nonneg I.admissible
    (actualGaps C I.owner_count) I.full_angle_domain
    (CompetitorAngles.phase C I.owner_count)
  intro i
  exact CompetitorAngles.actualAnchor_eq_circle C I.owner_count i

theorem actual_candidate_incidence_excluded
    (C : DiskCovering.N27.Lower.Classification.ActualCompetitor radius) (I : CandidateIncidence C) : False :=
  (not_le_of_gt C.below_candidate) (actual_candidate_lower C I)


end DiskCovering.N27.Lower.Candidate
end

section
/-!
The candidate network may be selected after one dihedral relabeling of the
actual owner cycle.  All centers and all common face witnesses are reflected
together.  The finite owner map selects the two actual rods at every switch,
while the same checked frame transports the entire closed gap domain.

No symmetry of a competing cover is assumed.  In particular, this does not
identify a relabeled owner with the owner having the same written index.
-/
namespace DiskCovering.N27.Lower.Candidate
open Root (radius)
open DiskCovering.N27.Lower.Classification
open DiskCovering.Energy.Graph.Exact.CyclicAngleTransport

namespace OwnerFrame

abbrev Relabel := B15.Elimination.Residual.B15SupportRelabel.Data

abbrev owner := B15.Elimination.Residual.B15SupportRelabel.owner
abbrev anchor := B15.Elimination.Residual.B15SupportRelabel.anchor
abbrev frame := B15.Elimination.Residual.B15SupportRelabel.frame

theorem edge (r : Relabel) (i : Anchor) :
    (owner r i = anchor r i ∧ owner r (nextOwner i) = nextOwner (anchor r i)) ∨
    (owner r i = nextOwner (anchor r i) ∧ owner r (nextOwner i) = anchor r i) :=
  B15.Elimination.Residual.B15SupportRelabel.owner_edge r i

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

variable {C : ActualCompetitor radius} {r : DiskCovering.N27.Lower.Candidate.OwnerFrame.Relabel}

/-- A single isometry acts on every point of the same physical network. -/
def realization (I : FramedCandidateIncidence C r) : Realization where
  anchors := fun i => reflect r.ownerReverse
    (actualAnchor C I.owner_count (DiskCovering.N27.Lower.Candidate.OwnerFrame.anchor r i))
  centers := fun i => reflect r.ownerReverse (C.centers (I.center i))
  witnesses := fun f => reflect r.ownerReverse (C.faceWitness (I.face f))

theorem admissible (I : FramedCandidateIncidence C r) :
    I.realization.Admissible C.coveringRadius := by
  constructor
  · intro i
    have h := actualAnchor_rods C I.owner_count (DiskCovering.N27.Lower.Candidate.OwnerFrame.anchor r i)
    have he := DiskCovering.N27.Lower.Candidate.OwnerFrame.edge r i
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
  fun i => actualGaps C I.owner_count ((DiskCovering.N27.Lower.Candidate.OwnerFrame.frame r).gap i)

theorem full_domain (I : FramedCandidateIncidence C r) :
    DiskCovering.N27.Lower.Candidate.FullAngle.FullDomain I.gaps :=
  (DiskCovering.N27.Lower.Candidate.OwnerFrame.frame r).domain (B15.Elimination.Residual.B15SupportRelabel.frame_valid r)
    (actualGaps_full_domain C I.owner_count)

def phase (I : FramedCandidateIncidence C r) : ℝ :=
  ((DiskCovering.N27.Lower.Candidate.OwnerFrame.frame r).sign : ℝ) *
    (DiskCovering.N27.Lower.Candidate.CompetitorAngles.phase C I.owner_count +
      DiskCovering.N27.Lower.Candidate.FullAngle.angles (actualGaps C I.owner_count) (DiskCovering.N27.Lower.Candidate.OwnerFrame.frame r).base)

theorem anchors (I : FramedCandidateIncidence C r) (i : Anchor) :
    I.realization.anchors i =
      (Real.cos (I.phase+DiskCovering.N27.Lower.Candidate.FullAngle.angles I.gaps i),
       Real.sin (I.phase+DiskCovering.N27.Lower.Candidate.FullAngle.angles I.gaps i)) := by
  change reflect r.ownerReverse (actualAnchor C I.owner_count (DiskCovering.N27.Lower.Candidate.OwnerFrame.anchor r i)) = _
  rw [DiskCovering.N27.Lower.Candidate.CompetitorAngles.actualAnchor_eq_circle]
  exact circle_transport (DiskCovering.N27.Lower.Candidate.OwnerFrame.frame r)
    (B15.Elimination.Residual.B15SupportRelabel.frame_valid r)
    (actualGaps C I.owner_count) (actualGaps_full_domain C I.owner_count).2
    (DiskCovering.N27.Lower.Candidate.CompetitorAngles.phase C I.owner_count) i

theorem lower (I : FramedCandidateIncidence C r) : radius ≤ C.coveringRadius :=
  DiskCovering.N27.Lower.Candidate.LowerPart.radius_le I.realization C.radius_nonneg I.admissible I.gaps
    I.full_domain I.phase I.anchors

theorem excluded (I : FramedCandidateIncidence C r) : False :=
  (not_le_of_gt C.below_candidate) I.lower


end
end FramedCandidateIncidence
end DiskCovering.N27.Lower.Candidate
end

section
/-! The retained graph is transported with one map of all physical centers.
Finite topology identities select actual faces; no fresh face witnesses or
independently selected center images are permitted.  The classification
theorem must still construct this incidence from a competing cover. -/
namespace DiskCovering.N27.Lower.Candidate
open Root (radius)

open DiskCovering.N27.Lower.Classification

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
  center := fun i => I.center (DiskCovering.N27.Lower.Candidate.SurvivorData.fromCandidate i)
  owner_binding := by
    intro i
    rw [DiskCovering.N27.Lower.Candidate.SurvivorData.owners_fixed]
    exact I.owner_binding i
  face := fun f => I.face (DiskCovering.N27.Lower.Candidate.SurvivorData.tightFace f)
  face_binding := by
    intro f j
    rw [DiskCovering.N27.Lower.Candidate.SurvivorData.tight_binding]
    exact I.face_binding (DiskCovering.N27.Lower.Candidate.SurvivorData.tightFace f) (DiskCovering.N27.Lower.Candidate.SurvivorData.tightCorner f j)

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

def toCandidate {C : ActualCompetitor radius} {r : DiskCovering.N27.Lower.Candidate.OwnerFrame.Relabel}
    (I : FramedSurvivorIncidence C r) : FramedCandidateIncidence C r where
  owner_count := I.owner_count
  center := fun i => I.center (DiskCovering.N27.Lower.Candidate.SurvivorData.fromCandidate i)
  owner_binding := by
    intro i
    rw [DiskCovering.N27.Lower.Candidate.SurvivorData.owners_fixed]
    exact I.owner_binding i
  face := fun f => I.face (DiskCovering.N27.Lower.Candidate.SurvivorData.tightFace f)
  face_binding := by
    intro f j
    rw [DiskCovering.N27.Lower.Candidate.SurvivorData.tight_binding]
    exact I.face_binding (DiskCovering.N27.Lower.Candidate.SurvivorData.tightFace f) (DiskCovering.N27.Lower.Candidate.SurvivorData.tightCorner f j)

theorem lower {C : ActualCompetitor radius} {r : DiskCovering.N27.Lower.Candidate.OwnerFrame.Relabel}
    (I : FramedSurvivorIncidence C r) : radius ≤ C.coveringRadius := I.toCandidate.lower

theorem excluded {C : ActualCompetitor radius} {r : DiskCovering.N27.Lower.Candidate.OwnerFrame.Relabel}
    (I : FramedSurvivorIncidence C r) : False := I.toCandidate.excluded

end FramedSurvivorIncidence
end DiskCovering.N27.Lower.Candidate
end
