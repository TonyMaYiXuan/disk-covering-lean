module

public import DiskCovering.N27.Lower.Candidate.ResponseBounds
public import DiskCovering.N27.Lower.Candidate.RootAngles
public import DiskCovering.N27.Lower.Candidate.CompetitorAngles

@[expose] public section

/-! The actual 93-rod candidate lower bound on the entire closed angle
domain.  The exact stress, actual root angles, Dirichlet response, rational
coefficient bounds and anchored Taylor certificate are all instantiated
here.  Competing centers and witnesses may be completely nonsymmetric.

This is a theorem for this incidence network.  Classification of an
arbitrary strict cover into this network or the residual libraries is a
separate obligation. -/
namespace DiskCovering.N27.Candidate.Lower
open scoped BigOperators
open ResponseBounds
noncomputable section

theorem root_pair_data :
    AnchoredTaylor.pairEnergy kappa
      (FullAngle.pairAngles MinorantData.pairs RootAngles.thetaStar) = radius^2 ∧
    ∀ i, FullAngle.angularGradient MinorantData.pairs kappa
      (FullAngle.pairAngles MinorantData.pairs RootAngles.thetaStar) i = 0 := by
  apply Response.root_pair_data MinorantData.pairs pair_binding weight matrix
    nonsingular equation weight_positive RootAngles.thetaStar
    (rootRealization Root.exactRoot) radius RootAngles.root_anchors
  · intro v
    exact ActualStress.free_balance Root.exactRoot Root.exactRoot_isRoot v
  · intro i
    exact ActualStress.anchor_tangential_balance Root.exactRoot Root.exactRoot_isRoot i
  · exact exact_root_energy weight weight_normalized

theorem root_energy : AnchoredTaylor.pairEnergy kappa
    (FullAngle.pairAngles MinorantData.pairs RootAngles.thetaStar) = radius^2 :=
  root_pair_data.1

theorem root_gradient (i : Anchor) :
    FullAngle.angularGradient MinorantData.pairs kappa
      (FullAngle.pairAngles MinorantData.pairs RootAngles.thetaStar) i = 0 :=
  root_pair_data.2 i

theorem pair_enclosed (e : Fin 105) :
    (MinorantData.pairs e).Encloses (kappa e)
      (FullAngle.pairAngles MinorantData.pairs RootAngles.thetaStar e) :=
  MinorantData.encloses_of_alpha_kappa e
    (RootAngles.pair_alpha_enclosed e) (actual_kappa_enclosed e)

/-- The exact same-root energy is a global support value on the full
polytope, with a positive 14-dimensional angular correction. -/
theorem full_angle_energy (g : Anchor → ℝ) (hg : FullAngle.FullDomain g) :
    radius^2 + (1/100000 : ℝ)*
      ∑ i : Fin 14, (FullAngle.angles g i.succ-RootAngles.thetaStar i.succ)^2 ≤
    AnchoredTaylor.pairEnergy kappa
      (FullAngle.pairAngles MinorantData.pairs (FullAngle.angles g)) := by
  have h := FullAngle.full_angle_support MinorantData.pairs MinorantData.gram
    MinorantData.actual_check kappa RootAngles.thetaStar RootAngles.thetaStar_zero
    pair_enclosed root_gradient g hg
  rwa [root_energy] at h

theorem pairAngles_add_constant (φ : ℝ) (θ : Anchor → ℝ) :
    FullAngle.pairAngles MinorantData.pairs (fun i => φ+θ i) =
      FullAngle.pairAngles MinorantData.pairs θ := by
  funext e
  unfold FullAngle.pairAngles
  ring

/-- A single arbitrary rotation is allowed.  The physical rods keep
their original centers and their one shared witness per face. -/
theorem schur_lower (p : Realization) (g : Anchor → ℝ) (φ : ℝ)
    (ha : ∀ i, p.anchors i =
      (Real.cos (φ+FullAngle.angles g i),Real.sin (φ+FullAngle.angles g i))) :
    AnchoredTaylor.pairEnergy kappa
      (FullAngle.pairAngles MinorantData.pairs (FullAngle.angles g)) ≤ p.energy weight := by
  have h := Response.pairEnergy_le_actual weight matrix nonsingular equation
    (fun e => (weight_positive e).le) (fun i => φ+FullAngle.angles g i) p ha
  rw [Response.pairEnergy_matches MinorantData.pairs pair_binding,
    pairAngles_add_constant] at h
  exact h

/-- Instantiated candidate lower bound; its only hypotheses are the
physical candidate incidence, nonnegative radius and actual angle domain. -/
theorem radius_le (p : Realization) {s : ℝ} (hs : 0 ≤ s)
    (hp : p.Admissible s) (g : Anchor → ℝ) (hg : FullAngle.FullDomain g) (φ : ℝ)
    (ha : ∀ i, p.anchors i =
      (Real.cos (φ+FullAngle.angles g i),Real.sin (φ+FullAngle.angles g i))) :
    radius ≤ s :=
  FullAngle.radius_lower_of_full_angle_support MinorantData.pairs MinorantData.gram
    MinorantData.actual_check kappa RootAngles.thetaStar RootAngles.thetaStar_zero
    pair_enclosed root_gradient radius_pos.le hs root_energy p hp
    weight (fun e => (weight_positive e).le) weight_normalized g hg
    (schur_lower p g φ ha)



end
end DiskCovering.N27.Candidate.Lower
