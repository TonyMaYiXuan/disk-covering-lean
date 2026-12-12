module

public import DiskCovering.N26.Lower.Candidate.Hessian.PhaseSound
public import DiskCovering.N26.Lower.Candidate.ActualRootAngles
public import DiskCovering.N26.Lower.Candidate.StationaryLiftActual
public import DiskCovering.N26.Lower.Candidate.PhysicalGaps
public import DiskCovering.N26.Lower.Candidate.Grounded
public import DiskCovering.N26.Lower.Candidate.Shares
public import DiskCovering.N26.Lower.Candidate.Hessian.TrueError
public import DiskCovering.N26.Lower.Candidate.Curvature
public import DiskCovering.Energy.Harmonic.HarmonicEdgeUnique

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate
open DiskCovering.N26.Root (anchors)
open Root (coordinates_spec radius_pos)
open Energy.Harmonic (harmonic_edge_difference_unique harmonic_variance_lower_bound weightedRodLength_pos_of_targetVarianceGap)
open Energy.Graph (weightedForce)
open Geometry.Basic (dot length length_sq sqNorm vsub)
open scoped BigOperators Matrix
open Energy.Harmonic.HarmonicFourier
noncomputable section

def testState (T : Extension) (θ : Anchor → ℝ) : Node → Point :=
  realization (Energy.Harmonic.DirichletResponse.fullResponse T) θ

theorem harmonic_free (w : Rod → ℝ) (T : Extension) (hT : SolvesDirichlet w T)
    (θ : Anchor → ℝ) (v : Node) (hv : v ∉ anchors) :
    nodeForce w (testState T θ) v = (0,0) := by
  have hlo : 16 ≤ v.val := by
    by_contra! hc
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
  let i : Fin 46 := ⟨v.val-16, by have := v.isLt; omega⟩
  have hi : Fin.natAdd 16 i = v := by
    apply Fin.ext
    change 16+(v.val-16) = v.val
    omega
  have balance := Energy.Harmonic.DirichletResponse.response_balance (a := 16) (f := 46) edge w T hT θ i
  change nodeForce w (testState T θ) (Fin.natAdd 16 i) = (0,0) at balance
  exact hi ▸ balance

theorem test_anchor (T : Extension) (θ : Anchor → ℝ) (j : Anchor) :
    testState T θ (anchorNode j) = unitAt (θ j) :=
  Energy.Harmonic.DirichletResponse.realization_anchor T θ j

private theorem same_force (w : Rod → ℝ) (a z : Node → Point)
    (he : ∀ e, vsub (a (edge e).1) (a (edge e).2) = vsub (z (edge e).1) (z (edge e).2))
    (v : Node) : nodeForce w a v = nodeForce w z v := by
  have hh : weightedForce edge w a = weightedForce edge w z := by
    funext e
    unfold weightedForce
    rw [he e]
  unfold nodeForce
  rw [hh]

/-- A competitor need only realize the declared original faces and anchors.
    All analytic data are tied to the reconstructed real root network. The
    remaining Hessian input is the raw quadratic form on the full segment. -/
theorem sharp_of_root_curvature
    (x : Root.Variables) (faceWeights : Fin 36 → ℝ)
    (θ h : Anchor → ℝ) (z : Node → Point) (r ρ : ℝ)
    (hr : 0 < r) (hsq : x 2 = r^2)
    (hx : Root.IsRoot x)
    (hweight : ∀ j, 0 < faceWeights j) (hweightSum : ∑ j, faceWeights j = 1)
    (hK : ∀ u : Center → Point, (u 0).2 = 0 → centerVariation x faceWeights u = 0)
    (ha : ∀ j, rootNodes x (anchorNode j) = unitAt (θ j))
    (hz : ∀ j, z (anchorNode j) = unitAt (Energy.Analytic.CosinePolynomial.line θ h 1 j))
    (hrods : ∀ e, length (vsub (z (edge e).1) (z (edge e).2)) ≤ ρ)
    (hcap : ∀ e, sqNorm
      (Energy.Harmonic.HarmonicFourier.point (difference edge (Energy.Harmonic.DirichletResponse.fullResponse (canonicalExtension (rodWeight x faceWeights))) e)
        (Energy.Analytic.CosinePolynomial.line θ h 1)) ≤ (27/10 : ℝ)*r^2)
    (hsecond : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ Energy.Analytic.CosinePolynomial.second rawFrequencyReal
        (moments (rodWeight x faceWeights) (difference edge (Energy.Harmonic.DirichletResponse.fullResponse (canonicalExtension (rodWeight x faceWeights)))) (r^2))
        (Energy.Analytic.CosinePolynomial.line θ h t) h) : r ≤ ρ := by
  let w := rodWeight x faceWeights
  have hw := weight_pos x faceWeights hweight (pair_shares_positive x hx.1) (triple_shares_positive x hx.1)
  let T := canonicalExtension w
  have hT := canonical_solves w hw
  have hs := (weight_sum x faceWeights).trans hweightSum
  have hu := (Upper.boundary_geometry_exact x hx.1 (Root.residual_eq_zero hx)).1
  obtain ⟨hfree,hradial⟩ := equilibrium_of_center_variations x faceWeights hx.1 hu (pair_transverse_actual x hx.1) (triple_nondegenerate x hx.1) hK
  have hc := all_contacts x hx
  let η := Energy.Analytic.CosinePolynomial.line θ h 1
  let a := testState T θ
  have heq (v : Node) (hv : v ∈ anchors) : a v = rootNodes x v := by
    obtain ⟨j,rfl⟩ := (anchor_iff v).mp hv
    exact (test_anchor T θ j).trans (ha j).symm
  have hedge := harmonic_edge_difference_unique edge w a (rootNodes x) anchors hw heq
    (harmonic_free w T hT θ) hfree
  have hcontact (e : Rod) : sqDist (a (edge e).1) (a (edge e).2) = r^2 := by
    change sqNorm (vsub (a (edge e).1) (a (edge e).2)) = _
    rw [hedge e]
    exact (hc e).trans hsq
  have hwork (v : Node) : dot (nodeForce w a v)
      (velocity (Energy.Harmonic.DirichletResponse.fullResponse T) θ h v) = 0 := by
    by_cases hv : v ∈ anchors
    · obtain ⟨j,rfl⟩ := (anchor_iff v).mp hv
      have tangent := fullResponse_anchor_velocity (a := 16) (f := 46) T θ h j
      change velocity (Energy.Harmonic.DirichletResponse.fullResponse T) θ h (anchorNode j) = _ at tangent
      rw [same_force w a (rootNodes x) hedge, tangent, Energy.Harmonic.HarmonicFourier.dot_tangent]
      have hh := hradial j
      rw [ha j] at hh
      change Real.cos (θ j) * (nodeForce w (rootNodes x) (anchorNode j)).2 -
        Real.sin (θ j) * (nodeForce w (rootNodes x) (anchorNode j)).1 = 0 at hh
      rw [hh,mul_zero]
    · rw [harmonic_free w T hT θ v hv]
      simp [dot]
  have hgap := endpoint_gap w (Energy.Harmonic.DirichletResponse.fullResponse T) θ h r
    hr.ne' hs hcontact hwork hsecond
  have hw0 : ∀ e, 0 ≤ w e := fun e => (hw e).le
  have hpos := weightedRodLength_pos_of_targetVarianceGap edge w (testState T η)
    hr (by norm_num : (1/7 : ℝ) < 1) hw0 hs hgap
  apply harmonic_variance_lower_bound edge w (testState T η) z anchors hr hw0 hs
    _ (harmonic_free w T hT η) _ hgap hpos hrods
  · intro v hv
    obtain ⟨j,rfl⟩ := (anchor_iff v).mp hv
    exact (test_anchor T η j).trans (hz j).symm
  · intro e
    apply variance_guard
    rw [length_sq]
    change sqNorm (vsub (realization _ η (edge e).1) (realization _ η (edge e).2)) ≤ _
    have rod := realization_difference edge (Energy.Harmonic.DirichletResponse.fullResponse T) η e
    exact (congrArg sqNorm rod).le.trans (hcap e)

/-- Quantitative scalar comparison for the 7380 rounded mode phases.
    Its left hand side is the actual, degree-elevated, integer matrix
    polynomial, in the 10¹⁸ units of the packet. -/
def phaseComparison : Prop :=
  ∀ x : Anchor → ℝ, (∀ i, 0≤x i) → (∑ i, x i)=1 → ∀ h : Anchor → ℝ,
    Hessian.checkedQuartic x (Hessian.reducedDirection h) +
      10^12*(∑ j, (Hessian.reducedDirection h j)^2) ≤
    10^18*Hessian.groupedSecond Hessian.proposalCoeffs
      (Hessian.cappedAngles Hessian.gapCap Hessian.surplus x) (Hessian.anchoredDirection h)

theorem phase_comparison : phaseComparison := Hessian.full_phase_bound

theorem sharp_of_phaseComparison (hphase : phaseComparison)
    (θ h : Anchor → ℝ) (z : Node → Point) (ρ : ℝ)
    (ha : ∀ j, rootNodes Root.coordinates (anchorNode j) = unitAt (θ j))
    (hz : ∀ j, z (anchorNode j) = unitAt (Energy.Analytic.CosinePolynomial.line θ h 1 j))
    (hθ : Response.PhysicalGaps θ) (hη : Response.PhysicalGaps (Energy.Analytic.CosinePolynomial.line θ h 1))
    (hrods : ∀ e, length (vsub (z (edge e).1) (z (edge e).2)) ≤ ρ) : radius ≤ ρ := by
  have hr : radius^2=Root.coordinates 2 := Real.sq_sqrt (by
    have hh := StationaryLift.se2.1
    exact le_trans (show (0:ℝ) ≤ (StationaryLift.sb2.lo:ℝ) by norm_num [StationaryLift.sb2,Root.Tape.bound]) hh)
  apply sharp_of_root_curvature Root.coordinates StationaryLift.multipliers θ h z radius ρ
    radius_pos hr.symm coordinates_spec StationaryLift.multiplier_pos StationaryLift.multipliers_sum
    StationaryLift.rotation_fixed_stationarity ha hz hrods
  · exact fun e => Response.fixed_rod_cap _ (Response.physical_arcs hη) e
  · intro t ht
    obtain ⟨β,x,hx,hS,hw⟩ := Hessian.lifted_segment θ h
      (Response.physical_lift hθ) (Response.physical_lift hη) ht
    have eqn : Energy.Analytic.CosinePolynomial.line θ h t=fun j => β+Hessian.cappedAngles Hessian.gapCap Hessian.surplus x j :=
      funext hw
    rw [eqn,hr,Hessian.second_anchored]
    have he := Hessian.true_second_error (Hessian.cappedAngles Hessian.gapCap Hessian.surplus x)
      (Hessian.anchoredDirection h)
    rw [Hessian.full_norm_eq] at he
    have hpoly := Hessian.checkedQuartic_nonneg x hx (Hessian.reducedDirection h)
    have hc := hphase x hx hS h
    have he' := (_root_.abs_le.mp he).1
    change 0 ≤ Energy.Analytic.CosinePolynomial.second rawFrequencyReal
      (moments Response.rootWeights Response.D Hessian.sourceRadiusSq)
      (Hessian.cappedAngles Hessian.gapCap Hessian.surplus x) (Hessian.anchoredDirection h)
    linarith

theorem mapped_sharp_of_phaseComparison (hphase : phaseComparison) (η : Anchor → ℝ)
    (z : Node → Point) (ρ : ℝ) (hy : Response.PhysicalGaps η)
    (hz : ∀ j, z (anchorNode j)=unitAt (η j))
    (hrod : ∀ e, length (vsub (z (edge e).1) (z (edge e).2)) ≤ ρ) : radius ≤ ρ := by
  obtain ⟨θ,ha,hθ⟩ := actual_root_angles
  let h : Anchor → ℝ := fun j => η j-θ j
  have line : Energy.Analytic.CosinePolynomial.line θ h 1=η := by
    funext j
    simp [Energy.Analytic.CosinePolynomial.line,h]
  apply sharp_of_phaseComparison hphase θ h z ρ ha _ hθ _ hrod
  · simpa only [line] using hz
  · rwa [line]

/-- A radius lower bound for any actual realization of the candidate rods and
    sixteen cyclic capped anchor gaps. -/
theorem mapped_sharp (η : Anchor → ℝ) (z : Node → Point) (ρ : ℝ)
    (hy : Response.PhysicalGaps η) (hz : ∀ j, z (anchorNode j)=unitAt (η j))
    (hrod : ∀ e, length (vsub (z (edge e).1) (z (edge e).2)) ≤ ρ) : radius ≤ ρ :=
  mapped_sharp_of_phaseComparison phase_comparison η z ρ hy hz hrod

end
end DiskCovering.N26.Lower.Candidate
