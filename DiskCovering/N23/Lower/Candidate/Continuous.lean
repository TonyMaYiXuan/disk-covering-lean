module

public import DiskCovering.N23.Lower.Candidate.Network
public import DiskCovering.N23.Lower.Candidate.VariableFourier
public import DiskCovering.Energy.Harmonic.DirichletResponse

@[expose] public section

/-! Complete continuous consumption of a true root stress and a full-domain
curvature proof. The data below is not filled with the approximate proposal.
Root reconstruction, positivity, response perturbation, rod bounds and the
finite curvature gates must supply the displayed facts for the SAME r. -/
namespace DiskCovering.N23.Candidate.Continuous
open scoped BigOperators Matrix
open Network HarmonicFourier CosinePolynomial
noncomputable section

abbrev Direction := Fin 14
abbrev Mode := RawMode 15

structure Data where
  weight : Rod → ℝ
  response : Matrix Free Anchor ℝ
  rootSimplex : Anchor → ℝ

def penalty (e : Rod) : ℝ := (Network.penalty e : ℝ)
def Data.full (d : Data) := DirichletResponse.fullResponse d.response
def Data.flow (d : Data) (x : Anchor → ℝ) : Fin (15+46) → Point :=
  HarmonicFourier.realization d.full (AngleSimplex.angle x)
def theta (x : Anchor → ℝ) (i : Direction) : ℝ := AngleSimplex.angle x i.succ
def frequency (m : Mode) (i : Direction) : ℝ := rawFrequencyReal m i.succ
def coefficient (d : Data) (r : ℝ) : Mode → ℝ :=
  VariableFourier.coefficient d.weight (difference edges d.full) r penalty
def objective (d : Data) (r : ℝ) (x : Anchor → ℝ) : ℝ :=
  evaluate frequency (coefficient d r) (theta x)

structure RootFacts (d : Data) (r : ℝ) : Prop where
  radius_pos : 0 < r
  weight_nonneg : ∀ e, 0 ≤ d.weight e
  weight_sum : ∑ e, d.weight e = 1
  balance : DirichletResponse.freeLaplacian edges d.weight*d.response+
    DirichletResponse.boundaryBlock edges d.weight = 0
  simplex : AngleSimplex.Simplex d.rootSimplex
  contact : ∀ e, sqDist (d.flow d.rootSimplex (edges e).1)
    (d.flow d.rootSimplex (edges e).2) = r^2
  radial : ∀ i : Anchor,
    let F := divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges d.weight (d.flow d.rootSimplex)) (Fin.castAdd 46 i)
    Real.cos (AngleSimplex.angle d.rootSimplex i)*F.2-
      Real.sin (AngleSimplex.angle d.rootSimplex i)*F.1 = 0

def PhysicalGaps (g : Anchor → ℝ) : Prop :=
  (∀ i, 0 ≤ g i) ∧ (∀ i, g i ≤ (candidateAngleCap : ℝ)) ∧ ∑ i, g i = 1

/-- These are continuous conclusions to be obtained from the verified
integer certificate and its exact-root perturbation. They are explicit;
this record does not purport to be a finite certificate or its checker. -/
structure DomainFacts (d : Data) (r : ℝ) : Prop where
  curvature : ∀ x, AngleSimplex.Simplex x → ∀ h : Direction → ℝ,
    0 ≤ second frequency (coefficient d r) (theta x) h
  penalty_bound : ∀ g, PhysicalGaps g → ∀ e,
    penalty e*(length (vsub
      (d.flow (AngleSimplex.ofGaps g) (edges e).1)
      (d.flow (AngleSimplex.ofGaps g) (edges e).2))+r)^2 ≤ r^2

theorem flow_anchor (d : Data) (x : Anchor → ℝ) (i : Anchor) :
    d.flow x (Fin.castAdd 46 i) =
      (Real.cos (AngleSimplex.angle x i),Real.sin (AngleSimplex.angle x i)) := by
  exact DirichletResponse.realization_anchor d.response (AngleSimplex.angle x) i

theorem flow_free (d : Data) {r : ℝ} (hr : RootFacts d r) (x : Anchor → ℝ)
    (v : Fin (15+46)) (hv : v ∉ anchors) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges d.weight (d.flow x)) v = (0,0) := by
  revert hv
  refine Fin.addCases ?_ ?_ v
  · intro i hv
    exact False.elim (hv (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  · intro i _
    exact DirichletResponse.response_balance edges d.weight d.response hr.balance
      (AngleSimplex.angle x) i

theorem root_work (d : Data) {r : ℝ} (hr : RootFacts d r)
    (h : Anchor → ℝ) (v : Fin (15+46)) :
    dot (divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges d.weight (d.flow d.rootSimplex)) v)
      (velocity d.full (AngleSimplex.angle d.rootSimplex) h v) = 0 := by
  refine Fin.addCases ?_ ?_ v
  · intro i
    have tangent : velocity d.full (AngleSimplex.angle d.rootSimplex) h (Fin.castAdd 46 i) =
        (h i * (-Real.sin (AngleSimplex.angle d.rootSimplex i)),
          h i * Real.cos (AngleSimplex.angle d.rootSimplex i)) :=
      fullResponse_anchor_velocity d.response (AngleSimplex.angle d.rootSimplex) h i
    rw [tangent, dot_tangent, hr.radial i, mul_zero]
  · intro i
    have hz := DirichletResponse.response_balance edges d.weight d.response hr.balance
      (AngleSimplex.angle d.rootSimplex) i
    change divergence _ _ (weightedForce _ _ (d.flow d.rootSimplex)) _ = (0,0) at hz
    rw [hz]
    simp [dot]

theorem objective_gap (d : Data) {r : ℝ} (hr : r ≠ 0) (x : Anchor → ℝ) :
    VariablePenalty.gap edges d.weight (d.flow x) r penalty =
      objective d r x+VariableFourier.constant d.weight r penalty := by
  rw [Data.flow, VariableFourier.expansion edges d.weight d.full _ r penalty hr]
  apply congrArg (fun x : ℝ => x + VariableFourier.constant d.weight r penalty)
  unfold objective evaluate
  apply Finset.sum_congr rfl
  intro m _
  apply congrArg (fun z => coefficient d r m*Real.cos z)
  simp only [phase, Fin.sum_univ_succ, AngleSimplex.angle_zero,
    mul_zero, zero_add, frequency, theta]

theorem root_first_zero (d : Data) {r : ℝ} (hr : RootFacts d r)
    (h : Direction → ℝ) : first frequency (coefficient d r) (theta d.rootSimplex) h = 0 := by
  let lifted : Anchor → ℝ := Fin.cases 0 h
  have hf := VariableFourier.first_zero edges d.weight d.full
    (AngleSimplex.angle d.rootSimplex) lifted r penalty hr.radius_pos.ne'
    hr.contact (root_work d hr lifted)
  simpa only [first, phase, Fin.sum_univ_succ, AngleSimplex.angle_zero,
    Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add,
    lifted, frequency, theta, coefficient] using hf

theorem objective_minimum (d : Data) {r : ℝ} (hr : RootFacts d r)
    (hd : DomainFacts d r) (x : Anchor → ℝ) (hx : AngleSimplex.Simplex x) :
    objective d r d.rootSimplex ≤ objective d r x := by
  let h : Direction → ℝ := theta x-theta d.rootSimplex
  have hline (t : ℝ) :
      theta (AngleSimplex.interpolate d.rootSimplex x t) =
        line (theta d.rootSimplex) h t := by
    funext i
    exact congrFun (AngleSimplex.interpolate_angle d.rootSimplex x t) i.succ
  have hsecond (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      0 ≤ second frequency (coefficient d r) (line (theta d.rootSimplex) h t) h := by
    rw [← hline t]
    exact hd.curvature _ (AngleSimplex.interpolate_mem _ _ hr.simplex hx ht) h
  have hm := line_minimum frequency (coefficient d r) (theta d.rootSimplex) h
    hsecond (root_first_zero d hr h)
  have hlast : line (theta d.rootSimplex) h 1 = theta x := by
    funext i
    dsimp only [line,h,Pi.sub_apply]
    ring
  simpa only [objective,hlast] using hm

theorem gap_nonneg (d : Data) {r : ℝ} (hr : RootFacts d r)
    (hd : DomainFacts d r) (x : Anchor → ℝ) (hx : AngleSimplex.Simplex x) :
    0 ≤ VariablePenalty.gap edges d.weight (d.flow x) r penalty := by
  have hmin := objective_minimum d hr hd x hx
  have hz := VariablePenalty.zero_of_contacts edges d.weight (d.flow d.rootSimplex)
    r penalty hr.weight_sum hr.contact
  rw [objective_gap d hr.radius_pos.ne'] at hz ⊢
  linarith

/-- The complete fixed-network lower bound. All competing free points are
arbitrary and potentially asymmetric. The only angular restriction is the
original physical gap cap; the minimum proof uses the entire outer simplex. -/
theorem radius_le_of_realization (d : Data) {r ρ : ℝ} (hr : RootFacts d r)
    (hd : DomainFacts d r) (R : GappedRealization ρ) : r ≤ ρ := by
  apply VariablePenalty.lower_bound (cmax := (2181/10000 : ℝ))
    edges d.weight (d.flow R.simplex) R.reindexed
    anchors penalty hr.radius_pos hr.weight_nonneg hr.weight_sum
  · intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact (flow_anchor d R.simplex i).trans (R.reindexed_anchor i).symm
  · exact flow_free d hr R.simplex
  · norm_num
  · intro e
    have he := (Input.penalty_bounds e).2
    change penalty e ≤ (2181/10000 : ℝ)
    simpa only [penalty, Network.penalty, Rat.cast_div, Rat.cast_ofNat] using!
      (Rat.cast_le (K:=ℝ)).mpr he
  · exact hd.penalty_bound R.gap ⟨R.gap_nonneg,R.gap_le,R.gap_sum⟩
  · exact gap_nonneg d hr hd R.simplex R.simplex_mem
  · exact R.reindexed_rods

theorem strict_realization_impossible (d : Data) {r ρ : ℝ}
    (hr : RootFacts d r) (hd : DomainFacts d r) (hρ : ρ < r)
    (R : GappedRealization ρ) : False :=
  (not_le_of_gt hρ) (radius_le_of_realization d hr hd R)

end
end DiskCovering.N23.Candidate.Continuous
