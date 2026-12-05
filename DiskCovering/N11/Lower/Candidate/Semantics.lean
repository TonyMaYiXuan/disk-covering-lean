module

public import DiskCovering.N11.Lower.Candidate.Geometry
public import DiskCovering.Exact.Matrix.HarmonicResponse
public import DiskCovering.Energy.Simplex.SimplexBernstein
public import DiskCovering.Energy.Analytic.TrigonometricCubic
public import DiskCovering.Energy.Harmonic.TargetVarianceAnalysis
public import DiskCovering.N11.Lower.Candidate.Response
public import DiskCovering.Energy.Harmonic.HarmonicFourierCoefficients
public import DiskCovering.Energy.Analytic.CubicEnvelope
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Sym.Card

@[expose] public section

namespace DiskCovering.N11.CandidateSemantics11
open scoped BigOperators Matrix
open Candidate
noncomputable section

def surplus : ℝ := 9 * (CandidateInput.gapCap : ℝ) - 2 * Real.pi

theorem surplus_pos : 0 < surplus := by
  have h := Real.pi_lt_d20
  norm_num [surplus, CandidateInput.gapCap] at *
  linarith

theorem surplus_lt_cap : surplus < (CandidateInput.gapCap : ℝ) := by
  have h := Real.pi_gt_d20
  norm_num [surplus, CandidateInput.gapCap] at *
  linarith

def simplexCoordinates (θ : Angle) (i : Anchor) : ℝ :=
  ((CandidateInput.gapCap : ℝ) - gap θ i) / surplus

/-- The entire necessary domain maps to the standard nine-coordinate
simplex. In particular the zero-gap boundary allowed by the target causes
no missing case. -/
theorem simplexCoordinates_spec (θ : Angle) (hθ : OrderedDomain θ) :
    (∀ i, 0 ≤ simplexCoordinates θ i) ∧ ∑ i, simplexCoordinates θ i = 1 := by
  refine ⟨fun i => div_nonneg (sub_nonneg.mpr (hθ.2 i).2) surplus_pos.le, ?_⟩
  simp only [simplexCoordinates, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [gap_sum θ hθ.1]
  norm_num
  change surplus / surplus = 1
  exact div_self surplus_pos.ne'

theorem gap_from_simplex (θ : Angle) (i : Anchor) :
    gap θ i = (CandidateInput.gapCap : ℝ) - surplus * simplexCoordinates θ i := by
  unfold simplexCoordinates
  field_simp [surplus_pos.ne']
  ring

theorem prefix_sum (f : ℕ → ℝ) (j : Anchor) :
    (∑ i : Anchor, if i.val < j.val then f i.val else 0) =
      ∑ i ∈ Finset.range j.val, f i := by
  calc
    _ = ∑ i ∈ Finset.range 9, if i < j.val then f i else 0 :=
      Fin.sum_univ_eq_sum_range (fun i => if i < j.val then f i else 0) 9
    _ = ∑ i ∈ Finset.range j.val, f i := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      have hj := j.isLt
      omega

theorem angle_eq_prefix (θ : Angle) (hzero : θ 0 = 0) (j : Anchor) :
    θ j = ∑ i : Anchor, if i.val < j.val then gap θ i else 0 := by
  have h := prefix_sum (fun k => angleAt θ (k+1) - angleAt θ k) j
  rw [Finset.sum_range_sub] at h
  simpa [gap, angleAt, j.isLt, hzero] using h.symm

/-- Reconstruct the actual angles, not just their gaps, from the simplex
coordinates. This fixes the phase convention used by the Fourier table. -/
theorem angle_from_simplex (θ : Angle) (hzero : θ 0 = 0) (j : Anchor) :
    θ j = (j.val : ℝ) * (CandidateInput.gapCap : ℝ) -
      surplus * ∑ i : Anchor, if i.val < j.val then simplexCoordinates θ i else 0 := by
  have hc : (∑ i : Anchor, if i.val < j.val then (CandidateInput.gapCap : ℝ) else 0) =
      (j.val : ℝ) * (CandidateInput.gapCap : ℝ) := by
    rw [prefix_sum (fun _ => (CandidateInput.gapCap : ℝ)) j]
    simp
  rw [angle_eq_prefix θ hzero j]
  calc
    _ = ∑ i : Anchor, ((if i.val < j.val then (CandidateInput.gapCap : ℝ) else 0) -
        surplus * (if i.val < j.val then simplexCoordinates θ i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hij : i.val < j.val
      · simp only [ite_eq_left hij, gap_from_simplex]
      · simp [hij]
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc]

def tail (a : Anchor → ℝ) (i : Anchor) : ℝ :=
  ∑ j : Anchor, if i.val < j.val then a j else 0

theorem phase_from_simplex (a : Anchor → ℝ) (θ : Angle) (hzero : θ 0 = 0) :
    (∑ j, a j * θ j) =
      (CandidateInput.gapCap : ℝ) * (∑ j, a j * (j.val : ℝ)) -
        surplus * ∑ i, simplexCoordinates θ i * tail a i := by
  have hswap : (∑ j : Anchor, a j *
      (∑ i : Anchor, if i.val < j.val then simplexCoordinates θ i else 0)) =
      ∑ i : Anchor, simplexCoordinates θ i * tail a i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [tail, Finset.mul_sum, mul_ite, ite_mul, mul_comm]
  simp_rw [angle_from_simplex θ hzero, mul_sub, Finset.sum_sub_distrib]
  have hcap : (∑ j : Anchor, a j * ((j.val : ℝ) * (CandidateInput.gapCap : ℝ))) =
      (CandidateInput.gapCap : ℝ) * ∑ j : Anchor, a j * (j.val : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hcap]
  congr 1
  simp_rw [show ∀ j : Anchor, a j * (surplus *
      (∑ i : Anchor, if i.val < j.val then simplexCoordinates θ i else 0)) =
      surplus * (a j * (∑ i : Anchor, if i.val < j.val then simplexCoordinates θ i else 0))
      from fun j => by ring]
  rw [← Finset.mul_sum, hswap]

theorem centered_phase_from_simplex (a : Anchor → ℝ) (θ : Angle)
    (hθ : OrderedDomain θ) (center : ℝ) :
    (∑ j, a j * θ j) =
      ((CandidateInput.gapCap : ℝ) * (∑ j, a j * (j.val : ℝ)) - surplus*center) +
        ∑ i, simplexCoordinates θ i * (surplus * (center - tail a i)) := by
  rw [phase_from_simplex a θ hθ.1]
  have hsum := (simplexCoordinates_spec θ hθ).2
  have ht (i : Anchor) : simplexCoordinates θ i * (surplus * (center - tail a i)) =
      surplus*center * simplexCoordinates θ i - surplus*(simplexCoordinates θ i * tail a i) := by ring
  simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  ring

theorem angleAt_convex_combination (θ ψ : Angle) (a b : ℝ) (hab : a + b = 1) (j : ℕ) :
    angleAt (a • θ + b • ψ) j = a * angleAt θ j + b * angleAt ψ j := by
  by_cases hj : j < 9
  · simp [angleAt, hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simp only [angleAt, dite_eq_right hj]
    rw [← add_mul, hab, one_mul]

theorem gap_convex_combination (θ ψ : Angle) (a b : ℝ) (hab : a + b = 1) (i : Anchor) :
    gap (a • θ + b • ψ) i = a * gap θ i + b * gap ψ i := by
  unfold gap
  rw [angleAt_convex_combination θ ψ a b hab,
    angleAt_convex_combination θ ψ a b hab]
  ring

theorem orderedDomain_convex : Convex ℝ {θ : Angle | OrderedDomain θ} := by
  intro θ hθ ψ hψ a b ha hb hab
  refine ⟨by simp [Pi.add_apply, Pi.smul_apply, hθ.1, hψ.1], ?_⟩
  intro i
  rw [gap_convex_combination θ ψ a b hab]
  constructor
  · exact add_nonneg (mul_nonneg ha (hθ.2 i).1) (mul_nonneg hb (hψ.2 i).1)
  · have h1 := mul_le_mul_of_nonneg_left (hθ.2 i).2 ha
    have h2 := mul_le_mul_of_nonneg_left (hψ.2 i).2 hb
    calc
      _ ≤ a * (CandidateInput.gapCap : ℝ) + b * (CandidateInput.gapCap : ℝ) :=
        add_le_add h1 h2
      _ = _ := by rw [← add_mul, hab, one_mul]

abbrev BernsteinIndex := SimplexBernstein.SimplexIndex Anchor 3

theorem bernstein_index_count : Fintype.card BernsteinIndex = 165 := by
  change Fintype.card (↥((Finset.univ : Finset (Fin 9)).sym 3)) = 165
  rw [Fintype.card_coe]
  simp only [Finset.sym_univ, Finset.card_univ]
  rw [Sym.card_sym_eq_choose]
  norm_num [Nat.choose]

def incident (e : Edge) (v : Node) : ℝ :=
  (if (edges e).1 = v then 1 else 0) - (if (edges e).2 = v then 1 else 0)

def laplacian (w : Edge → ℝ) : Matrix Node Node ℝ :=
  fun v u => ∑ e, w e * incident e v * incident e u

def freeNode (i : Fin 20) : Node := Fin.natAdd 9 i

def freeLaplacian (w : Edge → ℝ) : Matrix (Fin 20) (Fin 20) ℝ :=
  fun i j => laplacian w (freeNode i) (freeNode j)

def boundaryBlock (w : Edge → ℝ) : Matrix (Fin 20) Anchor ℝ :=
  fun i j => laplacian w (freeNode i) (anchorNode j)

def fullResponse (T : Matrix (Fin 20) Anchor ℝ) : Matrix Node Anchor ℝ :=
  fun v j => Fin.addCases (m := 9) (n := 20)
    (fun i => if i = j then 1 else 0) (fun i => T i j) v

def realization (T : Matrix (Fin 20) Anchor ℝ) (θ : Angle) (v : Node) : Point :=
  (∑ j, fullResponse T v j * Real.cos (θ j),
   ∑ j, fullResponse T v j * Real.sin (θ j))

theorem fullResponse_anchor (T : Matrix (Fin 20) Anchor ℝ) (i j : Anchor) :
    fullResponse T (anchorNode i) j = if i = j then 1 else 0 := by
  change fullResponse T (Fin.castAdd 20 i) j = _
  simp [fullResponse]

theorem fullResponse_free (T : Matrix (Fin 20) Anchor ℝ) (i : Fin 20) (j : Anchor) :
    fullResponse T (freeNode i) j = T i j := by simp [fullResponse, freeNode]

theorem realization_anchors (T : Matrix (Fin 20) Anchor ℝ) (θ : Angle) :
    AnchorAgreement (realization T θ) θ := by
  intro i
  simp [realization, fullResponse_anchor, circlePoint]

theorem incident_action (e : Edge) (f : Node → ℝ) :
    (∑ u, incident e u * f u) = f (edges e).1 - f (edges e).2 := by
  simp [incident, sub_mul, ite_mul, Finset.sum_sub_distrib]

theorem laplacian_action (w : Edge → ℝ) (f : Node → ℝ) (v : Node) :
    (∑ u, laplacian w v u * f u) = scalarDivergence
      (fun e => (edges e).1) (fun e => (edges e).2)
      (fun e => w e * (f (edges e).1 - f (edges e).2)) v := by
  simp only [laplacian, Finset.sum_mul]
  rw [Finset.sum_comm]
  have ht (e : Edge) : (∑ u, w e * incident e v * incident e u * f u) =
      incident e v * (w e * (f (edges e).1 - f (edges e).2)) := by
    rw [← incident_action e f, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  simp_rw [ht]
  simp [incident, scalarDivergence, sub_mul, ite_mul, Finset.sum_sub_distrib]

theorem incident_abs_le (e : Edge) (v : Node) : |incident e v| ≤ 1 := by
  unfold incident
  split_ifs <;> norm_num

theorem incident_row_sum (e : Edge) : ∑ v, |incident e v| ≤ 2 := by
  calc
    _ ≤ ∑ v : Node, ((if (edges e).1 = v then (1 : ℝ) else 0) +
        (if (edges e).2 = v then (1 : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro v _
      unfold incident
      split_ifs <;> norm_num
    _ = 2 := by simp [Finset.sum_add_distrib]; norm_num

/-- The factor 90 is twice the actual number of rods, with the node sharing
preserved. It applies to the full Laplacian and hence to both blocks. -/
theorem laplacian_perturbation (w wbar : Edge → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hw : ∀ e, |w e - wbar e| ≤ δ) :
    HarmonicResponse.rowNorm (laplacian w - laplacian wbar) ≤ 90 * δ := by
  apply HarmonicResponse.rowNorm_le _ (by positivity)
  intro v
  have hid (u : Node) : (laplacian w - laplacian wbar) v u =
      ∑ e, (w e - wbar e) * incident e v * incident e u := by
    simp only [laplacian, Matrix.sub_apply, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  simp_rw [hid]
  calc
    _ ≤ ∑ u : Node, ∑ e : Edge, |(w e - wbar e) * incident e v * incident e u| :=
      Finset.sum_le_sum (fun u _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ e : Edge, |w e - wbar e| * |incident e v| * ∑ u : Node, |incident e u| := by
      rw [Finset.sum_comm]
      simp_rw [abs_mul, ← Finset.mul_sum]
    _ ≤ ∑ _e : Edge, δ * 1 * 2 := by
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul (mul_le_mul (hw e) (incident_abs_le e v)
        (abs_nonneg _) hδ) (incident_row_sum e)
        (Finset.sum_nonneg (fun u _ => abs_nonneg _)) (by positivity)
    _ = 90 * δ := by norm_num; ring

theorem freeLaplacian_perturbation (w wbar : Edge → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hw : ∀ e, |w e - wbar e| ≤ δ) :
    HarmonicResponse.rowNorm (freeLaplacian w - freeLaplacian wbar) ≤ 90 * δ := by
  apply HarmonicResponse.rowNorm_le _ (by positivity)
  intro i
  have h := (HarmonicResponse.row_sum_le (laplacian w - laplacian wbar) (freeNode i)).trans
    (laplacian_perturbation w wbar hδ hw)
  rw [Fin.sum_univ_add (a := 9) (b := 20)] at h
  have hn : 0 ≤ ∑ j : Fin 9, |(laplacian w - laplacian wbar) (freeNode i)
      (Fin.castAdd 20 j)| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  change (∑ j : Fin 20, |(laplacian w - laplacian wbar) (freeNode i) (Fin.natAdd 9 j)|) ≤ _
  linarith

theorem boundaryBlock_perturbation (w wbar : Edge → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hw : ∀ e, |w e - wbar e| ≤ δ) :
    HarmonicResponse.rowNorm (boundaryBlock w - boundaryBlock wbar) ≤ 90 * δ := by
  apply HarmonicResponse.rowNorm_le _ (by positivity)
  intro i
  have h := (HarmonicResponse.row_sum_le (laplacian w - laplacian wbar) (freeNode i)).trans
    (laplacian_perturbation w wbar hδ hw)
  rw [Fin.sum_univ_add (a := 9) (b := 20)] at h
  have hn : 0 ≤ ∑ j : Fin 20, |(laplacian w - laplacian wbar) (freeNode i)
      (Fin.natAdd 9 j)| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  change (∑ j : Fin 9, |(laplacian w - laplacian wbar) (freeNode i) (Fin.castAdd 20 j)|) ≤ _
  linarith

theorem response_balance (w : Edge → ℝ) (T : Matrix (Fin 20) Anchor ℝ)
    (hT : freeLaplacian w * T + boundaryBlock w = 0)
    (θ : Angle) (v : Node) (hv : v ∉ anchorSet) :
    balancedAt w (realization T θ) v := by
  have hv9 : 9 ≤ v.val := by simpa [mem_anchorSet_iff] using hv
  let i : Fin 20 := ⟨v.val - 9, by omega⟩
  have hiv : freeNode i = v := by apply Fin.ext; dsimp [freeNode, i]; omega
  have hrow (j : Anchor) : ∑ u, laplacian w v u * fullResponse T u j = 0 := by
    have hj := congrFun (congrFun hT i) j
    rw [← hiv]
    rw [Fin.sum_univ_add (a := 9) (b := 20)
      (fun u => laplacian w (freeNode i) u * fullResponse T u j)]
    simp only [fullResponse, Fin.addCases_left, Fin.addCases_right]
    simpa [Matrix.mul_apply, freeLaplacian, boundaryBlock, freeNode, anchorNode,
      Matrix.add_apply, Matrix.zero_apply, add_comm, Fin.castAdd, Fin.castLE] using hj
  have hcoord (f : Anchor → ℝ) :
      scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
        (fun e => w e * ((∑ j, fullResponse T (edges e).1 j * f j) -
          ∑ j, fullResponse T (edges e).2 j * f j)) v = 0 := by
    rw [← laplacian_action w (fun u => ∑ j, fullResponse T u j * f j) v]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc]
    simp_rw [← Finset.sum_mul, hrow, zero_mul]
    simp
  exact Prod.ext (hcoord (fun j => Real.cos (θ j))) (hcoord (fun j => Real.sin (θ j)))

/-- Construct the actual harmonic response from an approximate inverse and
response. All numerical hypotheses are finite matrix inequalities; the
true weights enter only through the displayed, same-root enclosure.
In particular the proposal is never asserted to solve the true equations. -/
theorem extension_of_finite_response_bounds
    (w wbar : Edge → ℝ) (Y : Matrix (Fin 20) (Fin 20) ℝ)
    (Tbar : Matrix (Fin 20) Anchor ℝ) (δ y resA resT ε : ℝ)
    (hδ : 0 ≤ δ) (hw : ∀ e, |w e - wbar e| ≤ δ)
    (hy : HarmonicResponse.rowNorm Y ≤ y)
    (hresA : HarmonicResponse.rowNorm (1 - Y * freeLaplacian wbar) ≤ resA)
    (hresT : HarmonicResponse.rowNorm
      (freeLaplacian wbar * Tbar + boundaryBlock wbar) ≤ resT)
    (hη : resA + y * (90 * δ) < 1)
    (hbudget : y / (1 - (resA + y * (90 * δ))) *
      (resT + (90 * δ) * HarmonicResponse.rowNorm Tbar + 90 * δ) ≤ ε) :
    ∃ T : Matrix (Fin 20) Anchor ℝ,
      HarmonicResponse.rowNorm (T - Tbar) ≤ ε ∧
      (∀ θ, AnchorAgreement (realization T θ) θ) ∧
      (∀ θ v, v ∉ anchorSet → balancedAt w (realization T θ) v) := by
  have hA := freeLaplacian_perturbation w wbar hδ hw
  have hF := boundaryBlock_perturbation w wbar hδ hw
  have hres := HarmonicResponse.perturbed_inverse_residual
    (freeLaplacian w) (freeLaplacian wbar) Y hresA hy hA
  obtain ⟨hunit, herr⟩ := HarmonicResponse.response_error
    (freeLaplacian w) (freeLaplacian wbar) Y
    (boundaryBlock w) (boundaryBlock wbar) Tbar
    hres hη hy hA hF hresT hbudget
  refine ⟨HarmonicResponse.response (freeLaplacian w) (boundaryBlock w), herr,
    realization_anchors _, ?_⟩
  exact response_balance w _
    (HarmonicResponse.response_equation (freeLaplacian w) (boundaryBlock w) hunit)

theorem actual_graph_binding : edges = CandidateWitness11.graph := by
  funext e
  fin_cases e <;> rfl

theorem incident_integer_binding (e : Edge) (v : Node) :
    incident e v = (CandidateResponse11.incidence e v : ℝ) := by
  simp [incident, CandidateResponse11.incidence, actual_graph_binding]

theorem laplacian_integer_binding (cert : CandidateResponse11.Certificate) (v u : Node) :
    laplacian (CandidateResponse11.weights cert) v u =
      (CandidateResponse11.laplacian cert v u : ℝ) / (CandidateResponse11.q : ℝ) := by
  simp only [laplacian, CandidateResponse11.weights, CandidateResponse11.laplacian,
    incident_integer_binding, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem free_integer_binding (cert : CandidateResponse11.Certificate) :
    freeLaplacian (CandidateResponse11.weights cert) =
      CandidateResponse11.scaled (CandidateResponse11.A cert) CandidateResponse11.q := by
  ext i j
  exact laplacian_integer_binding cert (freeNode i) (freeNode j)

theorem boundary_integer_binding (cert : CandidateResponse11.Certificate) :
    boundaryBlock (CandidateResponse11.weights cert) =
      CandidateResponse11.scaled (CandidateResponse11.F cert) CandidateResponse11.q := by
  ext i j
  simpa [boundaryBlock, CandidateResponse11.scaled, CandidateResponse11.F, anchorNode,
    CandidateResponse11.FFor, CandidateResponse11.laplacian, freeNode, Fin.castAdd, Fin.castLE] using
    laplacian_integer_binding cert (freeNode i) (anchorNode j)

/-- Concrete same-input response bridge. The only root-dependent premise is
the displayed enclosure of the true weights by the fixed dyadic proposal.
The response, balance and uniform row error are conclusions. -/
theorem actual_response_from_check (w : Edge → ℝ)
    (hroot : ∀ e, |w e - CandidateResponse11.weights CandidateResponse11.actual e| ≤ 1 / 10^35)
    (hcheck : CandidateResponse11.checkResponse11 CandidateResponse11.actual = true) :
    ∃ T : Matrix (Fin 20) Anchor ℝ,
      HarmonicResponse.rowNorm
        (T - CandidateResponse11.scaled CandidateResponse11.actual.response CandidateResponse11.q)
        ≤ 1 / 10^20 ∧
      (∀ θ, AnchorAgreement (realization T θ) θ) ∧
      (∀ θ v, v ∉ anchorSet → balancedAt w (realization T θ) v) := by
  obtain ⟨hY, hA, hT, hprob⟩ := CandidateResponse11.bounds_of_check hcheck
  rw [← free_integer_binding] at hA hT
  rw [← boundary_integer_binding] at hT
  apply extension_of_finite_response_bounds w
    (CandidateResponse11.weights CandidateResponse11.actual)
    (CandidateResponse11.scaled CandidateResponse11.actual.inverse CandidateResponse11.q)
    (CandidateResponse11.scaled CandidateResponse11.actual.response CandidateResponse11.q)
    (1/10^35) (10^6) (1/10^25) (1/10^30) (1/10^20)
    (by norm_num) hroot hY hA hT (by norm_num)
  have hbound := mul_le_mul_of_nonneg_left hprob (by norm_num : (0 : ℝ) ≤ 90 * (1/10^35))
  have hp : (0 : ℝ) ≤ (10^6) / (1 - (1/10^25 + (10^6)*(90*(1/10^35)))) := by norm_num
  calc
    _ ≤ (10^6) / (1 - (1/10^25 + (10^6)*(90*(1/10^35)))) *
        (1/10^30 + 90*(1/10^35) + 90*(1/10^35)) :=
      mul_le_mul_of_nonneg_left (by linarith) hp
    _ ≤ 1/10^20 := by norm_num

def rationalResponse (cert : CandidateResponse11.Certificate) : Node → Anchor → ℚ :=
  fun v j => Fin.addCases (m := 9) (n := 20)
    (fun i => if i = j then 1 else 0)
    (fun i => (cert.response i j : ℚ) / (CandidateResponse11.q : ℚ)) v

theorem rationalResponse_cast (cert : CandidateResponse11.Certificate) (v : Node) (j : Anchor) :
    (rationalResponse cert v j : ℝ) =
      fullResponse (CandidateResponse11.scaled cert.response CandidateResponse11.q) v j := by
  refine Fin.addCases (m := 9) (n := 20) (fun i => ?_) (fun i => ?_) v
  · simp [rationalResponse, fullResponse, apply_ite]
  · simp [rationalResponse, fullResponse, CandidateResponse11.scaled]

def proposalWeights (e : Edge) : ℚ :=
  (CandidateResponse11.actual.weights e : ℚ) / (CandidateResponse11.q : ℚ)

def proposalDifference (e : Edge) (i : Anchor) : ℚ :=
  rationalResponse CandidateResponse11.actual (edges e).1 i -
    rationalResponse CandidateResponse11.actual (edges e).2 i

def proposalSquaredRadius : ℚ :=
  (CandidateWitness11.target : ℚ) / (CandidateResponse11.q : ℚ)

/-- The complete finite tensor definition of the proposed Fourier map.
Canonicalization merges opposite modes with a proved cosine identity. This
definition is a semantic specification, not an efficient runtime generator. -/
def proposalCoefficients : HarmonicFourier.Frequency 9 →₀ ℚ :=
  HarmonicFourier.coefficients proposalWeights proposalDifference
    proposalSquaredRadius CandidateInput.varianceCoefficient

/-- On the actual shared 45-rod proposal, the exact rational coefficients
represent the nonconstant quadratic/quartic part of the strengthened
function. No coefficient-representation premise is left to a caller. -/
theorem proposal_coefficients_sound (θ : Angle) :
    HarmonicFourier.evaluateCoefficients proposalCoefficients θ =
      (1 - 2 * varianceCoefficient) * weightedEnergy edges
        (CandidateResponse11.weights CandidateResponse11.actual)
        (realization (CandidateResponse11.scaled CandidateResponse11.actual.response CandidateResponse11.q) θ) +
      varianceCoefficient / (proposalSquaredRadius : ℝ) *
        (∑ e : Edge, CandidateResponse11.weights CandidateResponse11.actual e *
          (sqDist
            (realization (CandidateResponse11.scaled CandidateResponse11.actual.response CandidateResponse11.q) θ (edges e).1)
            (realization (CandidateResponse11.scaled CandidateResponse11.actual.response CandidateResponse11.q) θ (edges e).2))^2) := by
  let T := CandidateResponse11.scaled CandidateResponse11.actual.response CandidateResponse11.q
  have hw (e : Edge) : (proposalWeights e : ℝ) =
      CandidateResponse11.weights CandidateResponse11.actual e := by
    simp [proposalWeights, CandidateResponse11.weights]
  have hD (e : Edge) : (fun i : Anchor => (proposalDifference e i : ℝ)) =
      HarmonicFourier.difference edges (fullResponse T) e := by
    funext i
    simp [proposalDifference, HarmonicFourier.difference, rationalResponse_cast, T]
  have hpoint : HarmonicFourier.realization (fullResponse T) θ = realization T θ := rfl
  have hrod (e : Edge) : sqDist (realization T θ (edges e).1) (realization T θ (edges e).2) =
      HarmonicFourier.quadratic (fun i => (proposalDifference e i : ℝ)) θ := by
    rw [hD e]
    simpa only [hpoint] using HarmonicFourier.rod_quadratic edges (fullResponse T) θ e
  have h := HarmonicFourier.coefficients_sound proposalWeights proposalDifference
    proposalSquaredRadius CandidateInput.varianceCoefficient θ
  change HarmonicFourier.evaluateCoefficients proposalCoefficients θ = _
  simpa only [proposalCoefficients, hw, varianceCoefficient, weightedEnergy, hrod,
    HarmonicFourier.quadratic_sq, T] using h

end
end DiskCovering.N11.CandidateSemantics11
