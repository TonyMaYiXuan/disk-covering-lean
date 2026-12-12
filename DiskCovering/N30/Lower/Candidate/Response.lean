module

public import DiskCovering.N30.Lower.Candidate.Normalization
public import DiskCovering.Energy.Harmonic.RationalHarmonicCertificate
meta import DiskCovering.N30.Lower.Candidate.Normalization
meta import DiskCovering.Energy.Harmonic.RationalHarmonicCertificate

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Stress

open scoped BigOperators Matrix
open DiskCovering.Exact.Matrix.HarmonicResponse

abbrev Free := Fin 54
abbrev Anchor := Fin 16

/-- Put the anchors first, matching the shared Dirichlet response API. -/
def anchorFirst (v : Node) : Fin (16+54) :=
  if h : 54 ≤ v.val then ⟨v.val-54, by omega⟩ else ⟨16+v.val, by omega⟩

def graph (e : Rod) : Fin (16+54) × Fin (16+54) :=
  (anchorFirst (rod e).1,anchorFirst (rod e).2)

def inverseNumerators : Array Int := inverseCode.decode.getD #[]
theorem inverse_decoded : inverseCode.decode.isSome = true ∧ inverseNumerators.size = 54*54 := by
  native_decide

def Yq : Matrix Free Free ℚ := fun i j => (inverseNumerators.getD (54*i.val+j.val) 0 : ℚ)/2^60
def Tq : Matrix Free Anchor ℚ := fun i j => (proposal.getD (104+16*i.val+j.val) 0 : ℚ)/2^80
def barrierQ (i : Free) : ℚ := (proposal.getD (968+i.val) 0 : ℚ)
def proposedSquare : ℚ := (proposal.getD 1022 0 : ℚ)/2^80

def freeTable := DiskCovering.Exact.Certificate.FiniteTable.materialize (fun i j => Energy.Harmonic.DirichletResponse.freeLaplacian (a:=16) (f:=54) graph wBar i j)
def anchorTable := DiskCovering.Exact.Certificate.FiniteTable.materialize (fun i j => Energy.Harmonic.DirichletResponse.boundaryBlock (a:=16) (f:=54) graph wBar i j)
def Aq : Matrix Free Free ℚ := freeTable.get
def Fq : Matrix Free Anchor ℚ := anchorTable.get

def RowBound {m n : Nat} (mtrx : Matrix (Fin m) (Fin n) ℚ) (b : ℚ) : Prop :=
  ∀ i, ∑ j, |mtrx i j| ≤ b

instance {m n : Nat} (a : Matrix (Fin m) (Fin n) ℚ) (b : ℚ) : Decidable (RowBound a b) := by
  unfold RowBound
  infer_instance

theorem proposal_checks :
    RowBound Yq 1518 ∧ RowBound Tq 1 ∧ RowBound (1-Yq*Aq) (1/10^10) ∧
    RowBound (Aq*Tq+Fq) (1/10^22) ∧ (∀ i, 1 < (Aq *ᵥ barrierQ) i ∧ barrierQ i ≤ 1518) := by
  native_decide

noncomputable def lift {m n : Nat} (a : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (a i j : ℝ)

theorem lift_bound {m n : Nat} (a : Matrix (Fin m) (Fin n) ℚ) {b : ℚ}
    (hb : 0 ≤ b) (h : RowBound a b) : rowNorm (lift a) ≤ (b : ℝ) := by
  apply rowNorm_le _ (by exact_mod_cast hb)
  intro i
  change ∑ j, |(a i j : ℝ)| ≤ (b : ℝ)
  exact_mod_cast h i

theorem Aq_lift : lift Aq = Energy.Harmonic.DirichletResponse.freeLaplacian (a:=16) (f:=54)
    graph (fun e => (wBar e : ℝ)) := by
  funext i j
  unfold lift Aq freeTable
  rw [DiskCovering.Exact.Certificate.FiniteTable.materialize_get]
  simp only [Energy.Harmonic.DirichletResponse.freeLaplacian, Energy.Harmonic.DirichletResponse.laplacian_ratCast, Matrix.map_apply]

theorem Fq_lift : lift Fq = Energy.Harmonic.DirichletResponse.boundaryBlock (a:=16) (f:=54)
    graph (fun e => (wBar e : ℝ)) := by
  funext i j
  unfold lift Fq anchorTable
  rw [DiskCovering.Exact.Certificate.FiniteTable.materialize_get]
  simp only [Energy.Harmonic.DirichletResponse.boundaryBlock, Energy.Harmonic.DirichletResponse.laplacian_ratCast, Matrix.map_apply]

noncomputable def trueA := Energy.Harmonic.DirichletResponse.freeLaplacian (a:=16) (f:=54) graph rootWeight
noncomputable def trueF := Energy.Harmonic.DirichletResponse.boundaryBlock (a:=16) (f:=54) graph rootWeight
noncomputable def trueResponse := response trueA trueF

theorem grounded_response : IsUnit trueA ∧ rowNorm (trueResponse-lift Tq) ≤ 3/10^18 := by
  obtain ⟨hYq,hTq,hIq,hRq,_⟩ := proposal_checks
  have hY : rowNorm (lift Yq) ≤ 1518 := by exact_mod_cast lift_bound Yq (by norm_num) hYq
  have hT : rowNorm (lift Tq) ≤ 1 := by exact_mod_cast lift_bound Tq (by norm_num) hTq
  have hI : rowNorm (1-(lift Yq)*(lift Aq)) ≤ 1/10^10 := by
    have hi := lift_bound (1-Yq*Aq) (by norm_num) hIq
    have he : lift (1-Yq*Aq) = 1-(lift Yq)*(lift Aq) := by
      ext i j
      simp [lift,Matrix.mul_apply,Matrix.one_apply,apply_ite]
    rw [he] at hi
    push_cast at hi
    exact hi
  have hR : rowNorm ((lift Aq)*(lift Tq)+lift Fq) ≤ 1/10^22 := by
    have hr := lift_bound (Aq*Tq+Fq) (by norm_num) hRq
    have he : lift (Aq*Tq+Fq) = (lift Aq)*(lift Tq)+lift Fq := by
      ext i j
      simp [lift,Matrix.mul_apply]
    rw [he] at hr
    push_cast at hr
    exact hr
  have hA : rowNorm (trueA-lift Aq) ≤ 208/2^78 := by
    rw [Aq_lift]
    simpa only [trueA,Fintype.card_fin,Nat.cast_ofNat] using
      (show rowNorm (trueA-Energy.Harmonic.DirichletResponse.freeLaplacian (a:=16) (f:=54) graph
        (fun e => (wBar e : ℝ))) ≤ 208/2^78 by
        have h := Energy.Harmonic.DirichletResponse.freeLaplacian_perturbation (a:=16) (f:=54)
          graph rootWeight (fun e => (wBar e : ℝ)) (by positivity : 0 ≤ (1:ℝ)/2^78) rootWeight_error
        norm_num [trueA] at h ⊢
        exact h)
  have hF : rowNorm (trueF-lift Fq) ≤ 208/2^78 := by
    rw [Fq_lift]
    have h := Energy.Harmonic.DirichletResponse.boundaryBlock_perturbation (a:=16) (f:=54)
      graph rootWeight (fun e => (wBar e : ℝ)) (by positivity : 0 ≤ (1:ℝ)/2^78) rootWeight_error
    norm_num [trueF] at h ⊢
    exact h
  have hinv := perturbed_inverse_residual trueA (lift Aq) (lift Yq) hI hY hA
  exact response_error trueA (lift Aq) (lift Yq) trueF (lift Fq) (lift Tq) hinv
    (by norm_num) hY hA hF hR (by norm_num at hT ⊢; linarith)

theorem true_response_equation : trueA * trueResponse + trueF = 0 :=
  response_equation trueA trueF grounded_response.1

end DiskCovering.N30.Lower.Candidate.Stress
