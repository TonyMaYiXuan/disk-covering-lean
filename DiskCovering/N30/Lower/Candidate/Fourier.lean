module

public import DiskCovering.N30.Lower.Candidate.Response
public import DiskCovering.Energy.Harmonic.HarmonicRawPolynomial

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Stress
open Root (radius radius_pos)
open Energy.Harmonic (targetVarianceGap)

open Upper DiskCovering.Exact.Interval DiskCovering.Exact.Matrix.HarmonicResponse Energy.Harmonic.HarmonicTensorBounds
open scoped BigOperators

noncomputable section

def full (T : Matrix Free Anchor ℝ) (v : Node) (j : Anchor) : ℝ :=
  if hv : v.val < 54 then T ⟨v.val,hv⟩ j else if v.val = 54+j.val then 1 else 0

def actualD := Energy.Harmonic.HarmonicFourier.difference rod (full trueResponse)
def proposalD := Energy.Harmonic.HarmonicFourier.difference rod (full (lift Tq))

theorem nodeResponse_error (v : Node) :
    mass (full trueResponse v-full (lift Tq) v) ≤ 3/10^18 := by
  by_cases hv : v.val < 54
  · simpa only [mass,Pi.sub_apply,full,dite_eq_left hv,Matrix.sub_apply] using
      (row_sum_le (trueResponse-lift Tq) ⟨v.val,hv⟩).trans grounded_response.2
  · norm_num [mass, full, hv]

theorem proposed_node_mass (v : Node) : mass (full (lift Tq) v) ≤ 1 := by
  by_cases hv : v.val < 54
  · have h := proposal_checks.2.1 ⟨v.val,hv⟩
    simp only [mass,full,dite_eq_left hv,lift]
    exact_mod_cast h
  · let k : Anchor := ⟨v.val-54, by omega⟩
    have hbranch (j : Anchor) : v.val = 54+j.val ↔ k=j := by
      change v.val = 54+j.val ↔ (⟨v.val-54, _⟩ : Anchor)=j
      rw [Fin.ext_iff]
      change v.val = 54 + j.val ↔ v.val - 54 = j.val
      omega
    simp [mass,full,hv,hbranch,apply_ite]

theorem responseDifferences (e : Rod) :
    mass (proposalD e) ≤ 2 ∧ mass (actualD e-proposalD e) ≤ 2*(3/10^18) ∧ mass (actualD e) ≤ 3 := by
  let a := (rod e).1
  let b := (rod e).2
  have hb : mass (proposalD e) ≤ 2 :=
    (mass_sub_le (full (lift Tq) a) (full (lift Tq) b)).trans
      (by linarith [proposed_node_mass a,proposed_node_mass b])
  have hid : actualD e-proposalD e =
      (full trueResponse a-full (lift Tq) a)-(full trueResponse b-full (lift Tq) b) := by
    funext i
    dsimp [actualD,proposalD,Energy.Harmonic.HarmonicFourier.difference,a,b]
    ring
  have hd : mass (actualD e-proposalD e) ≤ 2*(3/10^18) := by
    rw [hid]
    exact (mass_sub_le _ _).trans (by linarith [nodeResponse_error a,nodeResponse_error b])
  exact ⟨hb,hd,(mass_le_mass_sub_add (actualD e) (proposalD e)).trans (by linarith)⟩

def coefficients (w : Rod → ℝ) (D : Rod → Anchor → ℝ) (s : ℝ) :
    Energy.Harmonic.HarmonicFourier.RawMode 16 → ℝ :=
  Sum.elim ((7/10 : ℝ) • quadraticMoment w D) (((3/20 : ℝ)/s) • quarticMoment w D)

open Energy.Harmonic.HarmonicFourier in
theorem raw_value (w : Rod → ℝ) (D : Rod → Anchor → ℝ) (target : ℝ) (θ : Anchor → ℝ) :
    Energy.Analytic.CosinePolynomial.evaluate rawFrequencyReal (coefficients w D target) θ =
      (7/10 : ℝ) * (∑ e, w e * Energy.Harmonic.HarmonicFourier.quadratic (D e) θ) +
        ((3/20 : ℝ)/target) * (∑ e, w e * Energy.Harmonic.HarmonicFourier.quartic (D e) θ) := by
  unfold Energy.Analytic.CosinePolynomial.evaluate
  rw [Fintype.sum_sum_type]
  simp only [coefficients, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
    smul_eq_mul, raw_phase_pair, raw_phase_fourth, mul_assoc, ← Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply congrArg ((7/10 : ℝ) * ·)
    rw [quadraticMoment, weighted_pairing]
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    simp [Energy.Harmonic.HarmonicTensorBounds.quadratic, tensor,Energy.Harmonic.HarmonicFourier.quadratic,Fintype.sum_prod_type]
  · apply congrArg (((3/20 : ℝ)/target) * ·)
    rw [quarticMoment, weighted_pairing]
    apply Finset.sum_congr rfl
    intro e _
    apply congrArg (w e * ·)
    simp only [Energy.Harmonic.HarmonicTensorBounds.quartic,Energy.Harmonic.HarmonicTensorBounds.quadratic,tensor,
      Fintype.sum_prod_type,Energy.Harmonic.HarmonicFourier.quartic]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

def exactCoeffs := coefficients rootWeight actualD (radius^2)
def proposedCoeffs := coefficients (fun e => (wBar e : ℝ)) proposalD (proposedSquare : ℝ)

theorem variance_fourier (θ : Anchor → ℝ) :
    targetVarianceGap rod rootWeight (Energy.Harmonic.HarmonicFourier.realization (full trueResponse) θ) radius (3/20) =
    Energy.Analytic.CosinePolynomial.evaluate Energy.Harmonic.HarmonicFourier.rawFrequencyReal exactCoeffs θ +
      ((3/20:ℝ)-1)*radius^2 := by
  rw [Energy.Harmonic.HarmonicFourier.targetVariance_expansion _ _ _ _ _ _ radius_pos.ne' rootWeight_sum,exactCoeffs,raw_value]
  norm_num [actualD]

end
end DiskCovering.N30.Lower.Candidate.Stress
