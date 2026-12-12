module

public import DiskCovering.N11.Lower.Candidate.SixthModel
public import DiskCovering.N11.Lower.Candidate.SixthIntervals
public import DiskCovering.N11.Lower.Candidate.BridgeContracts

@[expose] public section

/-!
End-to-end adapter from the new finite checker to the ACTUAL proposal
domain theorem. It uses the c=1/6 patch overlay and the shared generic files.

The theorem accepts only `checkSixth11 cert = true`. No actual Hessian,
whole-domain cosine envelope, response identity, angle decomposition,
positivity or rod bound is smuggled into the finite certificate.

No symmetry or unordered-pair multiplicity theorem is used: all ordered
81 pairs select a checked Gram row from the 45-row data.
-/

namespace DiskCovering.N11.Lower.Candidate.CandidateSixthSound11

open scoped BigOperators
open DiskCovering.N11.Lower.Candidate.CandidateSemantics11 DiskCovering.N11.Lower.Candidate.CandidatePerturbation11
open DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11 DiskCovering.N11.Lower.Candidate.CandidateSixthPhase11 DiskCovering.N11.Lower.Candidate.CandidateSixthIntervals11
open DiskCovering.N11.Lower.Candidate.CandidateSixthModel11 DiskCovering.N11.Lower.Candidate.CandidateBridgeContracts11
noncomputable section

theorem check_parts (cert : Certificate) (hc : checkSixth11 cert = true) :
    checkParameters = true ∧ checkRawBindingInt cert = true ∧ checkTrig cert = true ∧
    checkPhase cert = true ∧ checkModeLowers cert = true ∧
    checkGrams cert = true ∧ checkRods cert = true := by
  simpa only [checkSixth11, Bool.and_eq_true, and_assoc] using hc

def finiteLower (cert : Certificate) (m : Mode) (i j : Anchor) : ℚ :=
  modeLower cert ((cert.pairRef.get i).get j) m

theorem coefficient_lower (cert : Certificate) (hg : checkGrams cert = true)
    (i j : Anchor) (h : Fin 8 → ℝ) :
    (1/10000 : ℝ)*(∑ d, h d^2) ≤
      ∑ m : Mode, (finiteLower cert m i j : ℝ)*
        (∑ d : Fin 8, (frequency cert m d.succ : ℝ)*h d)^2 := by
  let p := (cert.pairRef.get i).get j
  unfold checkGrams at hg
  have hg' := (of_decide_eq_true hg) p
  have hgram := Energy.Analytic.QuadraticCosine.rational_gram_lower
    (lowerMatrix cert p) gamma (gram cert p) hg' h
  have hquad := Energy.Analytic.QuadraticCosine.coefficientMatrix_quadratic
    (fun (m : Mode) (d : Fin 8) => (frequency cert m d.succ : ℚ))
    (finiteLower cert) i j h
  have hmatrix : Energy.Analytic.QuadraticCosine.coefficientMatrix
      (fun (m : Mode) (d : Fin 8) => (frequency cert m d.succ : ℚ))
      (finiteLower cert) i j = lowerMatrix cert p := by
    funext u v
    rfl
  rw [hmatrix] at hquad
  rw [hquad] at hgram
  norm_num only [gamma, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_intCast] at hgram
  exact hgram

theorem proposal_curvature (cert : Certificate)
    (hb : checkRawBinding cert = true) (ht : checkTrig cert = true)
    (hp : checkPhase cert = true) (hl : checkModeLowers cert = true)
    (hg : checkGrams cert = true) (θ : Angle) (hθ : OrderedDomain θ)
    (h : Fin 8 → ℝ) :
    (1/10000 : ℝ)*(∑ i, h i^2) ≤
      Energy.Simplex.SimplexBernstein.quadraticForm (hessian proposalRawCoefficients θ) h := by
  obtain ⟨hx,hs⟩ := simplexCoordinates_spec θ hθ
  have he := Energy.Analytic.QuadraticCosine.quadratic_lower
    (fun (m : Mode) (d : Fin 8) => (frequency cert m d.succ : ℝ))
    (fun m => -(cert.coefficient.get m : ℝ))
    (center cert) (DiskCovering.N11.Lower.Candidate.CandidateSixthPhase11.radius cert) (vertex cert)
    (fun m i j => (finiteLower cert m i j : ℝ)) (1/10000)
    (simplexCoordinates θ) h hx hs
    (vertex_abs_le cert hp)
    (fun m i j => mode_lower cert ht hp hl m i j)
    (fun i j => coefficient_lower cert hg i j h)
  simp_rw [← phase_identity cert hp _ θ hθ] at he
  rw [← mergedHessian_binding cert hb θ h]
  exact he

theorem proposal_rods (cert : Certificate)
    (hb : checkRawBinding cert = true) (ht : checkTrig cert = true)
    (hp : checkPhase cert = true) (hr : checkRods cert = true)
    (θ : Angle) (hθ : OrderedDomain θ) (e : Edge) :
    sqDist (realization proposalResponse θ (edges e).1)
      (realization proposalResponse θ (edges e).2) ≤
        rodSquaredFactor*(proposalSquaredRadius : ℝ)-1/1000 := by
  obtain ⟨hx,hs⟩ := simplexCoordinates_spec θ hθ
  have he := Energy.Analytic.QuadraticCosine.affine_scalar_upper
    (fun k : RodMode => ((cert.rodCoefficient.get k).get e : ℝ))
    (fun k => center cert (cert.rodMode.get k))
    (fun k => DiskCovering.N11.Lower.Candidate.CandidateSixthPhase11.radius cert (cert.rodMode.get k))
    (fun k => vertex cert (cert.rodMode.get k))
    (2*(proposalSquaredRadius : ℝ)-1/1000) (simplexCoordinates θ) hx hs
    (fun k i => vertex_abs_le cert hp (cert.rodMode.get k) i)
    (fun i => rod_vertex_limit cert ht hp hr e i)
  simp_rw [← phase_identity cert hp _ θ hθ] at he
  rw [← mergedRod_binding cert hb θ e]
  norm_num only [rodSquaredFactor, DiskCovering.N11.Lower.Candidate.CandidateInput.rodSquaredFactor] at *
  exact he

/-- The continuous bridge requested by the new task division. The sole
input is a finite Boolean check over the actual Witness11-bound table.
The actual-table equation itself remains a separate finite execution gate.
-/
theorem checkSixth11_sound (cert : Certificate) (hc : checkSixth11 cert = true) :
    ProposalDomainBounds := by
  obtain ⟨_,hbi,ht,hp,hl,hg,hr⟩ := check_parts cert hc
  have hb := DiskCovering.N11.Lower.Candidate.CandidateSixthRawInteger11.checkRawBindingInt_sound cert hbi
  exact ⟨proposal_curvature cert hb ht hp hl hg, proposal_rods cert hb ht hp hr⟩


end
end DiskCovering.N11.Lower.Candidate.CandidateSixthSound11
