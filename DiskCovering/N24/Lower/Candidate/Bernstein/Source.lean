module

public import DiskCovering.N24.Lower.Candidate.Bernstein.Decode
public import DiskCovering.N24.Lower.Candidate.Bernstein.Perturbation
public import DiskCovering.N24.Lower.Candidate.Bernstein.Data.Block000
public import DiskCovering.N24.Lower.Candidate.Bernstein.Data.Response
meta import DiskCovering.N24.Lower.Candidate.Bernstein.Decode
meta import DiskCovering.N24.Lower.Candidate.Bernstein.Perturbation
meta import DiskCovering.N24.Lower.Candidate.Bernstein.Data.Block000
meta import DiskCovering.N24.Lower.Candidate.Bernstein.Data.Response

import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.Bernstein
open DiskCovering.N24.Lower.Candidate.Bernstein.Data
open scoped BigOperators

def assembled := sourceFromBlocks trigTable scalarModes [
  hessianModes000, hessianModes001, hessianModes002, hessianModes003, hessianModes004, hessianModes005, hessianModes006, hessianModes007, hessianModes008, hessianModes009, hessianModes010, hessianModes011]

def source : Source := assembled.getD ⟨#[],#[],#[]⟩

def decodedProposal := responseProposal.decode.bind proposalFromWords

def emptyProposal : Proposal :=
  ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, 0, fun _ => 0⟩

def proposal : Proposal := decodedProposal.getD emptyProposal

set_option maxRecDepth 12000 in
theorem source_shape : assembled.isSome = true ∧ source.hessian.size=5671 ∧ source.scalar.size=106 ∧
    source.trig.size=108 := by native_decide

theorem proposal_shape : decodedProposal.isSome=true := by native_decide

-- Recompile the consumers of the finite geometry vectors with FastFin.
private def rodAddressAt : Rod → RodAddress := compiledBody% rodAddress

@[local csimp] private theorem rodAddressAt_eq : rodAddress = rodAddressAt := rfl

private def contactAt : Fin 35 → Contact := compiledBody% contacts

@[local csimp] private theorem contactAt_eq : contacts = contactAt := rfl

private def orbitAddressAt : Fin 35 → Fin 18 × Nat := compiledBody% orbitAddress

@[local csimp] private theorem orbitAddressAt_eq : orbitAddress = orbitAddressAt := rfl

private def contactVertexAt : Fin 35 → Vertex := compiledBody% contactVertex

@[local csimp] private theorem contactVertexAt_eq : contactVertex = contactVertexAt := rfl

private def centerExpressionAt : Fin 24 → Root.Expr 42 × Root.Expr 42 := compiledBody% Root.centerExpr

@[local csimp] private theorem centerExpressionAt_eq : Root.centerExpr = centerExpressionAt := rfl

private def centerWithLookup : Fin 24 → DiskCovering.N24.Lower.Candidate.WeightExpr.XY := compiledBody% DiskCovering.N24.Lower.Candidate.WeightExpr.center

@[local csimp] private theorem centerWithLookup_eq : DiskCovering.N24.Lower.Candidate.WeightExpr.center = centerWithLookup := rfl

private def firstShareWithLookup : Contact → WeightExpr := compiledBody% DiskCovering.N24.Lower.Candidate.WeightExpr.firstShare

@[local csimp] private theorem firstShareWithLookup_eq : DiskCovering.N24.Lower.Candidate.WeightExpr.firstShare = firstShareWithLookup := rfl

private def secondShareWithLookup : Contact → WeightExpr := compiledBody% DiskCovering.N24.Lower.Candidate.WeightExpr.secondShare

@[local csimp] private theorem secondShareWithLookup_eq : DiskCovering.N24.Lower.Candidate.WeightExpr.secondShare = secondShareWithLookup := rfl

private def rodWithLookup : Rod → WeightExpr := compiledBody% DiskCovering.N24.Lower.Candidate.WeightExpr.rod

@[local csimp] private theorem rodWithLookup_eq : DiskCovering.N24.Lower.Candidate.WeightExpr.rod = rodWithLookup := rfl

private def edgeAt : Rod → Vertex × Vertex := compiledBody% edges

@[local csimp] private theorem edgeAt_eq : edges = edgeAt := rfl

private def responseRod : Proposal → Rod → Anchor → ℚ := compiledBody% Proposal.rod

@[local csimp] private theorem responseRod_eq : Proposal.rod = responseRod := rfl

private def responseResidual : Proposal → (Vertex → ℚ) → Vertex → Exact.Interval.Bounds := compiledBody% Proposal.residual

@[local csimp] private theorem responseResidual_eq : Proposal.residual = responseResidual := rfl

private def checkRoot : Proposal → Bool := compiledBody% Proposal.rootCheck

@[local csimp] private theorem checkRoot_eq : Proposal.rootCheck = checkRoot := rfl

private def checkModel : Proposal → Bool := compiledBody% Proposal.check

set_option maxRecDepth 12000 in
theorem model_checked : proposal.check=true := by
  change checkModel proposal = true
  native_decide

theorem true_response_bound (a : Anchor) (v : Vertex) :
    |responseColumn a v-(proposal.column a v : ℝ)| ≤ (2000:ℝ)/10^28 :=
  model_response proposal model_checked a v

theorem true_curvature_error (θ h : Anchor → ℝ) :
    |DiskCovering.Energy.Analytic.CosinePolynomial.second DiskCovering.Energy.Harmonic.HarmonicFourier.rawFrequencyReal
      (trueCoefficients criticalWeight exactResponse radius) θ h -
      DiskCovering.Energy.Analytic.CosinePolynomial.second DiskCovering.Energy.Harmonic.HarmonicFourier.rawFrequencyReal (modelCoefficients proposal) θ h| ≤
      (1/10000000)*∑ i, h i^2 := actual_second_error proposal model_checked θ h

end DiskCovering.N24.Lower.Candidate.Bernstein
