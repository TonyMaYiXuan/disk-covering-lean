module

public import DiskCovering.N23.Lower.Candidate.Network
public import DiskCovering.Energy.Harmonic.HarmonicReplay
meta import DiskCovering.N23.Lower.Candidate.Network
meta import DiskCovering.Energy.Harmonic.HarmonicReplay

@[expose] public section

/-! Exact rational response of the frozen proposal weights. The rational
proposal is not identified with the true root stress: that identification
would be false. This module provides the checked comparison network and its
continuous energy inequality on the same original 61 physical vertices. -/
namespace DiskCovering.N23.Lower.Candidate.Response
open Energy.Graph (weightedEnergy)
open scoped BigOperators
open DiskCovering.Exact Exact.Certificate DiskCovering.N23.Lower.Candidate.Network

def eliminationOrder : List ℕ := Energy.Harmonic.Exact.HarmonicReplay.faceFirstOrder 23 46

def certificate : Energy.Harmonic.RationalHarmonicCertificate.Certificate 15 46 99 105 :=
  Energy.Harmonic.Exact.HarmonicReplay.propose edges weight pairs eliminationOrder

theorem certificate_edges : certificate.edges = edges := rfl
theorem certificate_pairs : certificate.pairs = pairs := rfl
theorem certificate_weights : certificate.weights = weight := rfl
attribute [local irreducible] Energy.Harmonic.Exact.HarmonicReplay.response in
theorem certificate_response : certificate.response =
    Energy.Harmonic.Exact.HarmonicReplay.response edges weight eliminationOrder := by
  delta certificate Energy.Harmonic.Exact.HarmonicReplay.propose Energy.Harmonic.Exact.HarmonicReplay.fromResponse
  exact Eq.refl (Energy.Harmonic.Exact.HarmonicReplay.response edges weight eliminationOrder)
theorem certificate_eq_propose : certificate =
    Energy.Harmonic.Exact.HarmonicReplay.propose edges weight pairs eliminationOrder := rfl

/-- The computation is materialized by the shared `propose_eq_cached` rule.
The equality states exactly which public cached proposal is being consumed. -/
theorem certificate_eq_cached :
    certificate = Energy.Harmonic.Exact.HarmonicReplay.proposeCached edges weight pairs eliminationOrder :=
  (Energy.Harmonic.Exact.HarmonicReplay.proposeCached_eq_propose edges weight pairs eliminationOrder).symm

attribute [irreducible] certificate

/-- This finite gate is a local Lean obligation; no external PASS flag is used. -/
theorem checked : Energy.Harmonic.RationalHarmonicCertificate.check certificate = true := by
  rw [certificate_eq_cached]
  native_decide

/-- Full rational harmonic equation for the original proposal. -/
theorem balance :
    Energy.Harmonic.DirichletResponse.freeLaplacian edges weight *
      Energy.Harmonic.Exact.HarmonicReplay.response edges weight eliminationOrder +
      Energy.Harmonic.DirichletResponse.boundaryBlock edges weight = 0 := by
  apply Energy.Harmonic.Exact.HarmonicReplay.checked_balance edges weight pairs eliminationOrder
  simpa only [Energy.Harmonic.Exact.HarmonicReplay.check, ← certificate_eq_propose] using checked

theorem boundary_energy_le (θ : Anchor → ℝ) (z : Vertex → Point) (s : ℝ)
    (hboundary : ∀ i, z (rawAnchor i) = (Real.cos (θ i), Real.sin (θ i)))
    (hrods : ∀ e, sqDist (z (rawEdge e).1) (z (rawEdge e).2) ≤ s) :
    weightedEnergy pairs (fun p => (certificate.coefficients p : ℝ))
      (fun i => (Real.cos (θ i), Real.sin (θ i))) ≤ s := by
  rw [← certificate_pairs]
  apply Energy.Harmonic.RationalHarmonicCertificate.sound certificate checked θ
    (fun v => z (toOriginal v)) s
  · intro i
    exact (congrArg z (original_anchor i)).trans (hboundary i)
  · intro e
    rw [certificate_edges]
    simpa only [edges, to_from] using hrods e

end DiskCovering.N23.Lower.Candidate.Response
