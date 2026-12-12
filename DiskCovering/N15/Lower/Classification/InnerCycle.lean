module

public import DiskCovering.N15.Lower.Classification.ActualWinding
public import DiskCovering.N15.Lower.Classification.SupportedCycle

@[expose] public section

/-! Quantitative capacity consequences of the existing actual winding cycle.
The winding, face weights, and original-site identity are supplied once by
`ActualWinding`; this adapter does not redeclare those accepted providers. -/
namespace DiskCovering.N15.Lower.Classification
open Geometry.Basic (blend length)
open scoped BigOperators
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Wheel.PolarChordDistance
noncomputable section
namespace ActualBoundaryData
open Geometry.Basic (blend length)
variable {ρ : ℝ} (D : ActualBoundaryData ρ)

/-- All quantitative and discrete consequences are obtained from the actual
strict competitor: fifteen actual sites, a Hamiltonian inner cycle, distinct
real guards, and precisely the five-core or four-core cardinalities. -/
theorem actual_core_cycle (hρ : ρ < radiusMajorant) :
    ∃ c : SimpleCycle D.reducedInnerEdges,
      D.prepared.m = 15 ∧ c.length = D.innerCount ∧
      (guardOwners (D.supportedCycle c).guard).card = c.length ∧
      ((D.boundaryCount = 10 ∧ D.innerCount = 5) ∨
        (D.boundaryCount = 11 ∧ D.innerCount = 4)) ∧
      (∀ θ : ℝ, ∃ i : Fin c.length, ∃ s R : ℝ,
        0 ≤ s ∧ s ≤ 1 ∧ 0 < R ∧
        blend s (D.prepared.center (c.vertex i))
          (D.prepared.center (c.vertex (finRotate c.length i))) = polarPoint R θ) := by
  obtain ⟨c,hweight,hrays⟩ := D.exists_origin_winding_cycle hρ
  obtain ⟨hm,hk,hg,hcases⟩ := D.reducedInnerCycle_counts hρ c hrays
  exact ⟨c,hm,hk,hg,hcases,hrays⟩

/-- The same actual cycle with its nonzero angular weight retained for the
subsequent exclusion of supported chords. -/
theorem actual_core_cycle_with_weight (hρ : ρ < radiusMajorant) :
    ∃ c : SimpleCycle D.reducedInnerEdges,
      D.prepared.m = 15 ∧ c.length = D.innerCount ∧
      (guardOwners (D.supportedCycle c).guard).card = c.length ∧
      ((D.boundaryCount = 10 ∧ D.innerCount = 5) ∨
        (D.boundaryCount = 11 ∧ D.innerCount = 4)) ∧
      (∑ i : Fin c.length,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex i))
        (D.prepared.center (c.vertex (finRotate c.length i)))) ≠ 0 ∧
      (∀ θ : ℝ, ∃ i : Fin c.length, ∃ s R : ℝ,
        0 ≤ s ∧ s ≤ 1 ∧ 0 < R ∧
        blend s (D.prepared.center (c.vertex i))
          (D.prepared.center (c.vertex (finRotate c.length i))) = polarPoint R θ) := by
  obtain ⟨c,hweight,hrays⟩ := D.exists_origin_winding_cycle hρ
  obtain ⟨hm,hk,hg,hcases⟩ := D.reducedInnerCycle_counts hρ c hrays
  exact ⟨c,hm,hk,hg,hcases,hweight,hrays⟩

end ActualBoundaryData

end
end DiskCovering.N15.Lower.Classification
