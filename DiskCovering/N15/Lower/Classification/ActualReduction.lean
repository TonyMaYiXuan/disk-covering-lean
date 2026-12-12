module

public import DiskCovering.Proof.CaseCover
public import DiskCovering.N15.Lower.Classification.ActualStrictCover
public import DiskCovering.N15.Lower.Classification.ActualWinding

@[expose] public section

/-! The actual target-radius reduction through the first inner cycle.
The remaining numerical capacity estimates and classification are separate. -/
namespace DiskCovering.N15.Lower.Classification
open DiskCovering.Proof (StrictCaseCover)
open Geometry.Basic (blend length)

open Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Wheel.PolarChordDistance
noncomputable section

/-- The existing real boundary reduction retains a cycle on the same
prepared centers and a ray hit in every direction. -/
def WindingCore (ρ : ℝ) (_ : Unit) (D : ActualBoundaryData ρ) : Prop :=
  10 ≤ D.boundaryCount ∧ D.boundaryCount ≤ 12 ∧
    3 ≤ D.innerCount ∧ D.innerCount ≤ 5 ∧ D.boundaryCount + D.innerCount ≤ 15 ∧
    ∃ c : SimpleCycle D.reducedInnerEdges,
      3 ≤ c.length ∧ c.length ≤ D.innerCount ∧
        ∀ θ : ℝ, ∃ i : Fin c.length, ∃ s R : ℝ,
          0 ≤ s ∧ s ≤ 1 ∧ 0 < R ∧
            blend s (D.prepared.center (c.vertex i))
              (D.prepared.center (c.vertex (finRotate c.length i))) = polarPoint R θ

theorem strict_competitor_has_winding_core {centers : Fin 15 → Point} {r : ℝ}
    (hc : covers 15 centers r) (hr : r < radius) :
    ∃ ρ : ℝ, r < ρ ∧ ρ < radius ∧ ∃ D : ActualBoundaryData ρ, WindingCore ρ () D := by
  obtain ⟨ρ, hrρ, hρr, D, hB, _, hI, _, _⟩ := actual_competitor_boundary hc hr
  have hρU : ρ < radiusMajorant := hρr.trans radius_lt_majorant
  obtain ⟨c, _, hrays⟩ := D.exists_origin_winding_cycle hρU
  have hc3 := D.reducedInnerCycle_length_ge_three c
  have hcI := D.reducedInnerCycle_length_le c
  have hbudget := D.actual_count_budget
  have hI3 : 3 ≤ D.innerCount := by omega
  have hB12 : D.boundaryCount ≤ 12 := by omega
  exact ⟨ρ, hrρ, hρr, D, hB, hB12, hI3, hI, hbudget, c, hc3, hcI, hrays⟩

theorem actual_case_cover : StrictCaseCover 15 radius WindingCore := by
  intro c r hc hr
  obtain ⟨ρ, slack, below, D, model⟩ := strict_competitor_has_winding_core hc hr
  exact ⟨ρ, (), D, slack, below, model⟩

end
end DiskCovering.N15.Lower.Classification
