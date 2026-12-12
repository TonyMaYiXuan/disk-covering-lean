module

public import DiskCovering.N21.Lower.Candidate.StressNormalization
public import DiskCovering.Energy.Graph.GraphEnergy
public import DiskCovering.Energy.Graph.RodBudget

@[expose] public section

/-! Normalization and energy of the same 68 physical rods. -/

namespace DiskCovering.N21.Lower.Candidate.Stress
open Energy.Graph (weightedEnergy weighted_rod_budget)

open scoped BigOperators
open Root

private theorem sqDist_reverse (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

/-- The actual finite role bijection and the two generic face sums reduce the
normalization to the original fifteen r-stationarity terms. -/
theorem normalization_identity (z : Vector) :
    (∑ k : Fin 68, (weightExpr k).eval z) + (stationarity 20).eval z = 1 := by
  classical
  rw [weight_sum_by_roles, stationarity_eval]
  simp_rw [triangle_weights_sum, boundary_weights_sum]
  rw [role_totals_eq]
  have h := constraint_totals_cancel z
  linarith

theorem weight_sum : ∑ k : Fin 68, weight k = 1 := by
  have hs := congrFun exactRoot_system (35 : Fin 36)
  have hs' : (stationarity 20).eval exactRoot = 0 := by
    simpa [system, equations] using hs
  have hn := normalization_identity exactRoot
  simpa only [weight, hs', add_zero] using hn

noncomputable def rootRealization : Fin 47 → Point :=
  DiskCovering.N21.Lower.Candidate.Bridge.realization centers Root.Upper.anchor Root.Upper.witness

theorem root_rod_contact (k : Fin 68) :
    sqDist (rootRealization (DiskCovering.N21.Lower.Candidate.Data.rod k).1)
      (rootRealization (DiskCovering.N21.Lower.Candidate.Data.rod k).2) = radius ^ 2 := by
  have hinc := DiskCovering.N21.Lower.Candidate.Data.rod_incidence k
  by_cases h : (DiskCovering.N21.Lower.Candidate.Data.rodEndpoint k).val < 13
  · rw [dite_eq_left h] at hinc
    obtain ⟨s, hs⟩ := hinc
    have hb := Root.Upper.root_boundary_contact ⟨(DiskCovering.N21.Lower.Candidate.Data.rodEndpoint k).val, h⟩
    have hb' : sqDist (centers (DiskCovering.N21.Lower.Candidate.Data.boundaryPair ⟨(DiskCovering.N21.Lower.Candidate.Data.rodEndpoint k).val, h⟩ s))
        (Root.Upper.anchor ⟨(DiskCovering.N21.Lower.Candidate.Data.rodEndpoint k).val, h⟩) = radius ^ 2 := by
      rw [root_label_binding.2]
      fin_cases s
      · rw [sqDist_reverse]
        exact hb.2.1
      · rw [sqDist_reverse]
        exact hb.2.2
    simpa only [rootRealization, DiskCovering.N21.Lower.Candidate.Data.rod, DiskCovering.N21.Lower.Candidate.Data.endpointNode, dite_eq_left h,
      DiskCovering.N21.Lower.Candidate.Bridge.realization_center, DiskCovering.N21.Lower.Candidate.Bridge.realization_anchor, ← hs] using hb'
  · rw [dite_eq_right h] at hinc
    obtain ⟨s, hs⟩ := hinc
    have hb := Root.Upper.root_triangle_contact
      ⟨(DiskCovering.N21.Lower.Candidate.Data.rodEndpoint k).val - 13, by omega⟩ s
    rw [← root_label_binding.1] at hb
    have hb' : sqDist (centers (DiskCovering.N21.Lower.Candidate.Data.activeFace
        ⟨(DiskCovering.N21.Lower.Candidate.Data.rodEndpoint k).val - 13, by omega⟩ s))
        (Root.Upper.witness ⟨(DiskCovering.N21.Lower.Candidate.Data.rodEndpoint k).val - 13, by omega⟩) = radius ^ 2 := by
      rw [sqDist_reverse]
      exact hb
    simpa only [rootRealization, DiskCovering.N21.Lower.Candidate.Data.rod, DiskCovering.N21.Lower.Candidate.Data.endpointNode, dite_eq_right h,
      DiskCovering.N21.Lower.Candidate.Bridge.realization_center, DiskCovering.N21.Lower.Candidate.Bridge.realization_witness, ← hs] using hb'

theorem root_energy : weightedEnergy DiskCovering.N21.Lower.Candidate.Data.rod weight rootRealization = radius ^ 2 := by
  unfold weightedEnergy
  simp_rw [root_rod_contact]
  rw [← Finset.sum_mul, weight_sum, one_mul]

/-- The stress upper bound already applies to every physical realization of
the 68 rods; it has no symmetry or root-coordinate premise on the competitor. -/
theorem competitor_energy_le (z : Fin 47 → Point) (ρ : ℝ)
    (hrod : ∀ k : Fin 68, sqDist (z (DiskCovering.N21.Lower.Candidate.Data.rod k).1) (z (DiskCovering.N21.Lower.Candidate.Data.rod k).2) ≤ ρ ^ 2) :
    weightedEnergy DiskCovering.N21.Lower.Candidate.Data.rod weight z ≤ ρ ^ 2 := by
  have h := weighted_rod_budget weight
    (fun k => sqDist (z (DiskCovering.N21.Lower.Candidate.Data.rod k).1) (z (DiskCovering.N21.Lower.Candidate.Data.rod k).2)) (fun _ => 1)
    (ρ ^ 2) (fun k => (weight_positive k).le) (fun k => by simpa using hrod k)
  simpa only [weightedEnergy, mul_one, weight_sum] using h

end DiskCovering.N21.Lower.Candidate.Stress
