module

public import DiskCovering.N12.Lower.Candidate.Hessian
public import DiskCovering.N12.Lower.Candidate.Stationarity
public import DiskCovering.N12.Root.SameRoot

@[expose] public section

/-! Full angular-domain lower bound for the actual candidate stress graph.
This combines the actual KKT equations, actual interval/Gram data and the
proved Schur semantics.  It has no certificate-validity or convexity premise. -/

namespace DiskCovering.N12.Lower.Candidate
open Root (KKT Params RootBox kktRoot kktRoot_equations kktRoot_in_box kktRoot_radius radius)
open Energy.Graph (weightedEnergy weightedEnergy_le)
open Energy.Analytic.CosinePolynomial

theorem candidate_lower (x : Params) (hk : KKT x) (hx : RootBox x)
    (g : Fin 9 → ℝ) (hg : Admissible g) :
    (x 0)^2 ≤ reducedEnergy x g := by
  rw [← reducedEnergy_at_candidate x hk hx]
  exact actual_domain_minimum x hx g hg
    (candidate_first_zero x hk hx (fun k => g k-candidateGaps x k))

theorem candidate_graph_lower (x : Params) (hk : KKT x) (hx : RootBox x)
    (g : Fin 9 → ℝ) (hg : Admissible g) (p : Fin 27 → Point)
    (harcs : ∀ e, sqDist (p (Fin.castAdd 18 (pairIndices e).1))
      (p (Fin.castAdd 18 (pairIndices e).2)) =
      2*(1-Real.cos (phase (fun k => (frequency e k : ℝ)) g))) :
    (x 0)^2 ≤ weightedEnergy stressEdges (stressWeight x) p :=
  (candidate_lower x hk hx g hg).trans
    (reducedEnergy_le_weightedEnergy x hx g p harcs)

theorem candidate_rod_lower (x : Params) (hk : KKT x) (hx : RootBox x)
    (g : Fin 9 → ℝ) (hg : Admissible g) (p : Fin 27 → Point) (s : ℝ)
    (harcs : ∀ e, sqDist (p (Fin.castAdd 18 (pairIndices e).1))
      (p (Fin.castAdd 18 (pairIndices e).2)) =
      2*(1-Real.cos (phase (fun k => (frequency e k : ℝ)) g)))
    (hrods : ∀ e, sqDist (p (stressEdges e).1) (p (stressEdges e).2) ≤ s^2) :
    (x 0)^2 ≤ s^2 := by
  apply (candidate_graph_lower x hk hx g hg p harcs).trans
  exact weightedEnergy_le stressEdges (stressWeight x) p (s^2)
    (fun e => (stressWeight_positive x hx e).le) (stressWeight_sum x hk) hrods

/-- Public actual-root instance: no KKT, box or certificate premise remains. -/
theorem radius_sq_le_reducedEnergy (g : Fin 9 → ℝ) (hg : Admissible g) :
    radius^2 ≤ reducedEnergy kktRoot g := by
  simpa only [kktRoot_radius] using
    candidate_lower kktRoot kktRoot_equations kktRoot_in_box g hg

theorem radius_sq_le_candidate_graph (g : Fin 9 → ℝ) (hg : Admissible g)
    (p : Fin 27 → Point)
    (harcs : ∀ e, sqDist (p (Fin.castAdd 18 (pairIndices e).1))
      (p (Fin.castAdd 18 (pairIndices e).2)) =
      2*(1-Real.cos (phase (fun k => (frequency e k : ℝ)) g))) :
    radius^2 ≤ weightedEnergy stressEdges (stressWeight kktRoot) p := by
  simpa only [kktRoot_radius] using
    candidate_graph_lower kktRoot kktRoot_equations kktRoot_in_box g hg p harcs

theorem radius_sq_le_candidate_rods (g : Fin 9 → ℝ) (hg : Admissible g)
    (p : Fin 27 → Point) (s : ℝ)
    (harcs : ∀ e, sqDist (p (Fin.castAdd 18 (pairIndices e).1))
      (p (Fin.castAdd 18 (pairIndices e).2)) =
      2*(1-Real.cos (phase (fun k => (frequency e k : ℝ)) g)))
    (hrods : ∀ e, sqDist (p (stressEdges e).1) (p (stressEdges e).2) ≤ s^2) :
    radius^2 ≤ s^2 := by
  simpa only [kktRoot_radius] using
    candidate_rod_lower kktRoot kktRoot_equations kktRoot_in_box g hg p s harcs hrods

end DiskCovering.N12.Lower.Candidate
