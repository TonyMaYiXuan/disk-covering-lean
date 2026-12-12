module

public import DiskCovering.N29.Lower.Candidate.FlowRootBudget
public import DiskCovering.N29.Lower.Residual.Candidate

@[expose] public section

/-! The physical receiver placement uses radian gaps. The normalization here
feeds those same 17 gaps and all 106 actual rods into the rooted sharp budget. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot
open scoped BigOperators
open DiskCovering.N29.Lower.Candidate.FlowVariance
noncomputable section

def competitorTurns {n : ℕ} {d : Fin n → Point} {r : ℝ}
    (P : Residual.Receiver.CandidatePlacement d r) (i : Anchor) := P.gap i/(2*Real.pi)

theorem placement_angle {n : ℕ} {d : Fin n → Point} {r : ℝ}
    (P : Residual.Receiver.CandidatePlacement d r) (i : Anchor) :
    lifted P.base (competitorTurns P) i = Residual.Receiver.absoluteAngle P.base P.gap i := by
  simp only [lifted,Residual.Receiver.absoluteAngle,DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum,competitorTurns]
  congr 1
  have hf (j : Anchor) : (if j.val < i.val then P.gap j/(2*Real.pi) else 0) =
      (if j.val < i.val then P.gap j else 0)/(2*Real.pi) := by split <;> simp_all
  simp_rw [hf]
  rw [← Finset.sum_div]
  field_simp [Real.pi_ne_zero]

theorem placement_radius_le {n : ℕ} {d : Fin n → Point} {r : ℝ}
    (P : Residual.Receiver.CandidatePlacement d r) (hr : 0 ≤ r)
    (hpot : 0 ≤ potential mass (physicalHarmonic (Residual.Receiver.absoluteAngle P.base P.gap)) radius) :
    radius ≤ r := by
  have hpos : 0 < 2*Real.pi := by positivity
  have hθ : lifted P.base (competitorTurns P) = Residual.Receiver.absoluteAngle P.base P.gap :=
    funext (placement_angle P)
  apply radius_le_of_angular_potential (base:=P.base) (g:=competitorTurns P) (z:=P.z)
  · simp only [competitorTurns,← Finset.sum_div,P.anchors_ordered.degree_one,div_self hpos.ne']
  · intro i
    constructor
    · exact div_nonneg (P.anchors_ordered.nonnegative i) hpos.le
    · apply (div_le_iff₀ hpos).mpr
      have hcap : Residual.Receiver00.cap = capQ := by decide +kernel
      simpa only [hcap, mul_comm] using P.anchors_ordered.capped i
  · intro i
    simpa only [hθ, Residual.Receiver.rootHand] using P.angles i
  · exact P.rod_lengths hr
  · simpa only [hθ] using hpot

end
end DiskCovering.N29.Lower.Candidate.FlowRoot
