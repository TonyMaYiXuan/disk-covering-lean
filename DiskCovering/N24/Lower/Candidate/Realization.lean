module

public import DiskCovering.N24.Lower.Candidate.Network
public import DiskCovering.N24.Lower.Candidate.GapChart

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate
open Geometry.Basic (length vsub)
open scoped BigOperators
noncomputable section

/-- Consecutive contacts share the very same center vertex at every incident rod.
The boundary path may have zero gaps. -/
structure Physical (ρ : ℝ) where
  turn : ℕ → ℝ
  period : turn 15 = turn 0 + 2*Real.pi
  gap_nonneg : ∀ i : Anchor, 0 ≤ turn (i.val+1)-turn i.val
  gap_bound : ∀ i : Anchor, turn (i.val+1)-turn i.val ≤ 2*Real.arcsin ρ
  nodes : Vertex → Point
  anchor : ∀ i : Anchor, nodes (Fin.castAdd 43 i) =
    (Real.cos (turn i.val), Real.sin (turn i.val))
  rods : ∀ e, length (vsub (nodes (edges e).1) (nodes (edges e).2)) ≤ ρ

def Physical.gaps {ρ : ℝ} (z : Physical ρ) (i : Anchor) : ℝ :=
  z.turn (i.val+1)-z.turn i.val

theorem Physical.lift_eq {ρ : ℝ} (z : Physical ρ) (i : Anchor) :
    GapChart.lift (z.turn 0) z.gaps i = z.turn i.val := by
  rw [show z.gaps = (fun j : Anchor => z.turn (j.val+1)-z.turn j.val) from rfl,
    GapChart.lift_differences]
  ring

theorem Physical.simplex {ρ : ℝ} (z : Physical ρ) (h : ρ ≤ 245301651/1000000000) :
    ∃ x : Anchor → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧
      ∀ i, z.gaps i = GapChart.cap - GapChart.deficit * x i := by
  apply GapChart.simplex_coordinates
  · exact fun i => (z.gap_bound i).trans (GapChart.angular_upper h)
  · exact GapChart.sum_of_angleLift z.turn z.period

end
end DiskCovering.N24.Lower.Candidate
