module

public import DiskCovering.N19.Lower.Scalar.B14Finite
public import DiskCovering.N19.Lower.Scalar.RawSupport

@[expose] public section

/-!
Whole-family B14 exclusion.  The actual inner-core cover supplies an
origin-covering cycle node; its predecessor and successor edges are distinct.
Their original support witnesses give J, the other edges give F, and the
actual responsibility sum contradicts positive winding.  No triangulation
or candidate symmetry is assumed beyond RawCircle and the stated counts.
-/

namespace DiskCovering.N19.Scalar.B14Lower

open DiskCovering.N19.Model SupportCapacityGeometry
open scoped BigOperators
noncomputable section

theorem exclude
    (hconc : ConcaveOn ℝ (Set.Icc 0 A) F)
    {ρ : ℝ} (raw : RawCircle ρ)
    (hB : raw.B = 14) (hI : raw.I = 5) (hk : raw.k = 5)
    (hK : raw.supportCount = 5) : False := by
  classical
  obtain ⟨j, hj⟩ := RawSupport.origin_cycle_node raw (hk.trans hI.symm)
  obtain ⟨p, hp⟩ := RawSupport.next_surjective raw j
  have hne : j ≠ p := by
    intro he
    exact RawSupport.next_ne raw p (hp.trans he)
  have hprev : length (raw.cycleNode (raw.next p)) ≤ radius := by
    rw [hp]
    exact hj
  let a : Fin raw.k → ℝ := fun t => raw.arc (raw.supportOwner t)
  let cap : Fin raw.k → ℝ := fun t =>
    viewShare (raw.cycleNode t) (raw.cycleNode (raw.next t))
  apply B14Finite.exclude_five_edges a cap j p hne
    (by simpa only [Fintype.card_fin] using hk)
    (B14Finite.selected_resource raw hB hk hK) (RawSupport.one_le_edge_sum raw)
  · intro t
    exact (RawSupport.edge_F raw t).trans
      (B14Analytic.F_line hconc (StrictBudget.arc_mem raw (raw.supportOwner t)))
  · have h := RawSupport.edge_J raw j (Or.inl hj)
    exact h.2.trans (B14Analytic.J_line hconc
      ⟨StrictBudget.arc_mem raw (raw.supportOwner j), h.1⟩)
  · have h := RawSupport.edge_J raw p (Or.inr hprev)
    exact h.2.trans (B14Analytic.J_line hconc
      ⟨StrictBudget.arc_mem raw (raw.supportOwner p), h.1⟩)

end
end DiskCovering.N19.Scalar.B14Lower
