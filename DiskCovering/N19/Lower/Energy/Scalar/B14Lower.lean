module

public import DiskCovering.N19.Lower.Energy.Scalar.B14Finite
public import DiskCovering.N19.Lower.Energy.Scalar.RawSupport

@[expose] public section

/-!
Whole-family B14 exclusion.  The actual inner-core cover supplies an
origin-covering cycle node; its predecessor and successor edges are distinct.
Their original support witnesses give J, the other edges give F, and the
actual responsibility sum contradicts positive winding.  No triangulation
or candidate symmetry is assumed beyond RawCircle and the stated counts.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.B14Lower
open Root (radius)
open DiskCovering.Geometry.Basic (length)

open Classification.Model DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators
noncomputable section

theorem exclude
    (hconc : ConcaveOn ℝ (Set.Icc 0 A) F)
    {ρ : ℝ} (raw : RawCircle ρ)
    (hB : raw.B = 14) (hI : raw.I = 5) (hk : raw.k = 5)
    (hK : raw.supportCount = 5) : False := by
  classical
  obtain ⟨j, hj⟩ := DiskCovering.N19.Lower.Energy.Scalar.RawSupport.origin_cycle_node raw (hk.trans hI.symm)
  obtain ⟨p, hp⟩ := DiskCovering.N19.Lower.Energy.Scalar.RawSupport.next_surjective raw j
  have hne : j ≠ p := by
    intro he
    exact DiskCovering.N19.Lower.Energy.Scalar.RawSupport.next_ne raw p (hp.trans he)
  have hprev : length (raw.cycleNode (raw.next p)) ≤ radius := by
    rw [hp]
    exact hj
  let a : Fin raw.k → ℝ := fun t => raw.arc (raw.supportOwner t)
  let cap : Fin raw.k → ℝ := fun t =>
    viewShare (raw.cycleNode t) (raw.cycleNode (raw.next t))
  apply DiskCovering.N19.Lower.Energy.Scalar.B14Finite.exclude_five_edges a cap j p hne
    (by simpa only [Fintype.card_fin] using hk)
    (DiskCovering.N19.Lower.Energy.Scalar.B14Finite.selected_resource raw hB hk hK) (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.one_le_edge_sum raw)
  · intro t
    exact (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.edge_F raw t).trans
      (DiskCovering.N19.Lower.Energy.Scalar.B14Analytic.F_line hconc (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner t)))
  · have h := DiskCovering.N19.Lower.Energy.Scalar.RawSupport.edge_J raw j (Or.inl hj)
    exact h.2.trans (DiskCovering.N19.Lower.Energy.Scalar.B14Analytic.J_line hconc
      ⟨DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner j), h.1⟩)
  · have h := DiskCovering.N19.Lower.Energy.Scalar.RawSupport.edge_J raw p (Or.inr hprev)
    exact h.2.trans (DiskCovering.N19.Lower.Energy.Scalar.B14Analytic.J_line hconc
      ⟨DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner p), h.1⟩)

end
end DiskCovering.N19.Lower.Energy.Scalar.B14Lower
