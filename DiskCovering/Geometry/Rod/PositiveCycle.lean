module

public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
public import DiskCovering.Geometry.Rod.AngularHolonomy

@[expose] public section

namespace DiskCovering.Geometry.Rod.FiniteDirectedCycles
open FiniteComplex.FiniteDirectedCycles (Balanced SimpleCycle balanced_sdiff exists_simpleCycle)
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators
noncomputable section

/-- The positive-weight variant retains a positive cycle, not merely one
whose weight is nonzero.  Removing a nonpositive cycle preserves positivity.
-/
theorem exists_positive_weight_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (w : V → V → ℝ)
    (hbal : Balanced E) (hsum : 0 < ∑ e ∈ E, w e.1 e.2) :
    ∃ c : SimpleCycle E, 0 < ∑ i : Fin c.length,
      w (c.vertex i) (c.vertex (finRotate c.length i)) := by
  classical
  revert hbal hsum
  induction E using Finset.strongInduction with
  | H E ih =>
    intro hbal hsum
    have hne : E.Nonempty := by
      by_contra he
      have hz : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      rw [hz] at hsum
      simp at hsum
    obtain ⟨c⟩ := exists_simpleCycle hbal hne
    by_cases hc : 0 < ∑ i : Fin c.length,
        w (c.vertex i) (c.vertex (finRotate c.length i))
    · exact ⟨c, hc⟩
    · have hnonpos : (∑ e ∈ c.edges, w e.1 e.2) ≤ 0 := by
        rw [FiniteComplex.FiniteDirectedCycles.SimpleCycle.edges, Finset.sum_image c.edge_map_injective.injOn]
        exact le_of_not_gt hc
      have hsum' : 0 < ∑ e ∈ E \ c.edges, w e.1 e.2 := by
        rw [Finset.sum_sdiff_eq_sub c.edges_subset]
        linarith
      obtain ⟨c', hc'⟩ := ih (E \ c.edges)
        (Finset.sdiff_ssubset c.edges_subset c.edges_nonempty)
        (balanced_sdiff hbal c.balanced c.edges_subset) hsum'
      exact ⟨⟨c'.length, c'.length_pos, c'.vertex, c'.vertex_injective,
        fun i => (Finset.mem_sdiff.mp (c'.edge_mem i)).1⟩, hc'⟩

end
end DiskCovering.Geometry.Rod.FiniteDirectedCycles

namespace DiskCovering.Geometry.Rod.PositiveCycle
open DiskCovering.Geometry.Basic (cross length)

open Basic.VectorAngle DiskCovering.Geometry.Rod.AngularHolonomy FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

def total (u : ℕ → Point) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, angle (u i) (u (i + 1))

theorem angle_sum_ge_two_pi {k : ℕ} (hk : 0 < k) (u : ℕ → Point) (hclose : u k = u 0)
    (hcross : ∀ i, i < k → 0 < cross (u i) (u (i + 1))) :
    2 * Real.pi ≤ total u k := by
  let v : Fin k → Point := fun i => u i.val
  have hnext (i : Fin k) : v (finRotate k i) = u (i.val + 1) := by
    dsimp [v]
    rw [finRotate_val]
    by_cases hlast : i.val + 1 = k
    · rw [hlast, Nat.mod_self, hclose]
    · have hlt : i.val + 1 < k := by omega
      rw [Nat.mod_eq_of_lt hlt]
  have hv (i : Fin k) : 0 < length (v i) :=
    (lengths_pos_of_cross_pos (hcross i.val i.isLt)).1
  have hc (i : Fin k) : 0 < cross (v i) (v (finRotate k i)) := by
    rw [hnext i]
    exact hcross i.val i.isLt
  have hzero (i : Fin k) (hz : cross (v i) (v (finRotate k i)) = 0) :
      angle (v i) (v (finRotate k i)) = 0 :=
    False.elim ((hc i).ne' hz)
  have hsigned (i : Fin k) : signedAngle (v i) (v (finRotate k i)) =
      angle (u i.val) (u (i.val + 1)) := by
    rw [signedAngle_of_pos (hc i), hnext i]
  have hsum : (∑ i : Fin k, signedAngle (v i) (v (finRotate k i))) = total u k := by
    simp_rw [hsigned]
    exact Fin.sum_univ_eq_sum_range (fun i => angle (u i) (u (i + 1))) k
  have hpos : 0 < ∑ i : Fin k, signedAngle (v i) (v (finRotate k i)) := by
    let zero : Fin k := ⟨0, hk⟩
    exact Finset.sum_pos
      (fun i _ => by rw [signedAngle_of_pos (hc i)]; exact (angle_pos_lt_pi_of_cross_pos (hc i)).1)
      ⟨zero, Finset.mem_univ zero⟩
  have hle := two_pi_le_of_positive_angular_sum v hv hzero hpos
  rwa [hsum] at hle

end
end DiskCovering.Geometry.Rod.PositiveCycle
