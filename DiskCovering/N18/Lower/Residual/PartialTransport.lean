module

public import DiskCovering.Energy.Graph.Force

@[expose] public section

namespace DiskCovering.N18.Lower.Residual.Forest
open Energy.Graph (divergence force_work_identity)
open Geometry.Basic (dot dot_le_length_mul length length_nonneg sqNorm vsub)
open scoped BigOperators

theorem length_vsub_comm (p q : Point) : length (vsub p q) = length (vsub q p) := by
  unfold length sqNorm vsub
  congr 1
  ring

/-- Zero-force rods need no geometric realization.  This is the essential
distinction between the partial-force transports and whole-graph isomorphisms. -/
theorem force_work_upper_on_support {E V : Type*}
    [Fintype E] [Fintype V] [DecidableEq V]
    (source target : E → V) (force : E → Point) (z : V → Point) {r : ℝ}
    (hrods : ∀ e, force e ≠ (0, 0) →
      length (vsub (z (source e)) (z (target e))) ≤ r) :
    (∑ v, dot (divergence source target force v) (z v)) ≤
      r * ∑ e, length (force e) := by
  rw [force_work_identity, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  by_cases hz : force e = (0, 0)
  · simp [hz, dot, length, sqNorm]
  · calc
      dot (force e) (vsub (z (source e)) (z (target e))) ≤
          length (force e) * length (vsub (z (source e)) (z (target e))) :=
        dot_le_length_mul _ _
      _ ≤ length (force e) * r :=
        mul_le_mul_of_nonneg_left (hrods e hz) (length_nonneg _)
      _ = r * length (force e) := mul_comm _ _

theorem force_separator_excludes_on_support {E V : Type*}
    [Fintype E] [Fintype V] [DecidableEq V]
    (source target : E → V) (force : E → Point) (z : V → Point)
    (lower : V → ℝ) {r : ℝ}
    (hrods : ∀ e, force e ≠ (0, 0) →
      length (vsub (z (source e)) (z (target e))) ≤ r)
    (hlower : ∀ v, lower v ≤ dot (divergence source target force v) (z v))
    (hgap : r * ∑ e, length (force e) < ∑ v, lower v) : False := by
  have hw := force_work_upper_on_support source target force z hrods
  have hl : (∑ v, lower v) ≤ ∑ v, dot (divergence source target force v) (z v) :=
    Finset.sum_le_sum (fun v _ => hlower v)
  exact (not_lt_of_ge (hl.trans hw)) hgap

/-- A supported source edge maps to an actual target edge, with either
orientation.  The same `vertex` is used at *all* leaves of a transported tree. -/
structure PartialRodMap {E V F W : Type*}
    (source target : E → V) (source' target' : F → W) (active : E → Prop) where
  vertex : V → W
  edge : {e // active e} → F
  endpoints : ∀ e : {e // active e},
    (source' (edge e) = vertex (source e.val) ∧
      target' (edge e) = vertex (target e.val)) ∨
    (source' (edge e) = vertex (target e.val) ∧
      target' (edge e) = vertex (source e.val))

theorem PartialRodMap.pullback {E V F W : Type*}
    {source target : E → V} {source' target' : F → W} {active : E → Prop}
    (m : PartialRodMap source target source' target' active)
    (z : W → Point) {r : ℝ}
    (hrods : ∀ f, length (vsub (z (source' f)) (z (target' f))) ≤ r) :
    ∀ e, active e →
      length (vsub (z (m.vertex (source e))) (z (m.vertex (target e)))) ≤ r := by
  intro e he
  have h := hrods (m.edge ⟨e, he⟩)
  rcases m.endpoints ⟨e, he⟩ with hh | hh
  · simpa only [hh.1, hh.2] using h
  · rw [hh.1, hh.2, length_vsub_comm] at h
    exact h

/-- The active set may be the union of nonzero supports of every DUAL leaf.
Unused witnesses are unrestricted; every used face keeps one common witness. -/
theorem PartialRodMap.leaf_force_bound {E V F W : Type*}
    [Fintype E] [Fintype V] [DecidableEq V]
    {source target : E → V} {source' target' : F → W} {active : E → Prop}
    (m : PartialRodMap source target source' target' active)
    (force : E → Point) (supported : ∀ e, force e ≠ (0, 0) → active e)
    (z : W → Point) {r : ℝ}
    (hrods : ∀ f, length (vsub (z (source' f)) (z (target' f))) ≤ r) :
    (∑ v, dot (divergence source target force v) (z (m.vertex v))) ≤
      r * ∑ e, length (force e) := by
  apply force_work_upper_on_support source target force (fun v => z (m.vertex v))
  intro e he
  exact m.pullback z hrods e (supported e he)

end DiskCovering.N18.Lower.Residual.Forest
