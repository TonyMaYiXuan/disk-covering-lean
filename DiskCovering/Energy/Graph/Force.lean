module

public import DiskCovering.Geometry.Basic.Plane

@[expose] public section

namespace DiskCovering.Energy.Graph
open Geometry.Basic (cap_force_lower dot dot_le_length_mul length length_nonneg vsmul vsub)
open scoped BigOperators

def scalarDivergence {E V : Type*} [Fintype E] [DecidableEq V]
    (source target : E → V) (force : E → ℝ) (v : V) : ℝ :=
  (∑ e, if source e = v then force e else 0) -
    ∑ e, if target e = v then force e else 0

def divergence {E V : Type*} [Fintype E] [DecidableEq V]
    (source target : E → V) (force : E → Point) (v : V) : Point :=
  (scalarDivergence source target (fun e => (force e).1) v,
    scalarDivergence source target (fun e => (force e).2) v)

theorem sum_scalarDivergence_mul {E V : Type*}
    [Fintype E] [Fintype V] [DecidableEq V]
    (source target : E → V) (force : E → ℝ) (z : V → ℝ) :
    ∑ v, scalarDivergence source target force v * z v =
      ∑ e, force e * (z (source e) - z (target e)) := by
  calc
    _ = (∑ v, ∑ e, if source e = v then force e * z v else 0) -
        (∑ v, ∑ e, if target e = v then force e * z v else 0) := by
      simp only [scalarDivergence, sub_mul, Finset.sum_sub_distrib,
        Finset.sum_mul, ite_mul, zero_mul]
    _ = (∑ e, ∑ v, if source e = v then force e * z v else 0) -
        (∑ e, ∑ v, if target e = v then force e * z v else 0) := by
      congr 1 <;> apply Finset.sum_comm
    _ = (∑ e, force e * z (source e)) - (∑ e, force e * z (target e)) := by
      simp
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      ring

/-- Discrete integration by parts, for arbitrary finite directed graphs. -/
theorem force_work_identity {E V : Type*}
    [Fintype E] [Fintype V] [DecidableEq V]
    (source target : E → V) (force : E → Point) (z : V → Point) :
    ∑ v, dot (divergence source target force v) (z v) =
      ∑ e, dot (force e) (vsub (z (source e)) (z (target e))) := by
  simp only [dot, divergence, vsub, Finset.sum_add_distrib]
  rw [sum_scalarDivergence_mul, sum_scalarDivergence_mul]

theorem force_work_upper {E V : Type*}
    [Fintype E] [Fintype V] [DecidableEq V]
    (source target : E → V) (force : E → Point) (z : V → Point) {r : ℝ}
    (hrods : ∀ e, length (vsub (z (source e)) (z (target e))) ≤ r) :
    ∑ v, dot (divergence source target force v) (z v) ≤
      r * ∑ e, length (force e) := by
  rw [force_work_identity, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  calc
    dot (force e) (vsub (z (source e)) (z (target e))) ≤
        length (force e) * length (vsub (z (source e)) (z (target e))) :=
      dot_le_length_mul _ _
    _ ≤ length (force e) * r :=
      mul_le_mul_of_nonneg_left (hrods e) (length_nonneg _)
    _ = r * length (force e) := mul_comm _ _

/-- A force separator rules out the entire set on which its lower bounds hold.
No optimizer, root computation, or program success flag is an assumption. -/
theorem force_separator_excludes {E V : Type*}
    [Fintype E] [Fintype V] [DecidableEq V]
    (source target : E → V) (force : E → Point) (z : V → Point)
    (lower : V → ℝ) {r : ℝ}
    (hrods : ∀ e, length (vsub (z (source e)) (z (target e))) ≤ r)
    (hlower : ∀ v, lower v ≤ dot (divergence source target force v) (z v))
    (hgap : r * ∑ e, length (force e) < ∑ v, lower v) : False := by
  have hw := force_work_upper source target force z hrods
  have hl : (∑ v, lower v) ≤ ∑ v, dot (divergence source target force v) (z v) :=
    Finset.sum_le_sum (fun v _ => hlower v)
  exact (not_lt_of_ge (hl.trans hw)) hgap

noncomputable def capLower {V : Type*} [DecidableEq V] (base : V) (anchors : Finset V)
    (net : V → Point) (lam : V → ℝ) (normal : V → Point) (offset : V → ℝ)
    (v : V) : ℝ :=
  if v = base then (net base).1 else
  if v ∈ anchors then lam v * offset v - length (vsub (vsmul (lam v) (normal v)) (net v))
  else 0

/-- The full geometric force inequality, including free-node balance and the
fixed first anchor. It applies to every realization satisfying the cap bounds. -/
theorem force_cap_inequality {E V : Type*}
    [Fintype E] [Fintype V] [DecidableEq V]
    (source target : E → V) (force : E → Point) (z : V → Point)
    (base : V) (anchors : Finset V) (lam : V → ℝ)
    (normal : V → Point) (offset : V → ℝ) {r : ℝ}
    (hrods : ∀ e, length (vsub (z (source e)) (z (target e))) ≤ r)
    (hbase : z base = (1, 0))
    (hfree : ∀ v, v ∉ anchors → divergence source target force v = (0, 0))
    (hunit : ∀ v ∈ anchors, length (z v) = 1)
    (hlam : ∀ v ∈ anchors, 0 ≤ lam v)
    (hcap : ∀ v ∈ anchors, offset v ≤ dot (normal v) (z v)) :
    (∑ v, capLower base anchors (divergence source target force) lam normal offset v) ≤
      r * ∑ e, length (force e) := by
  have hl v : capLower base anchors (divergence source target force) lam normal offset v ≤
      dot (divergence source target force v) (z v) := by
    by_cases hb : v = base
    · subst v
      simp [capLower, hbase, dot]
    · by_cases ha : v ∈ anchors
      · simpa [capLower, hb, ha] using cap_force_lower (hlam v ha) (hunit v ha) (hcap v ha)
      · simp [capLower, hb, ha, hfree v ha, dot]
  exact (Finset.sum_le_sum (fun v _ => hl v)).trans
    (force_work_upper source target force z hrods)

end DiskCovering.Energy.Graph
