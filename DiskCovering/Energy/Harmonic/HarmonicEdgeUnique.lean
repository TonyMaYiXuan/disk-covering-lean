module

public import DiskCovering.Energy.Graph.GraphEnergy

@[expose] public section

/-! Edge-vector uniqueness for positive-weight harmonic extensions. -/

namespace DiskCovering.Energy.Harmonic
open DiskCovering.Energy.Graph (divergence weightedEnergy weightedEnergy_expansion weightedEnergy_le_of_harmonic weightedEnergy_nonneg weightedForce)
open Geometry.Basic (dot vsub)
open scoped BigOperators

/-- Two positive-weight harmonic extensions of the same boundary have the
same vector on every edge. This is the uniqueness needed for contact and
stress identities; no matrix inverse or graph-connectivity premise is
needed to compare the edge vectors themselves. -/
theorem harmonic_edge_difference_unique
    {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ) (a z : V → Point)
    (anchors : Finset V)
    (hw : ∀ e, 0 < w e)
    (hanchors : ∀ v ∈ anchors, a v = z v)
    (ha : ∀ v ∉ anchors, divergence (fun e => (edges e).1)
      (fun e => (edges e).2) (weightedForce edges w a) v = (0,0))
    (hz : ∀ v ∉ anchors, divergence (fun e => (edges e).1)
      (fun e => (edges e).2) (weightedForce edges w z) v = (0,0))
    (e : E) :
    vsub (a (edges e).1) (a (edges e).2) =
      vsub (z (edges e).1) (z (edges e).2) := by
  have hw0 : ∀ e, 0 ≤ w e := fun e => (hw e).le
  have hza := weightedEnergy_le_of_harmonic edges w z a anchors hw0
    (fun v hv => (hanchors v hv).symm) hz
  have hex := weightedEnergy_expansion edges w a z
  have hlinear :
      ∑ v, dot (divergence (fun e => (edges e).1)
        (fun e => (edges e).2) (weightedForce edges w a) v)
        (vsub (z v) (a v)) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : v ∈ anchors
    · rw [hanchors v hv]
      simp [vsub, dot]
    · rw [ha v hv]
      simp [dot]
  rw [hlinear] at hex
  have herr : weightedEnergy edges w (fun v => vsub (z v) (a v)) = 0 := by
    have hn := weightedEnergy_nonneg edges w (fun v => vsub (z v) (a v)) hw0
    linarith
  have hdist (k : E) :
      0 ≤ sqDist (vsub (z (edges k).1) (a (edges k).1))
        (vsub (z (edges k).2) (a (edges k).2)) := by
    unfold sqDist
    positivity
  have hsingle := Finset.single_le_sum
    (fun k (_ : k ∈ (Finset.univ : Finset E)) => mul_nonneg (hw0 k) (hdist k))
    (Finset.mem_univ e)
  change w e * sqDist (vsub (z (edges e).1) (a (edges e).1))
      (vsub (z (edges e).2) (a (edges e).2)) ≤
      weightedEnergy edges w (fun v => vsub (z v) (a v)) at hsingle
  rw [herr] at hsingle
  have he : sqDist (vsub (z (edges e).1) (a (edges e).1))
      (vsub (z (edges e).2) (a (edges e).2)) = 0 := by
    have hprod := le_antisymm hsingle (mul_nonneg (hw0 e) (hdist e))
    exact (mul_eq_zero.mp hprod).resolve_left (hw e).ne'
  simp only [sqDist, vsub] at he
  have hx : ((z (edges e).1).1-(a (edges e).1).1) -
      ((z (edges e).2).1-(a (edges e).2).1) = 0 := by
    apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg (((z (edges e).1).2-(a (edges e).1).2) -
      ((z (edges e).2).2-(a (edges e).2).2))]
  have hy : ((z (edges e).1).2-(a (edges e).1).2) -
      ((z (edges e).2).2-(a (edges e).2).2) = 0 := by
    apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg (((z (edges e).1).1-(a (edges e).1).1) -
      ((z (edges e).2).1-(a (edges e).2).1))]
  apply Prod.ext <;> simp only [vsub] <;> linarith

end DiskCovering.Energy.Harmonic
