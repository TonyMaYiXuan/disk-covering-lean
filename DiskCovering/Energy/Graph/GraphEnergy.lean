module

public import DiskCovering.Energy.Graph.Force

@[expose] public section

namespace DiskCovering.Energy.Graph
open Geometry.Basic (dot vsmul vsub)
open scoped BigOperators

def weightedEnergy {E V : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (z : V → Point) : ℝ :=
  ∑ e, w e*sqDist (z (edges e).1) (z (edges e).2)

def weightedForce {E V : Type*}
    (edges : E → V × V) (w : E → ℝ) (z : V → Point) (e : E) : Point :=
  vsmul (w e) (vsub (z (edges e).1) (z (edges e).2))

/-- Symmetric network encoding of a finite directed edge list.  Each listed
edge contributes its weight in both orientations; loops contribute nothing. -/
def edgeNetwork {E V : Type*} [Fintype E] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ) : V → V → ℝ := fun i j =>
  ∑ e, if (edges e).1 ≠ (edges e).2 then
    (if (edges e).1 = i ∧ (edges e).2 = j then w e else 0) +
    (if (edges e).1 = j ∧ (edges e).2 = i then w e else 0)
  else 0

theorem weightedEnergy_nonneg {E V : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (z : V → Point)
    (hw : ∀ e, 0 ≤ w e) : 0 ≤ weightedEnergy edges w z := by
  apply Finset.sum_nonneg
  intro e _
  apply mul_nonneg (hw e)
  unfold sqDist
  positivity

theorem weightedEnergy_le {E V : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (z : V → Point) (t : ℝ)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hrods : ∀ e, sqDist (z (edges e).1) (z (edges e).2) ≤ t) :
    weightedEnergy edges w z ≤ t := by
  calc
    _ ≤ ∑ e, w e*t :=
      Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hrods e) (hw e))
    _ = t := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Exact quadratic expansion about any realization of any finite graph.
Its linear term is the actual weighted-rod divergence. -/
theorem weightedEnergy_expansion {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ) (a z : V → Point) :
    weightedEnergy edges w z = weightedEnergy edges w a +
      weightedEnergy edges w (fun v => vsub (z v) (a v)) +
      2*∑ v, dot (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges w a) v) (vsub (z v) (a v)) := by
  rw [force_work_identity]
  have ht (e : E) : w e*sqDist (z (edges e).1) (z (edges e).2) =
      w e*sqDist (a (edges e).1) (a (edges e).2) +
      w e*sqDist (vsub (z (edges e).1) (a (edges e).1))
        (vsub (z (edges e).2) (a (edges e).2)) +
      2*dot (weightedForce edges w a e)
        (vsub (vsub (z (edges e).1) (a (edges e).1))
          (vsub (z (edges e).2) (a (edges e).2))) := by
    dsimp [weightedForce, sqDist, dot, vsub, vsmul]
    ring
  unfold weightedEnergy
  simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]

/- A harmonic extension minimizes the weighted graph energy among all
   realizations with the same boundary values.  This is the semantic part of
   a star-mesh certificate; the finite conductance arithmetic stays in the
   external exact input. -/
theorem weightedEnergy_le_of_harmonic
    {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ) (a z : V → Point)
    (anchors : Finset V)
    (hw : ∀ e, 0 ≤ w e)
    (hanchors : ∀ v ∈ anchors, a v = z v)
    (hfree : ∀ v ∉ anchors, divergence (fun e => (edges e).1)
      (fun e => (edges e).2) (weightedForce edges w a) v = (0,0)) :
    weightedEnergy edges w a ≤ weightedEnergy edges w z := by
  rw [weightedEnergy_expansion edges w a z]
  have hlinear :
      ∑ v, dot (divergence (fun e => (edges e).1)
        (fun e => (edges e).2) (weightedForce edges w a) v)
        (vsub (z v) (a v)) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : v ∈ anchors
    · have heq := hanchors v hv
      rw [heq]
      simp [vsub, dot]
    · rw [hfree v hv]
      simp [dot]
  rw [hlinear]
  have hnonneg := weightedEnergy_nonneg edges w
    (fun v => vsub (z v) (a v)) hw
  linarith

/-- Completing the square at a weighted harmonic node. This is the semantic
step behind exact star-mesh elimination; the balances are explicit equalities. -/
theorem star_energy_identity {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (a : ι → Point) (p c : Point) (total : ℝ)
    (hsum : ∑ i ∈ s, w i = total)
    (hx : ∑ i ∈ s, w i*(a i).1 = total*c.1)
    (hy : ∑ i ∈ s, w i*(a i).2 = total*c.2) :
    (∑ i ∈ s, w i*sqDist p (a i)) =
      total*sqDist p c + ∑ i ∈ s, w i*sqDist c (a i) := by
  have ht (i : ι) : w i*sqDist p (a i) = w i*sqDist c (a i) +
      w i*(p.1^2+p.2^2-c.1^2-c.2^2) -
      2*(p.1-c.1)*(w i*(a i).1) - 2*(p.2-c.2)*(w i*(a i).2) := by
    unfold sqDist
    ring
  simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum, hx, hy]
  unfold sqDist
  ring

theorem star_energy_minimum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (a : ι → Point) (p c : Point) (total : ℝ) (ht : 0 ≤ total)
    (hsum : ∑ i ∈ s, w i = total)
    (hx : ∑ i ∈ s, w i*(a i).1 = total*c.1)
    (hy : ∑ i ∈ s, w i*(a i).2 = total*c.2) :
    (∑ i ∈ s, w i*sqDist c (a i)) ≤ ∑ i ∈ s, w i*sqDist p (a i) := by
  rw [star_energy_identity s w a p c total hsum hx hy]
  have hd : 0 ≤ sqDist p c := by unfold sqDist; positivity
  have hp := mul_nonneg ht hd
  linarith

/- The algebraic identity behind star-mesh elimination.  The ordered pair
   sum counts each unordered leaf pair twice, so the factor is `2*total`. -/
theorem weighted_pair_variance_identity {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (a : ι → Point) (c : Point) (total : ℝ)
    (hsum : ∑ i ∈ s, w i = total)
    (hx : ∑ i ∈ s, w i * (a i).1 = total * c.1)
    (hy : ∑ i ∈ s, w i * (a i).2 = total * c.2) :
    ∑ i ∈ s, ∑ j ∈ s,
        w i * w j * sqDist (a i) (a j) =
      2 * total * (∑ i ∈ s, w i * sqDist c (a i)) := by
  have hterm (i j : ι) :
      w i * w j * sqDist (a i) (a j) =
        w i * w j * sqDist c (a i) +
        w i * w j * sqDist c (a j) -
        2 * (w i * (a i).1 - w i * c.1) *
          (w j * (a j).1 - w j * c.1) -
        2 * (w i * (a i).2 - w i * c.2) *
          (w j * (a j).2 - w j * c.2) := by
    unfold sqDist
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  have hxc : ∑ i ∈ s, (w i * (a i).1 - w i * c.1) = 0 := by
    calc
      _ = (∑ i ∈ s, w i * (a i).1) -
          ∑ i ∈ s, w i * c.1 := by
        rw [Finset.sum_sub_distrib]
      _ = 0 := by
        rw [hx, ← Finset.sum_mul, hsum]
        ring
  have hyc : ∑ i ∈ s, (w i * (a i).2 - w i * c.2) = 0 := by
    calc
      _ = (∑ i ∈ s, w i * (a i).2) -
          ∑ i ∈ s, w i * c.2 := by
        rw [Finset.sum_sub_distrib]
      _ = 0 := by
        rw [hy, ← Finset.sum_mul, hsum]
        ring
  simp_rw [hxc, hyc]
  simp only [mul_zero, sub_zero, Finset.sum_const_zero]
  have hfirst :
      ∑ i ∈ s, w i * total * sqDist c (a i) =
        total * (∑ i ∈ s, w i * sqDist c (a i)) := by
    calc
      _ = ∑ i ∈ s, total * (w i * sqDist c (a i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [Finset.mul_sum]
  have hsecond :
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * sqDist c (a j) =
        total * (∑ j ∈ s, w j * sqDist c (a j)) := by
    calc
      _ = ∑ i ∈ s, w i *
          (∑ j ∈ s, w j * sqDist c (a j)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = (∑ i ∈ s, w i) *
          (∑ j ∈ s, w j * sqDist c (a j)) := by
        rw [Finset.sum_mul]
      _ = _ := by rw [hsum]
  rw [hsum]
  rw [hfirst, hsecond]
  ring

/-- For signed weights the exact star-mesh bound still holds when the
total weight is positive. The centroid minimizes the energy because
the quadratic coefficient is the total weight. -/
theorem star_mesh_elimination_signed {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (a : ι → Point) (p c : Point) (total : ℝ)
    (htotal : 0 < total)
    (hsum : ∑ i ∈ s, w i = total)
    (hx : ∑ i ∈ s, w i * (a i).1 = total * c.1)
    (hy : ∑ i ∈ s, w i * (a i).2 = total * c.2) :
    (1 / (2 * total)) *
        (∑ i ∈ s, ∑ j ∈ s,
          w i * w j * sqDist (a i) (a j)) ≤
      ∑ i ∈ s, w i * sqDist p (a i) := by
  calc
    _ = ∑ i ∈ s, w i * sqDist c (a i) := by
      rw [weighted_pair_variance_identity s w a c total hsum hx hy]
      field_simp [ne_of_gt htotal]
    _ ≤ _ := star_energy_minimum s w a p c total htotal.le hsum hx hy

/- A single star can therefore be replaced by the corresponding complete
   graph on its leaves.  The premise says that `c` is the weighted harmonic
   point; no numerical approximation is involved. -/
theorem star_mesh_elimination {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (a : ι → Point) (p c : Point) (total : ℝ)
    (htotal : 0 ≤ total)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = total)
    (hx : ∑ i ∈ s, w i * (a i).1 = total * c.1)
    (hy : ∑ i ∈ s, w i * (a i).2 = total * c.2) :
    (1 / (2 * total)) *
        (∑ i ∈ s, ∑ j ∈ s,
          w i * w j * sqDist (a i) (a j)) ≤
      ∑ i ∈ s, w i * sqDist p (a i) := by
  by_cases ht : total = 0
  · simp [ht]
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (hw i hi) (by unfold sqDist; positivity)
  · have htpos : 0 < total := lt_of_le_of_ne htotal (Ne.symm ht)
    exact star_mesh_elimination_signed s w a p c total htpos hsum hx hy

end DiskCovering.Energy.Graph
