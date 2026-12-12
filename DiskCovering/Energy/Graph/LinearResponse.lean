module

public import DiskCovering.Energy.Graph.GraphEnergy

@[expose] public section

/-! A finite, explicitly supplied response matrix acts on arbitrary planar
anchor coordinates. Its checked column balances imply exact harmonicity.
No matrix inverse, uniqueness assertion, or symmetry of the anchors is used. -/
namespace DiskCovering.Energy.Graph.LinearResponse
open Geometry.Basic (vsmul vsub)
open scoped BigOperators
noncomputable section

variable {E V A : Type*} [Fintype E] [Fintype A] [DecidableEq V]

def realization (T : V → A → ℝ) (q : A → Point) (v : V) : Point :=
  (∑ j, T v j * (q j).1, ∑ j, T v j * (q j).2)

def columnForce (edges : E → V × V) (w : E → ℝ)
    (T : V → A → ℝ) (j : A) (e : E) : ℝ :=
  w e * (T (edges e).1 j - T (edges e).2 j)

private theorem ite_sum (P : Prop) [Decidable P] (f : A → ℝ) :
    (if P then ∑ j, f j else 0) = ∑ j, if P then f j else 0 := by
  by_cases h : P <;> simp [h]

theorem scalarDivergence_sum (tail head : E → V) (f : A → E → ℝ) (v : V) :
    scalarDivergence tail head (fun e => ∑ j, f j e) v =
      ∑ j, scalarDivergence tail head (f j) v := by
  unfold scalarDivergence
  simp_rw [ite_sum]
  rw [Finset.sum_sub_distrib]
  congr 1 <;> exact Finset.sum_comm

theorem scalarDivergence_mul (tail head : E → V) (f : E → ℝ) (c : ℝ) (v : V) :
    scalarDivergence tail head (fun e => f e*c) v =
      scalarDivergence tail head f v*c := by
  unfold scalarDivergence
  simp only [ite_mul, zero_mul, Finset.sum_mul, sub_mul]

omit [Fintype E] [DecidableEq V] in
theorem force_coordinates (edges : E → V × V) (w : E → ℝ)
    (T : V → A → ℝ) (q : A → Point) (e : E) :
    weightedForce edges w (realization T q) e =
      (∑ j, columnForce edges w T j e*(q j).1,
       ∑ j, columnForce edges w T j e*(q j).2) := by
  apply Prod.ext <;>
    simp only [weightedForce, vsmul, vsub, realization, columnForce,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← sub_mul, mul_assoc]

theorem divergence_eq (edges : E → V × V) (w : E → ℝ)
    (T : V → A → ℝ) (q : A → Point) (v : V) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges w (realization T q)) v =
    (∑ j, scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
        (columnForce edges w T j) v*(q j).1,
     ∑ j, scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
        (columnForce edges w T j) v*(q j).2) := by
  simp only [divergence, force_coordinates, scalarDivergence_sum,
    scalarDivergence_mul]

theorem harmonic (edges : E → V × V) (w : E → ℝ)
    (T : V → A → ℝ) (q : A → Point) (v : V)
    (hbalance : ∀ j, scalarDivergence
      (fun e => (edges e).1) (fun e => (edges e).2)
      (columnForce edges w T j) v = 0) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges w (realization T q)) v = (0,0) := by
  rw [divergence_eq]
  simp only [hbalance, zero_mul, Finset.sum_const_zero]

omit [DecidableEq V] in
theorem anchor (T : V → A → ℝ) (q : A → Point) (v : V) (j : A)
    [DecidableEq A] (hrow : ∀ k, T v k = if k=j then 1 else 0) :
    realization T q v = q j := by
  simp [realization, hrow]

end
end DiskCovering.Energy.Graph.LinearResponse
