module

public import DiskCovering.N24.Lower.Candidate.Bernstein.Checker

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.Bernstein
open scoped BigOperators
open DiskCovering.Energy.Analytic.CosinePolynomial
noncomputable section

def vertexGap (j k : Anchor) : ℝ := DiskCovering.N24.Lower.Candidate.GapChart.cap - if k=j then DiskCovering.N24.Lower.Candidate.GapChart.deficit else 0

def vertexAngle (a : ℝ) (j : Anchor) := DiskCovering.N24.Lower.Candidate.GapChart.lift a (vertexGap j)

theorem combine_gap (x : Anchor → ℝ) (hs : ∑ j, x j = 1) (k : Anchor) :
    ∑ j, x j * vertexGap j k = DiskCovering.N24.Lower.Candidate.GapChart.cap - DiskCovering.N24.Lower.Candidate.GapChart.deficit*x k := by
  simp only [vertexGap, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hs, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem combine_angle (a : ℝ) (x : Anchor → ℝ) (hs : ∑ j, x j = 1) (i : Anchor) :
    ∑ j, x j*vertexAngle a j i =
      DiskCovering.N24.Lower.Candidate.GapChart.lift a (fun k => DiskCovering.N24.Lower.Candidate.GapChart.cap-DiskCovering.N24.Lower.Candidate.GapChart.deficit*x k) i := by
  unfold vertexAngle DiskCovering.N24.Lower.Candidate.GapChart.lift
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hs,one_mul,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k < i
  · simpa only [ite_eq_left h] using combine_gap x hs k
  · simp [h]

/-- A single set of simplex coordinates drives every Fourier mode. The
constant rotation cancels when the integer frequency has zero total. -/
theorem phase_combination (f : Anchor → ℝ) (a : ℝ)
    (x : Anchor → ℝ) (hs : ∑ j, x j = 1) :
    ∑ j, x j*phase f (vertexAngle a j) =
      phase f (DiskCovering.N24.Lower.Candidate.GapChart.lift a (fun k => DiskCovering.N24.Lower.Candidate.GapChart.cap-DiskCovering.N24.Lower.Candidate.GapChart.deficit*x k)) := by
  unfold phase
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← combine_angle a x hs i,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem centered_phase (f : Anchor → ℝ) (a c : ℝ)
    (x : Anchor → ℝ) (hs : ∑ j, x j = 1) :
    phase f (DiskCovering.N24.Lower.Candidate.GapChart.lift a (fun k => DiskCovering.N24.Lower.Candidate.GapChart.cap-DiskCovering.N24.Lower.Candidate.GapChart.deficit*x k)) =
      c+∑ j, x j*(phase f (vertexAngle a j)-c) := by
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hs,one_mul,phase_combination]
  ring

theorem phase_rotation (f : Anchor → ℝ) (hf : ∑ i, f i = 0) (a : ℝ) (j : Anchor) :
    phase f (vertexAngle a j) = phase f (vertexAngle 0 j) := by
  unfold phase vertexAngle DiskCovering.N24.Lower.Candidate.GapChart.lift
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hf,zero_mul,zero_add]

end
end DiskCovering.N24.Lower.Candidate.Bernstein
