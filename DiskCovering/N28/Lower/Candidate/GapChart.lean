module

public import DiskCovering.Energy.Analytic.CosinePolynomial
public import DiskCovering.Geometry.Radial.BoundaryPhase

@[expose] public section

/-! The real turn lift and straight segment between two ordered gap vectors. -/
namespace DiskCovering.N28.Lower.Candidate.GapChart
open scoped BigOperators
noncomputable section

def lift (a : ℝ) (g : Fin 16 → ℝ) (i : Fin 16) := a+∑ j, if j < i then g j else 0

/-- Consecutive differences of any real turn lift telescope, including
when the N28 word begins immediately before the principal-argument cut. -/
theorem lift_differences (f : ℕ → ℝ) (a : ℝ) (i : Fin 16) :
    lift a (fun j => f (j.val+1)-f j.val) i = a+(f i.val-f 0) := by
  unfold lift
  congr 1
  exact Geometry.Radial.BoundaryPhase.prefix_gap 16 f i.val i.isLt.le

def shift (a : ℝ) (g h : Fin 16 → ℝ) (i : Fin 15) := lift a h i.succ-lift a g i.succ

theorem difference (a : ℝ) (g h : Fin 16 → ℝ) :
    Fin.cases 0 (shift a g h) = fun i => lift a h i-lift a g i := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [lift]
  · rfl

theorem line_lift (a : ℝ) (g h : Fin 16 → ℝ) (t : ℝ) :
    Energy.Analytic.CosinePolynomial.line (lift a g) (fun i => lift a h i-lift a g i) t =
      lift a (fun j => (1-t)*g j+t*h j) := by
  funext i
  unfold Energy.Analytic.CosinePolynomial.line lift
  have hh (j : Fin 16) :
      (if j < i then (1-t)*g j+t*h j else 0) =
      (1-t)*(if j < i then g j else 0)+t*(if j < i then h j else 0) := by
    split_ifs <;> ring
  simp only [hh,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem segment_gaps {cap : ℝ} (g h : Fin 16 → ℝ) (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1)
    (hg : ∀ j, g j≤cap) (hh : ∀ j, h j≤cap) (hsg : ∑ j,g j=2*Real.pi) (hsh : ∑ j,h j=2*Real.pi) :
    (∀ j, (1-t)*g j+t*h j≤cap) ∧ (∑ j, ((1-t)*g j+t*h j))=2*Real.pi := by
  constructor
  · intro j
    have h1 := mul_le_mul_of_nonneg_left (hg j) (sub_nonneg.mpr ht.2)
    have h2 := mul_le_mul_of_nonneg_left (hh j) ht.1
    linarith
  · simp only [Finset.sum_add_distrib,← Finset.mul_sum,hsg,hsh]
    ring

end
end DiskCovering.N28.Lower.Candidate.GapChart
