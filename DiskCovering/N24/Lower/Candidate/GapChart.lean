module

public import DiskCovering.Energy.Analytic.CosinePolynomial
public import DiskCovering.Energy.Analytic.GapSimplex
public import DiskCovering.Energy.Analytic.AnchoredTaylorSeventh
public import DiskCovering.Geometry.Radial.BoundaryPhase

@[expose] public section

/-! The real turn lift and straight segment between two ordered gap vectors. -/
namespace DiskCovering.N24.Lower.Candidate.GapChart
open scoped BigOperators
noncomputable section

def lift (a : ℝ) (g : Fin 15 → ℝ) (i : Fin 15) := a+∑ j, if j < i then g j else 0

/-- Consecutive differences of any real turn lift telescope, including
when the registered cyclic anchor order begins immediately before the principal-argument cut. -/
theorem lift_differences (f : ℕ → ℝ) (a : ℝ) (i : Fin 15) :
    lift a (fun j => f (j.val+1)-f j.val) i = a+(f i.val-f 0) := by
  unfold lift
  congr 1
  exact Geometry.Radial.BoundaryPhase.prefix_gap 15 f i.val i.isLt.le

def shift (a : ℝ) (g h : Fin 15 → ℝ) (i : Fin 14) := lift a h i.succ-lift a g i.succ

theorem difference (a : ℝ) (g h : Fin 15 → ℝ) :
    Fin.cases 0 (shift a g h) = fun i => lift a h i-lift a g i := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [lift]
  · rfl

theorem line_lift (a : ℝ) (g h : Fin 15 → ℝ) (t : ℝ) :
    Energy.Analytic.CosinePolynomial.line (lift a g) (fun i => lift a h i-lift a g i) t =
      lift a (fun j => (1-t)*g j+t*h j) := by
  funext i
  unfold Energy.Analytic.CosinePolynomial.line lift
  have hh (j : Fin 15) :
      (if j < i then (1-t)*g j+t*h j else 0) =
      (1-t)*(if j < i then g j else 0)+t*(if j < i then h j else 0) := by
    split_ifs <;> ring
  simp only [hh,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem segment_gaps {cap : ℝ} (g h : Fin 15 → ℝ) (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1)
    (hg : ∀ j, g j≤cap) (hh : ∀ j, h j≤cap) (hsg : ∑ j,g j=2*Real.pi) (hsh : ∑ j,h j=2*Real.pi) :
    (∀ j, (1-t)*g j+t*h j≤cap) ∧ (∑ j, ((1-t)*g j+t*h j))=2*Real.pi := by
  constructor
  · intro j
    have h1 := mul_le_mul_of_nonneg_left (hg j) (sub_nonneg.mpr ht.2)
    have h2 := mul_le_mul_of_nonneg_left (hh j) ht.1
    linarith
  · simp only [Finset.sum_add_distrib,← Finset.mul_sum,hsg,hsh]
    ring


def cap : ℝ := 247831/500000

def deficit : ℝ := 15*cap - 2*Real.pi

theorem deficit_pos : 0 < deficit := by
  have hp := Real.pi_lt_d2
  norm_num [deficit,cap] at *
  linarith

theorem upper_lt_sin_half : (245301651/1000000000 : ℝ) < Real.sin (cap/2) := by
  have h := (abs_le.mp (Energy.Analytic.AnchoredTaylorSeventh.sine_error (cap/2))).1
  norm_num [cap,Energy.Analytic.AnchoredTaylorSeventh.sinePolynomial] at h ⊢
  linarith

theorem angular_upper {r : ℝ} (h : r ≤ 245301651/1000000000) :
    2*Real.arcsin r ≤ cap := by
  have hπ := Real.pi_gt_three
  have hl : -(Real.pi/2) ≤ cap/2 := by unfold cap; linarith
  have hr : cap/2 ≤ Real.pi/2 := by unfold cap; linarith
  have hm := Real.arcsin_le_arcsin (h.trans upper_lt_sin_half.le)
  rw [Real.arcsin_sin hl hr] at hm
  linarith

theorem simplex_coordinates (g : Fin 15 → ℝ)
    (hg : ∀ i, g i ≤ cap) (hperiod : ∑ i, g i = 2*Real.pi) :
    ∃ x : Fin 15 → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧
      ∀ i, g i = cap-deficit*x i := by
  refine ⟨Energy.Analytic.GapSimplex.coordinate cap deficit g, ?_, ?_, ?_⟩
  · exact Energy.Analytic.GapSimplex.coordinate_nonneg cap deficit g deficit_pos hg
  · exact Energy.Analytic.GapSimplex.coordinate_sum cap (2*Real.pi) deficit g deficit_pos (by rfl) hperiod
  · exact Energy.Analytic.GapSimplex.gap_reconstruct cap deficit g deficit_pos

theorem sum_of_angleLift (f : ℕ → ℝ) (hp : f 15 = f 0+2*Real.pi) :
    (∑ j : Fin 15, (f (j.val+1)-f j.val)) = 2*Real.pi := by
  have h := Geometry.Radial.BoundaryPhase.prefix_gap 15 f 15 le_rfl
  simpa only [Fin.isLt,ite_true,hp,add_sub_cancel_left,Geometry.Radial.BoundaryPhase.gap] using h

end
end DiskCovering.N24.Lower.Candidate.GapChart
