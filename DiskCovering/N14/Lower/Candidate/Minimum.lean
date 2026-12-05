module

public import DiskCovering.N14.Lower.Candidate.RodBounds
public import DiskCovering.N14.Lower.Candidate.RootStationary
public import DiskCovering.N14.Lower.Candidate.VarianceBridge

@[expose] public section

/-! From true continuous curvature and the same exact root's true zero
derivative to the full-domain minimum. A strict competitor is then excluded
by the genuine harmonic/variance inequality on its own 32 shared nodes. -/
namespace DiskCovering.N14.Candidate.Minimum
open scoped BigOperators
open Response DiskCovering.CosinePolynomial

noncomputable def theta (x : Anchor → ℝ) (i : Fin 9) : ℝ := AngleSimplex.angle x i.succ
noncomputable def point (x : Anchor → ℝ) : Vertex → Point :=
  harmonic (fun j => (Real.cos (AngleSimplex.angle x j),Real.sin (AngleSimplex.angle x j)))
noncomputable def objective (x : Anchor → ℝ) : ℝ :=
  evaluate (fun r i => (Fourier.rawFrequency r i.succ : ℝ)) Fourier.trueCoefficient (theta x)

attribute [local irreducible] Fourier.rawFrequency Fourier.trueCoefficient RootStationary.rootX

theorem objective_gap (x : Anchor → ℝ) :
    targetVarianceGap edges weight (point x) radius (1/6)=objective x-(5/6:ℝ)*radius^2 := by
  rw [point,Fourier.true_evaluate]
  apply congrArg (fun y : ℝ => y-(5/6:ℝ)*radius^2)
  unfold objective evaluate
  apply Finset.sum_congr rfl
  intro r _
  apply congrArg (fun y : ℝ => Fourier.trueCoefficient r*Real.cos y)
  simp only [phase,Fin.sum_univ_succ,AngleSimplex.angle_zero,mul_zero,zero_add,theta]

theorem objective_minimum (x : Anchor → ℝ) (hx : AngleSimplex.Simplex x) :
    objective RootStationary.rootX ≤ objective x := by
  let x0 := RootStationary.rootX
  let h : Fin 9 → ℝ := theta x-theta x0
  have hline (t : ℝ) : theta (AngleSimplex.interpolate x0 x t)=line (theta x0) h t := by
    funext i
    exact congrFun (AngleSimplex.interpolate_angle x0 x t) i.succ
  have hsecond (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      0 ≤ second (fun r i => (Fourier.rawFrequency r i.succ : ℝ)) Fourier.trueCoefficient
        (line (theta x0) h t) h := by
    have hc := Fourier.true_curvature (AngleSimplex.interpolate x0 x t)
      (AngleSimplex.interpolate_mem x0 x RootStationary.rootX_mem hx ht) h
    change (1/4000:ℝ)*(∑ i, (h i)^2) ≤
      second _ _ (theta (AngleSimplex.interpolate x0 x t)) h at hc
    have heq := congrArg (fun y : Fin 9 → ℝ =>
      second (fun r i => (Fourier.rawFrequency r i.succ : ℝ)) Fourier.trueCoefficient y h)
      (hline t)
    have hQ : 0 ≤ ∑ i, (h i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/4000) hQ).trans (hc.trans_eq heq)
  have hf := RootStationary.root_first_zero h
  have he := line_minimum (I := Fin 9) (M := Fourier.Raw)
    (fun r (i : Fin 9) => (Fourier.rawFrequency r i.succ : ℝ))
    Fourier.trueCoefficient (theta x0) h hsecond hf
  have hlast : line (theta x0) h 1=theta x := by
    funext i
    dsimp only [line,h,Pi.sub_apply]
    ring
  simpa only [hlast,objective,x0] using he

theorem gap_nonneg (x : Anchor → ℝ) (hx : AngleSimplex.Simplex x) :
    0 ≤ targetVarianceGap edges weight (point x) radius (1/6) := by
  have hm := objective_minimum x hx
  have h0 := RootStationary.root_gap_zero
  change targetVarianceGap edges weight (point RootStationary.rootX) radius (1/6)=0 at h0
  rw [objective_gap] at h0 ⊢
  linarith only [hm,h0]

/-- The labels on this arbitrary placement may be completely asymmetric.
Only its actual anchors and original shared-node rod inequalities enter. -/
theorem radius_le_of_realization (z : Vertex → Point) (ρ : ℝ)
    (x : Anchor → ℝ) (hx : AngleSimplex.Simplex x)
    (hanchor : ∀ i : Anchor, z (anchorIndex i)=
      (Real.cos (AngleSimplex.angle x i),Real.sin (AngleSimplex.angle x i)))
    (hrods : ∀ e : Edge, length (vsub (z (edges e).1) (z (edges e).2)) ≤ ρ) :
    radius ≤ ρ := by
  apply n14_variance_lower_bound edges weight (point x) z anchorSet Root.radius_pos
    (fun e => (by have hp := Root.Realization.weight_positive e; change (1:ℝ)/200 < weight e at hp; linarith))
    Root.Realization.weights_sum_fin
  · intro v hv
    have hj : v.val < 10 := by simpa [anchorSet] using hv
    let i : Anchor := ⟨v.val,hj⟩
    have hi : anchorIndex i=v := Fin.ext rfl
    rw [← hi]
    exact (harmonic_anchor _ i).trans (hanchor i).symm
  · exact harmonic_free _
  · exact fun e => RodBounds.true_rod_upper e x hx
  · have hsum : ∑ e : Edge, weight e=1 := Root.Realization.weights_sum_fin
    rw [n14ExpandedPhi_eq_targetVarianceGap edges weight (point x) Root.radius_pos hsum]
    exact gap_nonneg x hx
  · exact hrods

theorem strict_realization_impossible (z : Vertex → Point) (ρ : ℝ)
    (hρ : ρ < radius) (x : Anchor → ℝ) (hx : AngleSimplex.Simplex x)
    (hanchor : ∀ i : Anchor, z (anchorIndex i)=
      (Real.cos (AngleSimplex.angle x i),Real.sin (AngleSimplex.angle x i)))
    (hrods : ∀ e : Edge, length (vsub (z (edges e).1) (z (edges e).2)) ≤ ρ) : False :=
  (not_le_of_gt hρ) (radius_le_of_realization z ρ x hx hanchor hrods)

end DiskCovering.N14.Candidate.Minimum
