module

public import DiskCovering.N23.Root.Constants
public import DiskCovering.Energy.Analytic.GapSimplex
public import DiskCovering.Energy.Analytic.CosinePolynomial
public import DiskCovering.Geometry.Radial.BoundaryPhase

@[expose] public section

/-! The complete closed fifteen-gap domain, in turns before multiplication by
`2*pi`. No order, reflection, or symmetry of the competing centres is
assumed. The first anchor is fixed by a common rotation only. -/
namespace DiskCovering.N23.Lower.Candidate.AngleSimplex
open Root (candidateAngleCap)
open scoped BigOperators

abbrev Anchor := Fin 15
def cap : ℚ := candidateAngleCap
def slack : ℚ := 15*cap-1

def Simplex (x : Anchor → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i=1

noncomputable def angle (x : Anchor → ℝ) (j : Anchor) : ℝ :=
  2*Real.pi*((j.val : ℝ)*(cap : ℝ)-
    (slack : ℝ)*(∑ i : Anchor, if i<j then x i else 0))

def tail (a : Anchor → ℤ) (i : Anchor) : ℤ :=
  ∑ j : Anchor, if i<j then a j else 0

def centerTurn (a : Anchor → ℤ) (mid : ℤ) : ℚ :=
  cap*(∑ j : Anchor, (a j : ℚ)*(j.val : ℚ))-slack*(mid : ℚ)/2

@[simp] theorem angle_zero (x : Anchor → ℝ) : angle x 0=0 := by
  simp [angle]

theorem tail_identity (a : Anchor → ℤ) (x : Anchor → ℝ) :
    (∑ j : Anchor, (a j : ℝ)*(∑ i : Anchor, if i<j then x i else 0)) =
      ∑ i : Anchor, x i*(tail a i : ℝ) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [tail,Int.cast_sum,Finset.mul_sum,apply_ite,Int.cast_zero]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

theorem phase_identity (a : Anchor → ℤ) (x : Anchor → ℝ) :
    Energy.Analytic.CosinePolynomial.phase (fun j => (a j : ℝ)) (angle x) =
      2*Real.pi*((cap : ℝ)*(∑ j : Anchor, (a j : ℝ)*(j.val : ℝ))-
        (slack : ℝ)*(∑ i : Anchor, x i*(tail a i : ℝ))) := by
  have h := tail_identity a x
  unfold Energy.Analytic.CosinePolynomial.phase angle
  calc
    _ = 2*Real.pi*((cap : ℝ)*(∑ j : Anchor, (a j : ℝ)*(j.val : ℝ))-
        (slack : ℝ)*(∑ j : Anchor,
          (a j : ℝ)*(∑ i : Anchor, if i<j then x i else 0))) := by
      simp only [Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        ring
      · apply Finset.sum_congr rfl
        intro j _
        ring_nf
    _ = _ := by rw [h]

/-- The three-valued vertex codes are checked algebraically. This theorem
then covers every point of the closed simplex, including all its faces. -/
theorem centered_phase (a : Anchor → ℤ) (mid rc : ℤ) (code : Anchor → ℤ)
    (hcode : ∀ i, rc*code i=mid-2*tail a i)
    (x : Anchor → ℝ) (hsum : ∑ i, x i=1) :
    Energy.Analytic.CosinePolynomial.phase (fun j => (a j : ℝ)) (angle x) =
      2*Real.pi*(centerTurn a mid : ℝ)+
        ∑ i : Anchor, x i*(Real.pi*(slack : ℝ)*(rc : ℝ)*(code i : ℝ)) := by
  have hcodeR (i : Anchor) : (rc : ℝ)*(code i : ℝ) =
      (mid : ℝ)-2*(tail a i : ℝ) := by exact_mod_cast hcode i
  have hs : (∑ i : Anchor, x i*(Real.pi*(slack : ℝ)*(rc : ℝ)*(code i : ℝ))) =
      Real.pi*(slack : ℝ)*((mid : ℝ)-2*(∑ i : Anchor, x i*(tail a i : ℝ))) := by
    calc
      _ = ∑ i : Anchor, x i*(Real.pi*(slack : ℝ)*
          ((mid : ℝ)-2*(tail a i : ℝ))) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = x i * (Real.pi * (slack : ℝ) * ((rc : ℝ) * (code i : ℝ))) := by ring
          _ = _ := by rw [hcodeR]
      _ = _ := by
        simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
          Finset.mul_sum]
        rw [hsum]
        ring_nf
  rw [phase_identity,hs]
  push_cast [centerTurn]
  ring

noncomputable def interpolate (x y : Anchor → ℝ) (t : ℝ) : Anchor → ℝ :=
  fun i => (1-t)*x i+t*y i

theorem interpolate_mem (x y : Anchor → ℝ) (hx : Simplex x) (hy : Simplex y)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : Simplex (interpolate x y t) := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hx.1 i))
      (mul_nonneg ht.1 (hy.1 i))
  · simp only [interpolate,Finset.sum_add_distrib,← Finset.mul_sum,hx.2,hy.2]
    ring

theorem interpolate_angle (x y : Anchor → ℝ) (t : ℝ) :
    angle (interpolate x y t) = Energy.Analytic.CosinePolynomial.line (angle x) (angle y-angle x) t := by
  funext j
  have hs : (∑ i : Anchor, if i<j then interpolate x y t i else 0) =
      (1-t)*(∑ i : Anchor, if i<j then x i else 0)+
      t*(∑ i : Anchor, if i<j then y i else 0) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp [interpolate]
  simp only [angle,Energy.Analytic.CosinePolynomial.line,Pi.sub_apply,hs]
  ring

noncomputable def ofGaps (g : Anchor → ℝ) (i : Anchor) : ℝ :=
  Energy.Analytic.GapSimplex.coordinate (cap : ℝ) (slack : ℝ) g i

theorem ofGaps_mem (g : Anchor → ℝ) (hupper : ∀ i, g i ≤ (cap : ℝ))
    (hsum : ∑ i, g i=1) : Simplex (ofGaps g) := by
  refine ⟨fun i => Energy.Analytic.GapSimplex.coordinate_nonneg _ _ g
    (by norm_num [slack, cap, candidateAngleCap]) hupper i, ?_⟩
  exact Energy.Analytic.GapSimplex.coordinate_sum (cap : ℝ) 1 (slack : ℝ) g
    (by norm_num [slack, cap, candidateAngleCap]) (by norm_num [cap,slack,candidateAngleCap]) hsum

theorem ofGaps_angle (g : Anchor → ℝ) (j : Anchor) :
    angle (ofGaps g) j=2*Real.pi*(∑ i : Anchor, if i<j then g i else 0) := by
  have hg (i : Anchor) : g i=(cap : ℝ)-(slack : ℝ)*ofGaps g i :=
    Energy.Analytic.GapSimplex.gap_reconstruct _ _ g (by norm_num [slack, cap, candidateAngleCap]) i
  have hc (j : Anchor) :
      (∑ i : Anchor, if i<j then (1:ℝ) else 0) = (j.val : ℝ) := by
    have hi : ∀ j : Anchor, (∑ i : Anchor, if i<j then (1:ℕ) else 0)=j.val := by
      decide +kernel
    exact_mod_cast hi j
  rw [angle]
  congr 1
  conv_rhs => arg 2; ext i; rw [hg i]
  have hs : (∑ i : Anchor, if i<j then (cap : ℝ)-(slack : ℝ)*ofGaps g i else 0) =
      (cap : ℝ)*(∑ i : Anchor, if i<j then (1:ℝ) else 0)-
        (slack : ℝ)*(∑ i : Anchor, if i<j then ofGaps g i else 0) := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [hs,hc]
  ring

/-- A literal lift is converted to simplex coordinates without imposing
any additional gap or interior-point hypothesis. -/
theorem lifted_gaps_sum (t : ℕ → ℝ) (hp : t 15=t 0+1) :
    (∑ i : Anchor, (t (i.val+1)-t i.val))=1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => t (i+1)-t i) 15,
    Finset.sum_range_sub,hp]
  ring

theorem lifted_prefix (t : ℕ → ℝ) (j : Anchor) :
    (∑ i : Anchor, if i<j then t (i.val+1)-t i.val else 0)=t j.val-t 0 := by
  simpa only [Fin.lt_def,Geometry.Radial.BoundaryPhase.gap] using
    Geometry.Radial.BoundaryPhase.prefix_gap 15 t j.val j.isLt.le

theorem lifted_angle (t : ℕ → ℝ) (h0 : t 0=0) (j : Anchor) :
    angle (ofGaps (fun i => t (i.val+1)-t i.val)) j=2*Real.pi*t j.val := by
  rw [ofGaps_angle,lifted_prefix,h0,sub_zero]

end DiskCovering.N23.Lower.Candidate.AngleSimplex
