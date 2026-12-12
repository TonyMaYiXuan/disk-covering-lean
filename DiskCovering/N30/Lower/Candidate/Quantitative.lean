module

public import DiskCovering.N30.Lower.Candidate.Bernstein.Domain

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate
open Root (radius radius_pos)
open Energy.Harmonic (targetVarianceGap)
open Geometry.Basic (Rotation length sqNorm)

open DiskCovering.N30.Lower.Candidate.Stress Force.Stress DiskCovering.N30.Lower.Candidate.Bernstein Set
open scoped BigOperators
noncomputable section

theorem integrated_gap {φ : Anchor → ℝ} (hφ : Capped φ) (hbase : φ 0=liftedAngle 0) :
    tailNorm (φ-liftedAngle)/12000 ≤ targetVarianceGap rod rootWeight (responseAt φ) radius (3/20) := by
  let h := φ-liftedAngle
  let g := tailNorm h/12000
  let a := @Energy.Harmonic.HarmonicFourier.rawFrequencyReal 16
  let c := exactCoeffs
  let f := fun t : ℝ => Energy.Analytic.CosinePolynomial.evaluate a c (Energy.Analytic.CosinePolynomial.line liftedAngle h t) - g*t^2
  let d := fun t : ℝ => Energy.Analytic.CosinePolynomial.first a c (Energy.Analytic.CosinePolynomial.line liftedAngle h t) h - 2*g*t
  let dd := fun t : ℝ => Energy.Analytic.CosinePolynomial.second a c (Energy.Analytic.CosinePolynomial.line liftedAngle h t) h - 2*g
  have df (t : ℝ) : HasDerivAt f (d t) t := by
    have p := ((hasDerivAt_id t).pow 2).const_mul g
    convert (Energy.Analytic.CosinePolynomial.evaluate_line_deriv a c liftedAngle h t).sub p using 1
    · rfl
    · dsimp [d]
      ring
  have ddf (t : ℝ) : HasDerivAt d (dd t) t := by
    have p := (hasDerivAt_id t).const_mul (2*g)
    convert (Energy.Analytic.CosinePolynomial.first_line_deriv a c liftedAngle h t).sub p using 1
    · rfl
    · dsimp [dd]
      ring
  have hzero : h 0=0 := by change φ 0-liftedAngle 0=0; rw [hbase,sub_self]
  have curv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0≤dd t := by
    have hh := capped_curvature (capped_line lifted_gap hφ ht) h hzero
    dsimp only [dd,a,c,g]
    change (1/6000 : ℝ)*tailNorm h ≤ Energy.Analytic.CosinePolynomial.second
      Energy.Harmonic.HarmonicFourier.rawFrequencyReal exactCoeffs (Energy.Analytic.CosinePolynomial.line liftedAngle h t) h at hh
    linarith only [hh]
  have hc : ContinuousOn f (Icc 0 1) :=
    (show Differentiable ℝ f from fun t => (df t).differentiableAt).continuous.continuousOn
  have convex : ConvexOn ℝ (Icc (0:ℝ) 1) f :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) hc
      (fun t _ => (df t).hasDerivWithinAt)
      (fun t _ => (ddf t).hasDerivWithinAt)
      (fun t ht => curv t (interior_subset ht))
  have df0 : HasDerivAt f 0 0 := by
    have hs := fourier_stationary_of_circle liftedAngle lifted_represents h
    simpa only [d,a,c,Energy.Analytic.CosinePolynomial.line_zero,hs,mul_zero,sub_zero] using df 0
  have hs := convex.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1:ℝ)∈Icc 0 1 by constructor <;> norm_num) (by norm_num : (0:ℝ)<1) df0
  have hend : Energy.Analytic.CosinePolynomial.line liftedAngle h 1=φ := by
    funext i
    simp [Energy.Analytic.CosinePolynomial.line,h]
  have hn : 0 ≤ Energy.Analytic.CosinePolynomial.evaluate a c φ-g-Energy.Analytic.CosinePolynomial.evaluate a c liftedAngle := by
    simpa [slope_def_field,f,hend] using hs
  have hroot := gap_zero_of_circle liftedAngle lifted_represents
  rw [responseAt,variance_fourier] at hroot ⊢
  dsimp only [a,c,g,h] at hn
  linarith only [hn,hroot]

theorem candidate_bound_fixed {φ : Anchor → ℝ} (hφ : Capped φ) (hbase : φ 0=liftedAngle 0)
    (z : Node → Point) (ρ : ℝ) (hz : ∀ j, z (anchorVertex j)=(Real.cos (φ j),Real.sin (φ j)))
    (hrod : ∀ e : Rod, length (Geometry.Basic.vsub (z (rod e).1) (z (rod e).2)) ≤ ρ) :
    radius+tailNorm (φ-liftedAngle)/(48000*radius) ≤ ρ := by
  apply stability rootWeight (responseAt φ) z radius_pos
    (Finset.sum_nonneg (fun i _ => sq_nonneg ((φ-liftedAngle) i.succ)))
    (fun e => (rootWeight_bound e).1.le) rootWeight_sum
  · intro v hv
    obtain ⟨j,rfl⟩ := label_checks.2.2.1 v hv
    exact (response_anchor φ j).trans (hz j).symm
  · exact response_harmonic φ
  · exact capped_length hφ
  · exact integrated_gap hφ hbase
  · exact hrod

def normalizedAngles (φ : Anchor → ℝ) : Anchor → ℝ :=
  fun i => (liftedAngle 0-φ 0) + φ i

theorem candidate_104 (φ : Anchor → ℝ) (hφ : Capped φ) (z : Node → Point) (ρ : ℝ)
    (hz : ∀ j, z (anchorVertex j)=(Real.cos (φ j),Real.sin (φ j)))
    (hrod : ∀ e : Rod, length (Geometry.Basic.vsub (z (rod e).1) (z (rod e).2)) ≤ ρ) :
    radius+tailNorm (normalizedAngles φ-liftedAngle)/(48000*radius) ≤ ρ := by
  let a := liftedAngle 0-φ 0
  let rotate : Rotation := ⟨Real.cos a, Real.sin a, Real.cos_sq_add_sin_sq a⟩
  have hcap : Capped (normalizedAngles φ) := by
    intro j
    have hh : cyclicGap (normalizedAngles φ) j=cyclicGap φ j := by
      simp only [cyclicGap,normalizedAngles]
      ring
    rw [hh]
    exact hφ j
  apply candidate_bound_fixed hcap (by simp [normalizedAngles]) (fun v => rotate.apply (z v)) ρ
  · intro j
    rw [hz]
    apply Prod.ext <;> simp [normalizedAngles,rotate,a,Geometry.Basic.Rotation.apply,Real.cos_add,Real.sin_add]
  · intro e
    have hh : sqDist (rotate.apply (z (rod e).1)) (rotate.apply (z (rod e).2)) =
        sqDist (z (rod e).1) (z (rod e).2) := rotate.sqDist_apply _ _
    change sqNorm (Geometry.Basic.vsub _ _)=sqNorm (Geometry.Basic.vsub _ _) at hh
    change Real.sqrt (sqNorm (Geometry.Basic.vsub _ _))≤_
    rw [hh]
    exact hrod e

theorem radius_le_of_candidate_104 (φ : Anchor → ℝ) (hφ : Capped φ) (z : Node → Point) (ρ : ℝ)
    (hz : ∀ j, z (anchorVertex j)=(Real.cos (φ j),Real.sin (φ j)))
    (hrod : ∀ e : Rod, length (Geometry.Basic.vsub (z (rod e).1) (z (rod e).2)) ≤ ρ) : radius≤ρ := by
  have hh := candidate_104 φ hφ z ρ hz hrod
  have hn : 0≤tailNorm (normalizedAngles φ-liftedAngle) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hp : 0≤tailNorm (normalizedAngles φ-liftedAngle)/(48000*radius) :=
    div_nonneg hn (mul_nonneg (by norm_num) radius_pos.le)
  linarith

end
end DiskCovering.N30.Lower.Candidate
