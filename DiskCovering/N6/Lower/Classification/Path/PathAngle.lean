module

public import DiskCovering.N6.Lower.Classification.Path.PathAngleCertificate
public import DiskCovering.N6.Lower.Classification.Path.PathStress
public import DiskCovering.N6.Lower.Classification.Path.AngleCap
meta import DiskCovering.N6.Lower.Classification.Path.PathAngleCertificate
meta import DiskCovering.N6.Lower.Classification.Path.PathStress
meta import DiskCovering.N6.Lower.Classification.Path.AngleCap

@[expose] public section
/-! The path-type obstruction on the entire angular domain.
The five deficit variables remain one common vector throughout. Rotation,
reflection, equal gaps, and central symmetry are never imposed.
-/

namespace DiskCovering.N6.Lower.Classification.Path.PathAngle
open Root (radius)

open Geometry.SixDisk

open scoped BigOperators
open DiskCovering.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.Energy.Analytic.Exact.CosineBoxCertificate
open DiskCovering.N6.Lower.Classification.Path.PathStress

theorem actual_check : check code = true := by native_decide

noncomputable section

/-- A global five-dimensional inequality, with the full sum constraint.
The bound is strict and exceeds `(139/250)^2` by `1/250000`. -/
theorem deficit_energy_lower (x : Fin 5 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ (4/5 : ℝ)) :
    (15457/50000 : ℝ) < DiskCovering.Energy.Analytic.Exact.CosineBoxCertificate.energy terms x := by
  simpa [target] using sound code actual_check x hx hs

def deficit (θ : Fin 7 → ℝ) (i : Fin 5) : ℝ :=
  (59/50 : ℝ) - (θ ⟨i.val+1,by omega⟩ - θ ⟨i.val,by omega⟩)

private theorem deficit_nonneg (θ : Fin 7 → ℝ)
    (hgap : ∀ i : Fin 6, θ i.succ - θ i.castSucc ≤ (59/50 : ℝ)) :
    ∀ i, 0 ≤ deficit θ i := by
  intro i
  have h := hgap i.castSucc
  exact sub_nonneg.mpr (by
    simpa [deficit, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] using h)

private theorem deficit_sum (θ : Fin 7 → ℝ)
    (hcycle : θ 6 = θ 0 + 2*Real.pi)
    (hgap : ∀ i : Fin 6, θ i.succ - θ i.castSucc ≤ (59/50 : ℝ)) :
    ∑ i, deficit θ i ≤ (4/5 : ℝ) := by
  have hsum : ∑ i : Fin 5, deficit θ i =
      5*(59/50 : ℝ) - (θ 5-θ 0) := by
    norm_num [Fin.sum_univ_succ, deficit, Fin.castSucc, Fin.castAdd, Fin.castLE,
      Fin.succ, Fin.ofNat]
    ring
  have hlast : θ 6-θ 5 ≤ (59/50 : ℝ) := by simpa using hgap 5
  have hp : (157/50 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d20
    norm_num at h ⊢
    linarith
  rw [hsum]
  linarith

private theorem segment_sum_explicit {n : ℕ} (x : Fin n → ℝ) (i j : ℕ) :
    DiskCovering.Exact.Interval.GapAngleBox.segmentSumR x i j =
      ∑ k, if i ≤ k.val ∧ k.val < j then x k else 0 := rfl

private theorem phase_deficit (θ : Fin 7 → ℝ) (j : Fin 15) :
    (terms j).phase (deficit θ) =
      θ (pairLeft j).castSucc - θ (pairRight j).castSucc := by
  simp only [DiskCovering.Energy.Analytic.Exact.CosineBoxCertificate.Term.phase,segment_sum_explicit]
  fin_cases j <;>
    norm_num [terms, pairLeft, pairRight, Fin.sum_univ_succ, deficit,
      Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Fin.ofNat] <;> ring

/-- Every cosine is transported back to the original pair of boundary
angles. No independent copies of the gap variables are introduced. -/
theorem deficit_energy_eq (θ : Fin 7 → ℝ) :
    DiskCovering.Energy.Analytic.Exact.CosineBoxCertificate.energy terms (deficit θ) =
      boundaryEnergy (fun i => θ i.castSucc) := by
  unfold DiskCovering.Energy.Analytic.Exact.CosineBoxCertificate.energy boundaryEnergy
  apply Finset.sum_congr rfl
  intro j hj
  rw [phase_deficit]
  simp only [terms]
  push_cast; ring

/-- Full lifted-circle angle theorem. The six upper gap bounds and the
cycle equality imply the compact deficit domain used by the certificate. -/
theorem boundaryEnergy_lower (θ : Fin 7 → ℝ)
    (hcycle : θ 6 = θ 0 + 2*Real.pi)
    (hgap : ∀ i : Fin 6, θ i.succ - θ i.castSucc ≤ (59/50 : ℝ)) :
    (15457/50000 : ℝ) < boundaryEnergy (fun i => θ i.castSucc) := by
  rw [← deficit_energy_eq]
  exact deficit_energy_lower (deficit θ) (deficit_nonneg θ hgap)
    (deficit_sum θ hcycle hgap)

/-- Quantitative exclusion of the complete path rod model. This uses only
18 physical distance rods, not Voronoi equal-distance equations. -/
theorem path_radius_gt {σ : ℝ} (M : PathRods radius σ) : (139/250 : ℝ) < σ := by
  have hgap : ∀ i : Fin 6,
      M.angle i.succ - M.angle i.castSucc ≤ (59/50 : ℝ) := by
    intro i
    exact (M.gap_le i).trans two_arcsin_radius_lt_59_50.le
  have hlo := boundaryEnergy_lower M.angle M.cycle hgap
  have hhi := boundaryEnergy_le M
  by_contra h
  have hσ : σ ≤ (139/250 : ℝ) := le_of_not_gt h
  have hs : σ^2 ≤ (139/250 : ℝ)^2 := by
    nlinarith [M.radius_nonneg]
  norm_num at hs
  linarith

end
end DiskCovering.N6.Lower.Classification.Path.PathAngle
