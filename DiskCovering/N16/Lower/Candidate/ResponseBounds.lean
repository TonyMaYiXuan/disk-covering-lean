module

public import DiskCovering.N16.Lower.Candidate.ResponseFinite
public import DiskCovering.N16.Lower.Candidate.IntegerWitnessBridge
public import DiskCovering.Energy.Harmonic.DirichletResponse

@[expose] public section

/-! Convert the checked integer response residual into rational and real
matrix bounds. Conversion is proved for a variable certificate first, so
instantiation does not unfold the actual 26-by-26 and 26-by-12 tables. -/

namespace DiskCovering.N16.Candidate.ResponseBounds

open DiskCovering.N16.Classification

open scoped BigOperators Matrix
open Candidate.IntegerBridge Candidate.IntegerRationalLemmas


def boundaryBlock (cert : Candidate.Certificate) : Matrix (Fin 26) (Fin 12) ℚ :=
  fun i j => Candidate.Certificate.laplacianEntry cert.edges cert.weights
    (Candidate.freeNode i) ⟨j.val, by omega⟩

def inverseResidualMatrix (cert : Candidate.Certificate) : Matrix (Fin 26) (Fin 26) ℚ :=
  1 - cert.inverse * Candidate.Certificate.freeLaplacian cert

def responseResidualMatrix (cert : Candidate.Certificate) : Matrix (Fin 26) (Fin 12) ℚ :=
  Candidate.Certificate.freeLaplacian cert * cert.response + boundaryBlock cert

theorem witnessFacts_actual : Candidate.Certificate.witnessFacts Candidate.Certificate.actual :=
  Candidate.IntegerWitnessBridge.rationalWitnessFacts_actual

private theorem scale_pos : (0 : ℚ) < (Candidate.IntegerCertificate.scaleNat : ℚ) := by
  norm_num [Candidate.IntegerCertificate.scaleNat]

theorem inverseNorm_of_facts (cert : Candidate.IntegerCertificate.ScaledCertificate) (h : Candidate.ResponseFinite.Facts cert) :
    ∀ i, ∑ j, |(toRational cert).inverse i j| ≤ (200 : ℚ) := by
  intro i
  change ∑ j, |(cert.inverse i j : ℚ) / (Candidate.IntegerCertificate.scaleNat : ℚ)| ≤ _
  rw [sum_abs_int_div _ scale_pos]
  apply (div_le_iff₀ scale_pos).mpr
  exact_mod_cast h.1 i

theorem inverseNorm_actual : ∀ i, ∑ j, |Candidate.Certificate.actual.inverse i j| ≤ (200 : ℚ) := by
  have h := inverseNorm_of_facts Candidate.IntegerCertificate.actual Candidate.ResponseFinite.facts_actual
  simpa only [toRational_actual] using h

theorem response_residual_scale (cert : Candidate.IntegerCertificate.ScaledCertificate) (i : Fin 26) (j : Fin 12) :
    responseResidualMatrix (toRational cert) i j =
      (Candidate.ResponseFinite.responseResidual cert i j : ℚ) / (Candidate.IntegerCertificate.scaleNat : ℚ)^2 := by
  have hA (k : Fin 26) : Candidate.Certificate.freeLaplacian (toRational cert) i k =
      (Candidate.IntegerCertificate.freeLaplacian cert i k : ℚ) / (Candidate.IntegerCertificate.scaleNat : ℚ) := by
    simpa only [Candidate.Certificate.freeLaplacian, Candidate.IntegerCertificate.freeLaplacian, toRational,
      Candidate.freeNode, Candidate.IntegerCertificate.freeNode] using
      laplacianEntry_scale cert.edges cert.weights (Candidate.IntegerCertificate.freeNode i) (Candidate.IntegerCertificate.freeNode k)
  have hF : boundaryBlock (toRational cert) i j =
      (Candidate.ResponseFinite.boundaryBlock cert i j : ℚ) / (Candidate.IntegerCertificate.scaleNat : ℚ) := by
    simpa only [boundaryBlock, Candidate.ResponseFinite.boundaryBlock, toRational,
      Candidate.freeNode, Candidate.IntegerCertificate.freeNode] using
      laplacianEntry_scale cert.edges cert.weights (Candidate.IntegerCertificate.freeNode i) ⟨j.val, by omega⟩
  change (∑ k, Candidate.Certificate.freeLaplacian (toRational cert) i k *
    ((cert.response k j : ℚ) / (Candidate.IntegerCertificate.scaleNat : ℚ))) +
    boundaryBlock (toRational cert) i j = _
  simp_rw [hA]
  rw [dot_scale, hF]
  simp only [Candidate.ResponseFinite.responseResidual, Int.cast_add, Int.cast_sum, Int.cast_mul]
  have hscale : (Candidate.IntegerCertificate.scaleInt : ℚ) = (Candidate.IntegerCertificate.scaleNat : ℚ) := by
    simp [Candidate.IntegerCertificate.scaleInt]
  rw [hscale]
  field_simp [scale_pos.ne']

private theorem residual_row_bound {J : Type*} [Fintype J] (r : J → Int)
    (h : (∑ j, Int.natAbs (r j)) * 10^30 ≤ Candidate.IntegerCertificate.scaleNat^2) :
    ∑ j, |(r j : ℚ) / (Candidate.IntegerCertificate.scaleNat : ℚ)^2| ≤ (1/10^30 : ℚ) := by
  rw [sum_abs_int_div _ (sq_pos_of_pos scale_pos)]
  apply (div_le_iff₀ (sq_pos_of_pos scale_pos)).mpr
  have hcast : ((∑ j, Int.natAbs (r j) : Nat) : ℚ) * (10^30 : ℚ) ≤
      (Candidate.IntegerCertificate.scaleNat : ℚ)^2 := by exact_mod_cast h
  have hden : (0 : ℚ) < 10^30 := by norm_num
  have hb := (le_div_iff₀ hden).mpr hcast
  nlinarith

theorem responseNorm_of_facts (cert : Candidate.IntegerCertificate.ScaledCertificate) (h : Candidate.ResponseFinite.Facts cert) :
    ∀ i, ∑ j, |responseResidualMatrix (toRational cert) i j| ≤ (1/10^30 : ℚ) := by
  intro i
  simp_rw [response_residual_scale]
  exact residual_row_bound _ (h.2 i)

theorem responseNorm_actual :
    ∀ i, ∑ j, |responseResidualMatrix Candidate.Certificate.actual i j| ≤ (1/10^30 : ℚ) := by
  have h := responseNorm_of_facts Candidate.IntegerCertificate.actual Candidate.ResponseFinite.facts_actual
  simpa only [toRational_actual] using h

theorem inverseResidual_entry (cert : Candidate.Certificate) (i j : Fin 26) :
    inverseResidualMatrix cert i j = -Candidate.Certificate.inverseResidual cert i j := by
  by_cases hij : i = j <;>
    simp [inverseResidualMatrix, Candidate.Certificate.inverseResidual,
      Matrix.mul_apply, hij]

theorem inverseResidualNorm_actual :
    ∀ i, ∑ j, |inverseResidualMatrix Candidate.Certificate.actual i j| ≤ (1/10^30 : ℚ) := by
  intro i
  simp_rw [inverseResidual_entry, abs_neg]
  exact witnessFacts_actual.2.2.2.2.1 i

theorem responseRowNorm_actual : ∀ i, ∑ j, |Candidate.Certificate.actual.response i j| ≤ (1 : ℚ) := by
  intro i
  have h := witnessFacts_actual.2.2.2.2.2.1 i
  have hε : (0 : ℚ) < Candidate.Input.epsilon := by norm_num [Candidate.Input.epsilon]
  have hpos (j : Fin 12) : 0 ≤ Candidate.Certificate.actual.response i j := (hε.trans (h.2 j).1).le
  simp_rw [abs_of_nonneg (hpos _)]
  exact h.1.le

noncomputable section

theorem inverse_bound : HarmonicResponse.rowNorm (Candidate.Certificate.actual.inverse.map ((↑) : ℚ → ℝ)) ≤
    (200 : ℝ) :=
  DirichletResponse.rowNorm_ratCast_le _ (by norm_num) inverseNorm_actual

theorem inverse_residual_bound : HarmonicResponse.rowNorm
    ((inverseResidualMatrix Candidate.Certificate.actual).map ((↑) : ℚ → ℝ)) ≤ (1/10^30 : ℝ) := by
  convert DirichletResponse.rowNorm_ratCast_le _ (by norm_num) inverseResidualNorm_actual using 1;
  norm_num

theorem response_residual_bound : HarmonicResponse.rowNorm
    ((responseResidualMatrix Candidate.Certificate.actual).map ((↑) : ℚ → ℝ)) ≤ (1/10^30 : ℝ) := by
  convert DirichletResponse.rowNorm_ratCast_le _ (by norm_num) responseNorm_actual using 1;
  norm_num

theorem response_bound : HarmonicResponse.rowNorm
    (Candidate.Certificate.actual.response.map ((↑) : ℚ → ℝ)) ≤ (1 : ℝ) := by
  convert DirichletResponse.rowNorm_ratCast_le _ (by norm_num) responseRowNorm_actual using 1;
  norm_num

end
end DiskCovering.N16.Candidate.ResponseBounds
