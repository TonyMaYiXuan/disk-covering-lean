module

public import DiskCovering.N16.Lower.Candidate.ResponseFinite
public import DiskCovering.N16.Lower.Candidate.IntegerWitnessBridge
public import DiskCovering.Energy.Harmonic.DirichletResponse

@[expose] public section

/-! Convert the checked integer response residual into rational and real
matrix bounds. Conversion is proved for a variable certificate first, so
instantiation does not unfold the actual 26-by-26 and 26-by-12 tables. -/

namespace DiskCovering.N16.Lower.Candidate.ResponseBounds



open scoped BigOperators Matrix
open DiskCovering.N16.Lower.Candidate.IntegerBridge DiskCovering.N16.Lower.Candidate.IntegerRationalLemmas


def boundaryBlock (cert : DiskCovering.N16.Lower.Candidate.Certificate) : Matrix (Fin 26) (Fin 12) ℚ :=
  fun i j => DiskCovering.N16.Lower.Candidate.Certificate.laplacianEntry cert.edges cert.weights
    (DiskCovering.N16.Lower.Candidate.freeNode i) ⟨j.val, by omega⟩

def inverseResidualMatrix (cert : DiskCovering.N16.Lower.Candidate.Certificate) : Matrix (Fin 26) (Fin 26) ℚ :=
  1 - cert.inverse * DiskCovering.N16.Lower.Candidate.Certificate.freeLaplacian cert

def responseResidualMatrix (cert : DiskCovering.N16.Lower.Candidate.Certificate) : Matrix (Fin 26) (Fin 12) ℚ :=
  DiskCovering.N16.Lower.Candidate.Certificate.freeLaplacian cert * cert.response + boundaryBlock cert

theorem witnessFacts_actual : DiskCovering.N16.Lower.Candidate.Certificate.witnessFacts DiskCovering.N16.Lower.Candidate.Certificate.actual :=
  DiskCovering.N16.Lower.Candidate.IntegerWitnessBridge.rationalWitnessFacts_actual

private theorem scale_pos : (0 : ℚ) < (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
  norm_num [DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat]

theorem inverseNorm_of_facts (cert : DiskCovering.N16.Lower.Candidate.IntegerCertificate.ScaledCertificate) (h : DiskCovering.N16.Lower.Candidate.ResponseFinite.Facts cert) :
    ∀ i, ∑ j, |(toRational cert).inverse i j| ≤ (200 : ℚ) := by
  intro i
  change ∑ j, |(cert.inverse i j : ℚ) / (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)| ≤ _
  rw [sum_abs_int_div _ scale_pos]
  apply (div_le_iff₀ scale_pos).mpr
  exact_mod_cast h.1 i

theorem inverseNorm_actual : ∀ i, ∑ j, |DiskCovering.N16.Lower.Candidate.Certificate.actual.inverse i j| ≤ (200 : ℚ) := by
  have h := inverseNorm_of_facts DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual DiskCovering.N16.Lower.Candidate.ResponseFinite.facts_actual
  simpa only [toRational_actual] using h

theorem response_residual_scale (cert : DiskCovering.N16.Lower.Candidate.IntegerCertificate.ScaledCertificate) (i : Fin 26) (j : Fin 12) :
    responseResidualMatrix (toRational cert) i j =
      (DiskCovering.N16.Lower.Candidate.ResponseFinite.responseResidual cert i j : ℚ) / (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)^2 := by
  have hA (k : Fin 26) : DiskCovering.N16.Lower.Candidate.Certificate.freeLaplacian (toRational cert) i k =
      (DiskCovering.N16.Lower.Candidate.IntegerCertificate.freeLaplacian cert i k : ℚ) / (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
    simpa only [DiskCovering.N16.Lower.Candidate.Certificate.freeLaplacian, DiskCovering.N16.Lower.Candidate.IntegerCertificate.freeLaplacian, toRational,
      DiskCovering.N16.Lower.Candidate.freeNode, DiskCovering.N16.Lower.Candidate.IntegerCertificate.freeNode] using
      laplacianEntry_scale cert.edges cert.weights (DiskCovering.N16.Lower.Candidate.IntegerCertificate.freeNode i) (DiskCovering.N16.Lower.Candidate.IntegerCertificate.freeNode k)
  have hF : boundaryBlock (toRational cert) i j =
      (DiskCovering.N16.Lower.Candidate.ResponseFinite.boundaryBlock cert i j : ℚ) / (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
    simpa only [boundaryBlock, DiskCovering.N16.Lower.Candidate.ResponseFinite.boundaryBlock, toRational,
      DiskCovering.N16.Lower.Candidate.freeNode, DiskCovering.N16.Lower.Candidate.IntegerCertificate.freeNode] using
      laplacianEntry_scale cert.edges cert.weights (DiskCovering.N16.Lower.Candidate.IntegerCertificate.freeNode i) ⟨j.val, by omega⟩
  change (∑ k, DiskCovering.N16.Lower.Candidate.Certificate.freeLaplacian (toRational cert) i k *
    ((cert.response k j : ℚ) / (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ))) +
    boundaryBlock (toRational cert) i j = _
  simp_rw [hA]
  rw [dot_scale, hF]
  simp only [DiskCovering.N16.Lower.Candidate.ResponseFinite.responseResidual, Int.cast_add, Int.cast_sum, Int.cast_mul]
  have hscale : (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleInt : ℚ) = (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
    simp [DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleInt]
  rw [hscale]
  field_simp [scale_pos.ne']

private theorem residual_row_bound {J : Type*} [Fintype J] (r : J → Int)
    (h : (∑ j, Int.natAbs (r j)) * 10^30 ≤ DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat^2) :
    ∑ j, |(r j : ℚ) / (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)^2| ≤ (1/10^30 : ℚ) := by
  rw [sum_abs_int_div _ (sq_pos_of_pos scale_pos)]
  apply (div_le_iff₀ (sq_pos_of_pos scale_pos)).mpr
  have hcast : ((∑ j, Int.natAbs (r j) : Nat) : ℚ) * (10^30 : ℚ) ≤
      (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)^2 := by exact_mod_cast h
  have hden : (0 : ℚ) < 10^30 := by norm_num
  have hb := (le_div_iff₀ hden).mpr hcast
  nlinarith

theorem responseNorm_of_facts (cert : DiskCovering.N16.Lower.Candidate.IntegerCertificate.ScaledCertificate) (h : DiskCovering.N16.Lower.Candidate.ResponseFinite.Facts cert) :
    ∀ i, ∑ j, |responseResidualMatrix (toRational cert) i j| ≤ (1/10^30 : ℚ) := by
  intro i
  simp_rw [response_residual_scale]
  exact residual_row_bound _ (h.2 i)

theorem responseNorm_actual :
    ∀ i, ∑ j, |responseResidualMatrix DiskCovering.N16.Lower.Candidate.Certificate.actual i j| ≤ (1/10^30 : ℚ) := by
  have h := responseNorm_of_facts DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual DiskCovering.N16.Lower.Candidate.ResponseFinite.facts_actual
  simpa only [toRational_actual] using h

theorem inverseResidual_entry (cert : DiskCovering.N16.Lower.Candidate.Certificate) (i j : Fin 26) :
    inverseResidualMatrix cert i j = -DiskCovering.N16.Lower.Candidate.Certificate.inverseResidual cert i j := by
  by_cases hij : i = j <;>
    simp [inverseResidualMatrix, DiskCovering.N16.Lower.Candidate.Certificate.inverseResidual,
      Matrix.mul_apply, hij]

theorem inverseResidualNorm_actual :
    ∀ i, ∑ j, |inverseResidualMatrix DiskCovering.N16.Lower.Candidate.Certificate.actual i j| ≤ (1/10^30 : ℚ) := by
  intro i
  simp_rw [inverseResidual_entry, abs_neg]
  exact witnessFacts_actual.2.2.2.2.1 i

theorem responseRowNorm_actual : ∀ i, ∑ j, |DiskCovering.N16.Lower.Candidate.Certificate.actual.response i j| ≤ (1 : ℚ) := by
  intro i
  have h := witnessFacts_actual.2.2.2.2.2.1 i
  have hε : (0 : ℚ) < DiskCovering.N16.Lower.Candidate.Input.epsilon := by norm_num [DiskCovering.N16.Lower.Candidate.Input.epsilon]
  have hpos (j : Fin 12) : 0 ≤ DiskCovering.N16.Lower.Candidate.Certificate.actual.response i j := (hε.trans (h.2 j).1).le
  simp_rw [abs_of_nonneg (hpos _)]
  exact h.1.le

noncomputable section

theorem inverse_bound : Exact.Matrix.HarmonicResponse.rowNorm (DiskCovering.N16.Lower.Candidate.Certificate.actual.inverse.map ((↑) : ℚ → ℝ)) ≤
    (200 : ℝ) :=
  Energy.Harmonic.DirichletResponse.rowNorm_ratCast_le _ (by norm_num) inverseNorm_actual

theorem inverse_residual_bound : Exact.Matrix.HarmonicResponse.rowNorm
    ((inverseResidualMatrix DiskCovering.N16.Lower.Candidate.Certificate.actual).map ((↑) : ℚ → ℝ)) ≤ (1/10^30 : ℝ) := by
  convert Energy.Harmonic.DirichletResponse.rowNorm_ratCast_le _ (by norm_num) inverseResidualNorm_actual using 1;
  norm_num

theorem response_residual_bound : Exact.Matrix.HarmonicResponse.rowNorm
    ((responseResidualMatrix DiskCovering.N16.Lower.Candidate.Certificate.actual).map ((↑) : ℚ → ℝ)) ≤ (1/10^30 : ℝ) := by
  convert Energy.Harmonic.DirichletResponse.rowNorm_ratCast_le _ (by norm_num) responseNorm_actual using 1;
  norm_num

theorem response_bound : Exact.Matrix.HarmonicResponse.rowNorm
    (DiskCovering.N16.Lower.Candidate.Certificate.actual.response.map ((↑) : ℚ → ℝ)) ≤ (1 : ℝ) := by
  convert Energy.Harmonic.DirichletResponse.rowNorm_ratCast_le _ (by norm_num) responseRowNorm_actual using 1;
  norm_num

end
end DiskCovering.N16.Lower.Candidate.ResponseBounds
