module

public import DiskCovering.N16.Lower.Candidate.QuinticTableEnvelope

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticTableError

open DiskCovering.N16.Root

open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticTableSemantics
open DiskCovering.N16.Lower.Candidate.QuinticTableEnvelope

theorem table_semantic_bounds (r : Fin 3) (p q : Fin 6)
    (hvalid : p.val + q.val ≤ 5) :
    tableCosLower r p q - tableRoundSlack ≤
        (cosTable r p q : ℚ) / tableScale ∧
      (cosTable r p q : ℚ) / tableScale ≤
        tableCosUpper r p q + tableRoundSlack ∧
      tableSinLower r p q - tableRoundSlack ≤
        (sinTable r p q : ℚ) / tableScale ∧
      (sinTable r p q : ℚ) / tableScale ≤
        tableSinUpper r p q + tableRoundSlack := by
  have hcheck := tableSemanticCheck_true
  change allFin (fun t : Fin 3 × Fin 6 × Fin 6 =>
    decide (if t.2.1.val + t.2.2.val ≤ 5 then
      tableCosLower t.1 t.2.1 t.2.2 - tableRoundSlack ≤
          (cosTable t.1 t.2.1 t.2.2 : ℚ) / tableScale ∧
        (cosTable t.1 t.2.1 t.2.2 : ℚ) / tableScale ≤
          tableCosUpper t.1 t.2.1 t.2.2 + tableRoundSlack ∧
        tableSinLower t.1 t.2.1 t.2.2 - tableRoundSlack ≤
          (sinTable t.1 t.2.1 t.2.2 : ℚ) / tableScale ∧
        (sinTable t.1 t.2.1 t.2.2 : ℚ) / tableScale ≤
          tableSinUpper t.1 t.2.1 t.2.2 + tableRoundSlack
      else True)) = true at hcheck
  have hcheck' : allFin (fun t : Fin 3 × Fin 6 × Fin 6 =>
      if t.2.1.val + t.2.2.val ≤ 5 then
        tableCosLower t.1 t.2.1 t.2.2 - tableRoundSlack ≤
            (cosTable t.1 t.2.1 t.2.2 : ℚ) / tableScale ∧
          (cosTable t.1 t.2.1 t.2.2 : ℚ) / tableScale ≤
            tableCosUpper t.1 t.2.1 t.2.2 + tableRoundSlack ∧
          tableSinLower t.1 t.2.1 t.2.2 - tableRoundSlack ≤
            (sinTable t.1 t.2.1 t.2.2 : ℚ) / tableScale ∧
          (sinTable t.1 t.2.1 t.2.2 : ℚ) / tableScale ≤
            tableSinUpper t.1 t.2.1 t.2.2 + tableRoundSlack
      else True) = true := by
    simpa only [decide_eq_true_eq] using hcheck
  have h := (allFin_eq_true_iff (P := fun t : Fin 3 × Fin 6 × Fin 6 =>
    if t.2.1.val + t.2.2.val ≤ 5 then
      tableCosLower t.1 t.2.1 t.2.2 - tableRoundSlack ≤
          (cosTable t.1 t.2.1 t.2.2 : ℚ) / tableScale ∧
        (cosTable t.1 t.2.1 t.2.2 : ℚ) / tableScale ≤
          tableCosUpper t.1 t.2.1 t.2.2 + tableRoundSlack ∧
        tableSinLower t.1 t.2.1 t.2.2 - tableRoundSlack ≤
          (sinTable t.1 t.2.1 t.2.2 : ℚ) / tableScale ∧
        (sinTable t.1 t.2.1 t.2.2 : ℚ) / tableScale ≤
          tableSinUpper t.1 t.2.1 t.2.2 + tableRoundSlack
    else True)).mp hcheck' (r, p, q)
  simpa [hvalid] using h

theorem table_cosine_error (r : Fin 3) (p q : Fin 6) (R : ℝ)
    (hvalid : p.val + q.val ≤ 5)
    (hlo : (radiusLower r : ℝ) ≤ R)
    (hhi : R ≤ (radiusUpper r : ℝ)) :
    |((cosTable r p q : ℚ) / tableScale : ℝ) -
        tablePolynomial r p q 0 R| ≤
      (tableRoundSlack + 1/10^15 : ℚ) := by
  have hs := table_semantic_bounds r p q hvalid
  simp [tableCosLower, tableCosUpper] at hs
  have ht := tablePolynomial_interval r p q 0 R hlo hhi
  have hw := table_interval_width_cos r p q
  rw [abs_le]
  have htol : ((tableRoundSlack + 1/10^15 : ℚ) : ℝ) =
      (tableRoundSlack : ℝ) + (1/10^15 : ℝ) := by
    norm_num [Rat.cast_add, Rat.cast_div]
  rw [htol]
  constructor
  · have hc0 : ((tableInterval r p q 0).1 : ℝ) ≤
        ((cosTable r p q : ℚ) / tableScale : ℝ) +
          (tableRoundSlack : ℝ) := by
      exact_mod_cast hs.1
    have hcR : ((tableInterval r p q 0).1 : ℝ) -
        (tableRoundSlack : ℝ) ≤
        ((cosTable r p q : ℚ) / tableScale : ℝ) := by linarith
    have htR := ht.2
    have hw0 : (((tableInterval r p q 0).2 -
        (tableInterval r p q 0).1 : ℚ) : ℝ) ≤
        ((1/10^15 : ℚ) : ℝ) := by exact_mod_cast hw
    have hwR : ((tableInterval r p q 0).2 : ℝ) -
        (tableInterval r p q 0).1 ≤ (1/10^15 : ℝ) := by
      simpa using hw0
    linarith
  · have hc := hs.2.1
    have hcR : ((cosTable r p q : ℚ) / tableScale : ℝ) ≤
        ((tableInterval r p q 0).2 : ℝ) + (tableRoundSlack : ℝ) := by
      exact_mod_cast hc
    have htR := ht.1
    have hw0 : (((tableInterval r p q 0).2 -
        (tableInterval r p q 0).1 : ℚ) : ℝ) ≤
        ((1/10^15 : ℚ) : ℝ) := by exact_mod_cast hw
    have hwR : ((tableInterval r p q 0).2 : ℝ) -
        (tableInterval r p q 0).1 ≤ (1/10^15 : ℝ) := by
      simpa using hw0
    linarith

theorem table_sine_error (r : Fin 3) (p q : Fin 6) (R : ℝ)
    (hvalid : p.val + q.val ≤ 5)
    (hlo : (radiusLower r : ℝ) ≤ R)
    (hhi : R ≤ (radiusUpper r : ℝ)) :
    |((sinTable r p q : ℚ) / tableScale : ℝ) -
        tablePolynomial r p q 1 R| ≤
      (tableRoundSlack + 1/10^15 : ℚ) := by
  have hs := table_semantic_bounds r p q hvalid
  simp [tableSinLower, tableSinUpper] at hs
  have ht := tablePolynomial_interval r p q 1 R hlo hhi
  have hw := table_interval_width_sin r p q
  rw [abs_le]
  have htol : ((tableRoundSlack + 1/10^15 : ℚ) : ℝ) =
      (tableRoundSlack : ℝ) + (1/10^15 : ℝ) := by
    norm_num [Rat.cast_add, Rat.cast_div]
  rw [htol]
  constructor
  · have hc0 : (tableInterval r p q 1).1 ≤
        (sinTable r p q : ℚ) / tableScale + tableRoundSlack := hs.2.2.1
    have hcR : (tableInterval r p q 1).1 -
        (tableRoundSlack : ℚ) ≤
        (sinTable r p q : ℚ) / tableScale := by linarith
    have ht' := ht.2
    have hw0 : (((tableInterval r p q 1).2 -
        (tableInterval r p q 1).1 : ℚ) : ℝ) ≤
        ((1/10^15 : ℚ) : ℝ) := by exact_mod_cast hw
    have hw' : ((tableInterval r p q 1).2 : ℝ) -
        (tableInterval r p q 1).1 ≤ (1/10^15 : ℝ) := by
      simpa using hw0
    have hcR' : ((tableInterval r p q 1).1 : ℝ) -
        (tableRoundSlack : ℝ) ≤
        ((sinTable r p q : ℚ) / tableScale : ℝ) := by
      exact_mod_cast hcR
    linarith
  · have hc0 : (sinTable r p q : ℚ) / tableScale ≤
        (tableInterval r p q 1).2 + tableRoundSlack := by
      exact hs.2.2.2
    have ht' := ht.1
    have hw0 : (((tableInterval r p q 1).2 -
        (tableInterval r p q 1).1 : ℚ) : ℝ) ≤
        ((1/10^15 : ℚ) : ℝ) := by exact_mod_cast hw
    have hw' : ((tableInterval r p q 1).2 : ℝ) -
        (tableInterval r p q 1).1 ≤ (1/10^15 : ℝ) := by
      simpa using hw0
    have hcR' : ((sinTable r p q : ℚ) / tableScale : ℝ) ≤
        ((tableInterval r p q 1).2 : ℝ) + (tableRoundSlack : ℝ) := by
      exact_mod_cast hc0
    linarith

end DiskCovering.N16.Lower.Candidate.QuinticTableError
