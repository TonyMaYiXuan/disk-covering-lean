module

public import DiskCovering.N16.Lower.Candidate.QuinticTableSemantics
meta import DiskCovering.N16.Lower.Candidate.QuinticTableSemantics

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticTableEnvelope

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticTableSemantics
open Exact.Matrix.FiniteMatrixCertificate

def tableEnvelopeCheck : Bool :=
  allFin (fun t : Fin 3 × Fin 6 × Fin 6 =>
    let r := t.1
    let p := t.2.1
    let q := t.2.2
    decide (
      ((tableInterval r p q 0).2 - (tableInterval r p q 0).1 ≤ 1/10^15) ∧
      ((tableInterval r p q 1).2 - (tableInterval r p q 1).1 ≤ 1/10^15) ∧
      |(cosTable r p q : ℚ) / tableScale| ≤ 2 ∧
      |(sinTable r p q : ℚ) / tableScale| ≤ 2))

theorem tableEnvelopeCheck_true : tableEnvelopeCheck = true := by
  native_decide

theorem table_interval_width_cos (r : Fin 3) (p q : Fin 6) :
    (tableInterval r p q 0).2 - (tableInterval r p q 0).1 ≤ 1/10^15 := by
  have h := (allFin_eq_true_iff (P := fun t : Fin 3 × Fin 6 × Fin 6 =>
    let r := t.1
    let p := t.2.1
    let q := t.2.2
    ((tableInterval r p q 0).2 - (tableInterval r p q 0).1 ≤ 1/10^15) ∧
    ((tableInterval r p q 1).2 - (tableInterval r p q 1).1 ≤ 1/10^15) ∧
    |(cosTable r p q : ℚ) / tableScale| ≤ 2 ∧
    |(sinTable r p q : ℚ) / tableScale| ≤ 2)).mp (by
      simpa [tableEnvelopeCheck] using tableEnvelopeCheck_true) (r, p, q)
  exact h.1

theorem table_interval_width_sin (r : Fin 3) (p q : Fin 6) :
    (tableInterval r p q 1).2 - (tableInterval r p q 1).1 ≤ 1/10^15 := by
  have h := (allFin_eq_true_iff (P := fun t : Fin 3 × Fin 6 × Fin 6 =>
    let r := t.1
    let p := t.2.1
    let q := t.2.2
    ((tableInterval r p q 0).2 - (tableInterval r p q 0).1 ≤ 1/10^15) ∧
    ((tableInterval r p q 1).2 - (tableInterval r p q 1).1 ≤ 1/10^15) ∧
    |(cosTable r p q : ℚ) / tableScale| ≤ 2 ∧
    |(sinTable r p q : ℚ) / tableScale| ≤ 2)).mp (by
      simpa [tableEnvelopeCheck] using tableEnvelopeCheck_true) (r, p, q)
  exact h.2.1

theorem table_cos_abs (r : Fin 3) (p q : Fin 6) :
    |(cosTable r p q : ℚ) / tableScale| ≤ 2 := by
  have h := (allFin_eq_true_iff (P := fun t : Fin 3 × Fin 6 × Fin 6 =>
    let r := t.1
    let p := t.2.1
    let q := t.2.2
    ((tableInterval r p q 0).2 - (tableInterval r p q 0).1 ≤ 1/10^15) ∧
    ((tableInterval r p q 1).2 - (tableInterval r p q 1).1 ≤ 1/10^15) ∧
    |(cosTable r p q : ℚ) / tableScale| ≤ 2 ∧
    |(sinTable r p q : ℚ) / tableScale| ≤ 2)).mp (by
      simpa [tableEnvelopeCheck] using tableEnvelopeCheck_true) (r, p, q)
  exact h.2.2.1

theorem table_sin_abs (r : Fin 3) (p q : Fin 6) :
    |(sinTable r p q : ℚ) / tableScale| ≤ 2 := by
  have h := (allFin_eq_true_iff (P := fun t : Fin 3 × Fin 6 × Fin 6 =>
    let r := t.1
    let p := t.2.1
    let q := t.2.2
    ((tableInterval r p q 0).2 - (tableInterval r p q 0).1 ≤ 1/10^15) ∧
    ((tableInterval r p q 1).2 - (tableInterval r p q 1).1 ≤ 1/10^15) ∧
    |(cosTable r p q : ℚ) / tableScale| ≤ 2 ∧
    |(sinTable r p q : ℚ) / tableScale| ≤ 2)).mp (by
      simpa [tableEnvelopeCheck] using tableEnvelopeCheck_true) (r, p, q)
  exact h.2.2.2

end DiskCovering.N16.Lower.Candidate.QuinticTableEnvelope
