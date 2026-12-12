module

public import DiskCovering.N11.Lower.Residual.Compressed.WheelRuntime
meta import DiskCovering.N11.Lower.Residual.Compressed.WheelRuntime
public import DiskCovering.N11.Lower.Residual.Compressed.ActualPolynomialArrayCheck
meta import DiskCovering.N11.Lower.Residual.Compressed.ActualPolynomialArrayCheck

@[expose] public section

/-!
All ordinary modes share one pure checker and one parameterized soundness
proof. A single actual gate covers both original families, avoiding one Lean
compilation and audit process per mode. The original certificates are passed
directly, including every square term and coefficient.
-/
namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
open DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedData11 GraphData.ResidualCompressedData11 PolynomialData.ResidualCompressedData11
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def ordinaryPolynomialArrayChecks {B degree n : ℕ}
    (data : Fin n → OrdinaryCertificate B) (table : ScalarTable B degree) : Bool :=
  (List.finRange n).all fun k =>
    flatCheckPolynomialArrayAggregate (data k).graph table (data k).polynomial

theorem ordinaryPolynomialArrayChecks_sound {B degree n : ℕ}
    (data : Fin n → OrdinaryCertificate B) (table : ScalarTable B degree)
    (h : ordinaryPolynomialArrayChecks data table = true) :
    ∀ k, checkPolynomial (data k).graph table (data k).polynomial = true := by
  intro k
  exact checkPolynomial_true_of_arrayAggregateCheck _ _ _
    (List.all_eq_true.mp h k (List.mem_finRange k))

def actualOrdinaryPolynomialChecks : Bool :=
  ordinaryPolynomialArrayChecks actual.ordinary9 actual.table9 &&
    ordinaryPolynomialArrayChecks actual.ordinary10 actual.table10

theorem actualOrdinaryPolynomialChecks_true :
    actualOrdinaryPolynomialChecks = true := by native_decide

private theorem actualOrdinaryPolynomialChecks_parts :
    ordinaryPolynomialArrayChecks actual.ordinary9 actual.table9 = true ∧
      ordinaryPolynomialArrayChecks actual.ordinary10 actual.table10 = true := by
  simpa only [actualOrdinaryPolynomialChecks, Bool.and_eq_true] using
    actualOrdinaryPolynomialChecks_true

theorem actualPolynomial9All : ∀ k : Fin 21,
    checkPolynomial (actual.ordinary9 k).graph actual.table9
      (actual.ordinary9 k).polynomial = true :=
  ordinaryPolynomialArrayChecks_sound _ _
    actualOrdinaryPolynomialChecks_parts.1

theorem actualPolynomial10All : ∀ k : Fin 17,
    checkPolynomial (actual.ordinary10 k).graph actual.table10
      (actual.ordinary10 k).polynomial = true :=
  ordinaryPolynomialArrayChecks_sound _ _
    actualOrdinaryPolynomialChecks_parts.2

end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
