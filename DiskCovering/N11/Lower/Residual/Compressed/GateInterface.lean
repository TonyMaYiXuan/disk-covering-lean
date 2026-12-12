module

public import DiskCovering.N11.Lower.Residual.Compressed.Data

@[expose] public section

/-! The two original actual Boolean gates and their projections. This interface
contains no continuous soundness proofs or actual-gate evaluation theorems. -/
namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
open scoped BigOperators
noncomputable section

abbrev actual := DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedData11.actual

def FixedChecks : Prop :=
  checkActualGraphs actual = true ∧ checkActualPolynomials actual = true

abbrev GraphChecks (cert : Certificate) : Prop :=
    (∀ k, checkGraph (cert.ordinary9 k).graph = true) ∧
    (∀ k, checkGraph (cert.ordinary10 k).graph = true) ∧
    checkGraph cert.wheelGraph = true ∧
    (∀ k : Fin 33, checkBinding
      (DiskCovering.N11.Lower.Residual.ResidualGeometry.actualCases ⟨k.val+4, by omega⟩)
      (cert.ordinary9 (ordinary9Ref k)).graph = true) ∧
    (∀ k : Fin 17, checkBinding
      (DiskCovering.N11.Lower.Residual.ResidualGeometry.actualCases ⟨k.val+37, by omega⟩)
      (cert.ordinary10 k).graph = true) ∧
    checkBinding (DiskCovering.N11.Lower.Residual.ResidualGeometry.actualCases 0) cert.wheelGraph = true

abbrev PolynomialChecks (cert : Certificate) : Prop :=
    checkScalarTable cert.table9 = true ∧
    checkScalarTable cert.table10 = true ∧
    checkScalarTable cert.wheelTable = true ∧
    (∀ k, checkPolynomial (cert.ordinary9 k).graph cert.table9
      (cert.ordinary9 k).polynomial = true) ∧
    (∀ k, checkPolynomial (cert.ordinary10 k).graph cert.table10
      (cert.ordinary10 k).polynomial = true) ∧
    checkPolynomial cert.wheelGraph cert.wheelTable cert.wheelPolynomial = true

private theorem six_checks {a b c d e f : Bool} (h : (a && b && c && d && e && f) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true := by
  simpa only [Bool.and_eq_true, and_assoc] using h

private theorem graph_checks {cert : Certificate} (h : checkActualGraphs cert = true) :
    GraphChecks cert := by
  unfold checkActualGraphs at h
  obtain ⟨h9, h10, hwheel, hb9, hb10, hbwheel⟩ := six_checks h
  exact ⟨of_decide_eq_true h9, of_decide_eq_true h10, hwheel,
    of_decide_eq_true hb9, of_decide_eq_true hb10, hbwheel⟩

private theorem polynomial_checks {cert : Certificate} (h : checkActualPolynomials cert = true) :
    PolynomialChecks cert := by
  unfold checkActualPolynomials at h
  obtain ⟨h9, h10, hwheel, hp9, hp10, hpwheel⟩ := six_checks h
  exact ⟨h9, h10, hwheel, of_decide_eq_true hp9, of_decide_eq_true hp10, hpwheel⟩

theorem actual_graph_checks (h : FixedChecks) : GraphChecks actual :=
  graph_checks (cert := actual) h.1

theorem actual_polynomial_checks (h : FixedChecks) : PolynomialChecks actual :=
  polynomial_checks (cert := actual) h.2

end
end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
