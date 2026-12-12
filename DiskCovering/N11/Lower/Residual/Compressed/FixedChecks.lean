module

public import DiskCovering.N11.Lower.Residual.Compressed.GateInterface
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSound
public import DiskCovering.N11.Lower.Residual.Compressed.PolynomialSound

@[expose] public section

/-! Continuous consequences of the original two finite gates. Actual
acceptance is supplied separately through GateInterface11.FixedChecks. -/
namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
open scoped BigOperators
noncomputable section

theorem actual9_graph_bound (h : FixedChecks) (k : Fin 33)
    (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle) (z : ℕ → Point) (ρ : ℝ)
    (hr : DiskCovering.N11.Lower.Residual.ResidualGeometry.Realization
      (DiskCovering.N11.Lower.Residual.ResidualGeometry.actualCases ⟨k.val+4, by omega⟩) θ z ρ) :
    anchorEnergy (by omega : 9 ≤ 31) (actual.ordinary9 (ordinary9Ref k)).graph
      (fun i => z i.val) ≤ ρ^2 := by
  have hg := actual_graph_checks h
  exact realized_anchorEnergy_le (by omega) _ _ (hg.2.2.2.1 k)
    (hg.1 (ordinary9Ref k)) θ z ρ hr

theorem actual10_graph_bound (h : FixedChecks) (k : Fin 17)
    (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle) (z : ℕ → Point) (ρ : ℝ)
    (hr : DiskCovering.N11.Lower.Residual.ResidualGeometry.Realization
      (DiskCovering.N11.Lower.Residual.ResidualGeometry.actualCases ⟨k.val+37, by omega⟩) θ z ρ) :
    anchorEnergy (by omega : 10 ≤ 31) (actual.ordinary10 k).graph
      (fun i => z i.val) ≤ ρ^2 := by
  have hg := actual_graph_checks h
  exact realized_anchorEnergy_le (by omega) _ _ (hg.2.2.2.2.1 k)
    (hg.2.1 k) θ z ρ hr

theorem wheel_graph_bound (h : FixedChecks)
    (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle) (z : ℕ → Point) (ρ : ℝ)
    (hr : DiskCovering.N11.Lower.Residual.ResidualGeometry.Realization (DiskCovering.N11.Lower.Residual.ResidualGeometry.actualCases 0) θ z ρ) :
    anchorEnergy (by omega : 10 ≤ 31) actual.wheelGraph
      (fun i => z i.val) ≤ ρ^2 := by
  have hg := actual_graph_checks h
  exact realized_anchorEnergy_le (by omega) _ _ hg.2.2.2.2.2 hg.2.2.1 θ z ρ hr

theorem actual9_polynomial_bound (h : FixedChecks) (k : Fin 21)
    (x : Fin 9 → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hcap : ∀ i, x i ≤ (coordinateCap 9 : ℝ)) :
    (threshold : ℝ) ≤ DiskCovering.Energy.Simplex.QuarticSimplex.average x
      (fun β => (tupleCoefficient (actual.ordinary9 k).graph actual.table9 β : ℝ)) :=
  checkPolynomial_sound _ _ _ ((actual_polynomial_checks h).2.2.2.1 k) x hx hsum hcap

theorem actual10_polynomial_bound (h : FixedChecks) (k : Fin 17)
    (x : Fin 10 → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hcap : ∀ i, x i ≤ (coordinateCap 10 : ℝ)) :
    (threshold : ℝ) ≤ DiskCovering.Energy.Simplex.QuarticSimplex.average x
      (fun β => (tupleCoefficient (actual.ordinary10 k).graph actual.table10 β : ℝ)) :=
  checkPolynomial_sound _ _ _ ((actual_polynomial_checks h).2.2.2.2.1 k) x hx hsum hcap

theorem wheel_polynomial_bound (h : FixedChecks)
    (x : Fin 10 → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hcap : ∀ i, x i ≤ (coordinateCap 10 : ℝ)) :
    (threshold : ℝ) ≤ DiskCovering.Energy.Simplex.QuarticSimplex.average x
      (fun β => (tupleCoefficient actual.wheelGraph actual.wheelTable β : ℝ)) :=
  checkPolynomial_sound _ _ _ (actual_polynomial_checks h).2.2.2.2.2 x hx hsum hcap

end
end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
