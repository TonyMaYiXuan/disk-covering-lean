module

public import DiskCovering.N11.Lower.Residual.Compressed.EnvelopeSound
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSound
public import DiskCovering.N11.Lower.Residual.Compressed.OrderedGap

@[expose] public section

/-! Complete mathematical adapter: the finite graph and polynomial checks
imply a strict rational lower threshold for an actual residual realization. -/
namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
open scoped BigOperators
noncomputable section

theorem circle_squared_distance (u v : ℝ) :
    (Real.cos u-Real.cos v)^2+(Real.sin u-Real.sin v)^2 =
      2*(1-Real.cos (v-u)) := by
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq u, Real.sin_sq_add_cos_sq v]

theorem realized_angularEnergy_eq (data : DiskCovering.N11.Lower.Residual.ResidualGeometry.CaseData)
    (h10 : data.boundaryCount ≤ 10) (g : GraphCertificate data.boundaryCount)
    (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle) (z : ℕ → Point) (ρ : ℝ)
    (hr : DiskCovering.N11.Lower.Residual.ResidualGeometry.Realization data θ z ρ) :
    angularEnergy g (ResidualCompressed.OrderedGap11.angle data h10 θ) =
      anchorEnergy (by omega : data.boundaryCount ≤ 31) g (fun i => z i.val) := by
  have ha (a : Fin data.boundaryCount) : z a.val =
      (Real.cos (ResidualCompressed.OrderedGap11.angle data h10 θ a),Real.sin (ResidualCompressed.OrderedGap11.angle data h10 θ a)) := by
    simpa only [ResidualCompressed.OrderedGap11.angle, ResidualCompressed.OrderedGap11.index, Fin.val_castLE] using
      hr.2.2.1 (ResidualCompressed.OrderedGap11.index data h10 a) a.isLt
  unfold angularEnergy anchorEnergy
  apply Finset.sum_congr rfl
  intro a ha'
  apply Finset.sum_congr rfl
  intro b hb'
  have hza : z (graphSoundAnchorNode (by omega : data.boundaryCount ≤ 31) a) =
      (Real.cos (ResidualCompressed.OrderedGap11.angle data h10 θ a),
        Real.sin (ResidualCompressed.OrderedGap11.angle data h10 θ a)) := by
    change z a.val = _
    exact ha a
  have hzb : z (graphSoundAnchorNode (by omega : data.boundaryCount ≤ 31) b) =
      (Real.cos (ResidualCompressed.OrderedGap11.angle data h10 θ b),
        Real.sin (ResidualCompressed.OrderedGap11.angle data h10 θ b)) := by
    change z b.val = _
    exact ha b
  simp only [squaredDistance, hza, hzb]
  rw [circle_squared_distance]
  ring

theorem realized_threshold {B degree : ℕ}
    (hfamily : B = 9 ∨ B = 10) (hdegree : degree = 2 ∨ degree = 4)
    (data : DiskCovering.N11.Lower.Residual.ResidualGeometry.CaseData) (g : GraphCertificate B)
    (t : ScalarTable B degree) (p : PolynomialCertificate B)
    (hb : checkBinding data g = true) (hg : checkGraph g = true)
    (ht : checkScalarTable t = true) (hp : checkPolynomial g t p = true)
    (θ : DiskCovering.N11.Lower.Residual.ResidualGeometry.Angle) (z : ℕ → Point) (ρ : ℝ)
    (hr : DiskCovering.N11.Lower.Residual.ResidualGeometry.Realization data θ z ρ) :
    (threshold : ℝ) ≤ ρ^2 := by
  have hbinding : (data.boundaryCount = B ∧ DiskCovering.N11.Lower.Residual.ResidualGeometry.nodeCount data = 31) ∧
      (∀ e, ((g.edges e).1.val,(g.edges e).2.val) ∈
        DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges data) := by
    simpa only [checkBinding, Bool.and_eq_true, decide_eq_true_eq] using hb
  rcases hbinding.1.1 with rfl
  have h10 : data.boundaryCount ≤ 10 := by omega
  have h31 : data.boundaryCount ≤ 31 := by omega
  let x := ResidualCompressed.OrderedGap11.coord data h10 θ
  let R := ResidualCompressed.OrderedGap11.slack data/2
  have hx : ∀ i, 0 ≤ x i := ResidualCompressed.OrderedGap11.coord_nonneg data h10 θ hfamily hr.2.1
  have hsum : ∑ i, x i = 1 := ResidualCompressed.OrderedGap11.coord_sum data h10 θ hfamily hr.2.1
  have hcap : ∀ i, x i ≤ (coordinateCap data.boundaryCount : ℝ) := by
    intro i
    simpa only [coordinateCap, cap, ResidualCompressed.OrderedGap11.rationalCap] using
      ResidualCompressed.OrderedGap11.coord_cap data h10 θ hfamily hr.2.1 i
  have hR : Exact.Interval.Contains (radiusBounds data.boundaryCount) R := by
    have h := (DiskCovering.Energy.Analytic.GapSimplex.gap_simplex_radius_bounds data.boundaryCount hfamily).2
    simpa only [Exact.Interval.Contains, radiusBounds, R, ResidualCompressed.OrderedGap11.slack, cap] using h
  have hparts : (((∀ e, 0 ≤ g.weight e) ∧ (∑ e, g.weight e = 1)) ∧
      (∀ a b, 0 ≤ g.conductance a b ∧
        (¬ a.val < b.val → g.conductance a b = 0))) ∧
      DiskCovering.Energy.Graph.GramDomination.check (fun i j => graphMatrix g i j-anchorMatrix g i j)
        g.gram = true := by
    exact checkGraph_parts g hg
  have hphase (a b : Fin data.boundaryCount) (hab : a.val < b.val) :
      ResidualCompressed.OrderedGap11.angle data h10 θ b-ResidualCompressed.OrderedGap11.angle data h10 θ a =
        Real.pi+(rationalCenter data.boundaryCount (b.val-a.val) : ℝ)+
          ∑ i, x i*vertex R a b i := by
    have h := ResidualCompressed.OrderedGap11.phase_identity data h10 θ hfamily hr.2.1 a b hab.le
    simpa only [ResidualCompressed.OrderedGap11.phaseCenter, ResidualCompressed.OrderedGap11.phaseVertex, ResidualCompressed.OrderedGap11.sign, rationalCenter,
      vertex, R, x, cap, Rat.cast_mul, Rat.cast_sub, Rat.cast_div,
      Rat.cast_natCast, Rat.cast_ofNat] using h
  calc
    (threshold : ℝ) ≤ DiskCovering.Energy.Simplex.QuarticSimplex.average x
        (fun β => (tupleCoefficient g t β : ℝ)) :=
      checkPolynomial_sound g t p hp x hx hsum hcap
    _ ≤ angularEnergy g (ResidualCompressed.OrderedGap11.angle data h10 θ) :=
      table_energy_lower hdegree g t ht hparts.1.2 x _ hx hsum R hR hphase
    _ = anchorEnergy h31 g (fun i => z i.val) :=
      realized_angularEnergy_eq data h10 g θ z ρ hr
    _ ≤ ρ^2 := realized_anchorEnergy_le h31 data g hb hg θ z ρ hr

end
end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
