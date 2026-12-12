module

public import DiskCovering.N24.Lower.B16.OriginalStress

@[expose] public section

namespace DiskCovering.N24.Lower.B15
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.Exact.Kernels.SignedBudget
open scoped BigOperators
noncomputable section

def energyFloor : ℚ :=
  15*((406736643075 / 1000000000000)/2 +
      (2/5)*(1-913545457643 / 1000000000000))

private theorem sin15 : DiskCovering.Exact.Interval.RationalTrig.checkSinTurn (1/15) (406736643075/1000000000000) 1 = true := by
  decide +kernel

private theorem cos15 : DiskCovering.Exact.Interval.RationalTrig.checkCosTurn (1/15) 0 (913545457643/1000000000000) = true := by
  decide +kernel

theorem energy_at_mean : (energyFloor:ℝ) ≤ 15*DiskCovering.N24.Lower.B16.arcEnergy ((2*Real.pi/15)) := by
  have hs := (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ sin15).1
  have hc := (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ cos15).2
  have he : 2*Real.pi*((1/15 : ℚ) : ℝ) = (2*Real.pi/15) := by push_cast; ring
  rw [he] at hs hc
  unfold energyFloor DiskCovering.N24.Lower.B16.arcEnergy
  push_cast at hs hc ⊢
  linarith

theorem arc_floor {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hρ : D.rho ≤ comparisonRadius) (hb : D.B = 15) :
    (energyFloor : ℝ) ≤ ∑ i,DiskCovering.N24.Lower.B16.arcEnergy (2*D.halfArc i) := by
  have ha : Real.arcsin D.rho ≤ 1/4 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      DiskCovering.Exact.Interval.InverseTrigUpper.asin_sound DiskCovering.N24.Lower.Minimality.asin_comparison_check hρ
  have hx (i : Fin D.B) : 2*D.halfArc i ∈ Set.Icc 0 (1/2 : ℝ) := by
    have he := D.boundary.halfArc_le_arcsin D.normalizedCover D.rho_half i
    change D.halfArc i ≤ Real.arcsin D.rho at he
    constructor <;> linarith [D.halfArc_pos i]
  have hm : (2*Real.pi/15) ∈ Set.Icc (0:ℝ) (1/2) := by constructor <;> linarith [Real.pi_pos,Real.pi_lt_d2]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin D.B) _ => DiskCovering.N24.Lower.B16.energy_tangent hm (hx i))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,Finset.sum_sub_distrib,D.halfArc_sum,hb] at hs
  norm_num at hs
  nlinarith [energy_at_mean]

theorem original_floor {n k : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (z : Fin k → Point) (p : List (Fin k × Fin k)) (hp : DiskCovering.N24.Lower.B16.OriginalPolygon D z p)
    (hρ : D.rho ≤ comparisonRadius) (hb : D.B = 15) :
    (energyFloor : ℝ) ≤ (p.map (edgeEnergy z)).sum := by
  obtain ⟨e,rfl,h⟩ := hp
  rw [List.map_ofFn,List.sum_ofFn]
  apply (arc_floor D hρ hb).trans_eq
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,edgeEnergy,(h i).1,(h i).2]
  rw [show D.boundary.switch i = DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (D.boundary.turns i.succ) by rfl,DiskCovering.N24.Lower.B16.consecutive_energy]
  rw [(Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)]
  unfold Energy.Analytic.RadialStrictVoronoiCover.arc
  ring_nf

end
end DiskCovering.N24.Lower.B15
