module

public import DiskCovering.N24.Lower.Minimality.OwnerCount
public import DiskCovering.N24.Lower.Geometry.RadialBoundarySwitches
public import DiskCovering.Energy.Analytic.CircleAnchorArea
public import Mathlib.Analysis.Convex.Deriv
meta import DiskCovering.N24.Lower.Minimality.OwnerCount
meta import DiskCovering.N24.Lower.Geometry.RadialBoundarySwitches
meta import DiskCovering.Energy.Analytic.CircleAnchorArea

@[expose] public section

namespace DiskCovering.N24.Lower.B16
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

/-- Contribution of one positively oriented arc, measured in radians. -/
def arcEnergy (x : ℝ) : ℝ := Real.sin x/2 + 2/5*(1-Real.cos x)
def arcSlope (x : ℝ) : ℝ := Real.cos x/2 + 2/5*Real.sin x

private theorem derivative (x : ℝ) : HasDerivAt arcEnergy (arcSlope x) x := by
  convert ((Real.hasDerivAt_sin x).div_const 2).add
    (((hasDerivAt_const x (1:ℝ)).sub (Real.hasDerivAt_cos x)).const_mul (2/5:ℝ)) using 1 <;>
    first | rfl | dsimp [arcEnergy,arcSlope]; ring

private theorem curvature (x : ℝ) : HasDerivAt arcSlope
    (-(Real.sin x)/2 + 2/5*Real.cos x) x := by
  convert ((Real.hasDerivAt_cos x).div_const 2).add
    ((Real.hasDerivAt_sin x).const_mul (2/5:ℝ)) using 1; rfl

theorem energy_convex : ConvexOn ℝ (Set.Icc 0 (1/2 : ℝ)) arcEnergy := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := arcSlope)
    (f'' := fun t => -(Real.sin t)/2 + 2/5*Real.cos t)
    (convex_Icc _ _) (by fun_prop [arcEnergy])
    (fun t _ => (derivative t).hasDerivWithinAt) (fun t _ => (curvature t).hasDerivWithinAt)
  intro t ht
  obtain ⟨hl,hu⟩ := interior_subset ht
  have hs := Real.sin_le hl
  have hc := Real.one_sub_sq_div_two_le_cos (x := t)
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1/2+t by linarith)]

theorem energy_tangent {m x : ℝ} (hm : m ∈ Set.Icc 0 (1/2:ℝ))
    (hx : x ∈ Set.Icc 0 (1/2:ℝ)) :
    arcEnergy m + arcSlope m*(x-m) ≤ arcEnergy x := by
  rcases lt_trichotomy m x with h | h | h
  · have t := energy_convex.le_slope_of_hasDerivAt hm hx h (derivative m)
    rw [slope_def_field] at t
    linarith [(le_div_iff₀ (sub_pos.mpr h)).mp t]
  · simp [h]
  · have t := energy_convex.slope_le_of_hasDerivAt hx hm h (derivative m)
    rw [slope_def_field] at t
    nlinarith [(div_le_iff₀ (sub_pos.mpr h)).mp t]

def energyFloor : ℚ := 2217899031777/625000000000

private theorem sin_sixteenth : Exact.Interval.RationalTrig.checkSinTurn (1/16)
    (76536686473/200000000000) 1 = true := by native_decide

private theorem cos_sixteenth : Exact.Interval.RationalTrig.checkCosTurn (1/16)
    0 (28871235391/31250000000) = true := by native_decide

theorem energy_at_mean : (energyFloor : ℝ) ≤ 16*arcEnergy (Real.pi/8) := by
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ sin_sixteenth).1
  have hc := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ cos_sixteenth).2
  have he : 2*Real.pi*((1/16 : ℚ) : ℝ) = Real.pi/8 := by push_cast; ring
  rw [he] at hs hc
  unfold arcEnergy energyFloor
  push_cast at hs hc ⊢
  linarith


theorem energy_sum_actual {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hρ : D.rho ≤ comparisonRadius) (hb : D.B = 16) :
    (energyFloor : ℝ) ≤ ∑ i, arcEnergy (2*D.halfArc i) := by
  have ha : Real.arcsin D.rho ≤ 1/4 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      Exact.Interval.InverseTrigUpper.asin_sound DiskCovering.N24.Lower.Minimality.asin_comparison_check hρ
  have hx (i : Fin D.B) : 2*D.halfArc i ∈ Set.Icc 0 (1/2 : ℝ) := by
    have he := D.boundary.halfArc_le_arcsin D.normalizedCover D.rho_half i
    change D.halfArc i ≤ Real.arcsin D.rho at he
    constructor <;> linarith [D.halfArc_pos i]
  have hm : Real.pi/8 ∈ Set.Icc (0:ℝ) (1/2) := by constructor <;> linarith [Real.pi_pos,Real.pi_lt_four]
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Fin D.B) _ => energy_tangent hm (hx i))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,Finset.sum_sub_distrib,D.halfArc_sum,hb] at hs
  norm_num at hs
  nlinarith [energy_at_mean]

theorem consecutive_energy (u v : ℝ) :
    cross (boundaryPoint u) (boundaryPoint v)/2 + sqDist (boundaryPoint u) (boundaryPoint v)/5 =
      arcEnergy (2*Real.pi*(v-u)) := by
  rw [show 2*Real.pi*(v-u)=2*Real.pi*v-2*Real.pi*u by ring]
  unfold arcEnergy boundaryPoint cross sqDist
  rw [Real.sin_sub,Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq (2*Real.pi*u),Real.sin_sq_add_cos_sq (2*Real.pi*v)]

/-- Lower budget on the actual oriented anchor edges, including the closing
edge. Using arc endpoints makes the lift at the closing edge explicit. -/
theorem original_polygon_floor {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hρ : D.rho ≤ comparisonRadius) (hb : D.B = 16) :
    (energyFloor : ℝ) ≤ ∑ i : Fin D.B,
      (cross (boundaryPoint (D.boundary.turns i.castSucc)) (D.boundary.switch i)/2 +
       sqDist (boundaryPoint (D.boundary.turns i.castSucc)) (D.boundary.switch i)/5) := by
  apply (energy_sum_actual D hρ hb).trans_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [show D.boundary.switch i = boundaryPoint (D.boundary.turns i.succ) by rfl, consecutive_energy]
  rw [(Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)]
  unfold Energy.Analytic.RadialStrictVoronoiCover.arc
  ring_nf

end
end DiskCovering.N24.Lower.B16
