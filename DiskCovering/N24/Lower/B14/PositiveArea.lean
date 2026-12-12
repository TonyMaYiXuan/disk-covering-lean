module

public import DiskCovering.N24.Lower.B14.AnchorObjective
public import DiskCovering.Energy.Analytic.CircleAnchorArea

@[expose] public section

namespace DiskCovering.N24.Lower.B14
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

def turnCap : ℚ := 9861/125000
def areaRatio : ℚ := 50157/1000

private theorem arc_check : DiskCovering.Exact.Interval.InverseTrigUpper.asinCheck comparisonQ (247832/1000000) = true := by
  decide +kernel

private theorem sin_cap : DiskCovering.Exact.Interval.RationalTrig.checkSinTurn turnCap (475619/1000000) 1 = true := by
  decide +kernel

private theorem sin_residual : DiskCovering.Exact.Interval.RationalTrig.checkSinTurn (1-12*turnCap) (328929/1000000) 1 = true := by
  decide +kernel

/-- Lower bound for the area of the actual circle-switch polygon. It
retains the final partial gap after twelve maximal arc lengths. -/
theorem switch_area_lower {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hρ : D.rho ≤ comparisonRadius) :
    (areaRatio:ℝ)*comparisonRadius^2 ≤
      (1/2)*∑ i : Fin D.B,Real.sin (2*D.halfArc i) := by
  let cap : ℝ := 2*Real.pi*(turnCap:ℝ)
  have ha := DiskCovering.Exact.Interval.InverseTrigUpper.asin_sound arc_check hρ
  have hmax : (2:ℝ)*(247832/1000000) ≤ cap := by
    dsimp [cap,turnCap]; push_cast; linarith [Real.pi_gt_d20]
  have physical (i : Fin D.B) : 0 ≤ 2*D.halfArc i ∧ 2*D.halfArc i ≤ cap := by
    have hi := D.boundary.halfArc_le_arcsin D.normalizedCover D.rho_half i
    change D.halfArc i ≤ Real.arcsin D.rho at hi
    push_cast at ha
    constructor <;> linarith [D.halfArc_pos i]
  have total : ∑ i,2*D.halfArc i = 2*Real.pi := by rw [← Finset.mul_sum,D.halfArc_sum]
  have extremum := Energy.Analytic.CircleAnchorArea.sineArea_lower_two_pi_concave (fun i => 2*D.halfArc i)
    (cap := cap) 12 (by dsimp [cap,turnCap]; positivity)
    (by dsimp [cap,turnCap]; push_cast; linarith [Real.pi_pos]) physical total
    (by dsimp [cap,turnCap]; push_cast; linarith [Real.pi_pos])
    (by dsimp [cap,turnCap]; push_cast; linarith [Real.pi_pos])
  have s₁ := (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ sin_cap).1
  have s₂ := (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ sin_residual).1
  have arg : 2*Real.pi*((1-12*turnCap:ℚ):ℝ) = 2*Real.pi-12*cap := by
    dsimp [cap]; push_cast; ring
  rw [arg] at s₂
  apply le_trans _ extremum
  change _ ≤ (12*Real.sin cap+Real.sin (2*Real.pi-12*cap))/2
  change _ ≤ Real.sin cap at s₁
  unfold areaRatio comparisonRadius comparisonQ
  push_cast at s₁ s₂ ⊢
  linarith

theorem original_switch_area {n k : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (z : Fin k → Point) (p : List (Fin k × Fin k)) (hp : DiskCovering.N24.Lower.B16.OriginalPolygon D z p)
    (hρ : D.rho ≤ comparisonRadius) :
    (areaRatio:ℝ)*comparisonRadius^2 ≤
      (p.map (fun e => cross (z e.1) (z e.2))).sum / 2 := by
  obtain ⟨e,rfl,h⟩ := hp
  rw [List.map_ofFn,List.sum_ofFn]
  apply (switch_area_lower D hρ).trans_eq
  rw [show (1/2:ℝ)*(∑ i,Real.sin (2*D.halfArc i)) =
      (∑ i,Real.sin (2*D.halfArc i))/2 by ring]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,(h i).1,(h i).2]
  rw [show D.boundary.switch i = boundaryPoint (D.boundary.turns i.succ) by rfl,
    (Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)]
  unfold Energy.Analytic.RadialStrictVoronoiCover.arc boundaryPoint cross
  rw [show 2*(Real.pi*(D.boundary.turns i.succ - D.boundary.turns i.castSucc)) =
      2*Real.pi*D.boundary.turns i.succ-2*Real.pi*D.boundary.turns i.castSucc by ring,Real.sin_sub]
  ring

end
end DiskCovering.N24.Lower.B14
