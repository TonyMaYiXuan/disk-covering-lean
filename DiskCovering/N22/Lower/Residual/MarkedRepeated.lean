module

public import DiskCovering.N22.Lower.Residual.IncidentOwnerBound
meta import DiskCovering.N22.Lower.Residual.IncidentOwnerBound
meta import DiskCovering.Energy.Analytic.ConcaveSupportCertificate
meta import DiskCovering.Energy.SupportCapacity.SupportCapacity
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityAlgebra
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityConcavityTwoSevenths
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityMarkedTwoSevenths
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityPointCertificate
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityProfile
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityRadial
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityRadialTwoSevenths
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityTangent
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.IntervalHorner
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.ScalarTrigInterval
meta import DiskCovering.N22.Lower.Residual.ScalarBudget
meta import DiskCovering.N22.Lower.Residual.ScalarPointCertificate

@[expose] public section

namespace DiskCovering.N22.Residual.MarkedRepeated

open CapacityCalculus RadialCalculus MarkedCalculus ScalarPointCertificate

theorem repeated_antitoneOn :
    AntitoneOn (capacity .repeated) (physical U) := by
  have hcont : ContinuousOn (capacity .repeated) (physical U) := by
    change ContinuousOn (repeated U) (Set.Icc (0 : ℝ) (Real.arcsin U / Real.pi))
    have hinner : ContinuousOn (fun x => (2 : ℝ) / radial U x)
        (Set.Icc (0 : ℝ) (Real.arcsin U / Real.pi)) := by
      apply continuousOn_const.div (continuous_radial U).continuousOn
      intro x hx
      have h := closed_radial_lower (r := U) (by norm_num [U]) (by norm_num [U]) hx
      linarith
    exact (Real.continuous_arcsin.comp_continuousOn hinner).div_const Real.pi
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    hcont
    (fun a ha => (hasDerivAt_repeated (r := U) (by norm_num [U])
      (by norm_num [U]) ha).hasDerivWithinAt)
  intro a ha
  obtain ⟨hs, hc, hrad⟩ := interior_bounds (r := U) (by norm_num [U]) (by norm_num [U]) ha
  have ht := radial_lower (r := U) (by norm_num [U]) (by norm_num [U]) hc.le hrad.le
  have houter := outerFirst_nonpos (b := 2) (z := radial U a) (by norm_num) (by linarith)
  have hT0 : 0 ≤ radial U a := by linarith
  have hfirst : 0 ≤ radialFirst U a := by
    change 0 ≤ Real.pi * Real.sin (Real.pi * a) * radial U a / SupportCapacity.radialRoot U a
    exact div_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hs.le) hT0) (Real.sqrt_nonneg _)
  exact mul_nonpos_of_nonpos_of_nonneg houter hfirst

def zeroCap : ℚ := 296591711865561 / 1250000000000000

def zeroCheck : Bool :=
  RationalTrig.checkSinTurn (zeroCap / 2)
    (33913887502377 / 50000000000000) (678277750047543 / 1000000000000000) &&
  decide ((126625729918 : ℚ) / 186687135041 ≤ 33913887502377 / 50000000000000)

theorem zeroCheck_eq_true : zeroCheck = true := by native_decide

theorem repeated_zero_le : capacity .repeated 0 ≤ (zeroCap : ℝ) := by
  have hh := zeroCheck_eq_true
  simp only [zeroCheck, Bool.and_eq_true, decide_eq_true_eq] at hh
  have hs := (sin_pi_contains zeroCap
    ⟨33913887502377 / 50000000000000, 678277750047543 / 1000000000000000⟩ hh.1).1
  have hs' : ((33913887502377 / 50000000000000 : ℚ) : ℝ) ≤
      Real.sin (Real.pi * (zeroCap : ℝ)) := by simpa using hs
  have harg : (126625729918 / 186687135041 : ℝ) ≤
      ((33913887502377 / 50000000000000 : ℚ) : ℝ) := by norm_num
  have hdom : (126625729918 / 186687135041 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have htheta : Real.pi * (zeroCap : ℝ) ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    norm_num [zeroCap]
    constructor <;> nlinarith [Real.pi_pos]
  have hinv := (Real.arcsin_le_iff_le_sin hdom htheta).mpr (harg.trans hs')
  have hT : ownerDistance 0 = (1 - U) / U := by
    simp [ownerDistance, Real.sqrt_sq_eq_abs, abs_of_pos (show 0 < U by norm_num [U])]
  have hid : (2 : ℝ) / ownerDistance 0 = 126625729918 / 186687135041 := by
    rw [hT]
    norm_num [U]
  simp only [capacity, hid]
  apply (div_le_iff₀ Real.pi_pos).mpr
  nlinarith

theorem line (p : ℚ) (hp : 0 ≤ p) :
    CapacityLine .markedRepeated (p : ℝ)
      ((zeroCap + p * (29267 / 1000000) : ℚ) : ℝ) := by
  intro a ha
  have hphys : a ∈ physical U := ⟨ha.1, ha.2.1⟩
  have ha0 : 0 ≤ Real.arcsin U := by
    simpa only [Real.arcsin_zero] using
      Real.arcsin_le_arcsin (show 0 ≤ U by norm_num [U])
  have hzero : (0 : ℝ) ∈ physical U := ⟨le_rfl, by positivity⟩
  have hmono := repeated_antitoneOn hzero hphys ha.1
  have hT : radial U a ≤ 3 := ha.2.2 (Or.inr (Or.inr rfl))
  have harc := IncidentOwnerBound.incident_arc_lt hphys hT
  have hpR : (0 : ℝ) ≤ p := by exact_mod_cast hp
  have hprice := mul_le_mul_of_nonneg_left harc.le hpR
  have hbound := repeated_zero_le
  change capacity .repeated a + (p : ℝ) * a ≤ _
  push_cast
  linarith

end DiskCovering.N22.Residual.MarkedRepeated
