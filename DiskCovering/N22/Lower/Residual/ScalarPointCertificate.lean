module

public import DiskCovering.N22.Lower.Residual.CapacityCalculus
public import DiskCovering.Energy.SupportCapacity.SupportCapacityPointCertificate
meta import DiskCovering.N22.Lower.Residual.CapacityCalculus
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityPointCertificate
meta import DiskCovering.Energy.Analytic.ConcaveSupportCertificate
meta import DiskCovering.Energy.SupportCapacity.SupportCapacity
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityAlgebra
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityConcavityTwoSevenths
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

@[expose] public section

namespace DiskCovering.N22.Residual.ScalarPointCertificate

open DiskCovering.Interval
open CapacityCalculus

export SupportCapacity.ScalarPointCertificate (Certificate sin_pi_contains cos_pi_contains)

def rationalU : ℚ := 63312864959 / 250000000000
def rationalCap : ℚ := 20375001 / 250000000

theorem rationalU_cast : (rationalU : ℝ) = U := by norm_num [rationalU, U]

abbrev distance := SupportCapacity.ScalarPointCertificate.distance rationalU
abbrev check := SupportCapacity.ScalarPointCertificate.check rationalU rationalCap

/-- The same outward arc cap used in the omitted-owner budgets. -/
theorem cap_bound : Real.arcsin U / Real.pi ≤ arcCap := by
  apply SupportCapacity.ScalarPointCertificate.arc_cap_of_sin
    (by norm_num [U]) (by norm_num [arcCap]) (by norm_num [arcCap])
  have hs : RationalTrig.checkSinTurn (rationalCap / 2)
      (253251461 / 1000000000) (253251463 / 1000000000) = true := by
    native_decide
  have hsin := (sin_pi_contains rationalCap
    ⟨253251461 / 1000000000, 253251463 / 1000000000⟩ hs).1
  have heq : (rationalCap : ℝ) = arcCap := by norm_num [rationalCap, arcCap]
  rw [heq] at hsin
  norm_num [U] at hsin ⊢
  linarith

theorem reference_interior {a shi : ℚ}
    (ha : 0 < a) (ha' : a < 1 / 2) (hs : shi < rationalU)
    (hsin : Real.sin (Real.pi * (a : ℝ)) ≤ (shi : ℝ)) :
    (a : ℝ) ∈ interior (Set.Icc 0 (Real.arcsin U / Real.pi)) := by
  simpa only [rationalU_cast] using SupportCapacity.ScalarPointCertificate.reference_interior
    (by norm_num [rationalU]) (by norm_num [rationalU]) ha ha' hs hsin

theorem point_sound (c : Certificate) (hc : check c = true) :
    SupportCapacity.ScalarPointCertificate.PointFacts rationalU c :=
  SupportCapacity.ScalarPointCertificate.point_sound
    (by norm_num [rationalU]) (by norm_num [rationalU]) c hc

theorem check_sound (c : Certificate) (hc : check c = true) :
    CapacityLine (if c.repeated then .repeated else .single)
      (c.price : ℝ) (c.intercept : ℝ) := by
  have hcap : Real.arcsin U / Real.pi ≤ (rationalCap : ℝ) := by
    simpa [rationalCap, arcCap] using cap_bound
  intro x hx
  have h := SupportCapacity.ScalarPointCertificate.check_sound_at rationalU_cast
    (by norm_num [rationalU]) (by norm_num [rationalU]) hcap single_at_U repeated_at_U
    c hc x ⟨hx.1, hx.2.1⟩
  cases hkind : c.repeated <;> simpa [hkind] using h

end DiskCovering.N22.Residual.ScalarPointCertificate
