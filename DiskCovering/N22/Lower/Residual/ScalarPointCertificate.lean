module

public import DiskCovering.N22.Lower.Residual.CapacityCalculus
public import DiskCovering.Energy.SupportCapacity.SupportCapacityPointCertificate
meta import DiskCovering.N22.Lower.Residual.CapacityCalculus
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityPointCertificate

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.ScalarPointCertificate

open Exact.Interval
open DiskCovering.N22.Lower.Residual.CapacityCalculus

export Energy.SupportCapacity.ScalarPointCertificate (Certificate sin_pi_contains cos_pi_contains)

def rationalU : ℚ := 63312864959 / 250000000000
def rationalCap : ℚ := 20375001 / 250000000

theorem rationalU_cast : (rationalU : ℝ) = U := by norm_num [rationalU, U]

abbrev distance := Energy.SupportCapacity.ScalarPointCertificate.distance rationalU
abbrev check := Energy.SupportCapacity.ScalarPointCertificate.check rationalU rationalCap

/-- The same outward arc cap used in the omitted-owner budgets. -/
theorem cap_bound : Real.arcsin U / Real.pi ≤ arcCap := by
  apply Energy.SupportCapacity.ScalarPointCertificate.arc_cap_of_sin
    (by norm_num [U]) (by norm_num [arcCap]) (by norm_num [arcCap])
  have hs : Exact.Interval.RationalTrig.checkSinTurn (rationalCap / 2)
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
  simpa only [rationalU_cast] using Energy.SupportCapacity.ScalarPointCertificate.reference_interior
    (by norm_num [rationalU]) (by norm_num [rationalU]) ha ha' hs hsin

theorem point_sound (c : Certificate) (hc : check c = true) :
    Energy.SupportCapacity.ScalarPointCertificate.PointFacts rationalU c :=
  Energy.SupportCapacity.ScalarPointCertificate.point_sound
    (by norm_num [rationalU]) (by norm_num [rationalU]) c hc

theorem check_sound (c : Certificate) (hc : check c = true) :
    CapacityLine (if c.repeated then .repeated else .single)
      (c.price : ℝ) (c.intercept : ℝ) := by
  have hcap : Real.arcsin U / Real.pi ≤ (rationalCap : ℝ) := by
    simpa [rationalCap, arcCap] using cap_bound
  intro x hx
  have h := Energy.SupportCapacity.ScalarPointCertificate.check_sound_at rationalU_cast
    (by norm_num [rationalU]) (by norm_num [rationalU]) hcap single_at_U repeated_at_U
    c hc x ⟨hx.1, hx.2.1⟩
  cases hkind : c.repeated <;> simpa [hkind] using h

end DiskCovering.N22.Lower.Residual.ScalarPointCertificate
