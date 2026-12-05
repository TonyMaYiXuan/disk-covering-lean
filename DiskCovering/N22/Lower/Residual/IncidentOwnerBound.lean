module

public import DiskCovering.N22.Lower.Residual.MarkedCalculus
public import DiskCovering.N22.Lower.Residual.ScalarPointCertificate
meta import DiskCovering.N22.Lower.Residual.MarkedCalculus
meta import DiskCovering.N22.Lower.Residual.ScalarPointCertificate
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

@[expose] public section

namespace DiskCovering.N22.Residual.IncidentOwnerBound

open RadialCalculus MarkedCalculus ScalarPointCertificate
open scoped BigOperators

def certificate : ScalarPointCertificate.Certificate :=
  { repeated := false
    reference := (29267 / 1000000)
    price := 0
    intercept := 1
    cosRef := ⟨(497888018102207 / 500000000000000), (9957760362044143 / 10000000000000000)⟩
    sinRef := ⟨(918154982615971 / 10000000000000000), (459077491307987 / 5000000000000000)⟩
    rootRadial := ⟨(1180108217368641 / 5000000000000000), (1180108217368643 / 5000000000000000)⟩
    rootOuter := ⟨(8660254339288687 / 5000000000000000), (17320508678577409 / 10000000000000000)⟩
    valueHi := (833333309350159 / 5000000000000000)
    sinValue := ⟨(4999999869497999 / 10000000000000000), (2499999934749001 / 5000000000000000)⟩ }

theorem certificate_check : ScalarPointCertificate.check certificate = true := by native_decide

def thresholdCheck : Bool := decide (3 < (distance certificate).lo)

theorem threshold_check : thresholdCheck = true := by native_decide

theorem threshold_mem : (29267 / 1000000 : ℝ) ∈ physical U := by
  simpa [certificate, physical, rationalU_cast] using
    (interior_subset (point_sound certificate certificate_check).reference_mem)

theorem threshold_gt_three : 3 < radial U (29267 / 1000000) := by
  have h := (point_sound certificate certificate_check).radial_mem
  have checkResult := threshold_check
  unfold thresholdCheck at checkResult
  have hchecked : 3 < (distance certificate).lo := of_decide_eq_true checkResult
  have hq : (3 : ℝ) < (distance certificate).lo := by exact_mod_cast hchecked
  simpa [certificate, rationalU_cast] using hq.trans_le h.1

/-- Every owner incident with an origin-covering cycle vertex has this
strictly smaller physical arc; the geometric input is T(a) ≤ 3. -/
theorem incident_arc_lt {a : ℝ} (ha : a ∈ physical U) (hT : radial U a ≤ 3) :
    a < (29267 / 1000000 : ℝ) := by
  by_contra hh
  have hmono := radial_monotoneOn (r := U) (by norm_num [U]) (by norm_num [U])
    threshold_mem ha (le_of_not_gt hh)
  linarith [threshold_gt_three]

/-- With thirteen owners, two distinct incident owners cannot both have
T ≤ 3: their two short arcs plus the other eleven arcs miss a full turn. -/
theorem two_incident_owners_excluded (a : ArcPartition 13 2)
    (hphysical : ∀ i, a.usedArc i ∈ physical U)
    (hT : ∀ i, radial U (a.usedArc i) ≤ 3) : False := by
  have h0 := incident_arc_lt (hphysical 0) (hT 0)
  have h1 := incident_arc_lt (hphysical 1) (hT 1)
  have hbudget := a.used_sum_lower
  norm_num [Fin.sum_univ_succ, arcCap] at hbudget
  linarith

end DiskCovering.N22.Residual.IncidentOwnerBound
