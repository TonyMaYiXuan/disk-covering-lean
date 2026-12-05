module

public import DiskCovering.N22.Lower.Certificates.RepeatedFanEndpointRectangles
meta import DiskCovering.Basic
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
meta import DiskCovering.Geometry.Wheel.DirectArcArea
meta import DiskCovering.Geometry.Wheel.WheelArcCalculus
meta import DiskCovering.Geometry.Wheel.WheelAreaCalculus
meta import DiskCovering.Geometry.Wheel.WheelPriceSupport
meta import DiskCovering.Geometry.Wheel.WheelScalarAlgebra
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.IntervalHorner
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.ScalarTrigInterval
meta import DiskCovering.Geometry.Basic.GeneralPosition
meta import DiskCovering.Geometry.Basic.Irredundant
meta import DiskCovering.Geometry.Basic.Planar
meta import DiskCovering.Geometry.Basic.Plane
meta import DiskCovering.Geometry.Basic.VectorAngle
meta import DiskCovering.Geometry.CentralPatch.DiskRayCone
meta import DiskCovering.Geometry.CentralPatch.MarkedLensAngle
meta import DiskCovering.Geometry.CentralPatch.MarkedLensCone
meta import DiskCovering.Geometry.CentralPatch.MarkedLensTransport
meta import DiskCovering.Geometry.Circle.CircularCap
meta import DiskCovering.Geometry.Circle.ClippedChord
meta import DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps
meta import DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking
meta import DiskCovering.Geometry.Rod.AngularSegment
meta import DiskCovering.Geometry.UnitDiskVoronoi.Boundary
meta import DiskCovering.Geometry.UnitDiskVoronoi.Circle
meta import DiskCovering.Geometry.UnitDiskVoronoi.Voronoi
meta import DiskCovering.Geometry.Wheel.PolarChordDistance
meta import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
meta import DiskCovering.Geometry.Wheel.WheelTriangleGeometry
meta import DiskCovering.N22.Lower.Certificates.FanDecoder
meta import DiskCovering.N22.Lower.Certificates.FanPayload
meta import DiskCovering.N22.Lower.Certificates.RepeatedFanEndpointRectangles
meta import DiskCovering.N22.Lower.Compact.Residual.RectangleGate
meta import DiskCovering.N22.Lower.Compact.Residual.RectanglePrimitives
meta import DiskCovering.N22.Lower.Residual.BallEndpoint
meta import DiskCovering.N22.Lower.Residual.EndpointRectangleCertificate
meta import DiskCovering.N22.Lower.Residual.RadialFootprint
meta import DiskCovering.N22.Lower.Residual.RepeatedEndpointRectangleCertificate
meta import DiskCovering.N22.Lower.Residual.ScalarBudget
meta import DiskCovering.N22.Lower.Residual.ScalarPointCertificate

@[expose] public section

/-! Finite coefficient identities for an eight-edge cycle with one
consecutive repeated owner.  These identities only redistribute the same
eight radius variables and the same seven owner variables. -/

namespace DiskCovering.N22.Residual.RepeatedFanBudgetAlgebra

open Certificates.RepeatedFanEndpointRectangles
open scoped BigOperators
noncomputable section

def kept {n : ℕ} (z : Fin n) : Finset (Fin n) := Finset.univ.erase z
def prev {n : ℕ} (z : Fin n) : Fin n := (finRotate n).symm z
def next {n : ℕ} (z : Fin n) : Fin n := finRotate n z

def endpoint {n : ℕ} (z e : Fin n) (b : Fin 2) : Fin n :=
  if b=0 then e else if e=prev z then next z else next e

def incoming {n : ℕ} (z i : Fin n) : Fin n :=
  if prev i=z then prev z else prev i

def incident {n : ℕ} (z i e : Fin n) : Prop := e=incoming z i ∨ e=i

def near {n : ℕ} (z i : Fin n) : Prop := i=prev z ∨ i=next z

instance {n : ℕ} (z i e : Fin n) : Decidable (incident z i e) := inferInstanceAs
  (Decidable (e=incoming z i ∨ e=i))
instance {n : ℕ} (z i : Fin n) : Decidable (near z i) := inferInstanceAs
  (Decidable (i=prev z ∨ i=next z))

def parameters {n : ℕ} (z i e : Fin n) (b : Fin 2) : EndpointRectangleCertificate.Parameters :=
  if near z i then
    if e=prev z then
      if endpoint z e b=i then nearGammaSharedParameters else nearGammaOtherParameters
    else if incident z i e then
      if endpoint z e b=i then nearESharedParameters else nearEOtherParameters
    else nearOrdinaryParameters
  else
    if e=prev z then farRepeatedParameters
    else if incident z i e then
      if endpoint z e b=i then farSharedParameters else farOtherParameters
    else farOrdinaryParameters

def pOne {n : ℕ} (z i : Fin n) : ℝ := if near z i then 82/25 else 53/10
def pZero {n : ℕ} (z i : Fin n) : ℝ := if near z i then 129/100 else 107/100
def lambda {n : ℕ} (z i : Fin n) : ℝ := if near z i then 83/1000 else 3/25
def totalIntercept {n : ℕ} (z i : Fin n) : ℝ :=
  if near z i then 5*(389/1000)+(179/500+69/250+339/1000+107/500)/2
  else 4*(553/1000)+661/1000+69/250+26/125

theorem radialPrice_eq {n : ℕ} (z i e : Fin n) (b : Fin 2) :
    ((parameters z i e b).radialPrice:ℝ)=lambda z i := by
  unfold parameters lambda
  split_ifs <;> norm_num [nearGammaSharedParameters,nearGammaOtherParameters,
    nearESharedParameters,nearEOtherParameters,nearOrdinaryParameters,
    farRepeatedParameters,farSharedParameters,farOtherParameters,farOrdinaryParameters]

theorem minimum_le_two {n : ℕ} (z i e : Fin n) (b : Fin 2) :
    (parameters z i e b).minimum≤2 := by
  unfold parameters
  split_ifs <;> norm_num [nearGammaSharedParameters,nearGammaOtherParameters,
    nearESharedParameters,nearEOtherParameters,nearOrdinaryParameters,
    farRepeatedParameters,farSharedParameters,farOtherParameters,farOrdinaryParameters]

theorem minimum_eq_one_of_not_shared {n : ℕ} (z i e : Fin n) (b : Fin 2)
    (h : endpoint z e b≠i) : (parameters z i e b).minimum=1 := by
  unfold parameters
  split_ifs <;> norm_num [h,nearGammaSharedParameters,nearGammaOtherParameters,
    nearESharedParameters,nearEOtherParameters,nearOrdinaryParameters,
    farRepeatedParameters,farSharedParameters,farOtherParameters,farOrdinaryParameters] at *

private theorem previous_eight : ∀ i : Fin 8,
    (finRotate 8).symm i=(![7,0,1,2,3,4,5,6] : Fin 8 → Fin 8) i := by native_decide

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Both occurrences at an ordinary cycle vertex pay two halves; the
deleted vertex is restored by the two half contributions at the repeated
block's two endpoints. -/
theorem resource_identity {n : ℕ} (hn : n=8) (z : Fin n) (f : Fin n → ℝ) :
    (∑ e∈kept z,∑ b : Fin 2,
      (f (endpoint z e b)+(if e=prev z then f z else 0)))/2=
      ∑ j : Fin n,f j := by
  subst n
  fin_cases z <;>
    simp (config := { decide := true }) [kept,endpoint,prev,next,
      Finset.sum_erase_eq_sub,Fin.sum_univ_succ] <;> ring

theorem price_identity {n : ℕ} (hn : n=8) (z i : Fin n) (hi : i≠z)
    (a : Fin n → ℝ) :
    (∑ e∈kept z,∑ b : Fin 2,((parameters z i e b).price:ℝ)*a e)/2=
      pOne z i*(∑ e∈kept z,a e)-
        (pOne z i-pZero z i)*(a (incoming z i)+a i) := by
  subst n
  fin_cases z <;> fin_cases i <;>
    first | exact (hi rfl).elim | (
    simp (config := { decide := true }) [kept,parameters,pOne,pZero,incident,incoming,endpoint,prev,next,-finRotate_symm_apply,previous_eight,
      Finset.sum_erase_eq_sub,Fin.sum_univ_succ,
      farOrdinaryParameters,farRepeatedParameters,farOtherParameters,farSharedParameters,
      nearOrdinaryParameters,nearGammaOtherParameters,nearEOtherParameters,
      nearGammaSharedParameters,nearESharedParameters]; ring)

theorem intercept_identity {n : ℕ} (hn : n=8) (z i : Fin n) (hi : i≠z) :
    (∑ e∈kept z,∑ b : Fin 2,((parameters z i e b).intercept:ℝ))/2=
      totalIntercept z i := by
  subst n
  fin_cases z <;> fin_cases i <;>
    first | exact (hi rfl).elim | (
    simp (config := { decide := true }) [kept,parameters,totalIntercept,incident,incoming,endpoint,prev,next,
      Finset.sum_erase_eq_sub,Fin.sum_univ_succ,
      farOrdinaryParameters,farRepeatedParameters,farOtherParameters,farSharedParameters,
      nearOrdinaryParameters,nearGammaOtherParameters,nearEOtherParameters,
      nearGammaSharedParameters,nearESharedParameters]; norm_num)

theorem collapsed_sum {n : ℕ} (hn : n=8) (z : Fin n) (f : Fin n → ℝ) :
    (∑ e∈kept z,if e=prev z then f e+f z else f e)=∑ j : Fin n,f j := by
  subst n
  fin_cases z <;>
    simp (config := { decide := true }) [kept,prev,Finset.sum_erase_eq_sub,Fin.sum_univ_succ] <;> ring

theorem numerical_contradiction {n : ℕ} (z i : Fin n) {A S b : ℝ}
    (hA : 1-4*arcCap≤A+b) (hS : S+b≤(27468083/100000000:ℝ))
    (hb : b≤2*arcCap)
    (hbudget : 1+pOne z i*A-(pOne z i-pZero z i)*S+
      lambda z i*(109/100)≤totalIntercept z i) : False := by
  by_cases hnear : near z i
  · simp only [pOne,pZero,lambda,totalIntercept,ite_eq_left hnear] at hbudget
    norm_num [arcCap] at hA hS hb hbudget
    linarith
  · simp only [pOne,pZero,lambda,totalIntercept,ite_eq_right hnear] at hbudget
    norm_num [arcCap] at hA hS hb hbudget
    linarith

end
end DiskCovering.N22.Residual.RepeatedFanBudgetAlgebra
