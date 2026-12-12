module

public import DiskCovering.N23.Lower.Geometry.EarJointEnvelope

@[expose] public section

/-! A single physical ear triangle couples the two original rim-chord
phases to the opposite patch-chord phase. The E arcs below are the two
raw original rim supports; the common-chord arguments may retain stronger
paired support arcs. They are not identified or substituted for each other.
The actual consumer supplies both geometric bounds and the one three-side
phase budget from the same original ear face. This file proves the joint
pricing identity, not a numerical exclusion of the remaining ear domain. -/
namespace DiskCovering.N23.Lower.Geometry.EarTriangleJointEnvelope
open Root (U)

open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.EarJointEnvelope
noncomputable section

def capacity (weight rimPrice patchPrice a b pairedA pairedB : ℝ) : ℝ :=
  weight*(pricedEnvelope .E U rimPrice a+pricedEnvelope .E U rimPrice b)+
    (1-weight)*joint patchPrice pairedA pairedB+weight*rimPrice

/-- Two true upper bounds for the same view can be combined without
selecting independent physical phases. -/
theorem convex_upper {v x y weight : ℝ}
    (hweight : weight∈Set.Icc (0 : ℝ) 1) (hx : v≤x) (hy : v≤y) :
    v≤weight*x+(1-weight)*y := by
  have hx' := mul_le_mul_of_nonneg_left hx hweight.1
  have hy' := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hweight.2)
  nlinarith only [hx',hy']

/-- The price balance makes the three original chord phases enter as
one ear-triangle sum. No phase is charged twice or independently replaced
by the phase at which one of the scalar envelopes is attained. -/
theorem joint_price_bound
    {view a b pairedA pairedB u v p weight rimPrice patchPrice starPrice : ℝ}
    (hweight : weight∈Set.Icc (0 : ℝ) 1)
    (hrim : rimPrice∈Set.Icc (0 : ℝ) (3/10))
    (hpatch : patchPrice∈Set.Icc (0 : ℝ) (3/10))
    (hbalance : (1-weight)*patchPrice=starPrice+weight*rimPrice)
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U)
    (hpa : pairedA∈physicalDomain U) (hpb : pairedB∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2))
    (hv : v∈Set.Icc (0 : ℝ) (1/2))
    (hp : p∈Set.Icc (0 : ℝ) (1/2))
    (htriangle : u+v+p≤1)
    (hrimView : view≤E U a u+E U b v)
    (hpatchView : view≤commonChord pairedA pairedB p) :
    view≤capacity weight rimPrice patchPrice a b pairedA pairedB+starPrice*p := by
  have hblend := convex_upper hweight hrimView hpatchView
  have hE0 := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E ha hrim hu
  have hE1 := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E hb hrim hv
  have hJ := commonChord_le_envelope hpatch hpa hpb hp
  have hEsum : E U a u+E U b v≤
      pricedEnvelope .E U rimPrice a+pricedEnvelope .E U rimPrice b+
        rimPrice*(u+v) := by
    linarith only [hE0,hE1]
  have hEweighted := mul_le_mul_of_nonneg_left hEsum hweight.1
  have hJ' : commonChord pairedA pairedB p≤joint patchPrice pairedA pairedB+
      patchPrice*p := by linarith only [hJ]
  have hJweighted := mul_le_mul_of_nonneg_left hJ' (sub_nonneg.mpr hweight.2)
  have hphase := mul_le_mul_of_nonneg_left htriangle
    (mul_nonneg hweight.1 hrim.1)
  have hphaseIdentity : weight*rimPrice*(u+v)+(1-weight)*patchPrice*p=
      starPrice*p+weight*rimPrice*(u+v+p) := by
    calc
      _=weight*rimPrice*(u+v)+((1-weight)*patchPrice)*p := by ring
      _=starPrice*p+weight*rimPrice*(u+v+p) := by rw [hbalance]; ring
  have hpriced : view≤
      weight*(pricedEnvelope .E U rimPrice a+pricedEnvelope .E U rimPrice b)+
        (1-weight)*joint patchPrice pairedA pairedB+
        (weight*rimPrice*(u+v)+(1-weight)*patchPrice*p) := by
    nlinarith only [hblend,hEweighted,hJweighted]
  rw [hphaseIdentity] at hpriced
  unfold capacity
  linarith only [hpriced,hphase]

/-- A concrete algebraic choice of prices, before any numerical gate.
It preserves the original star price and uses one half of each true view
bound. Whether its resulting global price is strict is a separate task. -/
theorem half_price_balance (starPrice : ℝ) :
    (1-(1/2 : ℝ))*(3*starPrice)=starPrice+(1/2)*starPrice := by ring

end
end DiskCovering.N23.Lower.Geometry.EarTriangleJointEnvelope
