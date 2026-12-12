module

public import DiskCovering.N23.Lower.Geometry.EarTriangleJointEnvelope
public import DiskCovering.N23.Lower.Geometry.NNGeometry
public import DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope
public import DiskCovering.Energy.SupportCapacity.CircumcircleChordBudget

@[expose] public section

/-! A long patch has a three-edge original rim path and two original
nonroot triangles. Their one common diagonal is retained in the price
identity. The missing middle rim edge need not have a new support owner.
The last two outlets cover a repeated outer owner using one physical
radius-2U disk, without treating the long patch as a two-edge ear.

These are continuous necessary capacities. This module introduces no
numerical certificate and asserts no contradiction for the long-patch
parent domain.
-/
namespace DiskCovering.N23.Lower.Geometry.LongEarTriangleEnvelope
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.N23.Lower.Geometry.EarJointEnvelope
noncomputable section

def capacity (weight rimPrice patchPrice a b c pairedA pairedC : ℝ) : ℝ :=
  weight*(pricedEnvelope .E U rimPrice a+pricedEnvelope .E U rimPrice b+
    pricedEnvelope .E U rimPrice c)+
    (1-weight)*joint patchPrice pairedA pairedC+2*weight*rimPrice

/-- This is the sum of the two original three-chord inequalities.
The diagonal occurs twice because it is the SAME side of the two
triangles. It is not chosen independently in either face.
-/
theorem two_triangle_phase_sum {u v w diagonal patch : ℝ}
    (hfirst : u+v+diagonal≤1) (hsecond : diagonal+w+patch≤1) :
    u+v+w+patch+2*diagonal≤2 := by
  linarith only [hfirst,hsecond]

/-- The three raw rim capacities and the whole-patch common chord
bound the same view. Their convex combination pays the two original
triangle budgets and retains a nonnegative-price diagonal deduction.
There is no assertion that this deduction has a uniform positive size.
-/
theorem joint_price_bound_of_sum
    {view a b c pairedA pairedC u v w diagonal patch
      weight rimPrice patchPrice starPrice : ℝ}
    (hweight : weight∈Set.Icc (0 : ℝ) 1)
    (hrim : rimPrice∈Set.Icc (0 : ℝ) (3/10))
    (hpatch : patchPrice∈Set.Icc (0 : ℝ) (3/10))
    (hbalance : (1-weight)*patchPrice=starPrice+weight*rimPrice)
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U)
    (hc : c∈physicalDomain U)
    (hpa : pairedA∈physicalDomain U) (hpc : pairedC∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2))
    (hv : v∈Set.Icc (0 : ℝ) (1/2))
    (hw : w∈Set.Icc (0 : ℝ) (1/2))
    (hp : patch∈Set.Icc (0 : ℝ) (1/2))
    (hphaseSum : u+v+w+patch+2*diagonal≤2)
    (hrimView : view≤E U a u+E U b v+E U c w)
    (hpatchView : view≤commonChord pairedA pairedC patch) :
    view≤capacity weight rimPrice patchPrice a b c pairedA pairedC+
      starPrice*patch-2*weight*rimPrice*diagonal := by
  have hblend := DiskCovering.N23.Lower.Geometry.EarTriangleJointEnvelope.convex_upper hweight hrimView hpatchView
  have hE₀ := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E ha hrim hu
  have hE₁ := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E hb hrim hv
  have hE₂ := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E hc hrim hw
  have hJ := commonChord_le_envelope hpatch hpa hpc hp
  have hEsum : E U a u+E U b v+E U c w≤
      pricedEnvelope .E U rimPrice a+pricedEnvelope .E U rimPrice b+
        pricedEnvelope .E U rimPrice c+rimPrice*(u+v+w) := by
    linarith only [hE₀,hE₁,hE₂]
  have hEweighted := mul_le_mul_of_nonneg_left hEsum hweight.1
  have hJ' : commonChord pairedA pairedC patch≤
      joint patchPrice pairedA pairedC+patchPrice*patch := by
    linarith only [hJ]
  have hJweighted := mul_le_mul_of_nonneg_left hJ'
    (sub_nonneg.mpr hweight.2)
  have hphase := mul_le_mul_of_nonneg_left hphaseSum (mul_nonneg hweight.1 hrim.1)
  have hphaseIdentity :
      weight*rimPrice*(u+v+w)+(1-weight)*patchPrice*patch=
        starPrice*patch+weight*rimPrice*(u+v+w+patch+2*diagonal)-
          2*weight*rimPrice*diagonal := by
    calc
      _=weight*rimPrice*(u+v+w)+((1-weight)*patchPrice)*patch := by ring
      _=starPrice*patch+weight*rimPrice*(u+v+w+patch+2*diagonal)-
          2*weight*rimPrice*diagonal := by rw [hbalance];ring
  have hpriced : view≤
      weight*(pricedEnvelope .E U rimPrice a+pricedEnvelope .E U rimPrice b+
        pricedEnvelope .E U rimPrice c)+(1-weight)*joint patchPrice pairedA pairedC+
          (weight*rimPrice*(u+v+w)+(1-weight)*patchPrice*patch) := by
    nlinarith only [hblend,hEweighted,hJweighted]
  rw [hphaseIdentity] at hpriced
  unfold capacity
  linarith only [hpriced,hphase]

/-- A convenient oriented-path wrapper. The sum form above also
handles the other original diagonal without reversing paired arguments.
-/
theorem joint_price_bound
    {view a b c pairedA pairedC u v w diagonal patch
      weight rimPrice patchPrice starPrice : ℝ}
    (hweight : weight∈Set.Icc (0 : ℝ) 1)
    (hrim : rimPrice∈Set.Icc (0 : ℝ) (3/10))
    (hpatch : patchPrice∈Set.Icc (0 : ℝ) (3/10))
    (hbalance : (1-weight)*patchPrice=starPrice+weight*rimPrice)
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U)
    (hc : c∈physicalDomain U)
    (hpa : pairedA∈physicalDomain U) (hpc : pairedC∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2))
    (hv : v∈Set.Icc (0 : ℝ) (1/2))
    (hw : w∈Set.Icc (0 : ℝ) (1/2))
    (hp : patch∈Set.Icc (0 : ℝ) (1/2))
    (hfirst : u+v+diagonal≤1)
    (hsecond : diagonal+w+patch≤1)
    (hrimView : view≤E U a u+E U b v+E U c w)
    (hpatchView : view≤commonChord pairedA pairedC patch) :
    view≤capacity weight rimPrice patchPrice a b c pairedA pairedC+
      starPrice*patch-2*weight*rimPrice*diagonal :=
  joint_price_bound_of_sum hweight hrim hpatch hbalance ha hb hc hpa hpc
    hu hv hw hp (two_triangle_phase_sum hfirst hsecond) hrimView hpatchView

/-- The fixed half-weight algebra needs no new optimization. Whether
its full physical domain has a strict numerical price is separate.
-/
theorem half_price_balance (starPrice : ℝ) :
    (1-(1/2 : ℝ))*(3*starPrice)=starPrice+(1/2)*starPrice := by ring

theorem half_capacity (eta a b c pairedA pairedC : ℝ) :
    capacity (1/2) eta (3*eta) a b c pairedA pairedC=
      (pricedEnvelope .E U eta a+pricedEnvelope .E U eta b+
        pricedEnvelope .E U eta c)/2+
      joint (3*eta) pairedA pairedC/2+eta := by
  unfold capacity
  ring

theorem view_triangle (p s q : Point) :
    viewShare p q≤viewShare p s+viewShare s q := by
  have h : DiskCovering.Geometry.Basic.VectorAngle.angle p q≤DiskCovering.Geometry.Basic.VectorAngle.angle p s+DiskCovering.Geometry.Basic.VectorAngle.angle s q := by
    simp only [Energy.SupportCapacity.CircumcircleChordBudget.angle_eq_inner]
    exact InnerProductGeometry.angle_le_angle_add_angle _ _ _
  have hh := div_le_div_of_nonneg_right h (by positivity : 0≤2*Real.pi)
  simpa only [viewShare,add_div] using hh

/-- This path bound does not require an additional original covering
face on the long chord, nor a flip of either original nonroot face.
-/
theorem three_rim_view (p s t q : Point) :
    viewShare p q≤viewShare p s+viewShare s t+viewShare t q := by
  have h₀ := view_triangle p s q
  have h₁ := view_triangle s t q
  linarith only [h₀,h₁]

/-- One original outer owner supplies both endpoint rods. The missing
rim owner is allowed to coincide with a selected owner; its arc is used
once in the merged capacity and is not counted as a new distinct owner.
No good covering triangle on the merged chord s-q is assumed.
-/
theorem common_outer_merge {b : ℝ} (hb : b∈physicalDomain U)
    {o p s q : Point}
    (howner : U*radialT U b≤length o)
    (hs : sqDist o s≤(2*U)^2) (hq : sqDist o q≤(2*U)^2) :
    viewShare p q≤viewShare p s+DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value 0 b := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hb).2.2.1
  have hm := DiskCovering.N23.Lower.Geometry.NNGeometry.merged_view U_pos hT hs hq howner
  have hphase : DiskCovering.N23.Lower.Geometry.NNGeometry.mergedPhase U s q∈Set.Icc (0 : ℝ) (1/2) :=
    DiskCovering.N23.Lower.Geometry.NNGeometry.phase_mem (mul_pos (by norm_num) U_pos) s q
  have he := DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.maximum hb
    (by norm_num : (0 : ℝ)∈Set.Icc 0 (3/10)) hphase
  simp only [mul_zero,zero_mul,sub_zero] at he
  exact (view_triangle p s q).trans (add_le_add_right (hm.trans he) _)

/-- The first original raw E rim is retained beside the common-owner
merged capacity. The two terms do not assert the existence of a shorter
rim triangulation or of a different origin star.
-/
theorem common_outer_raw_E {a b u : ℝ} (hb : b∈physicalDomain U)
    {o p s q : Point}
    (howner : U*radialT U b≤length o)
    (hs : sqDist o s≤(2*U)^2) (hq : sqDist o q≤(2*U)^2)
    (hrim : viewShare p s≤E U a u) :
    viewShare p q≤E U a u+DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value 0 b :=
  (common_outer_merge hb howner hs hq).trans (add_le_add_left hrim _)

end
end DiskCovering.N23.Lower.Geometry.LongEarTriangleEnvelope
