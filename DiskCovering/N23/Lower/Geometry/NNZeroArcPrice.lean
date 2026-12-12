module

public import DiskCovering.N23.Lower.Geometry.NNZeroArcData
public import DiskCovering.N23.Lower.Geometry.NNEnvelope
public import DiskCovering.N23.Lower.Geometry.EarCurvature
public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate
meta import DiskCovering.N23.Lower.Geometry.NNZeroArcData
meta import DiskCovering.Exact.Interval.IntervalPositiveInverse
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate
meta import DiskCovering.N23.Lower.Geometry.NNEnvelope
meta import DiskCovering.N23.Lower.Geometry.EarCurvature

@[expose] public section

/-! Two deliberately coarse prices which spend no owner arc.  The actual
radial parameter is bounded below first; then a fixed angular tangent
pays its full [0,1/2] error rectangle. There is no optimizer bracket or
sampling. These prices are used only for an actual owner selected inside
an independently established outer-cap resource group. -/

namespace DiskCovering.N23.Lower.Geometry.NNZeroArcPrice
open Root (U)
open Energy.SupportCapacity Exact.Interval DiskCovering.N23.Lower.Geometry.NNZeroArcData
open Energy.SupportCapacity.TangentCertificate

abbrev Certificate := DiskCovering.N23.Lower.Geometry.NNZeroArcData.Certificate

def phaseDen (d : Certificate) : Bounds :=
  addBounds (subBounds (pointBounds (d.radius^2))
    (scaleBounds (mulBounds (pointBounds d.radius) d.cosPhase) 2)) (pointBounds 1)
def phaseSlope (d : Certificate) : Bounds :=
  mulBounds (subBounds (mulBounds (pointBounds d.radius) d.cosPhase) (pointBounds 1))
    (positiveInvBounds (phaseDen d))
def phaseError (d : Certificate) : Bounds :=
  mulBounds (subBounds (phaseSlope d) (pointBounds d.price)) ⟨-d.phase,1/2-d.phase⟩

def Facts (d : Certificate) : Prop :=
  1<d.radius ∧ 0≤d.phase ∧ d.phase≤1/2 ∧ 0≤d.value ∧ d.value<1/2 ∧
  0≤d.sinPhase.lo ∧ 0≤d.sinValue.lo ∧ 0<d.cosValue.lo ∧
  0<d.radius-d.cosPhase.hi ∧ 0<(phaseDen d).lo ∧
  d.sinPhase.hi*d.cosValue.hi≤d.sinValue.lo*(d.radius-d.cosPhase.hi) ∧
  d.value-d.price*d.phase+(phaseError d).hi≤d.bound

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts;infer_instance

def check (d : Certificate) : Bool :=
  decide (Facts d) && checkSinPi d.phase d.sinPhase && checkCosPi d.phase d.cosPhase &&
    checkSinPi d.value d.sinValue && checkCosPi d.value d.cosValue

theorem check_facts {d : Certificate} (h : check d=true) : Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1.1

theorem ordinary_checked : check ordinary=true := by native_decide
theorem repeated_checked : check repeated=true := by native_decide

noncomputable section

theorem trig_sound {d : Certificate} (h : check d=true) :
    Contains d.sinPhase (Real.sin (Real.pi*(d.phase : ℝ))) ∧
    Contains d.cosPhase (Real.cos (Real.pi*(d.phase : ℝ))) ∧
    Contains d.sinValue (Real.sin (Real.pi*(d.value : ℝ))) ∧
    Contains d.cosValue (Real.cos (Real.pi*(d.value : ℝ))) := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨checkSinPi_sound h.1.1.1.2,checkCosPi_sound h.1.1.2,
    checkSinPi_sound h.1.2,checkCosPi_sound h.2⟩

theorem phaseSlope_sound {d : Certificate} (h : check d=true) :
    Contains (phaseSlope d) (DiskCovering.N23.Lower.Geometry.NNEnvelope.angularFirst d.radius d.phase) := by
  obtain ⟨hR,hu0,hu1,hv0,hv1,hsp,hsv,hcv,hquot,hden,hrest⟩:=check_facts h
  have ht:=trig_sound h
  have hp:=mulBounds_contains (pointBounds_contains d.radius) ht.2.1
  have hd:=addBounds_contains (subBounds_contains (pointBounds_contains (d.radius^2))
    (scaleBounds_contains hp 2)) (pointBounds_contains 1)
  have hh:=mulBounds_contains (subBounds_contains hp (pointBounds_contains 1))
    (positiveInvBounds_contains hden hd)
  simpa [phaseSlope,DiskCovering.N23.Lower.Geometry.NNEnvelope.angularFirst,Eden,phaseDen,
    div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hh

theorem value_upper {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.NNEnvelope.angular d.radius d.phase≤(d.value : ℝ) := by
  obtain ⟨hR,hu0,hu1,hv0,hv1,hsp,hsv,hcv,hquot,hden,hvalue,hrest⟩:=check_facts h
  have ht:=trig_sound h
  have hvR0 : (0 : ℝ)≤d.value := by exact_mod_cast hv0
  have hvR1 : (d.value : ℝ)<1/2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 hv1
  have hspR : (0 : ℝ)≤d.sinPhase.lo := by exact_mod_cast hsp
  have hsvR : (0 : ℝ)≤d.sinValue.lo := by exact_mod_cast hsv
  have hcvR : (0 : ℝ)<d.cosValue.lo := by exact_mod_cast hcv
  have hsin0:=hsvR.trans ht.2.2.1.1
  have hcos0:=hcvR.trans_le ht.2.2.2.1
  have hq : (0 : ℝ)<(d.radius : ℝ)-(d.cosPhase.hi : ℝ) := by exact_mod_cast hquot
  have hval : (d.sinPhase.hi : ℝ)*(d.cosValue.hi : ℝ)≤
      (d.sinValue.lo : ℝ)*((d.radius : ℝ)-(d.cosPhase.hi : ℝ)) := by exact_mod_cast hvalue
  have harg : Real.sin (Real.pi*(d.phase : ℝ))/
      ((d.radius : ℝ)-Real.cos (Real.pi*(d.phase : ℝ)))≤Real.tan (Real.pi*(d.value : ℝ)) := by
    rw [Real.tan_eq_sin_div_cos]
    apply (div_le_div_iff₀ (hq.trans_le (sub_le_sub_left ht.2.1.2 _)) hcos0).mpr
    have hl:=mul_le_mul ht.1.2 ht.2.2.2.2 hcos0.le ((hspR.trans ht.1.1).trans ht.1.2)
    have hr:=mul_le_mul ht.2.2.1.1 (sub_le_sub_left ht.2.1.2 _) hq.le hsin0
    exact hl.trans (hval.trans hr)
  have hh:=Real.arctan_mono harg
  rw [Real.arctan_tan (by nlinarith [Real.pi_pos] : -(Real.pi/2)<Real.pi*(d.value : ℝ))
    (by nlinarith [Real.pi_pos] : Real.pi*(d.value : ℝ)<Real.pi/2)] at hh
  change Real.arctan _/Real.pi≤_
  exact (div_le_iff₀ Real.pi_pos).mpr (by nlinarith only [hh])

theorem certificate_sound {d : Certificate} (h : check d=true)
    {u : ℝ} (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    DiskCovering.N23.Lower.Geometry.NNEnvelope.angular d.radius u-(d.price : ℝ)*u≤(d.bound : ℝ) := by
  obtain ⟨hR,hu0,hu1,hv0,hv1,hsp,hsv,hcv,hquot,hden,hvalue,hfinal⟩:=check_facts h
  have hR' : (1 : ℝ)<d.radius := by exact_mod_cast hR
  have hu₀ : (d.phase : ℝ)∈Set.Icc (0 : ℝ) (1/2) :=
    ⟨by exact_mod_cast hu0,by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hu1⟩
  have ht:=DiskCovering.N23.Lower.Geometry.NNEnvelope.angular_le_tangent hR' hu₀ hu
  have hs:=subBounds_contains (phaseSlope_sound h) (pointBounds_contains d.price)
  have hr : Contains ⟨-d.phase,1/2-d.phase⟩ (u-(d.phase : ℝ)) := by
    constructor <;> push_cast <;> linarith [hu.1,hu.2]
  have hm:=(mulBounds_contains hs hr).2
  have hv:=value_upper h
  have hf : (d.value : ℝ)-(d.price : ℝ)*(d.phase : ℝ)+((phaseError d).hi : ℝ)≤d.bound := by
    exact_mod_cast hfinal
  change (DiskCovering.N23.Lower.Geometry.NNEnvelope.angularFirst d.radius d.phase-(d.price : ℝ))*(u-(d.phase : ℝ))≤((phaseError d).hi : ℝ) at hm
  nlinarith only [ht,hm,hv,hf]

theorem angular_antitone_radius {R₀ R u : ℝ} (hR₀ : 1<R₀) (hR : R₀≤R)
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    Ecore R (Real.pi*u)≤Ecore R₀ (Real.pi*u) := by
  have hs : 0≤Real.sin (Real.pi*u) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by nlinarith [Real.pi_pos,hu.1]) (by nlinarith [Real.pi_pos,hu.2])
  have hd₀ : 0<R₀-Real.cos (Real.pi*u) := by linarith [Real.cos_le_one (Real.pi*u)]
  have hd : 0<R-Real.cos (Real.pi*u) := by linarith
  have hq : Real.sin (Real.pi*u)/(R-Real.cos (Real.pi*u))≤
      Real.sin (Real.pi*u)/(R₀-Real.cos (Real.pi*u)) := by
    apply (div_le_div_iff₀ hd hd₀).2
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hR _) hs
  exact div_le_div_of_nonneg_right (Real.arctan_mono hq) Real.pi_pos.le

/-- No arc resource is charged for this one actual ordinary owner. -/
theorem ordinary_zero_arc_bound {a u : ℝ} (ha : a∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    E U a u-(23/100 : ℝ)*u≤21/200 := by
  have hT:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hm:=angular_antitone_radius (R₀:=2) (R:=radialT U a-1) (by norm_num) (by linarith) hu
  have hp:=certificate_sound ordinary_checked hu
  norm_num only [ordinary,DiskCovering.N23.Lower.Geometry.NNEnvelope.angular,Rat.cast_div,Rat.cast_ofNat] at hp
  change Ecore (radialT U a-1) (Real.pi*u)-(23/100 : ℝ)*u≤21/200
  linarith only [hm,hp]

/-- The NN price pays both ORIGINAL phases through its merged phase.
The physical transport of that relation is supplied by NormalPair. -/
theorem repeated_zero_arc_bound {a u : ℝ} (ha : a∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    Ecore (radialT U a/2) (Real.pi*u)-2*(23/100 : ℝ)*u≤137/1000 := by
  have hT:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hm:=angular_antitone_radius (R₀:=3/2) (R:=radialT U a/2) (by norm_num) (by linarith) hu
  have hp:=certificate_sound repeated_checked hu
  norm_num only [repeated,DiskCovering.N23.Lower.Geometry.NNEnvelope.angular,Rat.cast_div,Rat.cast_ofNat] at hp
  linarith only [hm,hp]

end
end DiskCovering.N23.Lower.Geometry.NNZeroArcPrice
