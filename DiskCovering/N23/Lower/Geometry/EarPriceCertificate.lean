module

public import DiskCovering.N23.Lower.Geometry.EarCurvature
public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate

@[expose] public section

/-! A pair of analytic tangents proves each complete physical-arc bound.
The phase tangent bounds the actual attained maximum, including the error
of a rational trial phase.  The arc tangent then uses the proved N23 E/J
concavity.  Only rational arithmetic, square-root gates and the shared
rational trigonometric checks occur in `check`.
-/
namespace DiskCovering.N23.Lower.Geometry.EarPriceCertificate
open Root (U gapCap upperRadiusQ)

open Energy.SupportCapacity Exact.Interval
open Energy.SupportCapacity.TangentCertificate

structure Certificate where
  kind : PricedKind
  eta : ℚ
  anchor : ℚ
  phase : ℚ
  value : ℚ
  price : ℚ
  intercept : ℚ
  sinAnchor : Bounds
  cosAnchor : Bounds
  sinPhase : Bounds
  cosPhase : Bounds
  sinValue : Bounds
  cosValue : Bounds
  root : Bounds
  profileRoot : Bounds
  priceRoot : Bounds
  chordRoot : Bounds
  deriving DecidableEq, Repr

def radicand (d : Certificate) : Bounds :=
  subBounds (pointBounds (upperRadiusQ^2)) (nonnegativePowBounds d.sinAnchor 2)
def radial (d : Certificate) : Bounds :=
  scaleBounds (subBounds d.cosAnchor d.root) upperRadiusQ⁻¹
def shifted (d : Certificate) : Bounds := subBounds (radial d) (pointBounds d.kind.shift)
def profileRadicand (d : Certificate) : Bounds :=
  subBounds (nonnegativePowBounds (shifted d) 2) (pointBounds 1)
def factor (d : Certificate) : ℚ := if d.kind = .E then 1+d.eta else 1
def priceRadicand (d : Certificate) : Bounds :=
  subBounds (pointBounds ((factor d)^2))
    (scaleBounds (nonnegativePowBounds (shifted d) 2) (d.eta^2))
def chordRadicand (d : Certificate) : Bounds :=
  subBounds (nonnegativePowBounds (shifted d) 2) (nonnegativePowBounds d.sinPhase 2)
def phaseDen (d : Certificate) : Bounds :=
  addBounds (subBounds (nonnegativePowBounds (shifted d) 2)
    (scaleBounds (mulBounds (shifted d) d.cosPhase) 2)) (pointBounds 1)
def phaseSlope (d : Certificate) : Bounds :=
  if d.kind = .E then
    mulBounds (subBounds (mulBounds (shifted d) d.cosPhase) (pointBounds 1))
      (positiveInvBounds (phaseDen d))
  else mulBounds d.cosPhase (positiveInvBounds d.chordRoot)
def slopeDen (d : Certificate) : Bounds :=
  mulBounds (mulBounds d.root (shifted d)) d.profileRoot
def negativeSlope (d : Certificate) : Bounds :=
  mulBounds (mulBounds (mulBounds d.priceRoot d.sinAnchor) (radial d))
    (positiveInvBounds (slopeDen d))
def phaseError (d : Certificate) : Bounds :=
  mulBounds (subBounds (phaseSlope d) (pointBounds d.eta)) ⟨-d.phase,1/2-d.phase⟩
def arcError (d : Certificate) : Bounds :=
  mulBounds (subBounds (pointBounds d.price) (negativeSlope d)) ⟨-d.anchor,gapCap-d.anchor⟩

def Facts (d : Certificate) : Prop :=
  0 ≤ d.eta ∧ d.eta ≤ 3/10 ∧
  0 ≤ d.anchor ∧ d.anchor ≤ 1/2 ∧
  0 ≤ d.phase ∧ d.phase ≤ 1/2 ∧
  0 ≤ d.value ∧ d.value < 1/2 ∧
  0 ≤ d.sinAnchor.lo ∧ d.sinAnchor.hi < upperRadiusQ ∧
  CheckSqrt (radicand d) d.root ∧ 0 < d.root.lo ∧
  1 < (shifted d).lo ∧
  CheckSqrt (profileRadicand d) d.profileRoot ∧
  CheckSqrt (priceRadicand d) d.priceRoot ∧
  0 ≤ d.sinPhase.lo ∧
  CheckSqrt (chordRadicand d) d.chordRoot ∧
  0 < (phaseDen d).lo ∧ 0 < d.chordRoot.lo ∧ 0 < (slopeDen d).lo ∧
  0 ≤ d.sinValue.lo ∧ 0 < d.cosValue.lo ∧
  0 < (shifted d).lo-d.cosPhase.hi ∧
  (if d.kind = .E then
    d.sinPhase.hi*d.cosValue.hi ≤ d.sinValue.lo*((shifted d).lo-d.cosPhase.hi)
   else d.sinPhase.hi ≤ (shifted d).lo*d.sinValue.lo) ∧
  d.value-d.eta*d.phase+(phaseError d).hi+d.price*d.anchor+(arcError d).hi ≤ d.intercept

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts; infer_instance

def check (d : Certificate) : Bool :=
  decide (Facts d) && checkSinPi d.anchor d.sinAnchor && checkCosPi d.anchor d.cosAnchor &&
  checkSinPi d.phase d.sinPhase && checkCosPi d.phase d.cosPhase &&
  checkSinPi d.value d.sinValue && checkCosPi d.value d.cosValue

theorem check_facts {d : Certificate} (h : check d = true) : Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1.1.1.1

noncomputable section

theorem trig_sound {d : Certificate} (h : check d = true) :
    Contains d.sinAnchor (Real.sin (Real.pi*(d.anchor : ℝ))) ∧
    Contains d.cosAnchor (Real.cos (Real.pi*(d.anchor : ℝ))) ∧
    Contains d.sinPhase (Real.sin (Real.pi*(d.phase : ℝ))) ∧
    Contains d.cosPhase (Real.cos (Real.pi*(d.phase : ℝ))) ∧
    Contains d.sinValue (Real.sin (Real.pi*(d.value : ℝ))) ∧
    Contains d.cosValue (Real.cos (Real.pi*(d.value : ℝ))) := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨checkSinPi_sound h.1.1.1.1.1.2, checkCosPi_sound h.1.1.1.1.2,
    checkSinPi_sound h.1.1.1.2, checkCosPi_sound h.1.1.2,
    checkSinPi_sound h.1.2, checkCosPi_sound h.2⟩

theorem eta_mem {d : Certificate} (h : check d = true) :
    (d.eta : ℝ) ∈ Set.Icc (0 : ℝ) (3/10) := by
  have hf := check_facts h
  exact ⟨by exact_mod_cast hf.1, by simpa using (Rat.cast_le (K := ℝ)).mpr hf.2.1⟩

theorem anchor_mem {d : Certificate} (h : check d = true) :
    (d.anchor : ℝ) ∈ Set.Ico 0 (maxArc U) := by
  obtain ⟨hη0,hη1,ha0,ha1,hu0,hu1,hv0,hv1,hs0,hsU,hrest⟩ := check_facts h
  have hs := (trig_sound h).1
  have haR0 : (0 : ℝ) ≤ d.anchor := by exact_mod_cast ha0
  have haR1 : (d.anchor : ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr ha1
  have hsin : Real.sin (Real.pi*(d.anchor : ℝ)) < U :=
    hs.2.trans_lt (by simpa [U] using (Rat.cast_lt (K := ℝ)).mpr hsU)
  refine ⟨haR0, ?_⟩
  by_contra! hn
  have he : Real.arcsin U ≤ Real.pi*(d.anchor : ℝ) := by
    apply (div_le_iff₀ Real.pi_pos).mp at hn
    simpa only [maxArc, mul_comm] using hn
  have hh := Real.sin_le_sin_of_le_of_le_pi_div_two (Real.neg_pi_div_two_le_arcsin U)
    (by nlinarith [Real.pi_pos] : Real.pi*(d.anchor : ℝ) ≤ Real.pi/2) he
  rw [Real.sin_arcsin (by linarith [DiskCovering.N23.Lower.Geometry.EarCurvature.upper_pos])
    (by linarith [DiskCovering.N23.Lower.Geometry.EarCurvature.upper_lt_quarter])] at hh
  linarith

theorem radial_sound {d : Certificate} (h : check d = true) :
    Contains (radial d) (radialT U d.anchor) ∧ Contains d.root (radialRoot U d.anchor) := by
  obtain ⟨hη0,hη1,ha0,ha1,hu0,hu1,hv0,hv1,hs0,hsU,hroot,hrest⟩ := check_facts h
  have ht := trig_sound h
  have hr := Exact.Interval.sqrt hroot (subBounds_contains (pointBounds_contains (upperRadiusQ^2))
    (nonnegativePowBounds_contains hs0 ht.1 2))
  have hr' : Contains d.root (radialRoot U d.anchor) := by
    simpa only [radicand, radialRoot, U, Rat.cast_pow] using hr
  refine ⟨?_,hr'⟩
  have hh := scaleBounds_contains (subBounds_contains ht.2.1 hr') upperRadiusQ⁻¹
  simpa only [radial, radialT, outerRadius, U, div_eq_mul_inv, Rat.cast_inv] using hh

theorem shifted_sound {d : Certificate} (h : check d = true) :
    Contains (shifted d) (radialT U d.anchor-(d.kind.shift : ℝ)) := by
  simpa only [shifted, Rat.cast_natCast] using
    subBounds_contains (radial_sound h).1 (pointBounds_contains (d.kind.shift : ℚ))

theorem roots_sound {d : Certificate} (h : check d = true) :
    Contains d.profileRoot (Energy.SupportCapacity.profileRoot d.kind.shift 1 (radialT U d.anchor)) ∧
    Contains d.priceRoot (Energy.SupportCapacity.priceRoot d.kind.shift
      ((priceFactor d.kind d.eta)^2) d.eta (radialT U d.anchor)) ∧
    Contains d.chordRoot (Jroot (radialT U d.anchor-(d.kind.shift : ℝ)) (Real.pi*d.phase)) := by
  obtain ⟨hη0,hη1,ha0,ha1,hu0,hu1,hv0,hv1,hs0,hsU,hroot,hr0,hX,hprof,hprice,hsp,hchord,hrest⟩ :=
    check_facts h
  have hX0 : 0 ≤ (shifted d).lo := by linarith
  have hx := nonnegativePowBounds_contains hX0 (shifted_sound h) 2
  have hp := Exact.Interval.sqrt hprof (subBounds_contains hx (pointBounds_contains 1))
  have hfactor : ((factor d : ℚ) : ℝ) = priceFactor d.kind (d.eta : ℝ) := by
    cases hk : d.kind <;> simp [factor, hk, priceFactor]
  have hz := Exact.Interval.sqrt hprice
    (subBounds_contains (pointBounds_contains ((factor d)^2)) (scaleBounds_contains hx (d.eta^2)))
  have hc := Exact.Interval.sqrt hchord (subBounds_contains hx
    (nonnegativePowBounds_contains hsp (trig_sound h).2.2.1 2))
  refine ⟨?_,?_,?_⟩
  · simpa only [profileRadicand, Energy.SupportCapacity.profileRoot, Rat.cast_one, one_pow] using hp
  · simpa only [priceRadicand, Energy.SupportCapacity.priceRoot, Rat.cast_pow, hfactor,
      mul_comm] using hz
  · simpa only [chordRadicand, Jroot] using hc

theorem phaseSlope_sound {d : Certificate} (h : check d = true) :
    Contains (phaseSlope d) (angularFirst d.kind (radialT U d.anchor) d.phase) := by
  obtain ⟨hη0,hη1,ha0,ha1,hu0,hu1,hv0,hv1,hs0,hsU,hroot,hr0,hX,hprof,hprice,hsp,hchord,
    hden,hc0,hrest⟩ := check_facts h
  have ht := trig_sound h
  have hx := shifted_sound h
  have hX0 : 0 ≤ (shifted d).lo := by linarith
  have hprod := mulBounds_contains hx ht.2.2.2.1
  have hd := addBounds_contains
    (subBounds_contains (nonnegativePowBounds_contains hX0 hx 2)
      (scaleBounds_contains hprod 2)) (pointBounds_contains 1)
  cases hk : d.kind with
  | E =>
    have hh := mulBounds_contains (subBounds_contains hprod (pointBounds_contains 1))
      (positiveInvBounds_contains hden hd)
    simpa [phaseSlope, hk, angularFirst, Eden, phaseDen, Energy.SupportCapacity.PricedKind.shift,
      div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hh
  | J =>
    have hh := mulBounds_contains ht.2.2.2.1
      (positiveInvBounds_contains hc0 (roots_sound h).2.2)
    simpa [phaseSlope, hk, angularFirst, Energy.SupportCapacity.PricedKind.shift, div_eq_mul_inv] using hh

theorem negativeSlope_sound {d : Certificate} (h : check d = true) :
    Contains (negativeSlope d) (-envelopeFirst d.kind U d.eta d.anchor) := by
  obtain ⟨hη0,hη1,ha0,ha1,hu0,hu1,hv0,hv1,hs0,hsU,hroot,hr0,hX,hprof,hprice,hsp,hchord,
    hden,hc0,hd0,hrest⟩ := check_facts h
  have ht := trig_sound h
  have hr := radial_sound h
  have hx := shifted_sound h
  have hw := roots_sound h
  have hd := mulBounds_contains (mulBounds_contains hr.2 hx) hw.1
  have hn := mulBounds_contains (mulBounds_contains hw.2.1 ht.1) hr.1
  have hh := mulBounds_contains hn (positiveInvBounds_contains hd0 hd)
  have hrootR : 0 < radialRoot U d.anchor :=
    (show (0 : ℝ) < d.root.lo by exact_mod_cast hr0).trans_le hr.2.1
  have hXR : 1 < radialT U d.anchor-(d.kind.shift : ℝ) :=
    (show (1 : ℝ) < (shifted d).lo by exact_mod_cast hX).trans_le hx.1
  have hwR := profileRoot_pos (j := d.kind.shift) (c := 1)
    (T := radialT U d.anchor) (by norm_num) hXR
  have hid :
      Energy.SupportCapacity.priceRoot d.kind.shift ((priceFactor d.kind d.eta)^2) d.eta
        (radialT U d.anchor) * Real.sin (Real.pi*(d.anchor : ℝ)) * radialT U d.anchor *
        (radialRoot U d.anchor * (radialT U d.anchor-(d.kind.shift : ℝ)) *
          Energy.SupportCapacity.profileRoot d.kind.shift 1 (radialT U d.anchor))⁻¹ =
      -envelopeFirst d.kind U d.eta d.anchor := by
    unfold envelopeFirst pricedFirst profileFirst radialFirst
    field_simp [Real.pi_ne_zero, hrootR.ne', hwR.ne', show
      radialT U d.anchor-(d.kind.shift : ℝ) ≠ 0 by linarith]
  exact hid ▸ hh

theorem value_upper {d : Certificate} (h : check d = true) :
    angularCapacity d.kind (radialT U d.anchor) d.phase ≤ (d.value : ℝ) := by
  obtain ⟨hη0,hη1,ha0,ha1,hu0,hu1,hv0,hv1,hs0,hsU,hroot,hr0,hX,hprof,hprice,hsp,hchord,
    hden,hc0,hd0,hsv,hcv,hquot,hvalue,hrest⟩ := check_facts h
  have ht := trig_sound h
  have hx := shifted_sound h
  have hvR0 : (0 : ℝ) ≤ d.value := by exact_mod_cast hv0
  have hvR1 : (d.value : ℝ) < 1/2 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hv1
  have hsvR : (0 : ℝ) ≤ d.sinValue.lo := by exact_mod_cast hsv
  have hcvR : (0 : ℝ) < d.cosValue.lo := by exact_mod_cast hcv
  have hsphaseR : (0 : ℝ) ≤ d.sinPhase.lo := by exact_mod_cast hsp
  have hsin0 := hsvR.trans ht.2.2.2.2.1.1
  have hcos0 := hcvR.trans_le ht.2.2.2.2.2.1
  have hX0 : (0 : ℝ) < (shifted d).lo := by exact_mod_cast (show (0 : ℚ)<(shifted d).lo by linarith)
  cases hk : d.kind with
  | E =>
    have hval : (d.sinPhase.hi : ℝ)*(d.cosValue.hi : ℝ) ≤
        (d.sinValue.lo : ℝ)*((shifted d).lo-(d.cosPhase.hi : ℝ)) := by
      have hv := hvalue
      simp only [hk] at hv
      exact_mod_cast hv
    have hq : (0 : ℝ) < (shifted d).lo-(d.cosPhase.hi : ℝ) := by exact_mod_cast hquot
    have hpos : 0 < radialT U d.anchor - 1 - Real.cos (Real.pi * (d.phase : ℝ)) := by
      simpa [hk, Energy.SupportCapacity.PricedKind.shift] using hq.trans_le (sub_le_sub hx.1 ht.2.2.2.1.2)
    have harg : Real.sin (Real.pi*(d.phase : ℝ)) /
        (radialT U d.anchor-1-Real.cos (Real.pi*(d.phase : ℝ))) ≤
        Real.tan (Real.pi*(d.value : ℝ)) := by
      rw [Real.tan_eq_sin_div_cos]
      apply (div_le_div_iff₀ hpos hcos0).mpr
      have hleft := mul_le_mul ht.2.2.1.2 ht.2.2.2.2.2.2
        hcos0.le ((hsphaseR.trans ht.2.2.1.1).trans ht.2.2.1.2)
      have hright := mul_le_mul ht.2.2.2.2.1.1
        (sub_le_sub hx.1 ht.2.2.2.1.2) hq.le hsin0
      simpa [hk, Energy.SupportCapacity.PricedKind.shift] using hleft.trans (hval.trans hright)
    have hh := Real.arctan_mono harg
    rw [Real.arctan_tan (by nlinarith [Real.pi_pos] : -(Real.pi/2) < Real.pi*(d.value : ℝ))
      (by nlinarith [Real.pi_pos] : Real.pi*(d.value : ℝ) < Real.pi/2)] at hh
    change Real.arctan _/Real.pi ≤ _
    exact (div_le_iff₀ Real.pi_pos).mpr (by nlinarith only [hh])
  | J =>
    have hval : (d.sinPhase.hi : ℝ) ≤ (shifted d).lo*(d.sinValue.lo : ℝ) := by
      have hv := hvalue
      simp only [hk, reduceCtorEq, ite_false] at hv
      exact_mod_cast hv
    have harg : Real.sin (Real.pi*(d.phase : ℝ))/(radialT U d.anchor-2) ≤
        Real.sin (Real.pi*(d.value : ℝ)) := by
      apply (div_le_iff₀ (by simpa [hk,Energy.SupportCapacity.PricedKind.shift] using hX0.trans_le hx.1)).mpr
      have hm := mul_le_mul hx.1 ht.2.2.2.2.1.1 hsvR (hX0.le.trans hx.1)
      simpa [hk,Energy.SupportCapacity.PricedKind.shift,mul_comm] using ht.2.2.1.2.trans (hval.trans hm)
    have hh := Real.arcsin_le_arcsin harg
    rw [Real.arcsin_sin (by nlinarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi*(d.value : ℝ))
      (by nlinarith [Real.pi_pos] : Real.pi*(d.value : ℝ) ≤ Real.pi/2)] at hh
    change Real.arcsin _/Real.pi ≤ _
    exact (div_le_iff₀ Real.pi_pos).mpr (by nlinarith only [hh])

theorem envelope_upper {d : Certificate} (h : check d = true) :
    pricedEnvelope d.kind U d.eta d.anchor ≤
      (d.value : ℝ)-(d.eta : ℝ)*(d.phase : ℝ)+((phaseError d).hi : ℝ) := by
  have hf := check_facts h
  have ha := anchor_mem h
  have hη := eta_mem h
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1,ha.2.le⟩).2.2.1
  have hp := (DiskCovering.N23.Lower.Geometry.EarCurvature.local_price ⟨ha.1,ha.2.le⟩ hη).le
  have hu := optimizer_mem d.kind hT hη.1 hp
  have hu₀ : (d.phase : ℝ) ∈ Set.Icc (0 : ℝ) (1/2) :=
    ⟨by exact_mod_cast hf.2.2.2.2.1, by simpa using (Rat.cast_le (K := ℝ)).mpr hf.2.2.2.2.2.1⟩
  have ht := angular_le_tangent d.kind hT hu₀ hu
  have hs := subBounds_contains (phaseSlope_sound h) (pointBounds_contains d.eta)
  have hr : Contains ⟨-d.phase,1/2-d.phase⟩
      (optimizer d.kind d.eta (radialT U d.anchor)-(d.phase : ℝ)) := by
    constructor <;> push_cast <;> linarith [hu.1,hu.2]
  have hm := (mulBounds_contains hs hr).2
  change _ ≤ ((phaseError d).hi : ℝ) at hm
  have hv := value_upper h
  change angularCapacity d.kind (radialT U d.anchor)
      (optimizer d.kind d.eta (radialT U d.anchor)) -
      (d.eta : ℝ)*optimizer d.kind d.eta (radialT U d.anchor) ≤ _
  change (angularFirst d.kind (radialT U d.anchor) d.phase-(d.eta : ℝ))*
    (optimizer d.kind d.eta (radialT U d.anchor)-(d.phase : ℝ)) ≤ _ at hm
  nlinarith only [ht,hm,hv]

theorem sound {d : Certificate} (h : check d = true)
    (hA : maxArc U ≤ (gapCap : ℝ)) {a u : ℝ}
    (ha : a ∈ physicalDomain U) (hu : u ∈ Set.Icc (0 : ℝ) (1/2)) :
    chordCapacity d.kind U a u ≤
      (d.intercept : ℝ)-(d.price : ℝ)*a+(d.eta : ℝ)*u := by
  have ht := DiskCovering.N23.Lower.Geometry.EarCurvature.chordCapacity_le_tangent d.kind (eta_mem h) (anchor_mem h) ha hu
  have hv := envelope_upper h
  have hs := subBounds_contains (pointBounds_contains d.price) (negativeSlope_sound h)
  have hr : Contains ⟨-d.anchor,gapCap-d.anchor⟩ (a-(d.anchor : ℝ)) := by
    constructor <;> push_cast <;> linarith [ha.1,ha.2,hA]
  have hm := (mulBounds_contains hs hr).2
  change _ ≤ ((arcError d).hi : ℝ) at hm
  obtain ⟨hη0,hη1,ha0,ha1,hu0,hu1,hv0,hv1,hs0,hsU,hroot,hr0,hX,hprof,hprice,hsp,hchord,
    hden,hc0,hd0,hsv,hcv,hquot,hvalue,hfinal⟩ := check_facts h
  have hf : (d.value : ℝ)-(d.eta : ℝ)*(d.phase : ℝ)+((phaseError d).hi : ℝ)+
      (d.price : ℝ)*(d.anchor : ℝ)+((arcError d).hi : ℝ) ≤ (d.intercept : ℝ) := by
    exact_mod_cast hfinal
  change ((d.price : ℝ)- -envelopeFirst d.kind U d.eta d.anchor)*
    (a-(d.anchor : ℝ)) ≤ _ at hm
  nlinarith only [ht,hv,hm,hf]

theorem envelope_sound {d : Certificate} (h : check d = true)
    (hA : maxArc U ≤ (gapCap : ℝ)) {a : ℝ} (ha : a ∈ physicalDomain U) :
    pricedEnvelope d.kind U d.eta a ≤ (d.intercept : ℝ)-(d.price : ℝ)*a := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hη := eta_mem h
  have hu := optimizer_mem d.kind hT hη.1 (DiskCovering.N23.Lower.Geometry.EarCurvature.local_price ha hη).le
  have hh := sound h hA ha hu
  change chordCapacity d.kind U a (optimizer d.kind d.eta (radialT U a))-
    (d.eta : ℝ)*optimizer d.kind d.eta (radialT U a) ≤ _
  linarith only [hh]

/-- A rational supporting line with its negative slope rounded down in
the variable coefficient and up in the nonnegative anchor coefficient. -/
theorem linear_envelope {d : Certificate} (h : check d = true) {a : ℝ}
    (ha : a ∈ physicalDomain U) :
    pricedEnvelope d.kind U d.eta a ≤
      (d.value : ℝ)-(d.eta : ℝ)*(d.phase : ℝ)+((phaseError d).hi : ℝ)+
      ((negativeSlope d).hi : ℝ)*(d.anchor : ℝ)-((negativeSlope d).lo : ℝ)*a := by
  have ht := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_le_tangent d.kind (eta_mem h) (anchor_mem h) ha
  have hv := envelope_upper h
  have hd := negativeSlope_sound h
  have h₀ := mul_le_mul_of_nonneg_right hd.1 ha.1
  have h₁ := mul_le_mul_of_nonneg_right hd.2 (anchor_mem h).1
  nlinarith only [ht,hv,h₀,h₁]

end
end DiskCovering.N23.Lower.Geometry.EarPriceCertificate
