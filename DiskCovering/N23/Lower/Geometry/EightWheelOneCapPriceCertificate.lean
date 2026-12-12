module

public import DiskCovering.N23.Lower.Geometry.OneCapPriceCertificate

@[expose] public section

/-! One prescribed point for the eight-wheel phase price 23/100.
The U/3U cap geometry is the already checked seven-wheel geometry at the
same physical anchor. Only the E phase price changes. Its full physical
arc tangent error is retained, including both endpoints. -/
namespace DiskCovering.N23.Lower.Geometry.EightWheelOneCapPriceCertificate
open Root (U gapCap)

open Energy.SupportCapacity Exact.Interval
open DiskCovering.N23.Lower.Geometry.OneCapEnvelope

structure Certificate where
  normal : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  geometry : DiskCovering.N23.Lower.Geometry.OneCapPriceCertificate.CapPoint
  deriving DecidableEq,Repr

def slope (d : Certificate) : Bounds :=
  subBounds (subBounds (pointBounds (1/2)) (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.normal))
    (DiskCovering.N23.Lower.Geometry.OneCapPriceCertificate.capNegative d.geometry)

def value (d : Certificate) : ℚ :=
  d.normal.value-d.normal.eta*d.normal.phase+(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError d.normal).hi+
    d.normal.anchor/2+d.geometry.beta

def arcError (d : Certificate) : Bounds :=
  mulBounds (slope d) ⟨-d.normal.anchor,gapCap-d.normal.anchor⟩

def upper (d : Certificate) : ℚ := value d+(arcError d).hi

def Facts (d : Certificate) : Prop :=
  d.normal.kind=.E ∧ d.normal.eta=23/100 ∧ d.normal.anchor=7/192 ∧
  d.geometry.normal.anchor=d.normal.anchor ∧ upper d≤24533/100000

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts;infer_instance

def check (d : Certificate) : Bool :=
  DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.normal && DiskCovering.N23.Lower.Geometry.OneCapPriceCertificate.capCheck d.geometry && decide (Facts d)

theorem check_parts {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.normal=true ∧
      DiskCovering.N23.Lower.Geometry.OneCapPriceCertificate.capCheck d.geometry=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,of_decide_eq_true h.2⟩

noncomputable section

def pricedValue (η a : ℝ) : ℝ := pricedEnvelope .E U η a+allowance a
def pricedFirst (η a : ℝ) : ℝ :=
  envelopeFirst .E U η a+1/2+DiskCovering.N23.Lower.Geometry.OneCapEnvelope.profileFirst (distance a)*(U*radialFirst U a)

/-- The geometric tangent is independent of the phase price. Its
negative profile derivative multiplies the convex radial tangent with
the correct inequality direction. -/
theorem pricedValue_le_tangent {η a₀ a : ℝ}
    (hη : η∈Set.Icc (0 : ℝ) (3/10))
    (ha₀ : a₀∈Set.Ico 0 (maxArc U)) (ha : a∈physicalDomain U) :
    pricedValue η a≤pricedValue η a₀+pricedFirst η a₀*(a-a₀) := by
  have hE := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_le_tangent .E hη ha₀ ha
  have h₀ := distance_mem ⟨ha₀.1,ha₀.2.le⟩
  have hP := profile_le_tangent h₀ (distance_mem ha)
  have hR := distance_le_tangent ha₀ ha
  have hmul := mul_le_mul_of_nonpos_left
    (show U*radialFirst U a₀*(a-a₀)≤distance a-distance a₀ by linarith only [hR])
    (profileFirst_nonpos h₀)
  unfold pricedValue pricedFirst allowance
  nlinarith only [hE,hP,hmul]

theorem pricedFirst_eq {η a : ℝ} (ha : a∈Set.Ico 0 (maxArc U)) :
    pricedFirst η a=envelopeFirst .E U η a+1/2-
      (Real.sin (Real.pi*a)*radialT U a*((distance a)^2+9*U^2-1)*U)/
      (4*radialRoot U a*(distance a)^2*DiskCovering.N23.Lower.Geometry.OneCapEnvelope.profileRoot (distance a)) := by
  have h := DiskCovering.N23.Lower.Geometry.OneCapEnvelope.first_eq ha
  unfold pricedFirst DiskCovering.N23.Lower.Geometry.OneCapEnvelope.first at *
  linarith only [h]

theorem value_upper {d : Certificate} (h : check d=true) :
    pricedValue (23/100) d.normal.anchor≤(value d : ℝ) := by
  obtain ⟨hE,hG,hk,hη,ha,hmatch,hupper⟩ := check_parts h
  have he := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_upper hE
  rw [hk,hη] at he
  have hg := DiskCovering.N23.Lower.Geometry.OneCapPriceCertificate.cap_profile_upper hG
  rw [hmatch] at hg
  unfold pricedValue allowance value
  rw [hη]
  push_cast
  linarith only [he,hg]

theorem slope_contains {d : Certificate} (h : check d=true) :
    Contains (slope d) (pricedFirst (23/100) d.normal.anchor) := by
  obtain ⟨hE,hG,hk,hη,ha,hmatch,hupper⟩ := check_parts h
  have he := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope_sound hE
  rw [hk,hη] at he
  have hg := DiskCovering.N23.Lower.Geometry.OneCapPriceCertificate.capNegative_contains hG
  rw [hmatch] at hg
  have hh := subBounds_contains (subBounds_contains (pointBounds_contains (1/2 : ℚ)) he) hg
  rw [pricedFirst_eq (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem hE)]
  convert hh using 1 <;> first | rfl | (push_cast;ring)

theorem sound {d : Certificate} (h : check d=true) {a u : ℝ}
    (ha : a∈physicalDomain U) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    E U a u-(23/100 : ℝ)*u+DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance a≤24533/100000 := by
  have hf := check_parts h
  have ht := pricedValue_le_tangent
    (show (23/100 : ℝ)∈Set.Icc (0 : ℝ) (3/10) by norm_num)
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem hf.1) ha
  have hv := value_upper h
  have hb : Contains ⟨-d.normal.anchor,gapCap-d.normal.anchor⟩
      (a-(d.normal.anchor : ℝ)) := by
    constructor
    · push_cast
      linarith only [ha.1]
    · push_cast
      have hc := ha.2.trans DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap
      linarith only [hc]
  have hs := (mulBounds_contains (slope_contains h) hb).2
  have hupper : (upper d : ℝ)≤24533/100000 := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hf.2.2.2.2.2.2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at hcast
    exact hcast
  have hg : pricedValue (23/100) a≤(upper d : ℝ) := by
    dsimp only [upper]
    push_cast
    change pricedFirst (23/100) d.normal.anchor*(a-(d.normal.anchor : ℝ))≤
      ((arcError d).hi : ℝ) at hs
    linarith only [ht,hv,hs]
  have hm := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E ha
    (show (23/100 : ℝ)∈Set.Icc (0 : ℝ) (3/10) by norm_num) hu
  unfold pricedValue at hg
  linarith only [hm,hg,hupper]

end
end DiskCovering.N23.Lower.Geometry.EightWheelOneCapPriceCertificate
