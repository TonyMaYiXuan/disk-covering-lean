module

public import DiskCovering.N23.Lower.Geometry.EarPriceCertificate

@[expose] public section

/-! The original five-arc geometry is now consumed by two patch ports.
One J point at a=31/600 controls its half-envelope. The same real
half-derivative is retained in both supporting lines. The checker only
accepts eta=0, this prescribed anchor, a checked point upper bound and
a half-slope in [0,1873/1000]. No phase or arc search is an assumption.
-/
namespace DiskCovering.N23.Lower.Geometry.FiveArcPatchPriceCertificate
open Root (U)

open Energy.SupportCapacity Exact.Interval

def anchorQ : ℚ := 31/600
def priceQ : ℚ := 1873/1000
def pointUpperQ : ℚ := 31963/100000
def arcUpperQ : ℚ := 27/100

structure Certificate where
  patch : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  deriving DecidableEq, Repr

def pointUpper (d : Certificate) : ℚ :=
  d.patch.value-d.patch.eta*d.patch.phase+
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError d.patch).hi

def Facts (d : Certificate) : Prop :=
  d.patch.kind=.J ∧ d.patch.eta=0 ∧ d.patch.anchor=anchorQ ∧
    pointUpper d≤pointUpperQ ∧
    0≤(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.patch).lo ∧
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.patch).hi≤2*priceQ

instance (d : Certificate) : Decidable (Facts d) := by
  unfold Facts
  infer_instance

def check (d : Certificate) : Bool :=
  decide (Facts d) && DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.patch

theorem check_parts {d : Certificate} (h : check d=true) :
    Facts d ∧ DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.patch=true := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1,h.2⟩

noncomputable section

def slopeK : ℝ := -envelopeFirst .J U 0 (anchorQ : ℝ)/2

theorem anchor_mem {d : Certificate} (h : check d=true) :
    (anchorQ : ℝ)∈Set.Ico 0 (maxArc U) := by
  obtain ⟨hf,hJ⟩ := check_parts h
  have ha := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem hJ
  rw [hf.2.2.1] at ha
  exact ha

theorem point_bound {d : Certificate} (h : check d=true) :
    pricedEnvelope .J U 0 (anchorQ : ℝ)≤(pointUpperQ : ℝ) := by
  obtain ⟨hf,hJ⟩ := check_parts h
  have hj := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_upper hJ
  have hb : (pointUpper d : ℝ)≤(pointUpperQ : ℝ) := by
    exact_mod_cast hf.2.2.2.1
  rw [hf.1,hf.2.1,hf.2.2.1] at hj
  norm_num only [Rat.cast_zero,zero_mul,sub_zero] at hj
  have hv : (pointUpper d : ℝ)=(d.patch.value : ℝ)+
      ((DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError d.patch).hi : ℝ) := by
    unfold pointUpper
    rw [hf.2.1]
    push_cast
    ring
  rw [hv] at hb
  exact hj.trans hb

theorem slope_bounds {d : Certificate} (h : check d=true) :
    0≤slopeK ∧ slopeK≤(priceQ : ℝ) := by
  obtain ⟨hf,hJ⟩ := check_parts h
  have hs := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope_sound hJ
  rw [hf.1,hf.2.1,hf.2.2.1] at hs
  norm_num only [Rat.cast_zero] at hs
  have hlo : (0 : ℝ)≤(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.patch).lo := by
    exact_mod_cast hf.2.2.2.2.1
  have hhi : ((DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.patch).hi : ℝ)≤2*(priceQ : ℝ) := by
    exact_mod_cast hf.2.2.2.2.2
  unfold slopeK
  constructor <;> linarith [hs.1,hs.2]

/-- The whole closed physical arc interval is covered, including its
square-root endpoint. The two ports use this exact same half-slope. -/
theorem envelope_tangent {d : Certificate} (h : check d=true) {a : ℝ}
    (ha : a∈physicalDomain U) :
    pricedEnvelope .J U 0 a/2≤(pointUpperQ : ℝ)/2-slopeK*(a-(anchorQ : ℝ)) := by
  have ht := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_le_tangent .J
    (show (0 : ℝ)∈Set.Icc (0 : ℝ) (3/10) by norm_num) (anchor_mem h) ha
  have hp := point_bound h
  unfold slopeK
  nlinarith only [ht,hp]

/-- The cap constraint and the original five-arc constraint are each
used once with a nonnegative coefficient. The point value is a free
parameter, so this is the same geometric cancellation for half J. -/
theorem joint_of_tangents {w z γ x y k b : ℝ}
    (hx : x≤b-k*(w-(anchorQ : ℝ)))
    (hy : y≤b-k*(z-(anchorQ : ℝ)))
    (hk0 : 0≤k) (hkq : k≤(priceQ : ℝ))
    (hγ : γ≤1/6) (hsum : w+z+γ≤(arcUpperQ : ℝ)) :
    x+y+(priceQ : ℝ)*(w+z+γ)≤2*b+(priceQ : ℝ)*(arcUpperQ : ℝ) := by
  have hs := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hkq)
  have hc := mul_le_mul_of_nonneg_left hγ hk0
  have hid : 2*(anchorQ : ℝ)+1/6=(arcUpperQ : ℝ) := by
    norm_num [anchorQ,arcUpperQ]
  have hidk := congrArg (fun t : ℝ=>k*t) hid
  nlinarith only [hx,hy,hs,hc,hidk]

theorem envelope_sound {d : Certificate} (h : check d=true) {w z γ : ℝ}
    (hw : w∈physicalDomain U) (hz : z∈physicalDomain U)
    (_hγ0 : 0≤γ) (hγ : γ≤1/6) (hsum : w+z+γ≤27/100) :
    pricedEnvelope .J U 0 w/2+pricedEnvelope .J U 0 z/2+
      (1873/1000 : ℝ)*(w+z+γ)≤31963/100000+(1873/1000 : ℝ)*(27/100) := by
  have hs := slope_bounds h
  have hj := joint_of_tangents (envelope_tangent h hw) (envelope_tangent h hz)
    hs.1 hs.2 hγ (by simpa only [arcUpperQ,Rat.cast_div,Rat.cast_ofNat] using hsum)
  norm_num only [pointUpperQ,priceQ,arcUpperQ,Rat.cast_div,Rat.cast_ofNat] at hj
  linarith only [hj]

/-- Different phases are permitted. The same-patch consumer passes
the identical original phase twice, so no phase is duplicated there. -/
theorem sound {d : Certificate} (h : check d=true) {w z γ u v : ℝ}
    (hw : w∈physicalDomain U) (hz : z∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) (hv : v∈Set.Icc (0 : ℝ) (1/2))
    (hγ0 : 0≤γ) (hγ : γ≤1/6) (hsum : w+z+γ≤27/100) :
    J U w u/2+J U z v/2+(1873/1000 : ℝ)*(w+z+γ)≤
      31963/100000+(1873/1000 : ℝ)*(27/100) := by
  have hwj := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .J hw
    (show (0 : ℝ)∈Set.Icc (0 : ℝ) (3/10) by norm_num) hu
  have hzj := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .J hz
    (show (0 : ℝ)∈Set.Icc (0 : ℝ) (3/10) by norm_num) hv
  simp only [zero_mul,sub_zero] at hwj hzj
  have he := envelope_sound h hw hz hγ0 hγ hsum
  change J U w u≤_ at hwj
  change J U z v≤_ at hzj
  linarith only [hwj,hzj,he]

end
end DiskCovering.N23.Lower.Geometry.FiveArcPatchPriceCertificate
