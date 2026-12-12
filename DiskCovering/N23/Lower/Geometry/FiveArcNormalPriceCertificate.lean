module

public import DiskCovering.N23.Lower.Geometry.EarPriceCertificate

@[expose] public section

/-! One exact E tangent selected by the original five-arc geometry:
2*(31/600)+1/6=27/100. The phase price is zero. The checker pays the
full phase-tangent error and checks both signs of the slope interval.
The two physical endpoint arcs and the original three-cap arc are
consumed together, without replacing either selected endpoint by an
additional omitted owner. No new curvature or parameter search.
-/
namespace DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceCertificate
open Root (U)

open Energy.SupportCapacity Exact.Interval

def anchorQ : ℚ := 31/600
def priceQ : ℚ := 1873/1000
def pointUpperQ : ℚ := 1513/10000
def arcUpperQ : ℚ := 27/100

structure Certificate where
  normal : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  deriving DecidableEq, Repr

def pointUpper (d : Certificate) : ℚ :=
  d.normal.value-d.normal.eta*d.normal.phase+
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError d.normal).hi

def Facts (d : Certificate) : Prop :=
  d.normal.kind=.E ∧ d.normal.eta=0 ∧ d.normal.anchor=anchorQ ∧
    pointUpper d≤pointUpperQ ∧
    0≤(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.normal).lo ∧
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.normal).hi≤priceQ

instance (d : Certificate) : Decidable (Facts d) := by
  unfold Facts
  infer_instance

def check (d : Certificate) : Bool :=
  decide (Facts d) && DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.normal

theorem check_parts {d : Certificate} (h : check d=true) :
    Facts d ∧ DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.normal=true := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1,h.2⟩

noncomputable section

def slopeK : ℝ := -envelopeFirst .E U 0 (anchorQ : ℝ)

theorem anchor_mem {d : Certificate} (h : check d=true) :
    (anchorQ : ℝ)∈Set.Ico 0 (maxArc U) := by
  obtain ⟨hf,hE⟩ := check_parts h
  have ha := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem hE
  rw [hf.2.2.1] at ha
  exact ha

theorem point_bound {d : Certificate} (h : check d=true) :
    pricedEnvelope .E U 0 (anchorQ : ℝ)≤(pointUpperQ : ℝ) := by
  obtain ⟨hf,hE⟩ := check_parts h
  have he := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_upper hE
  have hb : (pointUpper d : ℝ)≤(pointUpperQ : ℝ) := by
    exact_mod_cast hf.2.2.2.1
  rw [hf.1,hf.2.1,hf.2.2.1] at he
  norm_num only [Rat.cast_zero,zero_mul,sub_zero] at he
  have hv : (pointUpper d : ℝ)=(d.normal.value : ℝ)+
      ((DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError d.normal).hi : ℝ) := by
    unfold pointUpper
    rw [hf.2.1]
    push_cast
    ring
  rw [hv] at hb
  exact he.trans hb

theorem slope_bounds {d : Certificate} (h : check d=true) :
    0≤slopeK ∧ slopeK≤(priceQ : ℝ) := by
  obtain ⟨hf,hE⟩ := check_parts h
  have hs := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope_sound hE
  rw [hf.1,hf.2.1,hf.2.2.1] at hs
  norm_num only [Rat.cast_zero] at hs
  have hlo : (0 : ℝ)≤(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.normal).lo := by
    exact_mod_cast hf.2.2.2.2.1
  have hhi : ((DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.normal).hi : ℝ)≤(priceQ : ℝ) := by
    exact_mod_cast hf.2.2.2.2.2
  exact ⟨hlo.trans hs.1,hs.2.trans hhi⟩

/-- The exact common real derivative is retained. It is not rounded
independently at the two arcs, so the geometric cancellation is exact. -/
theorem tangent_bound {d : Certificate} (h : check d=true) {a u : ℝ}
    (ha : a∈physicalDomain U) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    E U a u≤(pointUpperQ : ℝ)-slopeK*(a-(anchorQ : ℝ)) := by
  have ht := DiskCovering.N23.Lower.Geometry.EarCurvature.chordCapacity_le_tangent .E
    (show (0 : ℝ)∈Set.Icc (0 : ℝ) (3/10) by norm_num)
    (anchor_mem h) ha hu
  have hp := point_bound h
  change E U a u≤pricedEnvelope .E U 0 (anchorQ : ℝ)+
    envelopeFirst .E U 0 (anchorQ : ℝ)*(a-(anchorQ : ℝ))+0*u at ht
  unfold slopeK
  nlinarith only [ht,hp]

/-- Two nonnegative weighted arc constraints replace a rectangular
maximum. The identity fixing the anchor comes from the actual cap
and five-arc bounds; neither endpoint is presumed to equal the anchor. -/
theorem joint_of_tangents {w z γ x y k : ℝ}
    (hx : x≤(pointUpperQ : ℝ)-k*(w-(anchorQ : ℝ)))
    (hy : y≤(pointUpperQ : ℝ)-k*(z-(anchorQ : ℝ)))
    (hk0 : 0≤k) (hkq : k≤(priceQ : ℝ))
    (hγ : γ≤1/6) (hsum : w+z+γ≤(arcUpperQ : ℝ)) :
    x+y+(priceQ : ℝ)*(w+z+γ)≤
      2*(pointUpperQ : ℝ)+(priceQ : ℝ)*(arcUpperQ : ℝ) := by
  have hs := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hkq)
  have hc := mul_le_mul_of_nonneg_left hγ hk0
  have hid : 2*(anchorQ : ℝ)+1/6=(arcUpperQ : ℝ) := by
    norm_num [anchorQ,arcUpperQ]
  have hidk := congrArg (fun t : ℝ=>k*t) hid
  nlinarith only [hx,hy,hs,hc,hidk]

/-- Full physical-domain joint price for two actual normal faces and
one original cap arc sum. The original phases are arbitrary in their
whole allowed interval; no optimizer or phase-budget assumption. -/
theorem sound {d : Certificate} (h : check d=true) {w z γ u v : ℝ}
    (hw : w∈physicalDomain U) (hz : z∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) (hv : v∈Set.Icc (0 : ℝ) (1/2))
    (_hγ0 : 0≤γ) (hγ : γ≤1/6) (hsum : w+z+γ≤27/100) :
    E U w u+E U z v+(1873/1000 : ℝ)*(w+z+γ)≤
      2*(1513/10000 : ℝ)+(1873/1000 : ℝ)*(27/100) := by
  have hs := slope_bounds h
  have hj := joint_of_tangents (tangent_bound h hw hu) (tangent_bound h hz hv)
    hs.1 hs.2 hγ (by simpa only [arcUpperQ,Rat.cast_div,Rat.cast_ofNat] using hsum)
  simpa only [pointUpperQ,priceQ,arcUpperQ,Rat.cast_div,Rat.cast_ofNat] using hj

end
end DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceCertificate
