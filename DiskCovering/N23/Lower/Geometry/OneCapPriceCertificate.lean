module

public import DiskCovering.N23.Lower.Geometry.OneCapEnvelope
public import DiskCovering.N23.Lower.Geometry.EarPriceCertificate

@[expose] public section

/-! Four rational scalar jets and a fixed convex combination of their
global tangents. A CapPoint checks the SAME endpoint's U/3U footprint.
All trigonometric and square-root assertions are accepted by existing
pure rational gates. The actual E phase is maximized analytically before
the two physical-arc tangents are combined. -/
namespace DiskCovering.N23.Lower.Geometry.OneCapPriceCertificate
open Root (U gapCap upperRadiusQ)

open Energy.SupportCapacity Exact.Interval
open Energy.SupportCapacity.TangentCertificate

structure CapPoint where
  normal : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  beta : ℚ
  cosBeta : Bounds
  betaRoot : Bounds
  deriving DecidableEq,Repr

def capDistance (d : CapPoint) : Bounds :=
  scaleBounds (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial d.normal) upperRadiusQ
def capArgument (d : CapPoint) : Bounds :=
  mulBounds (addBounds (nonnegativePowBounds (capDistance d) 2)
    (pointBounds (1-9*upperRadiusQ^2)))
    (positiveInvBounds (scaleBounds (capDistance d) 2))
def capRadicand (d : CapPoint) : Bounds :=
  subBounds (pointBounds 1) (nonnegativePowBounds (capArgument d) 2)
def capDenominator (d : CapPoint) : Bounds :=
  scaleBounds (mulBounds
    (mulBounds d.normal.root (nonnegativePowBounds (capDistance d) 2)) d.betaRoot) 4
def capNegative (d : CapPoint) : Bounds :=
  mulBounds
    (scaleBounds (mulBounds
      (mulBounds d.normal.sinAnchor (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial d.normal))
      (addBounds (nonnegativePowBounds (capDistance d) 2)
        (pointBounds (9*upperRadiusQ^2-1)))) upperRadiusQ)
    (positiveInvBounds (capDenominator d))

def CapFacts (d : CapPoint) : Prop :=
  d.normal.kind=.E ∧ d.normal.eta=1/8 ∧
  0≤d.beta ∧ d.beta≤1/2 ∧
  0<(capDistance d).lo ∧
  0<(capArgument d).lo ∧ (capArgument d).hi<1 ∧
  CheckSqrt (capRadicand d) d.betaRoot ∧ 0<d.betaRoot.lo ∧
  d.cosBeta.hi≤(capArgument d).lo ∧ 0<(capDenominator d).lo

instance (d : CapPoint) : Decidable (CapFacts d) := by unfold CapFacts;infer_instance

def capCheck (d : CapPoint) : Bool :=
  DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.normal && checkCosPi (2*d.beta) d.cosBeta && decide (CapFacts d)

structure Jet where
  anchor : ℚ
  value : ℚ
  slope : Bounds
  deriving DecidableEq,Repr

def ordinaryJet (d : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate) : Jet :=
  ⟨d.anchor,d.value-d.eta*d.phase+(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError d).hi+d.anchor,
    subBounds (pointBounds 1) (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d)⟩
def capJet (d : CapPoint) : Jet :=
  ⟨d.normal.anchor,d.normal.value-d.normal.eta*d.normal.phase+
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError d.normal).hi+d.normal.anchor/2+d.beta,
    subBounds (subBounds (pointBounds (1/2)) (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.normal))
      (capNegative d)⟩

def combinedIntercept (p q : Jet) (t : ℚ) : Bounds :=
  addBounds (scaleBounds (subBounds (pointBounds p.value) (scaleBounds p.slope p.anchor)) t)
    (scaleBounds (subBounds (pointBounds q.value) (scaleBounds q.slope q.anchor)) (1-t))
def combinedSlope (p q : Jet) (t : ℚ) : Bounds :=
  addBounds (scaleBounds p.slope t) (scaleBounds q.slope (1-t))
def combinedUpper (p q : Jet) (t : ℚ) : ℚ :=
  (combinedIntercept p q t).hi+(mulBounds (combinedSlope p q t) ⟨0,gapCap⟩).hi

structure Certificate where
  ordinary0 : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  ordinary1 : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  cap0 : CapPoint
  cap1 : CapPoint
  deriving DecidableEq,Repr

def Facts (d : Certificate) : Prop :=
  d.ordinary0.kind=.E ∧ d.ordinary0.eta=1/8 ∧ d.ordinary0.anchor=1/16 ∧
  d.ordinary1.kind=.E ∧ d.ordinary1.eta=1/8 ∧ d.ordinary1.anchor=31/480 ∧
  d.cap0.normal.anchor=7/192 ∧ d.cap1.normal.anchor=1/24 ∧
  combinedUpper (ordinaryJet d.ordinary0) (ordinaryJet d.ordinary1) (4/35)≤3317/20000 ∧
  combinedUpper (capJet d.cap0) (capJet d.cap1) (15/17)≤27223/100000

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts;infer_instance

def check (d : Certificate) : Bool :=
  DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.ordinary0 && DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.ordinary1 &&
    capCheck d.cap0 && capCheck d.cap1 && decide (Facts d)

theorem cap_parts {d : CapPoint} (h : capCheck d=true) :
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.normal=true ∧
      checkCosPi (2*d.beta) d.cosBeta=true ∧ CapFacts d := by
  unfold capCheck at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,of_decide_eq_true h.2⟩

theorem check_parts {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.ordinary0=true ∧
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.ordinary1=true ∧
    capCheck d.cap0=true ∧ capCheck d.cap1=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,of_decide_eq_true h.2⟩

noncomputable section

theorem capDistance_contains {d : CapPoint} (h : capCheck d=true) :
    Contains (capDistance d) (DiskCovering.N23.Lower.Geometry.OneCapEnvelope.distance d.normal.anchor) := by
  have hh:=scaleBounds_contains (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial_sound (cap_parts h).1).1 upperRadiusQ
  simpa only [capDistance,DiskCovering.N23.Lower.Geometry.OneCapEnvelope.distance,U,mul_comm] using hh

theorem capArgument_contains {d : CapPoint} (h : capCheck d=true) :
    Contains (capArgument d) (DiskCovering.N23.Lower.Geometry.OneCapEnvelope.argument (DiskCovering.N23.Lower.Geometry.OneCapEnvelope.distance d.normal.anchor)) := by
  obtain ⟨hE,hcos,hk,he,hb0,hb1,hd,hq0,hq1,hr,hr0,hcosq,hden⟩:=cap_parts h
  have hx:=capDistance_contains h
  have hn:=addBounds_contains (nonnegativePowBounds_contains hd.le hx 2)
    (pointBounds_contains (1-9*upperRadiusQ^2))
  have htwo : 0<(scaleBounds (capDistance d) 2).lo := by
    have hhi := hd.trans_le ((Rat.cast_le (K:=ℝ)).mp (hx.1.trans hx.2))
    simp only [scaleBounds, mulBounds, pointBounds, lt_min_iff]
    exact ⟨⟨mul_pos hd (by norm_num), mul_pos hd (by norm_num)⟩,
      ⟨mul_pos hhi (by norm_num), mul_pos hhi (by norm_num)⟩⟩
  have hh:=mulBounds_contains hn
    (positiveInvBounds_contains htwo (scaleBounds_contains hx 2))
  convert hh using 1 <;> first | rfl |
    (unfold DiskCovering.N23.Lower.Geometry.OneCapEnvelope.argument U;push_cast;ring)

theorem capRoot_contains {d : CapPoint} (h : capCheck d=true) :
    Contains d.betaRoot (DiskCovering.N23.Lower.Geometry.OneCapEnvelope.profileRoot (DiskCovering.N23.Lower.Geometry.OneCapEnvelope.distance d.normal.anchor)) := by
  obtain ⟨hE,hcos,hk,he,hb0,hb1,hd,hq0,hq1,hr,hr0,hcosq,hden⟩:=cap_parts h
  have hh:=Exact.Interval.sqrt hr (subBounds_contains (pointBounds_contains 1)
    (nonnegativePowBounds_contains hq0.le (capArgument_contains h) 2))
  simpa only [capRadicand,DiskCovering.N23.Lower.Geometry.OneCapEnvelope.profileRoot,Rat.cast_one] using hh

theorem cap_profile_upper {d : CapPoint} (h : capCheck d=true) :
    DiskCovering.N23.Lower.Geometry.OneCapEnvelope.profile (DiskCovering.N23.Lower.Geometry.OneCapEnvelope.distance d.normal.anchor)≤(d.beta : ℝ) := by
  obtain ⟨hE,hcos,hk,he,hb0,hb1,hd,hq0,hq1,hr,hr0,hcosq,hden⟩:=cap_parts h
  have hc:=checkCosPi_sound hcos
  have hq:=capArgument_contains h
  have hcq : Real.cos (2*Real.pi*(d.beta : ℝ))≤
      DiskCovering.N23.Lower.Geometry.OneCapEnvelope.argument (DiskCovering.N23.Lower.Geometry.OneCapEnvelope.distance d.normal.anchor) := by
    have hh : ((d.cosBeta.hi : ℚ) : ℝ)≤(capArgument d).lo := by exact_mod_cast hcosq
    have heq : Real.pi*((2*d.beta : ℚ) : ℝ)=2*Real.pi*(d.beta : ℝ) := by push_cast;ring
    rw [heq] at hc
    exact hc.2.trans (hh.trans hq.1)
  have hbeta0 : (0 : ℝ)≤d.beta := by exact_mod_cast hb0
  have hbeta1 : (d.beta : ℝ)≤1/2 := by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hb1
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hh:=Real.arccos_le_arccos hcq
  rw [Real.arccos_cos (by positivity : 0≤2*Real.pi*(d.beta : ℝ))
    (by nlinarith [Real.pi_pos] : 2*Real.pi*(d.beta : ℝ)≤Real.pi)] at hh
  unfold DiskCovering.N23.Lower.Geometry.OneCapEnvelope.profile
  exact (div_le_iff₀ (by positivity : 0<2*Real.pi)).2 (by nlinarith only [hh])

theorem capNegative_contains {d : CapPoint} (h : capCheck d=true) :
    Contains (capNegative d)
      ((Real.sin (Real.pi*(d.normal.anchor : ℝ))*radialT U d.normal.anchor*
        ((DiskCovering.N23.Lower.Geometry.OneCapEnvelope.distance d.normal.anchor)^2+9*U^2-1)*U)/
       (4*radialRoot U d.normal.anchor*(DiskCovering.N23.Lower.Geometry.OneCapEnvelope.distance d.normal.anchor)^2*
        DiskCovering.N23.Lower.Geometry.OneCapEnvelope.profileRoot (DiskCovering.N23.Lower.Geometry.OneCapEnvelope.distance d.normal.anchor))) := by
  obtain ⟨hE,hcos,hk,he,hb0,hb1,hd,hq0,hq1,hr,hr0,hcosq,hden⟩:=cap_parts h
  have hd2:=nonnegativePowBounds_contains hd.le (capDistance_contains h) 2
  have hn:=scaleBounds_contains
    (mulBounds_contains
      (mulBounds_contains (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.trig_sound hE).1 (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial_sound hE).1)
      (addBounds_contains hd2 (pointBounds_contains (9*upperRadiusQ^2-1)))) upperRadiusQ
  have hdenr:=scaleBounds_contains
    (mulBounds_contains (mulBounds_contains (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial_sound hE).2 hd2)
      (capRoot_contains h)) 4
  have hh:=mulBounds_contains hn (positiveInvBounds_contains hden hdenr)
  convert hh using 1 <;> first | rfl |
    (push_cast;unfold U;ring)

theorem cap_slope_contains {d : CapPoint} (h : capCheck d=true) :
    Contains (capJet d).slope (DiskCovering.N23.Lower.Geometry.OneCapEnvelope.first d.normal.anchor) := by
  have hf:=(cap_parts h).2.2
  have hE:=(cap_parts h).1
  have he:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope_sound hE
  rw [hf.1,hf.2.1] at he
  have hh:=subBounds_contains (subBounds_contains (pointBounds_contains (1/2 : ℚ)) he)
    (capNegative_contains h)
  rw [DiskCovering.N23.Lower.Geometry.OneCapEnvelope.first_eq (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem hE)]
  convert hh using 1 <;> first | rfl | (push_cast;ring)

theorem cap_value_upper {d : CapPoint} (h : capCheck d=true) :
    DiskCovering.N23.Lower.Geometry.OneCapEnvelope.value d.normal.anchor≤((capJet d).value : ℝ) := by
  have hf:=(cap_parts h).2.2
  have he:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_upper (cap_parts h).1
  rw [hf.1,hf.2.1] at he
  have hp:=cap_profile_upper h
  unfold DiskCovering.N23.Lower.Geometry.OneCapEnvelope.value DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance capJet
  rw [hf.2.1]
  push_cast
  linarith only [he,hp]

theorem ordinary_slope_contains {d : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate}
    (h : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d=true) (hk : d.kind=.E) (he : d.eta=1/8) :
    Contains (ordinaryJet d).slope (envelopeFirst .E U (1/8) d.anchor+1) := by
  have hs:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope_sound h
  rw [hk,he] at hs
  have hh:=subBounds_contains (pointBounds_contains (1 : ℚ)) hs
  convert hh using 1 <;> first | rfl | (push_cast;ring)

theorem ordinary_value_upper {d : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate}
    (h : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d=true) (hk : d.kind=.E) (he : d.eta=1/8) :
    pricedEnvelope .E U (1/8) d.anchor+(d.anchor : ℝ)≤((ordinaryJet d).value : ℝ) := by
  have hv:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_upper h
  rw [hk,he] at hv
  unfold ordinaryJet
  rw [he]
  push_cast
  linarith only [hv]

/-- Two already proved global tangents, with actual derivative intervals,
give one scalar bound on the entire physical interval. -/
theorem combine_sound {p q : Jet} {t : ℚ} {f : ℝ→ℝ} {s₀ s₁ x : ℝ}
    (ht0 : 0≤t) (ht1 : t≤1) (hx : x∈physicalDomain U)
    (hv₀ : f p.anchor≤(p.value : ℝ)) (hv₁ : f q.anchor≤(q.value : ℝ))
    (hs₀ : Contains p.slope s₀) (hs₁ : Contains q.slope s₁)
    (hp : f x≤f p.anchor+s₀*(x-(p.anchor : ℝ)))
    (hq : f x≤f q.anchor+s₁*(x-(q.anchor : ℝ))) :
    f x≤(combinedUpper p q t : ℝ) := by
  have htR0 : (0 : ℝ)≤t:=by exact_mod_cast ht0
  have htR1 : (t : ℝ)≤1:=by exact_mod_cast ht1
  have htp:=mul_le_mul_of_nonneg_left
    (hp.trans (add_le_add_left hv₀ _)) htR0
  have htq:=mul_le_mul_of_nonneg_left
    (hq.trans (add_le_add_left hv₁ _)) (sub_nonneg.mpr htR1)
  have hi:=addBounds_contains
    (scaleBounds_contains (subBounds_contains (pointBounds_contains p.value)
      (scaleBounds_contains hs₀ p.anchor)) t)
    (scaleBounds_contains (subBounds_contains (pointBounds_contains q.value)
      (scaleBounds_contains hs₁ q.anchor)) (1-t))
  have hs:=addBounds_contains (scaleBounds_contains hs₀ t) (scaleBounds_contains hs₁ (1-t))
  have hbox : Contains ⟨0,gapCap⟩ x :=
    ⟨by simpa only [Rat.cast_zero] using hx.1,hx.2.trans DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap⟩
  have hm:=mulBounds_contains hs hbox
  have hu:=add_le_add hi.2 hm.2
  have hcast : (combinedUpper p q t : ℝ)=
      ((combinedIntercept p q t).hi : ℝ)+
        ((mulBounds (combinedSlope p q t) ⟨0,gapCap⟩).hi : ℝ) := by
    simp only [combinedUpper,Rat.cast_add]
  rw [hcast]
  push_cast at hu
  unfold combinedIntercept combinedSlope
  nlinarith only [htp,htq,hu]

theorem ordinary_bound {d : Certificate} (h : check d=true) {a u : ℝ}
    (ha : a∈physicalDomain U) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    E U a u-(1/8 : ℝ)*u+a≤3317/20000 := by
  obtain ⟨h0,h1,hc0,hc1,hk0,he0,ha0,hk1,he1,ha1,hac0,hac1,hG,hJ⟩:=check_parts h
  have ht0:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_le_tangent .E
    (show (1/8 : ℝ)∈Set.Icc (0 : ℝ) (3/10) by norm_num) (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem h0) ha
  have ht1:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_le_tangent .E
    (show (1/8 : ℝ)∈Set.Icc (0 : ℝ) (3/10) by norm_num) (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem h1) ha
  have hmix:=combine_sound (p:=ordinaryJet d.ordinary0) (q:=ordinaryJet d.ordinary1)
    (t:=4/35) (f:=fun x=>pricedEnvelope .E U (1/8) x+x)
    (by norm_num) (by norm_num) ha
    (ordinary_value_upper h0 hk0 he0) (ordinary_value_upper h1 hk1 he1)
    (ordinary_slope_contains h0 hk0 he0) (ordinary_slope_contains h1 hk1 he1)
    (by dsimp only [ordinaryJet];nlinarith only [ht0])
    (by dsimp only [ordinaryJet];nlinarith only [ht1])
  have hm:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E ha
    (show (1/8 : ℝ)∈Set.Icc (0 : ℝ) (3/10) by norm_num) hu
  have hb : (combinedUpper (ordinaryJet d.ordinary0) (ordinaryJet d.ordinary1) (4/35) : ℝ)≤
      3317/20000 := by
        have castBound := (Rat.cast_le (K:=ℝ)).mpr hG
        norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
          Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
        exact castBound
  linarith only [hm,hmix,hb]

theorem one_cap_bound {d : Certificate} (h : check d=true) {a u : ℝ}
    (ha : a∈physicalDomain U) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    E U a u-(1/8 : ℝ)*u+DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance a≤27223/100000 := by
  obtain ⟨h0,h1,hc0,hc1,hk0,he0,ha0,hk1,he1,ha1,hac0,hac1,hG,hJ⟩:=check_parts h
  have ht0:=DiskCovering.N23.Lower.Geometry.OneCapEnvelope.value_le_tangent
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem (cap_parts hc0).1) ha
  have ht1:=DiskCovering.N23.Lower.Geometry.OneCapEnvelope.value_le_tangent
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem (cap_parts hc1).1) ha
  have hmix:=combine_sound (p:=capJet d.cap0) (q:=capJet d.cap1)
    (t:=15/17) (f:=DiskCovering.N23.Lower.Geometry.OneCapEnvelope.value) (by norm_num) (by norm_num) ha
    (cap_value_upper hc0) (cap_value_upper hc1)
    (cap_slope_contains hc0) (cap_slope_contains hc1) ht0 ht1
  have hb : (combinedUpper (capJet d.cap0) (capJet d.cap1) (15/17) : ℝ)≤
      27223/100000 := by
        have castBound := (Rat.cast_le (K:=ℝ)).mpr hJ
        norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
          Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
        exact castBound
  exact (DiskCovering.N23.Lower.Geometry.OneCapEnvelope.maximum ha hu).trans (hmix.trans hb)

end
end DiskCovering.N23.Lower.Geometry.OneCapPriceCertificate
