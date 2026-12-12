module

public import DiskCovering.N19.Lower.Energy.Scalar.StaircasePointCore

@[expose] public section

/-!
Actual saturated profiles and supporting lines for rational anchor records.
The body-anchor gates below are precisely the premises of the proved seam
lemmas.  They are checked from the actual radial-coordinate enclosure.
No finite check assumes concavity of an extension beyond physical contact.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.StaircasePointProfiles
open Root (radius radius_pos)

open Classification.Model DiskCovering.N19.Lower.Energy.Scalar.TriangleProfiles DiskCovering.N19.Lower.Energy.Scalar.StaircasePointCore Exact.Interval

inductive Kind where
  | F | G | E | EG | M | N
  deriving DecidableEq, Repr

structure Parameters where
  kind : Kind
  anchor : ℚ
  d : ℚ
  z : ℚ
  deriving DecidableEq, Repr

def Kind.body : Kind → Bool
  | .F | .G => false
  | _ => true

def Kind.shift : Kind → ℚ
  | .F | .E => 1
  | _ => 0

def Kind.scale : Kind → ℚ
  | .G | .EG => 2
  | _ => 1

def Parameters.bodyRadius (p : Parameters) : ℚ :=
  match p.kind with
  | .EG => p.d / 2
  | .M | .N => p.z + 1
  | .E => p.d
  | .F | .G => 1

def Parameters.extraRatio (p : Parameters) : ℚ :=
  match p.kind with
  | .M => 1 / (p.z + 1)
  | .N => ((p.z + 1) ^ 2 + p.d ^ 2 - 1) / (2 * (p.z + 1) * p.d)
  | _ => 0

structure Certificate where
  core : CoreCertificate
  term : TermCertificate
  extra : AngleCertificate
  deriving DecidableEq, Repr

def extraFacts (p : Parameters) (c : Certificate) : Prop :=
  match p.kind with
  | .M => checkAngle .asin (pointBounds p.extraRatio) c.extra = true
  | .N => checkAngle .acos (pointBounds p.extraRatio) c.extra = true
  | _ => c.extra.upper = 0

def branchFacts (p : Parameters) (c : Certificate) : Prop :=
  let t := c.core.radial
  match p.kind with
  | .F | .G => True
  | .E => 0 < p.d ∧ 1 ≤ t.lo ∧
      p.d ^ 2 ≤ (t.lo - 1) ^ 2 - 1 ∧ t.hi - 2 < p.d
  | .EG => 0 < p.d ∧ 0 ≤ t.lo ∧ p.d ^ 2 ≤ t.lo ^ 2 - 4 ∧ t.hi - 2 < p.d
  | .M => 0 < p.z ∧ 0 ≤ t.lo ∧ (p.z + 1) ^ 2 ≤ t.lo ^ 2 - 3 ∧ t.hi - 2 < p.z
  | .N => 0 < p.d ∧ 0 < p.z ∧ 0 ≤ t.lo ∧
      2 < (p.z + 1) ^ 2 - p.d ^ 2 + 1 ∧
      (p.z + 1) ^ 2 - p.d ^ 2 + 1 ≤ t.lo ^ 2 - (p.z + 1) ^ 2 - 1 ∧
      t.hi - 2 < p.d ∧ t.hi - 2 < p.z

instance (p : Parameters) (c : Certificate) : Decidable (extraFacts p c) := by
  unfold extraFacts
  split <;> infer_instance

instance (p : Parameters) (c : Certificate) : Decidable (branchFacts p c) := by
  unfold branchFacts
  split <;> infer_instance

def Facts (p : Parameters) (c : Certificate) : Prop :=
  checkCore p.anchor c.core = true ∧
  checkTerm p.kind.body p.kind.shift p.kind.scale p.bodyRadius c.core c.term = true ∧
  extraFacts p c ∧ branchFacts p c

instance (p : Parameters) (c : Certificate) : Decidable (Facts p c) := by
  unfold Facts
  infer_instance

def check (p : Parameters) (c : Certificate) : Bool := decide (Facts p c)

def valueUpper (c : Certificate) : ℚ := c.term.value.upper + c.extra.upper

noncomputable section

def argument (p : Parameters) (a : ℝ) : ℝ :=
  (T a - (p.kind.shift : ℝ)) / (p.kind.scale : ℝ)

def extraValue (p : Parameters) : ℝ :=
  match p.kind with
  | .M => DiskCovering.Energy.Analytic.TriangleCapacity.cap ((p.z : ℝ) + 1)
  | .N => DiskCovering.Energy.Analytic.TriangleCapacity.e ((p.z : ℝ) + 1) (p.d : ℝ)
  | _ => 0

def anchorValue (p : Parameters) : ℝ :=
  termValue p.kind.body (argument p (p.anchor : ℝ)) (p.bodyRadius : ℝ) + extraValue p

def slope (p : Parameters) : ℝ :=
  termDerivative p.kind.body (argument p (p.anchor : ℝ))
    (p.bodyRadius : ℝ) (p.kind.scale : ℝ) (p.anchor : ℝ)

def target (p : Parameters) (a : ℝ) : ℝ :=
  match p.kind with
  | .F => F a
  | .G => G a
  | .E => E a (p.d : ℝ)
  | .EG => EG a (p.d : ℝ)
  | .M => M a (p.z : ℝ)
  | .N => N a (p.d : ℝ) (p.z : ℝ)

def targetDomain (p : Parameters) : Set ℝ :=
  match p.kind with
  | .F | .G => Set.Icc 0 A
  | .E | .EG => domain (p.d : ℝ)
  | .M => domain (p.z : ℝ)
  | .N => linkedDomain (p.d : ℝ) (p.z : ℝ)

theorem targetDomain_subset (p : Parameters) : targetDomain p ⊆ Set.Icc 0 A := by
  intro a ha
  cases h : p.kind <;> simp only [targetDomain, h, domain, linkedDomain] at ha <;>
    first | exact ha | exact ha.1

def BranchSound (p : Parameters) : Prop :=
  match p.kind with
  | .F | .G => True
  | .E => 0 < (p.d : ℝ) ∧ (p.d : ℝ) ^ 2 ≤ (T p.anchor - 1) ^ 2 - 1 ∧ T p.anchor - 2 < p.d
  | .EG => 0 < (p.d : ℝ) ∧ (p.d : ℝ) ^ 2 ≤ (T p.anchor) ^ 2 - 4 ∧ T p.anchor - 2 < p.d
  | .M => 0 < (p.z : ℝ) ∧ ((p.z : ℝ) + 1) ^ 2 ≤ (T p.anchor) ^ 2 - 3 ∧ T p.anchor - 2 < p.z
  | .N => 0 < (p.d : ℝ) ∧ 0 < (p.z : ℝ) ∧
      2 < linkedC p.d p.z ∧ linkedC p.d p.z ≤ linkedB p.anchor p.z ∧
      T p.anchor - 2 < p.d ∧ T p.anchor - 2 < p.z

theorem branch_sound {p : Parameters} {c : Certificate}
    (ht : Contains c.core.radial (T p.anchor)) (hc : branchFacts p c) : BranchSound p := by
  cases h : p.kind <;> simp only [branchFacts, BranchSound, h] at hc ⊢
  · obtain ⟨hd, hlo, hb, hs⟩ := hc
    have hdR : (0 : ℝ) < p.d := by exact_mod_cast hd
    have hloR : (1 : ℝ) ≤ c.core.radial.lo := by exact_mod_cast hlo
    have hbR : (p.d : ℝ) ^ 2 ≤ ((c.core.radial.lo : ℝ) - 1) ^ 2 - 1 := by exact_mod_cast hb
    have hsR : (c.core.radial.hi : ℝ) - 2 < p.d := by exact_mod_cast hs
    exact ⟨hdR, by nlinarith [ht.1], by linarith [ht.2]⟩
  · obtain ⟨hd, hlo, hb, hs⟩ := hc
    have hdR : (0 : ℝ) < p.d := by exact_mod_cast hd
    have hloR : (0 : ℝ) ≤ c.core.radial.lo := by exact_mod_cast hlo
    have hbR : (p.d : ℝ) ^ 2 ≤ (c.core.radial.lo : ℝ) ^ 2 - 4 := by exact_mod_cast hb
    have hsR : (c.core.radial.hi : ℝ) - 2 < p.d := by exact_mod_cast hs
    exact ⟨hdR, by nlinarith [ht.1], by linarith [ht.2]⟩
  · obtain ⟨hz, hlo, hb, hs⟩ := hc
    have hzR : (0 : ℝ) < p.z := by exact_mod_cast hz
    have hloR : (0 : ℝ) ≤ c.core.radial.lo := by exact_mod_cast hlo
    have hbR : ((p.z : ℝ) + 1) ^ 2 ≤ (c.core.radial.lo : ℝ) ^ 2 - 3 := by exact_mod_cast hb
    have hsR : (c.core.radial.hi : ℝ) - 2 < p.z := by exact_mod_cast hs
    exact ⟨hzR, by nlinarith [ht.1], by linarith [ht.2]⟩
  · obtain ⟨hd, hz, hlo, hC, hB, hds, hzs⟩ := hc
    have hdR : (0 : ℝ) < p.d := by exact_mod_cast hd
    have hzR : (0 : ℝ) < p.z := by exact_mod_cast hz
    have hloR : (0 : ℝ) ≤ c.core.radial.lo := by exact_mod_cast hlo
    have hCR : (2 : ℝ) < ((p.z : ℝ) + 1) ^ 2 - (p.d : ℝ) ^ 2 + 1 := by exact_mod_cast hC
    have hBR : ((p.z : ℝ) + 1) ^ 2 - (p.d : ℝ) ^ 2 + 1 ≤
        (c.core.radial.lo : ℝ) ^ 2 - ((p.z : ℝ) + 1) ^ 2 - 1 := by exact_mod_cast hB
    have hdsR : (c.core.radial.hi : ℝ) - 2 < p.d := by exact_mod_cast hds
    have hzsR : (c.core.radial.hi : ℝ) - 2 < p.z := by exact_mod_cast hzs
    exact ⟨hdR, hzR, hCR, by dsimp [linkedB, linkedC]; nlinarith [ht.1],
      by linarith [ht.2], by linarith [ht.2]⟩

structure Sound (p : Parameters) (c : Certificate) : Prop where
  anchor : (p.anchor : ℝ) ∈ Set.Ioo 0 A
  value : anchorValue p ≤ (valueUpper c : ℝ)
  slope : Contains c.term.slope (slope p)
  branch : BranchSound p

theorem sound {p : Parameters} {c : Certificate} (hc : check p c = true) : Sound p c := by
  obtain ⟨hc0, hterm, hextra, hbranch⟩ := (of_decide_eq_true hc : Facts p c)
  have hcore := core_sound hc0
  have ht := term_sound hcore hterm
  have he : extraValue p ≤ (c.extra.upper : ℝ) := by
    cases h : p.kind <;> simp only [extraFacts, extraValue, h] at hextra ⊢
    · rw [hextra]; norm_num
    · rw [hextra]; norm_num
    · rw [hextra]; norm_num
    · rw [hextra]; norm_num
    · have hv := angle_sound hextra (pointBounds_contains p.extraRatio)
      simpa only [Parameters.extraRatio, h, angleValue, DiskCovering.Energy.Analytic.TriangleCapacity.cap,
        Rat.cast_div, Rat.cast_add, Rat.cast_one] using hv
    · have hv := angle_sound hextra (pointBounds_contains p.extraRatio)
      simpa only [Parameters.extraRatio, h, angleValue, DiskCovering.Energy.Analytic.TriangleCapacity.e,
        DiskCovering.Energy.Analytic.TriangleCapacity.cosine, Rat.cast_div, Rat.cast_add, Rat.cast_sub,
        Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one,
        mul_comm, mul_left_comm, mul_assoc] using hv
  refine ⟨hcore.anchor, ?_, ht.slope, branch_sound hcore.radial hbranch⟩
  have hv := add_le_add ht.value he
  simpa only [anchorValue, argument, valueUpper, Rat.cast_add] using hv

private theorem cap_tangent {shift scale a₀ a : ℝ}
    (hc : ConcaveOn ℝ (Set.Icc 0 A) (DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.capArgument radius shift scale))
    (ha₀ : a₀ ∈ Set.Ioo 0 A) (ha : a ∈ Set.Icc 0 A)
    (hu : 1 < DiskCovering.Energy.Analytic.TriangleCapacity.Radial.argument radius shift scale a₀) :
    DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.capArgument radius shift scale a ≤
      DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.capArgument radius shift scale a₀ +
        termDerivative false (DiskCovering.Energy.Analytic.TriangleCapacity.Radial.argument radius shift scale a₀) 1 scale a₀ *
          (a - a₀) := by
  have haint : a₀ ∈ interior (DiskCovering.Energy.SupportCapacity.physicalDomain radius) := by
    simpa only [DiskCovering.Energy.SupportCapacity.physicalDomain, DiskCovering.Energy.SupportCapacity.maxArc, A, interior_Icc] using ha₀
  have hd := (DiskCovering.Energy.Analytic.TriangleCapacity.hasDerivAt_cap hu).comp a₀
    (DiskCovering.Energy.Analytic.TriangleCapacity.Radial.hasDerivAt_argument
      radius_pos DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_le_two_sevenths haint)
  exact DiskCovering.Energy.Analytic.ConcaveSupportCertificate.le_tangent hc ⟨ha₀.1.le, ha₀.2.le⟩ ha hd

/-- The returned line bounds the complete actual saturated profile on its
physical domain, even when the target lies to the left of either seam. -/
theorem tangent {p : Parameters} {c : Certificate} (hc : Sound p c)
    {a : ℝ} (ha : a ∈ targetDomain p) :
    target p a ≤ anchorValue p + slope p * (a - p.anchor) := by
  have ha₀ := hc.anchor
  have hb := hc.branch
  have hlo := (DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ⟨ha₀.1.le, ha₀.2.le⟩).1
  cases h : p.kind <;> simp only [targetDomain, target, BranchSound, h] at ha hb ⊢
  · have ht := cap_tangent E_cap_concave ha₀ ha
      (by rw [argument_E]; linarith : 1 < DiskCovering.Energy.Analytic.TriangleCapacity.Radial.argument radius 1 1 p.anchor)
    simpa only [anchorValue, slope, argument, extraValue, Parameters.bodyRadius,
      Kind.body, Kind.shift, Kind.scale, h, Rat.cast_one, Rat.cast_zero,
      termValue, DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.capArgument, argument_E, termDerivative,
      Bool.false_eq_true, ite_false, div_one, add_zero, DiskCovering.Energy.Analytic.TriangleCapacity.cap, F] using ht
  · have ht := cap_tangent EG_cap_concave ha₀ ha
      (by rw [argument_EG]; linarith : 1 < DiskCovering.Energy.Analytic.TriangleCapacity.Radial.argument radius 0 2 p.anchor)
    simpa only [anchorValue, slope, argument, extraValue, Parameters.bodyRadius,
      Kind.body, Kind.shift, Kind.scale, h, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat,
      termValue, DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.capArgument, argument_EG, termDerivative,
      Bool.false_eq_true, ite_false, sub_zero, add_zero, DiskCovering.Energy.Analytic.TriangleCapacity.cap, one_div_div, G] using ht
  · have ht := E_le_body_tangent hb.1 ha₀ ha hb.2.1 hb.2.2
    simpa only [anchorValue, slope, argument, extraValue, Parameters.bodyRadius,
      Kind.body, Kind.shift, Kind.scale, h, Rat.cast_one, termValue, termDerivative,
      ite_true, div_one, add_zero, Ebody, EFirst] using ht
  · have ht := EG_le_body_tangent hb.1 ha₀ ha hb.2.1 hb.2.2
    simpa only [anchorValue, slope, argument, extraValue, Parameters.bodyRadius,
      Kind.body, Kind.shift, Kind.scale, h, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_div,
      termValue, termDerivative, ite_true, sub_zero, add_zero, EGbody, EGFirst] using ht
  · have ht := M_le_body_tangent hb.1 ha₀ ha hb.2.1 hb.2.2
    simpa only [anchorValue, slope, argument, extraValue, Parameters.bodyRadius,
      Kind.body, Kind.shift, Kind.scale, h, Rat.cast_zero, Rat.cast_one, Rat.cast_add,
      termValue, termDerivative, ite_true, sub_zero, div_one, DiskCovering.Energy.Analytic.TriangleCapacity.cap,
      Mbody, MFirst] using ht
  · have ht := N_le_body_tangent hb.1 hb.2.1 ha₀ ha hb.2.2.1 hb.2.2.2.1
      hb.2.2.2.2.1 hb.2.2.2.2.2
    simpa only [anchorValue, slope, argument, extraValue, Parameters.bodyRadius,
      Kind.body, Kind.shift, Kind.scale, h, Rat.cast_zero, Rat.cast_one, Rat.cast_add,
      termValue, termDerivative, ite_true, sub_zero, div_one, Nbody, NFirst, MFirst] using ht

end

def LineFacts (coefficient price intercept coverage error : ℚ)
    (p : Parameters) (c : Certificate) : Prop :=
  0 ≤ coefficient ∧
  (coefficient * c.term.slope.lo + price) * (-p.anchor) ≤ error ∧
  (coefficient * c.term.slope.lo + price) * (4473 / 50000 - p.anchor) ≤ error ∧
  (coefficient * c.term.slope.hi + price) * (-p.anchor) ≤ error ∧
  (coefficient * c.term.slope.hi + price) * (4473 / 50000 - p.anchor) ≤ error ∧
  coefficient * valueUpper c + price * p.anchor + coverage + error ≤ intercept

instance (coefficient price intercept coverage error : ℚ) (p : Parameters) (c : Certificate) :
    Decidable (LineFacts coefficient price intercept coverage error p c) := by
  unfold LineFacts
  infer_instance

def checkLine (coefficient price intercept coverage error : ℚ)
    (p : Parameters) (c : Certificate) : Bool :=
  decide (LineFacts coefficient price intercept coverage error p c)

theorem line_sound {coefficient price intercept coverage error : ℚ}
    {p : Parameters} {c : Certificate} (hp : check p c = true)
    (hc : checkLine coefficient price intercept coverage error p c = true)
    {a resource : ℝ} (ha : a ∈ targetDomain p) (hresource : resource ≤ (coverage : ℝ)) :
    (coefficient : ℝ) * target p a + (price : ℝ) * a + resource ≤ (intercept : ℝ) := by
  have hs := sound hp
  have ht := tangent hs ha
  have ha' := targetDomain_subset p ha
  have hA : a ≤ (4473 / 50000 : ℝ) := ha'.2.trans (by
    have := DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.A_precise
    norm_num at this ⊢
    exact this.le)
  obtain ⟨hk, hll, hlu, hul, huu, hconst⟩ :=
    (of_decide_eq_true hc : LineFacts coefficient price intercept coverage error p c)
  have hkR : (0 : ℝ) ≤ coefficient := by exact_mod_cast hk
  have hsl := mul_le_mul_of_nonneg_left hs.slope.1 hkR
  have hsu := mul_le_mul_of_nonneg_left hs.slope.2 hkR
  have hr : ((coefficient : ℝ) * slope p + (price : ℝ)) * (a - (p.anchor : ℝ)) ≤
      (error : ℝ) := by
    apply Exact.Interval.IntervalHorner.rectangle_upper
      (show (coefficient : ℝ) * c.term.slope.lo + price ≤
          (coefficient : ℝ) * slope p + price ∧
        (coefficient : ℝ) * slope p + price ≤
          (coefficient : ℝ) * c.term.slope.hi + price from
        ⟨by linarith, by linarith⟩)
      (show -(p.anchor : ℝ) ≤ a - p.anchor ∧
        a - p.anchor ≤ 4473 / 50000 - p.anchor from
        ⟨by linarith [ha'.1], by linarith⟩)
    have hluR : ((coefficient : ℝ) * c.term.slope.lo + price) *
        (((4473 / 50000 : ℚ) : ℝ) - p.anchor) ≤ error := by exact_mod_cast hlu
    have huuR : ((coefficient : ℝ) * c.term.slope.hi + price) *
        (((4473 / 50000 : ℚ) : ℝ) - p.anchor) ≤ error := by exact_mod_cast huu
    norm_num at hluR huuR
    exact ⟨by exact_mod_cast hll, hluR, by exact_mod_cast hul, huuR⟩
  have hv := mul_le_mul_of_nonneg_left hs.value hkR
  have htan := mul_le_mul_of_nonneg_left ht hkR
  have hcR : (coefficient : ℝ) * valueUpper c + (price : ℝ) * p.anchor +
      (coverage : ℝ) + error ≤ intercept := by exact_mod_cast hconst
  nlinarith

end DiskCovering.N19.Lower.Energy.Scalar.StaircasePointProfiles
