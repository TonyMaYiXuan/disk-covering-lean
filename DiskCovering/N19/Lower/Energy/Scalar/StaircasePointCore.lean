module

public import DiskCovering.N19.Lower.Energy.Scalar.TriangleLensProfiles
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-!
Shared rational anchor checker for the N19 staircases.

Each record stores only rational intervals, and every accepted interval is
bound below to the actual radius, sine, cosine, radial coordinate, triangle
capacity, and derivative used in `TriangleProfiles`.  In particular, a
proposed upper value is never reused as a lower value.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.StaircasePointCore
open Root (radius radius_pos radius_sq)

open Classification.Model Exact.Interval

def radiusBounds : Bounds :=
  ⟨277350098112614561 / 10^18, 277350098112614562 / 10^18⟩

def radiusInvBounds : Bounds :=
  ⟨3605551275463989280 / 10^18, 3605551275463989294 / 10^18⟩

theorem radiusBounds_checked : CheckSqrt (pointBounds (1 / 13)) radiusBounds := by
  decide +kernel

theorem radiusInvBounds_checked : CheckInv radiusBounds radiusInvBounds := by
  decide +kernel

theorem radius_contains : Contains radiusBounds radius := by
  have h := Exact.Interval.sqrt radiusBounds_checked (pointBounds_contains (1 / 13))
  simpa [radius] using h

theorem radiusInv_contains : Contains radiusInvBounds radius⁻¹ :=
  Exact.Interval.inv radiusInvBounds_checked radius_contains

structure CoreCertificate where
  sine : Bounds
  cosine : Bounds
  root : Bounds
  invRoot : Bounds
  radial : Bounds
  velocity : Bounds
  deriving DecidableEq, Repr

def rootInput (c : CoreCertificate) : Bounds :=
  subBounds (pointBounds (1 / 13)) (mulBounds c.sine c.sine)

def CoreFacts (a : ℚ) (c : CoreCertificate) : Prop :=
  0 < a ∧ a ≤ 1 / 2 ∧ c.sine.hi < radiusBounds.lo ∧
  Exact.Interval.RationalTrig.checkSinTurn (a / 2) c.sine.lo c.sine.hi = true ∧
  Exact.Interval.RationalTrig.checkCosTurn (a / 2) c.cosine.lo c.cosine.hi = true ∧
  CheckSqrt (rootInput c) c.root ∧ CheckInv c.root c.invRoot ∧
  CheckSubset (mulBounds (subBounds c.cosine c.root) radiusInvBounds) c.radial ∧
  CheckSubset (mulBounds (mulBounds c.sine c.radial) c.invRoot) c.velocity

instance (a : ℚ) (c : CoreCertificate) : Decidable (CoreFacts a c) := by
  unfold CoreFacts
  infer_instance

def checkCore (a : ℚ) (c : CoreCertificate) : Bool := decide (CoreFacts a c)

noncomputable def velocity (a : ℝ) : ℝ :=
  Real.sin (Real.pi * a) * T a /
    Real.sqrt (radius ^ 2 - Real.sin (Real.pi * a) ^ 2)

structure CoreSound (a : ℚ) (c : CoreCertificate) : Prop where
  anchor : (a : ℝ) ∈ Set.Ioo 0 A
  sine : Contains c.sine (Real.sin (Real.pi * (a : ℝ)))
  cosine : Contains c.cosine (Real.cos (Real.pi * (a : ℝ)))
  root : Contains c.root (Real.sqrt (radius ^ 2 - Real.sin (Real.pi * (a : ℝ)) ^ 2))
  invRoot : Contains c.invRoot (Real.sqrt (radius ^ 2 - Real.sin (Real.pi * (a : ℝ)) ^ 2))⁻¹
  radial : Contains c.radial (T (a : ℝ))
  velocity : Contains c.velocity (velocity (a : ℝ))

theorem core_sound {a : ℚ} {c : CoreCertificate} (hc : checkCore a c = true) :
    CoreSound a c := by
  obtain ⟨ha0, ha1, hslt, hs, hcos, hroot, hinv, ht, hv⟩ :=
    (of_decide_eq_true hc : CoreFacts a c)
  have he : 2 * Real.pi * ((a / 2 : ℚ) : ℝ) = Real.pi * (a : ℝ) := by
    push_cast
    ring
  have hsin := Exact.Interval.RationalTrig.sinTurnBounds_sound (a / 2) c.sine.lo c.sine.hi hs
  have hcosine := Exact.Interval.RationalTrig.cosTurnBounds_sound (a / 2) c.cosine.lo c.cosine.hi hcos
  rw [he] at hsin hcosine
  have hrootInput : Contains (rootInput c)
      (radius ^ 2 - Real.sin (Real.pi * (a : ℝ)) ^ 2) := by
    rw [radius_sq]
    simpa only [rootInput, pow_two, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      subBounds_contains (pointBounds_contains (1 / 13)) (mulBounds_contains hsin hsin)
  have hr := Exact.Interval.sqrt hroot hrootInput
  have hir := Exact.Interval.inv hinv hr
  have hT0 := Exact.Interval.subset ht
    (mulBounds_contains (subBounds_contains hcosine hr) radiusInv_contains)
  have hT : Contains c.radial (T (a : ℝ)) := by
    simpa only [T, div_eq_mul_inv] using hT0
  have hvel := Exact.Interval.subset hv (mulBounds_contains (mulBounds_contains hsin hT) hir)
  have ha0R : (0 : ℝ) < a := by exact_mod_cast ha0
  have ha1R : (a : ℝ) ≤ 1 / 2 := by
    have hcast : (a : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast ha1
    norm_num at hcast ⊢
    exact hcast
  have hsltR : (c.sine.hi : ℝ) < radiusBounds.lo := by exact_mod_cast hslt
  have haA : (a : ℝ) < A := by
    have h := (Real.lt_arcsin_iff_sin_lt
      (show Real.pi * (a : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
      (show radius ∈ Set.Icc (-1 : ℝ) 1 from
        ⟨by linarith [radius_pos], DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_lt_one.le⟩)).mpr
      (hsin.2.trans_lt (hsltR.trans_le radius_contains.1))
    unfold A
    exact (lt_div_iff₀ Real.pi_pos).mpr (by nlinarith)
  exact ⟨⟨ha0R, haA⟩, hsin, hcosine, hr, hir, hT, by
    simpa only [velocity, div_eq_mul_inv] using hvel⟩

theorem radialFirst_eq (a : ℝ) :
    DiskCovering.Energy.SupportCapacity.radialFirst radius a = Real.pi * velocity a := by
  change Real.pi * Real.sin (Real.pi * a) * T a /
    Real.sqrt (radius ^ 2 - Real.sin (Real.pi * a) ^ 2) = _
  unfold velocity
  ring

inductive AngleKind where
  | asin | acos
  deriving DecidableEq, Repr

structure AngleCertificate where
  upper : ℚ
  trig : Bounds
  deriving DecidableEq, Repr

def AngleFacts (kind : AngleKind) (x : Bounds) (c : AngleCertificate) : Prop :=
  match kind with
  | .asin => 0 ≤ c.upper ∧ c.upper ≤ 1 / 2 ∧
      Exact.Interval.RationalTrig.checkSinTurn (c.upper / 2) c.trig.lo c.trig.hi = true ∧ x.hi ≤ c.trig.lo
  | .acos => 0 ≤ c.upper ∧ c.upper ≤ 1 ∧
      Exact.Interval.RationalTrig.checkCosTurn (c.upper / 2) c.trig.lo c.trig.hi = true ∧ c.trig.hi ≤ x.lo

instance (kind : AngleKind) (x : Bounds) (c : AngleCertificate) :
    Decidable (AngleFacts kind x c) := by cases kind <;> unfold AngleFacts <;> infer_instance

def checkAngle (kind : AngleKind) (x : Bounds) (c : AngleCertificate) : Bool :=
  decide (AngleFacts kind x c)

noncomputable def angleValue (kind : AngleKind) (x : ℝ) : ℝ :=
  match kind with | .asin => Real.arcsin x / Real.pi | .acos => Real.arccos x / Real.pi

theorem angle_sound {kind : AngleKind} {x : Bounds} {c : AngleCertificate}
    (hc : checkAngle kind x c = true) {t : ℝ} (ht : Contains x t) :
    angleValue kind t ≤ (c.upper : ℝ) := by
  have hf : AngleFacts kind x c := of_decide_eq_true hc
  have he : 2 * Real.pi * ((c.upper / 2 : ℚ) : ℝ) = Real.pi * (c.upper : ℝ) := by
    push_cast
    ring
  cases kind with
  | asin =>
      obtain ⟨hy0, hy1, hs, hx⟩ := hf
      have hy0R : (0 : ℝ) ≤ c.upper := by exact_mod_cast hy0
      have hy1R : (c.upper : ℝ) ≤ 1 / 2 := by
        have hcast : (c.upper : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hy1
        norm_num at hcast ⊢
        exact hcast
      have hsin := Exact.Interval.RationalTrig.sinTurnBounds_sound
        (c.upper / 2) c.trig.lo c.trig.hi hs
      rw [he] at hsin
      have hxR : (x.hi : ℝ) ≤ c.trig.lo := by exact_mod_cast hx
      have h := Real.arcsin_le_arcsin (ht.2.trans (hxR.trans hsin.1))
      rw [Real.arcsin_sin (by nlinarith [Real.pi_pos] :
        -(Real.pi / 2) ≤ Real.pi * (c.upper : ℝ))
        (by nlinarith [Real.pi_pos] : Real.pi * (c.upper : ℝ) ≤ Real.pi / 2)] at h
      exact (div_le_iff₀ Real.pi_pos).mpr (by nlinarith)
  | acos =>
      obtain ⟨hy0, hy1, hs, hx⟩ := hf
      have hy0R : (0 : ℝ) ≤ c.upper := by exact_mod_cast hy0
      have hy1R : (c.upper : ℝ) ≤ 1 := by exact_mod_cast hy1
      have hcos := Exact.Interval.RationalTrig.cosTurnBounds_sound
        (c.upper / 2) c.trig.lo c.trig.hi hs
      rw [he] at hcos
      have hxR : (c.trig.hi : ℝ) ≤ x.lo := by exact_mod_cast hx
      have h := Real.arccos_le_arccos (hcos.2.trans (hxR.trans ht.1))
      rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le hy0R)
        (by nlinarith [Real.pi_pos] : Real.pi * (c.upper : ℝ) ≤ Real.pi)] at h
      exact (div_le_iff₀ Real.pi_pos).mpr (by nlinarith)

structure TermCertificate where
  argument : Bounds
  invArgument : Bounds
  root : Bounds
  invRoot : Bounds
  ratio : Bounds
  slope : Bounds
  value : AngleCertificate
  deriving DecidableEq, Repr

def bBounds (d : ℚ) (c : TermCertificate) : Bounds :=
  subBounds (subBounds (mulBounds c.argument c.argument) (pointBounds (d ^ 2))) (pointBounds 1)

def termRadicand (body : Bool) (d : ℚ) (c : TermCertificate) : Bounds :=
  if body then subBounds (pointBounds (4 * d ^ 2)) (mulBounds (bBounds d c) (bBounds d c))
  else subBounds (mulBounds c.argument c.argument) (pointBounds 1)

def termNumerator (body : Bool) (d : ℚ) (c : TermCertificate) : Bounds :=
  if body then addBounds (bBounds d c) (pointBounds 2) else pointBounds 1

def termRatio (body : Bool) (d : ℚ) (c : TermCertificate) : Bounds :=
  if body then scaleBounds
    (mulBounds (subBounds (addBounds (mulBounds c.argument c.argument)
      (pointBounds (d ^ 2))) (pointBounds 1)) c.invArgument) (1 / (2 * d))
  else c.invArgument

def termSlope (body : Bool) (scale d : ℚ) (core : CoreCertificate)
    (c : TermCertificate) : Bounds :=
  negBounds (scaleBounds
    (mulBounds (mulBounds (mulBounds core.velocity (termNumerator body d c))
      c.invArgument) c.invRoot) (1 / scale))

def TermFacts (body : Bool) (shift scale d : ℚ) (core : CoreCertificate)
    (c : TermCertificate) : Prop :=
  0 < scale ∧ (body = true → 0 < d) ∧ 1 < c.argument.lo ∧
  CheckSubset (scaleBounds (subBounds core.radial (pointBounds shift)) (1 / scale)) c.argument ∧
  CheckInv c.argument c.invArgument ∧
  CheckSqrt (termRadicand body d c) c.root ∧ CheckInv c.root c.invRoot ∧
  CheckSubset (termRatio body d c) c.ratio ∧
  CheckSubset (termSlope body scale d core c) c.slope ∧
  checkAngle (if body then .acos else .asin) c.ratio c.value = true

instance (body : Bool) (shift scale d : ℚ) (core : CoreCertificate)
    (c : TermCertificate) : Decidable (TermFacts body shift scale d core c) := by
  unfold TermFacts
  infer_instance

def checkTerm (body : Bool) (shift scale d : ℚ) (core : CoreCertificate)
    (c : TermCertificate) : Bool := decide (TermFacts body shift scale d core c)

noncomputable def termValue (body : Bool) (u d : ℝ) : ℝ :=
  if body then DiskCovering.Energy.Analytic.TriangleCapacity.e u d else DiskCovering.Energy.Analytic.TriangleCapacity.cap u

noncomputable def termDerivative (body : Bool) (u d scale a : ℝ) : ℝ :=
  (if body then DiskCovering.Energy.Analytic.TriangleCapacity.eFirst u d else DiskCovering.Energy.SupportCapacity.profileFirst 0 1 u) *
    (DiskCovering.Energy.SupportCapacity.radialFirst radius a / scale)

structure TermSound (body : Bool) (shift scale d a : ℚ) (c : TermCertificate) : Prop where
  argument : Contains c.argument ((T (a : ℝ) - (shift : ℝ)) / (scale : ℝ))
  value : termValue body ((T (a : ℝ) - (shift : ℝ)) / (scale : ℝ)) (d : ℝ) ≤ c.value.upper
  slope : Contains c.slope
    (termDerivative body ((T (a : ℝ) - (shift : ℝ)) / (scale : ℝ)) (d : ℝ) (scale : ℝ) (a : ℝ))

theorem term_sound {body : Bool} {shift scale d a : ℚ}
    {core : CoreCertificate} {c : TermCertificate}
    (hcore : CoreSound a core) (hc : checkTerm body shift scale d core c = true) :
    TermSound body shift scale d a c := by
  obtain ⟨hscale, hd, hu1, hucheck, huinv, hroot, hrootinv, hratio, hslope, hvalue⟩ :=
    (of_decide_eq_true hc : TermFacts body shift scale d core c)
  let u : ℝ := (T (a : ℝ) - (shift : ℝ)) / (scale : ℝ)
  have hu : Contains c.argument u := by
    have h := Exact.Interval.subset hucheck
      (scaleBounds_contains (subBounds_contains hcore.radial (pointBounds_contains shift)) (1 / scale))
    simpa only [Rat.cast_div, Rat.cast_inv, Rat.cast_one, div_eq_mul_inv, one_mul, u] using h
  have hui := Exact.Interval.inv huinv hu
  have huR : 1 < u := (show (1 : ℝ) < c.argument.lo by exact_mod_cast hu1).trans_le hu.1
  have husq : Contains (mulBounds c.argument c.argument) (u ^ 2) := by
    simpa only [pow_two] using mulBounds_contains hu hu
  have hb : Contains (bBounds d c) (DiskCovering.Energy.Analytic.TriangleCapacity.b u (d : ℝ)) := by
    have h := subBounds_contains
      (subBounds_contains husq (pointBounds_contains (d ^ 2))) (pointBounds_contains 1)
    simpa only [bBounds, DiskCovering.Energy.Analytic.TriangleCapacity.b, Rat.cast_pow, Rat.cast_one] using h
  have hrad : Contains (termRadicand body d c)
      (if body then DiskCovering.Energy.Analytic.TriangleCapacity.delta u (d : ℝ) else u ^ 2 - 1) := by
    cases body
    · simpa only [termRadicand, Bool.false_eq_true, ite_false, Rat.cast_one] using
        subBounds_contains husq (pointBounds_contains 1)
    · have h := subBounds_contains (pointBounds_contains (4 * d ^ 2)) (mulBounds_contains hb hb)
      simpa only [termRadicand, ite_true, DiskCovering.Energy.Analytic.TriangleCapacity.delta,
        Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow, pow_two] using h
  have hr := Exact.Interval.sqrt hroot hrad
  have hri := Exact.Interval.inv hrootinv hr
  have hn : Contains (termNumerator body d c)
      (if body then DiskCovering.Energy.Analytic.TriangleCapacity.b u (d : ℝ) + 2 else (1 : ℝ)) := by
    cases body
    · simpa only [termNumerator, Bool.false_eq_true, ite_false, Rat.cast_one] using
        (pointBounds_contains (1 : ℚ))
    · simpa only [termNumerator, ite_true, Rat.cast_ofNat] using
        addBounds_contains hb (pointBounds_contains 2)
  have hq : Contains c.ratio
      (if body then DiskCovering.Energy.Analytic.TriangleCapacity.cosine u (d : ℝ) else 1 / u) := by
    apply Exact.Interval.subset hratio
    cases body
    · simpa only [termRatio, Bool.false_eq_true, ite_false, one_div] using hui
    · have hdR : (d : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hd rfl)
      have h := scaleBounds_contains
        (mulBounds_contains (subBounds_contains
          (addBounds_contains husq (pointBounds_contains (d ^ 2)))
          (pointBounds_contains 1)) hui) (1 / (2 * d))
      have he : ((u ^ 2 + (d : ℝ) ^ 2 - 1) * u⁻¹) * (1 / (2 * (d : ℝ))) =
          DiskCovering.Energy.Analytic.TriangleCapacity.cosine u (d : ℝ) := by
        unfold DiskCovering.Energy.Analytic.TriangleCapacity.cosine
        field_simp [hdR, (ne_of_gt (show 0 < u by linarith))]
      simpa only [termRatio, ite_true, Rat.cast_div, Rat.cast_mul,
        Rat.cast_ofNat, Rat.cast_pow, Rat.cast_one, he] using h
  have hv := angle_sound hvalue hq
  have hs := Exact.Interval.subset hslope
    (negBounds_contains (scaleBounds_contains
      (mulBounds_contains (mulBounds_contains (mulBounds_contains hcore.velocity hn) hui) hri)
      (1 / scale)))
  have hscaleR : (scale : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hscale)
  have hu0 : u ≠ 0 := ne_of_gt (by linarith : 0 < u)
  have hr0 : Real.sqrt (if body then DiskCovering.Energy.Analytic.TriangleCapacity.delta u (d : ℝ) else u ^ 2 - 1) ≠ 0 :=
    Exact.Interval.ne_zero hrootinv.1 hr
  refine ⟨hu, ?_, ?_⟩
  · cases body <;> simpa only [termValue, angleValue, DiskCovering.Energy.Analytic.TriangleCapacity.e,
      DiskCovering.Energy.Analytic.TriangleCapacity.cap, Bool.false_eq_true, ite_false, ite_true] using hv
  · have he : termDerivative body u (d : ℝ) (scale : ℝ) (a : ℝ) =
        -(((velocity (a : ℝ) *
          (if body then DiskCovering.Energy.Analytic.TriangleCapacity.b u (d : ℝ) + 2 else (1 : ℝ))) * u⁻¹) *
          (Real.sqrt (if body then DiskCovering.Energy.Analytic.TriangleCapacity.delta u (d : ℝ) else u ^ 2 - 1))⁻¹ *
          (1 / (scale : ℝ))) := by
      unfold termDerivative
      rw [radialFirst_eq]
      cases body <;> simp only [Bool.false_eq_true, ite_false, ite_true,
        DiskCovering.Energy.Analytic.TriangleCapacity.eFirst, DiskCovering.Energy.SupportCapacity.profileFirst, DiskCovering.Energy.SupportCapacity.profileRoot,
        sub_zero, one_pow] at hr0 ⊢ <;>
        field_simp [Real.pi_ne_zero, hscaleR, hu0, hr0]
    rw [he]
    simpa only [Rat.cast_div, Rat.cast_one] using hs

end DiskCovering.N19.Lower.Energy.Scalar.StaircasePointCore
