module

public import DiskCovering.Energy.Analytic.ChordPhaseTangent
public import DiskCovering.Geometry.Wheel.FiniteWheelArea



@[expose] public section

/-! Exact affine upper bounds on `2 sin (π u)` for the entire closed
interval `0 ≤ u ≤ 1/2`. The rational slope may differ from the derivative:
the checker bounds that error over the whole interval. This is also an
upper bound on one actual normalized length expressed in its principal
chord phase `asin (ℓ/2)/π`. -/

namespace DiskCovering.N25.Lower.Energy.ChordSinePlane

open Exact.Interval DiskCovering.Energy.SupportCapacity.TangentCertificate

structure Certificate where
  anchor : ℚ
  intercept : ℚ
  slope : ℚ
  sinAnchor : Bounds
  cosAnchor : Bounds
  deriving Repr, DecidableEq

def derivativeBox (c : Certificate) : Bounds :=
  scaleBounds (mulBounds DiskCovering.Energy.Analytic.ChordPhaseCertificate.piBounds c.cosAnchor) 2

def errorBox (c : Certificate) : Bounds :=
  mulBounds (subBounds (derivativeBox c) (pointBounds c.slope))
    ⟨-c.anchor,1/2-c.anchor⟩

def Facts (c : Certificate) : Prop :=
  0≤c.anchor ∧ c.anchor≤1/2 ∧
  2*c.sinAnchor.hi-c.slope*c.anchor+(errorBox c).hi≤c.intercept

instance (c : Certificate) : Decidable (Facts c) := by
  unfold Facts
  infer_instance

def check (c : Certificate) : Bool :=
  (decide (Facts c) && checkSinPi c.anchor c.sinAnchor) &&
    checkCosPi c.anchor c.cosAnchor

theorem check_parts {c : Certificate} (h : check c=true) :
    Facts c ∧ checkSinPi c.anchor c.sinAnchor=true ∧
      checkCosPi c.anchor c.cosAnchor=true := by
  have hh := Bool.and_eq_true_iff.mp h
  have hh' := Bool.and_eq_true_iff.mp hh.1
  exact ⟨of_decide_eq_true hh'.1,hh'.2,hh.2⟩

noncomputable section

theorem derivative_contains {c : Certificate} (h : check c=true) :
    Contains (derivativeBox c) (2*Real.pi*Real.cos (Real.pi*(c.anchor:ℝ))) := by
  have hc := checkCosPi_sound (check_parts h).2.2
  have hh := mulBounds_contains DiskCovering.Energy.Analytic.ChordPhaseCertificate.piBounds_contains hc
  simpa [derivativeBox,mul_comm,mul_assoc,mul_left_comm] using
    scaleBounds_contains hh (2:ℚ)

theorem sound {c : Certificate} (h : check c=true) {u : ℝ}
    (hu : u∈Set.Icc (0:ℝ) (1/2)) :
    2*Real.sin (Real.pi*u)≤(c.intercept:ℝ)+(c.slope:ℝ)*u := by
  obtain ⟨⟨hx0,hx1,hline⟩,hsin,hcos⟩ := check_parts h
  have hx0R : (0:ℝ)≤c.anchor := by exact_mod_cast hx0
  have hx1R : (c.anchor:ℝ)≤1/2 := by
    have hh : (c.anchor : ℝ) ≤ ((1/2 : ℚ) : ℝ) := Rat.cast_le.mpr hx1
    simpa using hh
  have hx : Real.pi*(c.anchor:ℝ)∈Set.Icc (0:ℝ) Real.pi := by
    constructor <;> nlinarith [Real.pi_pos]
  have hu' : Real.pi*u∈Set.Icc (0:ℝ) Real.pi := by
    constructor <;> nlinarith [Real.pi_pos,hu.1,hu.2]
  have ht := Geometry.Wheel.FiniteWheelArea.sin_le_tangent hx hu'
  have hs := checkSinPi_sound hsin
  have hd := subBounds_contains (derivative_contains h) (pointBounds_contains c.slope)
  have hdiff : Contains ⟨-c.anchor,1/2-c.anchor⟩ (u-(c.anchor:ℝ)) := by
    constructor <;> push_cast <;> linarith [hu.1,hu.2]
  have he := (mulBounds_contains hd hdiff).2
  have hlineR : 2*(c.sinAnchor.hi:ℝ)-(c.slope:ℝ)*(c.anchor:ℝ)+
      ((errorBox c).hi:ℝ)≤(c.intercept:ℝ) := by exact_mod_cast hline
  change (2*Real.pi*Real.cos (Real.pi*(c.anchor:ℝ))-(c.slope:ℝ))*
    (u-(c.anchor:ℝ))≤((errorBox c).hi:ℝ) at he
  nlinarith [hs.2]

theorem phase_mem {ℓ : ℝ} (hℓ : ℓ∈Set.Icc (0:ℝ) 2) :
    DiskCovering.Energy.Analytic.ChordPhaseCertificate.value ℓ∈Set.Icc (0:ℝ) (1/2) := by
  have hzero : 0≤Real.arcsin (ℓ/2) := by
    simpa only [Real.arcsin_zero] using
      Real.arcsin_le_arcsin (show 0≤ℓ/2 by linarith [hℓ.1])
  constructor
  · exact div_nonneg hzero Real.pi_pos.le
  · exact (div_le_iff₀ Real.pi_pos).mpr (by
      linarith [Real.arcsin_le_pi_div_two (ℓ/2)])

theorem sine_phase {ℓ : ℝ} (hℓ : ℓ∈Set.Icc (0:ℝ) 2) :
    2*Real.sin (Real.pi*DiskCovering.Energy.Analytic.ChordPhaseCertificate.value ℓ)=ℓ := by
  have he : Real.pi*DiskCovering.Energy.Analytic.ChordPhaseCertificate.value ℓ=Real.arcsin (ℓ/2) := by
    unfold DiskCovering.Energy.Analytic.ChordPhaseCertificate.value
    field_simp [Real.pi_ne_zero]
  rw [he,Real.sin_arcsin (by linarith [hℓ.1]) (by linarith [hℓ.2])]
  ring

theorem length_sound {c : Certificate} (h : check c=true) {ℓ : ℝ}
    (hℓ : ℓ∈Set.Icc (0:ℝ) 2) :
    ℓ-(c.slope:ℝ)*DiskCovering.Energy.Analytic.ChordPhaseCertificate.value ℓ≤(c.intercept:ℝ) := by
  have hh := sound h (phase_mem hℓ)
  rw [sine_phase hℓ] at hh
  linarith


end
end DiskCovering.N25.Lower.Energy.ChordSinePlane
