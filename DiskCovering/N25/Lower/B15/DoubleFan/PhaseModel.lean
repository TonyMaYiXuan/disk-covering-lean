module

public import DiskCovering.Energy.Graph.BoundaryResponse

@[expose] public section

namespace DiskCovering.N25.B15.DoubleFan

open DiskCovering.Interval
open DiskCovering.Energy

/-- A rational quadratic minorant for one actual circle chord on a full turn interval. -/
structure PhasePair where
  sample : RoundedSchurAngles.Sample
  lower : ℚ
  upper : ℚ
  rate : ℚ
  base : ℚ
  slope : ℚ
  quadratic : ℚ
  cosLower : ℚ
  deriving Repr

instance : Inhabited PhasePair :=
  ⟨⟨⟨0, ⟨0,0⟩, ⟨0,0⟩⟩, 0, 0, 0, 0, 0, 0, 0⟩⟩

def PhasePair.curvature (p : PhasePair) : Bounds :=
  scaleBounds (mulBounds ScalarTrigInterval.piBounds ScalarTrigInterval.piBounds)
    (4*p.rate*p.cosLower)

def PhasePair.check (p : PhasePair) (w : ℚ) : Bool :=
  (p.sample.check && CosineCurvature.check p.lower p.upper p.cosLower) &&
    decide (0 ≤ p.rate ∧ p.rate ≤ w ∧ p.lower ≤ p.sample.argument ∧
      p.sample.argument ≤ p.upper ∧
      p.base ≤ (RoundedSchurAngles.valueBounds p.rate p.sample).lo +
        RoundedSchurAngles.tangentPayment p.rate p.slope p.lower p.upper p.sample ∧
      p.quadratic ≤ p.curvature.lo)

noncomputable def PhasePair.eval (p : PhasePair) (x : ℝ) : ℝ :=
  p.base + p.slope*(x-p.sample.argument) + p.quadratic*(x-p.sample.argument)^2

theorem PhasePair.sound (p : PhasePair) (w : ℚ) (h : p.check w = true)
    {x : ℝ} (hx : (p.lower : ℝ) ≤ x ∧ x ≤ (p.upper : ℝ)) :
    p.eval x ≤ (w : ℝ)*(2*(1-Real.cos (2*Real.pi*x))) := by
  simp only [PhasePair.check, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨⟨hs,hc⟩,hk,hw,hl,hu,hbase,hcurve⟩ := h
  have hkR : 0 ≤ (p.rate : ℝ) := by exact_mod_cast hk
  have hwR : (p.rate : ℝ) ≤ w := by exact_mod_cast hw
  have ha : (p.lower : ℝ) ≤ p.sample.argument ∧ (p.sample.argument : ℝ) ≤ p.upper :=
    ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩
  have ht := CosineCurvature.pair_tangent p.lower p.upper p.cosLower hc
    p.rate p.sample.argument x hkR ha hx
  have hv := (RoundedSchurAngles.valueBounds_sound p.rate p.sample hs).1
  have hd := RoundedSchurAngles.slopeBounds_sound p.rate p.sample hs
  have hdif : Contains ⟨p.lower-p.sample.argument,p.upper-p.sample.argument⟩
      (x-p.sample.argument) := by
    constructor <;> push_cast <;> linarith [hx.1,hx.2]
  have hpay := (mulBounds_contains (subBounds_contains hd (pointBounds_contains p.slope)) hdif).1
  change (RoundedSchurAngles.tangentPayment p.rate p.slope p.lower p.upper p.sample : ℝ) ≤
    (RoundedSchurAngles.derivative p.rate p.sample.argument - (p.slope : ℝ)) *
      (x-p.sample.argument) at hpay
  have hbR : (p.base : ℝ) ≤ (RoundedSchurAngles.valueBounds p.rate p.sample).lo +
      (RoundedSchurAngles.tangentPayment p.rate p.slope p.lower p.upper p.sample : ℝ) := by
    exact_mod_cast hbase
  have hcoef := (scaleBounds_contains (mulBounds_contains ScalarTrigInterval.pi_contains
    ScalarTrigInterval.pi_contains) (4*p.rate*p.cosLower)).1
  have hqR : (p.quadratic : ℝ) ≤ (p.curvature.lo : ℝ) := by exact_mod_cast hcurve
  have hq := hqR.trans hcoef
  push_cast at hq
  have hquadratic := mul_le_mul_of_nonneg_right hq (sq_nonneg (x-p.sample.argument))
  have hchord := mul_le_mul_of_nonneg_right hwR
    (show 0 ≤ 2*(1-Real.cos (2*Real.pi*x)) by linarith [Real.cos_le_one (2*Real.pi*x)])
  dsimp only [PhasePair.eval, RoundedSchurAngles.energy, RoundedSchurAngles.derivative] at *
  nlinarith only [hv,hpay,hbR,hquadratic,ht,hchord]

end DiskCovering.N25.B15.DoubleFan
