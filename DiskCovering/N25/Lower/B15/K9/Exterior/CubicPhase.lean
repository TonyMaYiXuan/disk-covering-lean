module

public import DiskCovering.N25.Lower.B15.DoubleFan.PhaseModel
public import DiskCovering.Energy.Analytic.TrigonometricCubic

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior

open Exact.Interval DiskCovering.Energy Energy.Graph DiskCovering.N25.Lower.B15.DoubleFan

def radian (q : ℚ) : Bounds := scaleBounds Exact.Interval.ScalarTrigInterval.piBounds (2*q)

def remainderAt (p : PhasePair) (z : ℚ) : Bounds :=
  subBounds (subBounds p.sample.cosine (scaleBounds p.sample.sine (z/3)))
    (pointBounds (z^2/12))

def integralCheck (p : PhasePair) (w : ℚ) : Bool :=
  p.sample.check && decide
    (0 ≤ p.rate ∧ p.rate ≤ w ∧ p.lower ≤ p.sample.argument ∧
      p.sample.argument ≤ p.upper ∧
      p.cosLower ≤ (remainderAt p (radian (p.lower-p.sample.argument)).lo).lo ∧
      p.cosLower ≤ (remainderAt p (radian (p.upper-p.sample.argument)).hi).lo ∧
      p.base ≤ (Energy.Graph.RoundedSchurAngles.valueBounds p.rate p.sample).lo +
        Energy.Graph.RoundedSchurAngles.tangentPayment p.rate p.slope p.lower p.upper p.sample ∧
      p.quadratic ≤ p.curvature.lo)

private theorem endpoint {p : PhasePair} (hs : p.sample.check = true) (z : ℚ) :
    ((remainderAt p z).lo : ℝ) ≤ Real.cos (2*Real.pi*p.sample.argument) -
      (z : ℝ)*Real.sin (2*Real.pi*p.sample.argument)/3 - (z : ℝ)^2/12 := by
  have h := (subBounds_contains (subBounds_contains (p.sample.sound hs).2
    (scaleBounds_contains (p.sample.sound hs).1 (z/3))) (pointBounds_contains (z^2/12))).1
  change ((remainderAt p z).lo : ℝ) ≤ _ at h
  push_cast at h
  nlinarith only [h]

private theorem between {a b z c s k : ℝ} (hz : a ≤ z ∧ z ≤ b)
    (ha : k ≤ c-a*s/3-a^2/12) (hb : k ≤ c-b*s/3-b^2/12) :
    k ≤ c-z*s/3-z^2/12 := by
  by_cases hs : 0 ≤ -s/3-(z+a)/12
  · nlinarith only [ha,mul_nonneg (sub_nonneg.mpr hz.1) hs]
  · have h : 0 ≤ s/3+(z+b)/12 := by linarith [hz.1,hz.2]
    nlinarith only [hb,mul_nonneg (sub_nonneg.mpr hz.2) h]

private theorem normalized_tangent (c z k : ℝ) (h : k ≤ Real.cos c-z*Real.sin c/3-z^2/12) :
    2*(1-Real.cos c) + 2*Real.sin c*z + k*z^2 ≤ 2*(1-Real.cos (c+z)) := by
  have ht := (abs_le.mp (Energy.Analytic.TrigonometricCubic.cosine_error c z)).2
  have he : |z|^4 = z^4 := by
    calc
      |z|^4 = (|z|^2)^2 := by ring
      _ = (z^2)^2 := by rw [sq_abs]
      _ = z^4 := by ring
  rw [he] at ht
  dsimp only [Energy.Analytic.TrigonometricCubic.cosine] at ht
  nlinarith only [ht,mul_le_mul_of_nonneg_right h (sq_nonneg z)]

theorem integral_sound (p : PhasePair) (w : ℚ) (h : integralCheck p w = true)
    {x : ℝ} (hx : (p.lower : ℝ) ≤ x ∧ x ≤ (p.upper : ℝ)) :
    p.eval x ≤ (w : ℝ)*(2*(1-Real.cos (2*Real.pi*x))) := by
  simp only [integralCheck,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨hs,hk,hw,_,_,hl,hu,hbase,hcurve⟩ := h
  have hkR : 0 ≤ (p.rate : ℝ) := by exact_mod_cast hk
  have hwR : (p.rate : ℝ) ≤ w := by exact_mod_cast hw
  let l := (radian (p.lower-p.sample.argument)).lo
  let r := (radian (p.upper-p.sample.argument)).hi
  let z : ℝ := 2*Real.pi*(x-p.sample.argument)
  let c : ℝ := 2*Real.pi*p.sample.argument
  have hlow := (scaleBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains (2*(p.lower-p.sample.argument))).1
  have hhigh := (scaleBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains (2*(p.upper-p.sample.argument))).2
  change (l : ℝ) ≤ _ at hlow
  change _ ≤ (r : ℝ) at hhigh
  push_cast at hlow hhigh
  have hz : (l : ℝ) ≤ z ∧ z ≤ (r : ℝ) := by
    dsimp only [z]
    constructor
    · nlinarith only [hlow,mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx.1)]
    · nlinarith only [hhigh,mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx.2)]
  have hlR : (p.cosLower : ℝ) ≤ ((remainderAt p l).lo : ℝ) := by exact_mod_cast hl
  have hrR : (p.cosLower : ℝ) ≤ ((remainderAt p r).lo : ℝ) := by exact_mod_cast hu
  have hh : (p.cosLower : ℝ) ≤ Real.cos c - z*Real.sin c/3-z^2/12 :=
    between hz (hlR.trans (endpoint hs l)) (hrR.trans (endpoint hs r))
  have he : c+z=2*Real.pi*x := by dsimp [c,z]; ring
  have ht := mul_le_mul_of_nonneg_left (normalized_tangent c z p.cosLower hh) hkR
  rw [he] at ht
  dsimp only [c,z] at ht
  have hv := (Energy.Graph.RoundedSchurAngles.valueBounds_sound p.rate p.sample hs).1
  have hd := Energy.Graph.RoundedSchurAngles.slopeBounds_sound p.rate p.sample hs
  have hdif : Contains ⟨p.lower-p.sample.argument,p.upper-p.sample.argument⟩
      (x-p.sample.argument) := by
    constructor <;> push_cast <;> linarith [hx.1,hx.2]
  have hpay := (mulBounds_contains (subBounds_contains hd (pointBounds_contains p.slope)) hdif).1
  change (Energy.Graph.RoundedSchurAngles.tangentPayment p.rate p.slope p.lower p.upper p.sample : ℝ) ≤
    (Energy.Graph.RoundedSchurAngles.derivative p.rate p.sample.argument - (p.slope : ℝ)) *
      (x-p.sample.argument) at hpay
  have hbR : (p.base : ℝ) ≤ (Energy.Graph.RoundedSchurAngles.valueBounds p.rate p.sample).lo +
      (Energy.Graph.RoundedSchurAngles.tangentPayment p.rate p.slope p.lower p.upper p.sample : ℝ) := by
    exact_mod_cast hbase
  have hcoef := (scaleBounds_contains (mulBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains
    Exact.Interval.ScalarTrigInterval.pi_contains) (4*p.rate*p.cosLower)).1
  have hqR : (p.quadratic : ℝ) ≤ (p.curvature.lo : ℝ) := by exact_mod_cast hcurve
  have hq := hqR.trans hcoef
  push_cast at hq
  have hquadratic := mul_le_mul_of_nonneg_right hq (sq_nonneg (x-p.sample.argument))
  have hchord := mul_le_mul_of_nonneg_right hwR
    (show 0 ≤ 2*(1-Real.cos (2*Real.pi*x)) by linarith [Real.cos_le_one (2*Real.pi*x)])
  dsimp only [DoubleFan.PhasePair.eval, Energy.Graph.RoundedSchurAngles.energy, Energy.Graph.RoundedSchurAngles.derivative] at *
  nlinarith only [hv,hpay,hbR,hquadratic,ht,hchord]

def pairCheck (p : PhasePair) (w : ℚ) : Bool := p.check w || integralCheck p w

theorem pair_sound (p : PhasePair) (w : ℚ) (hc : pairCheck p w = true)
    {x : ℝ} (hx : (p.lower : ℝ) ≤ x ∧ x ≤ (p.upper : ℝ)) :
    p.eval x ≤ (w : ℝ)*(2*(1-Real.cos (2*Real.pi*x))) := by
  rcases Bool.or_eq_true_iff.mp hc with h | h
  · exact p.sound w h hx
  · exact integral_sound p w h hx

end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior
