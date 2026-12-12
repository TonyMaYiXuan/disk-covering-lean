module

public import DiskCovering.Exact.Interval.RationalTrig50
public import DiskCovering.Energy.Analytic.PolarEnvelope



@[expose] public section

/-!
Exact endpoint and outward-rounding certificates for sine secants and
polar-coordinate rows.  The pure gate verifies the original rational
coefficients against closed-domain analytic bounds.  Variable intervals
are supplied by the consumer for the same actual variables; their source
provenance is checked separately by the staged program adapter.
-/

namespace DiskCovering.N25.Lower.Exact.PolarLinearCertificate

open DiskCovering.Exact.Interval

structure SineChord where
  lower : ℚ
  upper : ℚ
  left : ℚ
  right : ℚ
  sinLower : Bounds
  sinUpper : Bounds
  deriving Repr,DecidableEq

def SineChord.slope (c : SineChord) : ℚ := (c.right-c.left)/(c.upper-c.lower)
def SineChord.intercept (c : SineChord) : ℚ := c.left-c.slope*c.lower
def SineChord.minimum (c : SineChord) : ℚ := min c.left c.right
def SineChord.maximum (c : SineChord) : ℚ := max c.left c.right

def SineChord.check (c : SineChord) : Bool :=
  (decide (0≤c.lower ∧ c.lower<c.upper ∧ c.upper≤1 ∧
    0≤c.left ∧ 0≤c.right ∧ c.left≤c.sinLower.lo ∧ c.right≤c.sinUpper.lo) &&
      DiskCovering.Exact.Interval.RationalTrig50.checkSinPi c.lower c.sinLower) &&
      DiskCovering.Exact.Interval.RationalTrig50.checkSinPi c.upper c.sinUpper

structure Polar where
  lower : ℚ
  upper : ℚ
  direction : ℚ
  anchor : ℚ
  tangent : Bool
  cosDirection : Bounds
  sinDirection : Bounds
  first : Bounds
  second : Bounds
  deriving Repr,DecidableEq

def Polar.slopeBox (c : Polar) : Bounds :=
  if c.tangent then scaleBounds (mulBounds DiskCovering.Exact.Interval.RationalTrig50.piBounds c.second) (-2)
  else scaleBounds (subBounds c.second c.first) (c.upper-c.lower)⁻¹

def Polar.interceptBox (c : Polar) : Bounds :=
  subBounds c.first (scaleBounds c.slopeBox (if c.tangent then c.anchor else c.lower))

def Polar.xBox (c : Polar) : Bounds :=
  if c.tangent then c.cosDirection else negBounds c.cosDirection
def Polar.yBox (c : Polar) : Bounds :=
  if c.tangent then c.sinDirection else negBounds c.sinDirection
def Polar.radiusBox (c : Polar) : Bounds :=
  if c.tangent then negBounds c.interceptBox else c.interceptBox
def Polar.productBox (c : Polar) : Bounds :=
  if c.tangent then negBounds c.slopeBox else c.slopeBox

def Polar.check (c : Polar) : Bool :=
  (((decide (c.lower<c.upper ∧ c.upper-c.lower<1/2 ∧
    -1/4≤c.lower-c.direction ∧ c.upper-c.direction≤1/4 ∧
    (c.tangent=true → c.lower≤c.anchor ∧ c.anchor≤c.upper)) &&
      DiskCovering.Exact.Interval.RationalTrig50.checkCosPi (2*c.direction) c.cosDirection) &&
      DiskCovering.Exact.Interval.RationalTrig50.checkSinPi (2*c.direction) c.sinDirection) &&
    if c.tangent then
      DiskCovering.Exact.Interval.RationalTrig50.checkCosPi (2*(c.anchor-c.direction)) c.first &&
      DiskCovering.Exact.Interval.RationalTrig50.checkSinPi (2*(c.anchor-c.direction)) c.second
    else
      DiskCovering.Exact.Interval.RationalTrig50.checkCosPi (2*(c.lower-c.direction)) c.first &&
      DiskCovering.Exact.Interval.RationalTrig50.checkCosPi (2*(c.upper-c.direction)) c.second)

/-- Payment for replacing one exact real coefficient by a rational one,
on the original closed variable interval. -/
def roundingError (exact value : Bounds) (rounded : ℚ) : ℚ :=
  (mulBounds (subBounds (pointBounds rounded) exact) value).hi

noncomputable section

theorem SineChord.sound {c : SineChord} (h:c.check=true) {x : ℝ}
    (hx:x∈Set.Icc (c.lower:ℝ) c.upper) :
    (c.intercept:ℝ)+(c.slope:ℝ)*x≤Real.sin (Real.pi*x) ∧
      (c.minimum:ℝ)≤(c.intercept:ℝ)+(c.slope:ℝ)*x ∧
      (c.intercept:ℝ)+(c.slope:ℝ)*x≤(c.maximum:ℝ) := by
  have hh:=Bool.and_eq_true_iff.mp h
  have hh':=Bool.and_eq_true_iff.mp hh.1
  obtain ⟨hl,hlh,hu,hy₀,hy₁,hs₀,hs₁⟩:=of_decide_eq_true hh'.1
  have hleft : (c.left:ℝ)≤Real.sin (Real.pi*(c.lower:ℝ)) :=
    (show (c.left:ℝ)≤(c.sinLower.lo:ℝ) by exact_mod_cast hs₀).trans
      (DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound hh'.2).1
  have hright : (c.right:ℝ)≤Real.sin (Real.pi*(c.upper:ℝ)) :=
    (show (c.right:ℝ)≤(c.sinUpper.lo:ℝ) by exact_mod_cast hs₁).trans
      (DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound hh.2).1
  have hlhR : (c.lower:ℝ)<c.upper:=by exact_mod_cast hlh
  have hs:=Energy.Analytic.PolarEnvelope.sine_chord_lower (by exact_mod_cast hl) hlhR
    (by exact_mod_cast hu) hx hleft hright
  have hi:=Energy.Analytic.PolarEnvelope.interpolation_mem (y₀:=(c.left:ℝ)) (y₁:=(c.right:ℝ)) hlhR hx
  have he : (c.intercept:ℝ)+(c.slope:ℝ)*x=
      (c.left:ℝ)+((c.right:ℝ)-(c.left:ℝ))/((c.upper:ℝ)-(c.lower:ℝ))*(x-(c.lower:ℝ)) := by
    simp only [SineChord.intercept,SineChord.slope,Rat.cast_sub,Rat.cast_mul,Rat.cast_div]
    ring
  rw [he]
  refine ⟨hs,?_,?_⟩
  · simpa only [SineChord.minimum,Rat.cast_min] using hi.1
  · simpa only [SineChord.maximum,Rat.cast_max] using hi.2

theorem roundingError_sound {exact value : Bounds} {a x : ℝ} (q : ℚ)
    (ha:Contains exact a) (hx:Contains value x) :
    (q:ℝ)*x-a*x≤(roundingError exact value q:ℝ) := by
  have hh:=(mulBounds_contains (subBounds_contains (pointBounds_contains q) ha) hx).2
  simpa only [roundingError,sub_mul] using hh

def Polar.realSlope (c : Polar) : ℝ :=
  if c.tangent then -2*Real.pi*Real.sin (2*Real.pi*((c.anchor:ℝ)-c.direction))
  else (Real.cos (2*Real.pi*((c.upper:ℝ)-c.direction))-
    Real.cos (2*Real.pi*((c.lower:ℝ)-c.direction)))/((c.upper:ℝ)-c.lower)

def Polar.realIntercept (c : Polar) : ℝ :=
  Real.cos (2*Real.pi*((if c.tangent then (c.anchor:ℝ) else c.lower)-c.direction))-
    c.realSlope*(if c.tangent then (c.anchor:ℝ) else c.lower)

def Polar.realX (c : Polar) : ℝ :=
  (if c.tangent then 1 else -1)*Real.cos (2*Real.pi*(c.direction:ℝ))
def Polar.realY (c : Polar) : ℝ :=
  (if c.tangent then 1 else -1)*Real.sin (2*Real.pi*(c.direction:ℝ))
def Polar.realRadius (c : Polar) : ℝ :=
  (if c.tangent then -1 else 1)*c.realIntercept
def Polar.realProduct (c : Polar) : ℝ :=
  (if c.tangent then -1 else 1)*c.realSlope

theorem Polar.coefficients_contain {c : Polar} (h:c.check=true) :
    Contains c.xBox c.realX ∧ Contains c.yBox c.realY ∧
      Contains c.radiusBox c.realRadius ∧ Contains c.productBox c.realProduct := by
  unfold Polar.check at h
  have hh:=Bool.and_eq_true_iff.mp h
  have hp:=Bool.and_eq_true_iff.mp hh.1
  have hq:=Bool.and_eq_true_iff.mp hp.1
  have hcos := DiskCovering.Exact.Interval.RationalTrig50.checkCosPi_sound hq.2
  have hsin := DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound hp.2
  have hcos' : Contains c.cosDirection (Real.cos (2*Real.pi*(c.direction:ℝ))) := by
    convert hcos using 2; push_cast; ring
  have hsin' : Contains c.sinDirection (Real.sin (2*Real.pi*(c.direction:ℝ))) := by
    convert hsin using 2; push_cast; ring
  cases ht:c.tangent
  · have hs:=Bool.and_eq_true_iff.mp (by simpa only [ht,Bool.false_eq_true,ite_false] using hh.2)
    have hfirst:=DiskCovering.Exact.Interval.RationalTrig50.checkCosPi_sound hs.1
    have hsecond:=DiskCovering.Exact.Interval.RationalTrig50.checkCosPi_sound hs.2
    have h₀ : Contains c.first (Real.cos (2*Real.pi*((c.lower:ℝ)-c.direction))) := by
      convert hfirst using 2; push_cast; ring
    have h₁ : Contains c.second (Real.cos (2*Real.pi*((c.upper:ℝ)-c.direction))) := by
      convert hsecond using 2; push_cast; ring
    have hd : Contains c.slopeBox c.realSlope := by
      simpa [Polar.slopeBox,Polar.realSlope,ht,div_eq_mul_inv] using
        scaleBounds_contains (subBounds_contains h₁ h₀) (c.upper-c.lower)⁻¹
    have hb : Contains c.interceptBox c.realIntercept := by
      simpa only [Polar.interceptBox,Polar.realIntercept,ht,Bool.false_eq_true,ite_false] using
        subBounds_contains h₀ (scaleBounds_contains hd c.lower)
    exact ⟨by simpa [Polar.xBox,Polar.realX,ht] using negBounds_contains hcos',
      by simpa [Polar.yBox,Polar.realY,ht] using negBounds_contains hsin',
      by simpa [Polar.radiusBox,Polar.realRadius,ht] using hb,
      by simpa [Polar.productBox,Polar.realProduct,ht] using hd⟩
  · have hs:=Bool.and_eq_true_iff.mp (by simpa only [ht,ite_true] using hh.2)
    have hfirst:=DiskCovering.Exact.Interval.RationalTrig50.checkCosPi_sound hs.1
    have hsecond:=DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound hs.2
    have h₀ : Contains c.first (Real.cos (2*Real.pi*((c.anchor:ℝ)-c.direction))) := by
      convert hfirst using 2; push_cast; ring
    have h₁ : Contains c.second (Real.sin (2*Real.pi*((c.anchor:ℝ)-c.direction))) := by
      convert hsecond using 2; push_cast; ring
    have hd : Contains c.slopeBox c.realSlope := by
      have hm:=scaleBounds_contains (mulBounds_contains DiskCovering.Exact.Interval.RationalTrig50.piBounds_contains h₁) (-2)
      simpa [Polar.slopeBox,Polar.realSlope,ht,mul_comm,mul_assoc,mul_left_comm] using hm
    have hb : Contains c.interceptBox c.realIntercept := by
      simpa only [Polar.interceptBox,Polar.realIntercept,ht,ite_true] using
        subBounds_contains h₀ (scaleBounds_contains hd c.anchor)
    exact ⟨by simpa [Polar.xBox,Polar.realX,ht] using hcos',
      by simpa [Polar.yBox,Polar.realY,ht] using hsin',
      by simpa [Polar.radiusBox,Polar.realRadius,ht] using negBounds_contains hb,
      by simpa [Polar.productBox,Polar.realProduct,ht] using negBounds_contains hd⟩

theorem Polar.exact_row {c : Polar} (h:c.check=true) {p : Point} {r θ : ℝ}
    (hp:p=Geometry.Wheel.PolarChordDistance.polarPoint r (2*Real.pi*θ)) (hr:0≤r)
    (hθ:θ∈Set.Icc (c.lower:ℝ) c.upper) :
    c.realX*p.1+c.realY*p.2+c.realRadius*r+c.realProduct*(r*θ)≤0 := by
  have hq:=of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
  obtain ⟨hlh,hlen,hl,hu,ha⟩:=hq
  have hlR : -(1 : ℝ) / 4 ≤ (c.lower : ℝ) - (c.direction : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hl
  have huR : (c.upper : ℝ) - (c.direction : ℝ) ≤ 1 / 4 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hu
  cases ht:c.tangent
  · have hh:=Energy.Analytic.PolarEnvelope.polar_chord_row hp hr (by exact_mod_cast hlh) hlR huR hθ
    dsimp only at hh
    refine le_trans (le_of_eq ?_) hh
    simp only [Polar.realX,Polar.realY,Polar.realRadius,Polar.realProduct,
      Polar.realIntercept,Polar.realSlope,ht,Bool.false_eq_true,ite_false]
    ring
  · have haR : (c.anchor:ℝ)∈Set.Icc (c.lower:ℝ) c.upper :=
      ⟨by exact_mod_cast (ha ht).1,by exact_mod_cast (ha ht).2⟩
    have hh:=Energy.Analytic.PolarEnvelope.polar_tangent_row hp hr hlR huR haR hθ
    dsimp only at hh
    refine le_trans (le_of_eq ?_) hh
    simp only [Polar.realX,Polar.realY,Polar.realRadius,Polar.realProduct,
      Polar.realIntercept,Polar.realSlope,ht,ite_true]
    ring

theorem Polar.rounded_row {c : Polar} (h:c.check=true) {p : Point} {r θ : ℝ}
    (hp:p=Geometry.Wheel.PolarChordDistance.polarPoint r (2*Real.pi*θ)) (hr:0≤r)
    (hθ:θ∈Set.Icc (c.lower:ℝ) c.upper)
    {bx byBox br bt : Bounds} (hx:Contains bx p.1) (hy:Contains byBox p.2)
    (hrr:Contains br r) (ht:Contains bt (r*θ)) (qx qy qr qt upper : ℚ)
    (hround:roundingError c.xBox bx qx+roundingError c.yBox byBox qy+
      roundingError c.radiusBox br qr+roundingError c.productBox bt qt≤upper) :
    (qx:ℝ)*p.1+(qy:ℝ)*p.2+(qr:ℝ)*r+(qt:ℝ)*(r*θ)≤(upper:ℝ) := by
  obtain ⟨hc₀,hc₁,hc₂,hc₃⟩:=c.coefficients_contain h
  have h₀:=roundingError_sound qx hc₀ hx
  have h₁:=roundingError_sound qy hc₁ hy
  have h₂:=roundingError_sound qr hc₂ hrr
  have h₃:=roundingError_sound qt hc₃ ht
  have he:=c.exact_row h hp hr hθ
  have hh : (roundingError c.xBox bx qx:ℝ)+(roundingError c.yBox byBox qy:ℝ)+
      (roundingError c.radiusBox br qr:ℝ)+(roundingError c.productBox bt qt:ℝ)≤upper := by
    exact_mod_cast hround
  linarith


end
end DiskCovering.N25.Lower.Exact.PolarLinearCertificate
