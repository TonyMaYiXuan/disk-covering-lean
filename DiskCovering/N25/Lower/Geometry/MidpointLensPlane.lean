module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
public import DiskCovering.N25.Lower.Energy.ChordSinePlane
public import DiskCovering.Energy.Analytic.PolarEnvelope
public import DiskCovering.Exact.Interval.HighPrecisionTrig

@[expose] public section

/-!
A vector midpoint-lens inequality for one actual common unit-disk witness.
The scalar row retains the same two endpoints, witness and principal chord
phase.  Its rational direction and tangent are checked over the whole
closed phase interval; the tangent is not a restriction of that interval.
-/
namespace DiskCovering.N25.Lower.Geometry.MidpointLensPlane
open DiskCovering.Geometry.Basic (cross dot length length_nonneg length_sq sqNorm sqNorm_nonneg)

open DiskCovering.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry Exact.Interval

def offset (w p q : Point) : Point :=
  (2*w.1-p.1-q.1,2*w.2-p.2-q.2)

structure Certificate where
  anchor : ℚ
  slope : ℚ
  upper : ℚ
  sinAnchor : Bounds
  cosAnchor : Bounds
  deriving Repr,DecidableEq

instance : Inhabited Certificate := ⟨⟨0,0,0,⟨0,0⟩,⟨0,0⟩⟩⟩

def derivativeBox (c : Certificate) : Bounds :=
  scaleBounds (mulBounds Exact.Interval.HighPrecisionTrig.piBounds c.sinAnchor) 2

def errorBox (c : Certificate) : Bounds :=
  mulBounds (subBounds (pointBounds c.slope) (derivativeBox c))
    ⟨-c.anchor,1/2-c.anchor⟩

def check (c : Certificate) : Bool :=
  (decide (0≤c.anchor ∧ c.anchor≤1/2 ∧
    2*c.cosAnchor.hi+c.slope*c.anchor+(errorBox c).hi≤c.upper) &&
    Exact.Interval.HighPrecisionTrig.checkSinPi c.anchor c.sinAnchor) &&
    Exact.Interval.HighPrecisionTrig.checkCosPi c.anchor c.cosAnchor

theorem check_parts {c : Certificate} (h:check c=true) :
    (0≤c.anchor ∧ c.anchor≤1/2 ∧
      2*c.cosAnchor.hi+c.slope*c.anchor+(errorBox c).hi≤c.upper) ∧
    Exact.Interval.HighPrecisionTrig.checkSinPi c.anchor c.sinAnchor=true ∧
    Exact.Interval.HighPrecisionTrig.checkCosPi c.anchor c.cosAnchor=true := by
  obtain ⟨ha,hcos⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨hf,hsin⟩:=Bool.and_eq_true_iff.mp ha
  exact ⟨of_decide_eq_true hf,hsin,hcos⟩

noncomputable section

theorem offset_sq (w p q : Point) :
    sqNorm (offset w p q)=4*sqDist w (edgeMidpoint p q) := by
  unfold offset edgeMidpoint sqDist sqNorm
  ring

theorem offset_lens {w p q : Point}
    (hp:sqDist w p≤1) (hq:sqDist w q≤1) :
    length (offset w p q)≤2*lengthRoot (edgeLength p q) := by
  have hℓ:edgeLength p q∈Set.Icc (0:ℝ) 2 := by
    simpa [normalizedLength] using normalizedLength_mem (r:=1) (by norm_num)
      (by simpa using hp) (by simpa using hq)
  have hmid:=midpoint_lens_square (r:=1) (by simpa using hp) (by simpa using hq)
  have hroot:=lengthRoot_sq hℓ
  have hsq:(length (offset w p q))^2≤(2*lengthRoot (edgeLength p q))^2:=by
    rw [length_sq,offset_sq]
    nlinarith
  exact nonneg_le_of_sq_le (length_nonneg _) (by
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hsq

theorem unit_projection_le {e z : Point} (he:sqNorm e≤1) : dot e z≤length z := by
  have hid:=DiskCovering.Geometry.Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq e z
  have hm:=mul_le_mul_of_nonneg_right he (sqNorm_nonneg z)
  have hz:=length_sq z
  have hn:=length_nonneg z
  nlinarith [sq_nonneg (cross e z)]

theorem cosine_lens {w p q e : Point}
    (he:sqNorm e≤1) (hp:sqDist w p≤1) (hq:sqDist w q≤1) :
    dot e (offset w p q)≤
      2*Real.cos (Real.pi*DiskCovering.Energy.Analytic.ChordPhaseCertificate.value (edgeLength p q)) := by
  have hl:=offset_lens hp hq
  have harg:Real.pi*DiskCovering.Energy.Analytic.ChordPhaseCertificate.value (edgeLength p q)=
      Real.arcsin (edgeLength p q/2):=by
    unfold DiskCovering.Energy.Analytic.ChordPhaseCertificate.value
    field_simp [Real.pi_ne_zero]
  rw [harg,Real.cos_arcsin]
  exact (unit_projection_le he).trans hl

theorem derivative_contains {c : Certificate} (h:check c=true) :
    Contains (derivativeBox c) (2*Real.pi*Real.sin (Real.pi*(c.anchor:ℝ))) := by
  have hs:=Exact.Interval.HighPrecisionTrig.checkSinPi_sound (check_parts h).2.1
  have hh:=scaleBounds_contains
    (mulBounds_contains Exact.Interval.HighPrecisionTrig.piBounds_contains hs) (2:ℚ)
  simpa [derivativeBox,mul_assoc,mul_comm,mul_left_comm] using hh

theorem cosine_tangent {a u : ℝ}
    (ha:a∈Set.Icc (0:ℝ) (1/2)) (hu:u∈Set.Icc (0:ℝ) (1/2)) :
    2*Real.cos (Real.pi*u)≤2*Real.cos (Real.pi*a)-
      (2*Real.pi*Real.sin (Real.pi*a))*(u-a) := by
  have hh:=DiskCovering.Energy.Analytic.PolarEnvelope.cosine_tangent_upper
    (l:=0) (h:=1/4) (φ:=0) (a:=a/2) (x:=u/2)
    (by norm_num) (by norm_num)
    ⟨by linarith [ha.1],by linarith [ha.2]⟩
    ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have he (t : ℝ) : 2*Real.pi*(t/2-0)=Real.pi*t:=by ring
  rw [he,he] at hh
  nlinarith

theorem tangent_sound {c : Certificate} (hc:check c=true) {u : ℝ}
    (hu:u∈Set.Icc (0:ℝ) (1/2)) :
    2*Real.cos (Real.pi*u)+(c.slope:ℝ)*u≤(c.upper:ℝ) := by
  obtain ⟨hshape,hsin,hcos⟩:=check_parts hc
  have ha:(c.anchor:ℝ)∈Set.Icc (0:ℝ) (1/2):=
    ⟨by exact_mod_cast hshape.1,by simpa using (Rat.cast_le (K := ℝ)).mpr hshape.2.1⟩
  have ht:=cosine_tangent ha hu
  have hc₀:=Exact.Interval.HighPrecisionTrig.checkCosPi_sound hcos
  have hdiff:Contains (⟨-c.anchor,1/2-c.anchor⟩:Bounds) (u-(c.anchor:ℝ)):=by
    constructor <;> push_cast <;> linarith [hu.1,hu.2]
  have herr:((c.slope:ℝ)-2*Real.pi*Real.sin (Real.pi*(c.anchor:ℝ)))*
      (u-(c.anchor:ℝ))≤((errorBox c).hi:ℝ):=
    (mulBounds_contains
      (subBounds_contains (pointBounds_contains c.slope) (derivative_contains hc)) hdiff).2
  have hup:2*(c.cosAnchor.hi:ℝ)+(c.slope:ℝ)*(c.anchor:ℝ)+
      ((errorBox c).hi:ℝ)≤(c.upper:ℝ):=by exact_mod_cast hshape.2.2
  nlinarith [hc₀.2]

theorem sound {c : Certificate} (hc:check c=true) {w p q : Point}
    {x y : ℚ} (hxy:x*x+y*y≤1)
    (hp:sqDist w p≤1) (hq:sqDist w q≤1) :
    (x:ℝ)*(2*w.1-p.1-q.1)+(y:ℝ)*(2*w.2-p.2-q.2)+
      (c.slope:ℝ)*DiskCovering.Energy.Analytic.ChordPhaseCertificate.value (edgeLength p q)≤(c.upper:ℝ) := by
  have he:sqNorm ((x:ℝ),(y:ℝ))≤1:=by
    simp only [sqNorm,pow_two]
    exact_mod_cast hxy
  have hl:=cosine_lens he hp hq
  have hℓ:edgeLength p q∈Set.Icc (0:ℝ) 2 := by
    simpa [normalizedLength] using normalizedLength_mem (r:=1) (by norm_num)
      (by simpa using hp) (by simpa using hq)
  have ht:=tangent_sound hc (DiskCovering.N25.Lower.Energy.ChordSinePlane.phase_mem hℓ)
  dsimp [dot,offset] at hl
  linarith

end
end DiskCovering.N25.Lower.Geometry.MidpointLensPlane
