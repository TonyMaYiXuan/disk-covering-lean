module

public import DiskCovering.N29.Lower.B15.TwoStepChart
public import DiskCovering.N29.Lower.B16.Ear.QuietSkewBound
public import DiskCovering.Exact.Interval.IntervalRounded
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
open Exact.Interval Geometry.Circle.HarmonicCapTree Exact.Interval.ScalarTrigInterval
open B16.Ear.Classification.SixteenSingleEar.Ten.Quiet

def width (T : Bounds) := (T.hi-T.lo)/2
def wave (cs : Bool) (T : Bounds) : Bounds :=
  let c:=Geometry.Circle.HarmonicCapTree.midpoint T
  let z:=if cs then Exact.Interval.RationalTrig.cosRadianBounds c else Exact.Interval.RationalTrig.sinRadianBounds c
  Exact.Interval.Rounded.outward (10^8) ⟨z.1-width T,z.2+width T⟩
def unitWave (cs : Bool) (T : Bounds) : Bounds :=
  let B:=wave cs T
  ⟨max 0 B.lo,min 1 B.hi⟩

theorem wave_sound {T : Bounds} {x : ℝ} (box : Contains T x) (span : |Geometry.Circle.HarmonicCapTree.midpoint T|≤7) (cs : Bool) :
    Contains (wave cs T) (if cs then Real.cos x else Real.sin x) := by
  have abs' : |x-(Geometry.Circle.HarmonicCapTree.midpoint T:ℝ)|≤(width T:ℝ):=by
    unfold Geometry.Circle.HarmonicCapTree.midpoint width;push_cast;apply _root_.abs_le.mpr;constructor <;> linarith only [box.1,box.2]
  apply Exact.Interval.Rounded.outward_contains
  cases cs
  · have m:=Exact.Interval.RationalTrig.sinRadian_enclosed (Geometry.Circle.HarmonicCapTree.midpoint T) span
    have d:=_root_.abs_le.mp ((Real.abs_sin_sub_sin_le x (Geometry.Circle.HarmonicCapTree.midpoint T)).trans abs')
    change (↑((Exact.Interval.RationalTrig.sinRadianBounds (Geometry.Circle.HarmonicCapTree.midpoint T)).1-width T):ℝ)≤Real.sin x ∧ Real.sin x≤(↑((Exact.Interval.RationalTrig.sinRadianBounds (Geometry.Circle.HarmonicCapTree.midpoint T)).2+width T):ℝ)
    push_cast;constructor <;> linarith only [d.1,d.2,m.1,m.2]
  · have m:=Exact.Interval.RationalTrig.cosRadian_enclosed (Geometry.Circle.HarmonicCapTree.midpoint T) span
    have d:=_root_.abs_le.mp ((Real.abs_cos_sub_cos_le x (Geometry.Circle.HarmonicCapTree.midpoint T)).trans abs')
    change (↑((Exact.Interval.RationalTrig.cosRadianBounds (Geometry.Circle.HarmonicCapTree.midpoint T)).1-width T):ℝ)≤Real.cos x ∧ Real.cos x≤(↑((Exact.Interval.RationalTrig.cosRadianBounds (Geometry.Circle.HarmonicCapTree.midpoint T)).2+width T):ℝ)
    push_cast;constructor <;> linarith only [d.1,d.2,m.1,m.2]

theorem unit_sound {T : Bounds} {x : ℝ} (box : Contains T x) (span : |Geometry.Circle.HarmonicCapTree.midpoint T|≤7)
    (cs : Bool) (non : 0≤(if cs then Real.cos x else Real.sin x)) :
    Contains (unitWave cs T) (if cs then Real.cos x else Real.sin x) := by
  have h:=wave_sound box span cs
  have top' : (if cs then Real.cos x else Real.sin x)≤1:=by cases cs <;> first | exact Real.sin_le_one _ | exact Real.cos_le_one _
  unfold unitWave Contains;push_cast
  exact ⟨max_le non h.1,le_min top' h.2⟩

def q : ℚ:=DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q
def baseProduct : ℚ:=49/4
def lowerProduct (T F : Bounds) :=
  let H:=(wave false (addBounds T F)).hi
  if 0<H then max baseProduct ((q^2-1)*(unitWave false F).lo/H) else baseProduct

def upperVariance (T F : Bounds) :=
  4*((unitWave false F).hi)^2-2*lowerProduct T F*(1-(unitWave true T).hi)

def kappa (T F : Bounds) :=
  let V:=upperVariance T F
  DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (V/(4*lowerProduct T F+V))+1/DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale

def xi (T F : Bounds) :=
  let s:=(unitWave false T).lo
  if 0<s then max 0 ((3141592/1000000-T.hi)/2-kappa T F*(1+(unitWave true T).hi)/s) else 0

def roof (w : ℚ) (F : Bounds) :=
  let s:=(unitWave false F).hi
  let c:=unitWave true F
  max (s*(1+c.hi)+w*F.hi) (s*(1-c.lo)+w*(3141593/1000000-F.lo))

def marked (F : Bounds) :=
  min (roof (77/100) F+(7/20)*(3141593/1000000))
      (roof (77/100-7/40) F+(7/40)*(3141593/1000000)+B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid.loss (4*((unitWave false F).lo)^2) (7/20))

def flux (T F : Bounds) := lowerProduct T F*(unitWave false T).lo/2-(99/8)*T.hi

def stop (T F : Bounds) : Bool :=decide (
  |Geometry.Circle.HarmonicCapTree.midpoint T|≤7 ∧ |Geometry.Circle.HarmonicCapTree.midpoint F|≤7 ∧ |Geometry.Circle.HarmonicCapTree.midpoint (addBounds T F)|≤7 ∧
  (upperVariance T F<0 ∨ (
    0≤kappa T F ∧ upperVariance T F≤(kappa T F)^2*(4*lowerProduct T F+upperVariance T F) ∧
    -(38967/10000)<flux T F-roof (77/100) F ∧
    -(3843/1000)<flux T F+(7/20)*xi T F-marked F)))

def search (T F : Bounds) : ℕ→Bool
  | 0=>stop T F
  | k+1=>stop T F || (if 3*(T.hi-T.lo)≥F.hi-F.lo then
        search (leftHalf T) F k && search (rightHalf T) F k
      else search T (leftHalf F) k && search T (rightHalf F) k)

end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
