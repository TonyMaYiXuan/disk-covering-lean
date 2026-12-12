module

public import DiskCovering.N29.Lower.B16.Sole.FanTrig

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep
open Exact.Interval DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice DiskCovering.N29.Lower.Classification.TenInnerRadial B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan

def differences (S U : Bounds) : Bounds := ⟨(separation S U)^2,(absUpper (subBounds U S))^2⟩
def squared (S U A : Bounds) :=
  let sides:=mulBounds (mulBounds S U) (subBounds (pointBounds 1) (cosineBox A))
  let d:=addBounds (differences S U) (scaleBounds sides 2)
  (⟨max 0 d.lo,min 4 d.hi⟩ : Bounds)
def lengths (S U A : Bounds) :=
  let L:=squared S U A
  (⟨lowerRoot L.lo,min 2 (lowerRoot L.hi+1/rootScale)⟩ : Bounds)
def rootOK (S U A : Bounds) := decide (CheckSqrt (squared S U A) (lengths S U A))
def armX (S U A : Bounds) := subBounds (mulBounds U (cosineBox A)) S
def armCos (X V : Bounds) : Bounds :=
  if 0<V.lo then mulBounds X ⟨V.hi⁻¹,V.lo⁻¹⟩ else ⟨-1,1⟩

theorem square_mem {s u v a b : ℝ} {S U A : Bounds} (hs : Contains S s) (hu : Contains U u) (ha : Contains A a)
    (ok : legal A) (sc : Scalar s u v a b) : Contains (squared S U A) (v^2) := by
  have sep0 : (0:ℝ)≤(separation S U:ℝ):=by exact_mod_cast le_max_left (0:ℚ) (max (U.lo-S.hi) (S.lo-U.hi))
  have ls : (separation S U:ℝ)≤|u-s|:=by
    unfold separation;push_cast
    exact max_le (abs_nonneg _) (max_le (by linarith only [le_abs_self (u-s),hu.1,hs.2])
      (by linarith only [neg_le_abs (u-s),hu.2,hs.1]))
  have hs':=absUpper_sound (subBounds_contains hu hs)
  have a1:=pow_le_pow_left₀ sep0 ls 2;have a2:=pow_le_pow_left₀ (abs_nonneg _) hs' 2
  rw [sq_abs] at a1 a2
  have diff : Contains (differences S U) ((u-s)^2):=by constructor <;> dsimp [differences] <;> push_cast <;> assumption
  have bit:=subBounds_contains (pointBounds_contains 1) (trigs ok ha).1
  have raw:=addBounds_contains diff (scaleBounds_contains (mulBounds_contains (mulBounds_contains hs hu) bit) 2)
  have eq : (u-s)^2+s*u*(((1:ℚ):ℝ)-Real.cos a)*((2:ℚ):ℝ)=v^2:=by push_cast;rw [sc.distance];ring
  rw [eq] at raw
  have top:=pow_le_pow_left₀ sc.chord.1 sc.chord.2 2
  constructor
  · dsimp only [squared];push_cast;exact max_le (sq_nonneg _) raw.1
  · dsimp only [squared];push_cast;exact le_min (by norm_num at top;exact top) raw.2

theorem length_mem {s u v a b : ℝ} {S U A : Bounds} (hs : Contains S s) (hu : Contains U u) (ha : Contains A a)
    (ok : legal A) (sc : Scalar s u v a b) (roots : rootOK S U A=true) : Contains (lengths S U A) v := by
  simpa only [Real.sqrt_sq sc.chord.1] using Exact.Interval.sqrt (of_decide_eq_true roots) (square_mem hs hu ha ok sc)

theorem arm_cos {x v b : ℝ} {X V : Bounds} (hx : Contains X x) (hv : Contains V v)
    (eq : x=v*Real.cos b) : Contains (armCos X V) (Real.cos b) := by
  unfold armCos;split
  · rename_i pos
    have vp : 0<v:=(by exact_mod_cast pos : (0:ℝ)<V.lo).trans_le hv.1
    have h:=mulBounds_contains hx (Exact.Interval.inv (a:=V) (c:=⟨V.hi⁻¹,V.lo⁻¹⟩) ⟨Or.inl pos,le_rfl,le_rfl⟩ hv)
    rwa [eq,mul_right_comm,_root_.mul_inv_cancel₀ vp.ne',one_mul] at h
  · exact ⟨by simpa using Real.neg_one_le_cos b,by simpa using Real.cos_le_one b⟩

theorem angle_mem {s u v a b : ℝ} {S U A : Bounds} (hs : Contains S s) (hu : Contains U u) (ha : Contains A a)
    (ok : legal A) (sc : Scalar s u v a b) (roots : rootOK S U A=true) :
    Contains (inverseCos (armCos (armX S U A) (lengths S U A))) b := by
  have hx : Contains (armX S U A) (u * Real.cos a - s) :=
    subBounds_contains (mulBounds_contains hu (trigs ok ha).1) hs
  have mem:=arm_cos hx (length_mem hs hu ha ok sc roots) sc.abscissa
  simpa only [Real.arccos_cos sc.inner.1 sc.inner.2] using inverse_cos mem

end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep
namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep
open Exact.Interval DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice DiskCovering.N29.Lower.Classification.TenInnerRadial B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan

def mid (A : Bounds) := (A.lo+A.hi)/2
def half (A : Bounds) := (A.hi-A.lo)/2
def trigPoint (p : ℚ×ℚ) : Bounds:=⟨p.1,p.2⟩
def center (K : ℚ) (S U A : Bounds) :=
  subBounds (pointBounds (K*mid A)) (mulBounds (prod S U) (trigPoint (Exact.Interval.RationalTrig.sinRadianBounds (mid A))))
def derivative (K : ℚ) (S U A : Bounds) := subBounds (pointBounds K)
  (mulBounds (prod S U) (trigPoint (Exact.Interval.RationalTrig.cosRadianBounds (mid A))))
def error (K : ℚ) (S U A : Bounds) :=
  absUpper (derivative K S U A)*half A+(prod S U).hi*(half A)^2/2
def centered (K : ℚ) (S U A : Bounds) :=
  addBounds (center K S U A) ⟨-error K S U A,error K S U A⟩

theorem centered_mem {S U A : Bounds} {s u a : ℝ} (K : ℚ)
    (hs : Contains S s) (hu : Contains U u) (ha : Contains A a) (ok : legal A)
    (sp : 0≤s) (up : 0≤u) : Contains (centered K S U A) ((K:ℝ)*a-s*u*Real.sin a/2) := by
  let t:ℝ:=mid A
  let h:=a-t
  let p:=s*u/2
  have hp : Contains (prod S U) p:=by
    convert scaleBounds_contains (mulBounds_contains hs hu) (1/2) using 1
    · rfl
    · dsimp only [p]
      push_cast
      ring
  have pp : 0≤p:=by dsimp [p];positivity
  obtain ⟨ll,ord,hh⟩:=ok
  have ht : |mid A|≤7:=by unfold mid;rw [abs_of_nonneg (by linarith)];linarith
  have sn:=Exact.Interval.RationalTrig.sinRadian_enclosed (mid A) ht
  have cs:=Exact.Interval.RationalTrig.cosRadian_enclosed (mid A) ht
  have cen : Contains (center K S U A) ((K:ℝ)*t-p*Real.sin t):=by
    simpa only [center,t,Rat.cast_mul] using subBounds_contains (pointBounds_contains (K*mid A))
      (mulBounds_contains hp (show Contains (trigPoint (Exact.Interval.RationalTrig.sinRadianBounds (mid A))) (Real.sin (mid A:ℝ)) from sn))
  have slope : |(K : ℝ) - p * Real.cos t| ≤ (absUpper (derivative K S U A) : ℝ) :=
    absUpper_sound (subBounds_contains (pointBounds_contains K)
    (mulBounds_contains hp (show Contains (trigPoint (Exact.Interval.RationalTrig.cosRadianBounds (mid A))) (Real.cos t) from cs)))
  have hw : |h|≤(half A:ℝ):=by
    apply _root_.abs_le.mpr;constructor <;> dsimp [h,t,mid,half] <;> push_cast <;> linarith only [ha.1,ha.2]
  have hp2:=pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs] at hp2
  have se:=B17.Fan.B17Unit22.FanScalar.sin_err t h
  rw [show t+h=a by dsimp [h];ring] at se
  have nonneg : (0:ℝ)≤(absUpper (derivative K S U A):ℝ):=by exact_mod_cast absUpper_nonneg _
  have linear:=mul_le_mul slope hw (abs_nonneg _) nonneg
  have tail:=mul_le_mul hp.2 (se.trans (div_le_div_of_nonneg_right hp2 (by norm_num))) (abs_nonneg _) (pp.trans hp.2)
  let delta:=((K:ℝ)-p*Real.cos t)*h-p*(Real.sin a-Real.sin t-Real.cos t*h)
  have de : |delta|≤(error K S U A:ℝ):=by
    have tri:=abs_sub (((K:ℝ)-p*Real.cos t)*h) (p*(Real.sin a-Real.sin t-Real.cos t*h))
    rw [abs_mul,abs_mul,abs_of_nonneg pp] at tri
    unfold delta error;push_cast
    linarith only [tri,linear,tail]
  have box : Contains ⟨-error K S U A,error K S U A⟩ delta:=by
    have ends:=_root_.abs_le.mp de
    simpa only [Contains,Rat.cast_neg] using ends
  have total:=addBounds_contains cen box
  have eq : ((K:ℝ)*t-p*Real.sin t)+delta=(K:ℝ)*a-s*u*Real.sin a/2:=by dsimp [delta,h,p];ring
  rwa [eq] at total

def valueBox (lam nu : ℚ) (S U A : Bounds) :=
  addBounds (centered (213/20-lam) S U A)
    (scaleBounds (inverseCos (armCos (armX S U A) (lengths S U A))) (13/20-nu))

theorem value_mem {s u v a b : ℝ} {S U A : Bounds} (lam nu : ℚ)
    (hs : Contains S s) (hu : Contains U u) (ha : Contains A a) (ok : legal A)
    (sp : 0≤s) (up : 0≤u) (sc : Scalar s u v a b) (roots : rootOK S U A=true) :
    Contains (valueBox lam nu S U A) (endpointValue (lam:ℝ) (nu:ℝ) s u a b) := by
  have h:=addBounds_contains (centered_mem (213/20-lam) hs hu ha ok sp up)
    (scaleBounds_contains (angle_mem hs hu ha ok sc roots) (13/20-nu))
  convert h using 1
  · rfl
  · dsimp only [endpointValue]
    push_cast
    ring

end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep
