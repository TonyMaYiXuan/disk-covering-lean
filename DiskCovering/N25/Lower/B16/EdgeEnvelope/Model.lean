module

public import DiskCovering.N25.Lower.B16.LensEnvelope.Model
public import DiskCovering.Energy.SupportCapacity.SupportCapacityLength

@[expose] public section

/-! Upper planes for a supported true shell edge with its actual halfchord.
A single variable z=p*a+m*(1-x) selects a closed interval. A global radial
tangent of slope s*p pays s*m*x. Cauchy–Schwarz on the unit semicircle pays
the remaining chord and square root coefficients together. -/

namespace DiskCovering.N25.Lower.B16.EdgeEnvelope

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity

structure Strip where
  right : ℚ
  multiplier : ℚ
  tangent : DiskCovering.N25.Lower.Energy.RadialPlane.Certificate
  sinAngle : Exact.Interval.Bounds
  cosAngle : Exact.Interval.Bounds
  cotBound : ℚ
  deriving DecidableEq, Repr

def budget (_p m _b left : ℚ) (s : Strip) : ℚ := 1+s.tangent.intercept+s.multiplier*(left-m)

def weight (m : ℚ) (s : Strip) : ℚ := max 0 (s.cotBound-s.multiplier*m)

def Strip.facts (s : Strip) (p m b left : ℚ) : Prop :=
  left<s.right ∧ 0<b+m-s.right ∧ b+m-s.right<1/2 ∧ 0<s.sinAngle.lo ∧ 0≤s.cotBound ∧
  s.cosAngle.hi≤s.cotBound*s.sinAngle.lo ∧ 0≤s.multiplier ∧ s.tangent.arcPrice=s.multiplier*p ∧
  0≤budget p m b left s ∧ 1+(weight m s)^2≤(budget p m b left s)^2

instance (s : Strip) (p m b left : ℚ) : Decidable (s.facts p m b left) := by
  dsimp only [Strip.facts]
  infer_instance

def Strip.check (s : Strip) (p m b left : ℚ) : Bool :=
  decide (s.facts p m b left) && DiskCovering.N25.Lower.Energy.RadialPlane.check DiskCovering.N25.Lower.B16.LensEnvelope.U DiskCovering.N25.Lower.B16.LensEnvelope.A DiskCovering.N25.Lower.B16.LensEnvelope.B s.tangent &&
  Exact.Interval.HighPrecisionTrig.checkSinPi (b+m-s.right) s.sinAngle &&
  Exact.Interval.HighPrecisionTrig.checkCosPi (b+m-s.right) s.cosAngle

def covers (p m b : ℚ) : ℚ → ℚ → List Strip → Bool
  | left,last,[] => decide (left=last)
  | left,last,s::rest => s.check p m b left && covers p m b s.right last rest

structure Plane where
  p : ℚ
  m : ℚ
  b : ℚ
  strips : List Strip
  deriving DecidableEq, Repr

def Plane.check (s : Plane) : Bool :=
  decide (0≤s.p ∧ 0≤s.m ∧ 0<s.p*DiskCovering.N25.Lower.B16.LensEnvelope.A+s.m) &&
    covers s.p s.m s.b 0 (s.p*DiskCovering.N25.Lower.B16.LensEnvelope.A+s.m) s.strips

private theorem semicircle {x y q L : ℝ} (h : x^2+y^2=1) (hL : 0≤L) (limit : 1+q^2≤L^2) :
    y+q*x≤L := by
  have unit : (y+q*x)^2+(x-q*y)^2=(1+q^2)*(x^2+y^2) := by ring
  rw [h,mul_one] at unit
  nlinarith only [hL,limit,unit,sq_nonneg (x-q*y)]

private theorem strip_sound {p m b lo : ℚ} {s : Strip} (hc : s.check p m b lo=true)
    {a x : ℝ} (arc : a∈physicalDomain Residual.Capacity.upper) (hx : x∈Set.Icc (0:ℝ) 1)
    (range : (lo:ℝ)≤(p:ℝ)*a+(m:ℝ)*(1-x) ∧ (p:ℝ)*a+(m:ℝ)*(1-x)≤(s.right:ℝ)) :
    lengthCapacity .E (radialT Residual.Capacity.upper a) (2*x)≤(b:ℝ)-(p:ℝ)*a+(m:ℝ)*x := by
  simp only [Strip.check,Bool.and_eq_true] at hc
  obtain ⟨_,hpos,hhalf,hsl,hk,hcot,hs,hprice,hbase,hbound⟩:=of_decide_eq_true hc.1.1.1
  let arg : ℝ := ((b+m-s.right:ℚ):ℝ)
  have a0 : 0<arg := Rat.cast_pos.mpr hpos
  have a1 : arg<1/2 := by
    have hh : arg<((1/2:ℚ):ℝ) := Rat.cast_lt.mpr hhalf
    simpa using hh
  have sinBound := (Exact.Interval.HighPrecisionTrig.checkSinPi_sound hc.1.2).1
  have cosBound := (Exact.Interval.HighPrecisionTrig.checkCosPi_sound hc.2).2
  change (s.sinAngle.lo:ℝ)≤Real.sin (Real.pi*arg) at sinBound
  change Real.cos (Real.pi*arg)≤(s.cosAngle.hi:ℝ) at cosBound
  have sinPos : 0<Real.sin (Real.pi*arg) := lt_of_lt_of_le (by exact_mod_cast hsl) sinBound
  have cosPos : 0<Real.cos (Real.pi*arg) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith only [Real.pi_pos,mul_pos Real.pi_pos a0],by nlinarith only [Real.pi_pos,mul_lt_mul_of_pos_left a1 Real.pi_pos]⟩
  have kpos : (0:ℝ)≤s.cotBound := by exact_mod_cast hk
  have ksin := mul_le_mul_of_nonneg_left sinBound kpos
  have cosPay : Real.cos (Real.pi*arg)≤(s.cotBound:ℝ)*Real.sin (Real.pi*arg) :=
    cosBound.trans ((by exact_mod_cast hcot : (s.cosAngle.hi:ℝ)≤(s.cotBound:ℝ)*(s.sinAngle.lo:ℝ)).trans ksin)
  let T := radialT Residual.Capacity.upper a
  let y := lengthRoot (2*x)
  have yl : y≤1 := lengthRoot_le_one _
  have hT : 3<T := (radial_bounds Residual.Capacity.upper_pos Residual.Capacity.upper_sq arc).2.2.2.2
  have denom : 0<T-1-y := by linarith only [yl,hT]
  have actual := DiskCovering.N25.Lower.Energy.RadialPlane.profile_lower hc.1.1.2 Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le (by norm_num [DiskCovering.N25.Lower.B16.LensEnvelope.B]) arc
  rw [hprice] at actual
  push_cast at actual
  change (s.tangent.intercept : ℝ) + (s.multiplier : ℝ) * (p : ℝ) * a + 2 ≤ T at actual
  have smult : (0:ℝ)≤s.multiplier := by exact_mod_cast hs
  have spend := mul_le_mul_of_nonneg_left range.1 smult
  have unit : x^2+y^2=1 := by
    have hr:=lengthRoot_sq (ℓ:=2*x) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    change _ + (lengthRoot (2*x))^2=1
    nlinarith only [hr]
  have cauchy:=semicircle (q:=((weight m s:ℚ):ℝ)) (L:=((budget p m b lo s:ℚ):ℝ))
    unit (by exact_mod_cast hbase) (by exact_mod_cast hbound)
  have wu : s.cotBound-s.multiplier*m≤weight m s := le_max_right _ _
  have wr : (s.cotBound:ℝ)-(s.multiplier:ℝ)*(m:ℝ)≤((weight m s:ℚ):ℝ) := by exact_mod_cast wu
  have wh:=mul_le_mul_of_nonneg_right wr hx.1
  dsimp only [budget] at cauchy
  push_cast at cauchy
  have diff : (s.cotBound:ℝ)*x≤T-1-y := by
    dsimp only [T]
    nlinarith only [actual,spend,wh,cauchy]
  have arctanArg : x/(T-1-y)≤Real.tan (Real.pi*arg) := by
    rw [Real.tan_eq_sin_div_cos]
    apply (div_le_div_iff₀ denom cosPos).2
    have lhs:=mul_le_mul_of_nonneg_left cosPay hx.1
    have rhs:=mul_le_mul_of_nonneg_right diff sinPos.le
    nlinarith only [lhs,rhs]
  have lim:=Real.arctan_mono arctanArg
  rw [Real.arctan_tan (by nlinarith [Real.pi_pos,mul_pos Real.pi_pos a0])
    (by nlinarith only [mul_lt_mul_of_pos_left a1 Real.pi_pos])] at lim
  have val : lengthCapacity .E T (2*x)≤arg := by
    change Real.arctan ((2*x/2)/(T-1-y))/Real.pi≤arg
    rw [show 2*x/2=x by ring]
    exact (div_le_iff₀ Real.pi_pos).mpr (by linarith only [lim])
  dsimp only [arg] at val
  push_cast at val
  linarith only [val,range.2]

private theorem cover_sound {p m b hi : ℚ} {a x : ℝ} (arc : a∈physicalDomain Residual.Capacity.upper)
    (hx : x∈Set.Icc (0:ℝ) 1) {lo : ℚ} {rows : List Strip}
    (check : covers p m b lo hi rows=true) (proper : lo<hi)
    (lower : (lo:ℝ)≤(p:ℝ)*a+(m:ℝ)*(1-x)) (upper : (p:ℝ)*a+(m:ℝ)*(1-x)≤(hi:ℝ)) :
    lengthCapacity .E (radialT Residual.Capacity.upper a) (2*x)≤(b:ℝ)-(p:ℝ)*a+(m:ℝ)*x := by
  induction rows generalizing lo with
  | nil =>
    have eqn : lo=hi := of_decide_eq_true check
    exact (ne_of_lt proper eqn).elim
  | cons s rest ih =>
    simp only [covers,Bool.and_eq_true] at check
    by_cases hit : (p:ℝ)*a+(m:ℝ)*(1-x)≤(s.right:ℝ)
    · exact strip_sound check.1 arc hx ⟨lower,hit⟩
    · have lt : (s.right:ℝ)<(hi:ℝ) := (lt_of_not_ge hit).trans_le upper
      exact ih check.2 (by exact_mod_cast lt) (le_of_lt (lt_of_not_ge hit))

theorem Plane.sound (s : Plane) (check : s.check=true) {a x : ℝ}
    (arc : a∈physicalDomain Residual.Capacity.upper) (hx : x∈Set.Icc (0:ℝ) 1) :
    lengthCapacity .E (radialT Residual.Capacity.upper a) (2*x)≤(s.b:ℝ)-(s.p:ℝ)*a+(s.m:ℝ)*x := by
  simp only [Plane.check,Bool.and_eq_true] at check
  obtain ⟨p,m,span⟩:=of_decide_eq_true check.1
  have pp : (0:ℝ)≤s.p := by exact_mod_cast p
  have mm : (0:ℝ)≤s.m := by exact_mod_cast m
  apply cover_sound arc hx check.2 span
  · push_cast
    exact add_nonneg (mul_nonneg pp arc.1) (mul_nonneg mm (sub_nonneg.mpr hx.2))
  · have aq : a≤(DiskCovering.N25.Lower.B16.LensEnvelope.A:ℝ) := arc.2.trans Residual.CentralSevenCapacity.maxArc_le
    have pa:=mul_le_mul_of_nonneg_left aq pp
    have mx:=mul_le_mul_of_nonneg_left (show 1-x≤1 by linarith [hx.1]) mm
    push_cast
    linarith only [pa,mx]

end DiskCovering.N25.Lower.B16.EdgeEnvelope
