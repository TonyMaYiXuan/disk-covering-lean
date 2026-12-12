module

public import DiskCovering.N29.Lower.B17.K11.Moments

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCircleMass Set
open scoped Classical

def poly {K : Type*} [Field K] (b c k e s w : K) := b*w+c*s*(k*w^2-e)
def projection {K : Type*} [Field K] (E t s : K) := (t^2-s^2-E^2)/(2*s)

theorem projection_mono {E t u s v : ℝ} (e : 0≤E) (et : E≤t) (tu : t≤u) (v0 : 0<v) (vs : v≤s) :
    projection E t s≤projection E u v := by
  have s0:=v0.trans_le vs
  have n0:=pow_le_pow_left₀ e (et.trans tu) 2
  have nn:=pow_le_pow_left₀ (e.trans et) tu 2
  have line:=div_le_div₀ (sub_nonneg.mpr n0) (sub_le_sub_right nn (E^2)) (by linarith : 0<2*v)
    (by linarith : 2*v≤2*s)
  have expand (x d : ℝ) (d0 : 0<d) : projection E x d=(x^2-E^2)/(2*d)-d/2 := by
    unfold projection;field_simp [d0.ne']; ring
  rw [expand _ _ s0,expand _ _ v0];linarith

def corners (k e : ℚ) (S W : Bounds) :=
  let f:=poly linearPart quadraticPart k e
  max (max (f S.lo W.lo) (f S.hi W.lo)) (max (f S.lo W.hi) (f S.hi W.hi))

private theorem quadratic_nonneg : 0≤(quadraticPart:ℝ) := by
  apply Rat.cast_nonneg.mpr
  have h1 : 0≤m 1 := (price_checks.1 1).2.1
  have h2 : 0≤m 2 := (price_checks.1 2).2.1
  unfold quadraticPart amplitude
  positivity

theorem corners_sound {k e : ℚ} {S W : Bounds} {s w : ℝ} (k0 : 0≤k) (s0 : 0≤s)
    (hs : Contains S s) (hw : Contains W w) :
    poly (linearPart:ℝ) (quadraticPart:ℝ) (k:ℝ) (e:ℝ) s w≤(corners k e S W:ℝ) := by
  let b:ℝ:=linearPart
  let c:ℝ:=quadraticPart
  have c0 : 0≤c:=quadratic_nonneg
  have kk : 0≤(k:ℝ):=by exact_mod_cast k0
  let cap:ℝ:=corners k e S W
  have ends (a : ℚ) (endpt : a=W.lo ∨ a=W.hi) :
      poly b c k e (S.lo:ℝ) (a:ℝ)≤cap ∧ poly b c k e (S.hi:ℝ) (a:ℝ)≤cap := by
    rcases endpt with rfl|rfl <;> unfold cap corners <;> dsimp only [b,c,poly] <;> push_cast <;> constructor <;>
      first | exact le_trans (le_max_left _ _) (le_max_left _ _)
            | exact le_trans (le_max_right _ _) (le_max_left _ _)
            | exact le_trans (le_max_left _ _) (le_max_right _ _)
            | exact le_trans (le_max_right _ _) (le_max_right _ _)
  have fix (a : ℚ) (endpt : a=W.lo ∨ a=W.hi) : poly b c k e s a≤cap := by
    obtain ⟨l,h⟩:=ends a endpt
    unfold poly at l h ⊢
    by_cases sign : 0≤(k:ℝ)*(a:ℝ)^2-(e:ℝ)
    · have stop:=mul_le_mul_of_nonneg_right hs.2 (mul_nonneg c0 sign)
      nlinarith only [h,stop]
    · have stop:=mul_le_mul_of_nonpos_right hs.1 (mul_nonpos_of_nonneg_of_nonpos c0 (le_of_not_ge sign))
      nlinarith only [l,stop]
  have low:=fix _ (Or.inl rfl);have high:=fix _ (Or.inr rfl)
  unfold poly at low high ⊢
  have peak:=Geometry.Circle.HarmonicCapEnvelope.quadratic_le_of_endpoints (a:=c*s*(k:ℝ)) (b:=b) (c:= -(c*s*(e:ℝ)))
    (bound:=cap) (mul_nonneg (mul_nonneg c0 s0) kk) hw (by linarith only [low]) (by linarith only [high])
  linarith only [peak]

def gapRange (T S : Bounds) : Bounds :=
  ⟨max (-eccentricity) (T.lo-S.hi),min eccentricity (T.hi-S.lo)⟩
def projected (T S : Bounds) : Bounds :=
  ⟨projection eccentricity T.lo S.hi,projection eccentricity T.hi S.lo⟩
def peak (T S : Bounds) := max (corners (1/2) 0 S (gapRange T S))
  (corners 1 (eccentricity^2/2) S (projected T S))
def markedUpper (T S : Bounds) := amplitude*(proposeAngle (S.lo/2)+
  max ((radical S).lo*peak T S) ((radical S).hi*peak T S))
def admissible (T S : Bounds) := decide (eccentricity≤T.lo ∧ 0<S.lo ∧ S.hi≤2 ∧
  CheckSqrt (radicalIn S) (radical S)) && Exact.Interval.InverseTrigUpper.acosCheck (S.lo/2) (proposeAngle (S.lo/2))

theorem endpoints {T S : Bounds} {t s y : ℝ} (ht : Contains T t) (hs : Contains S s)
    (low : (t-s)^2≤y) (high : y≤(eccentricity:ℝ)^2) (ok : admissible T S=true) :
    markPay t s y≤(markedUpper T S:ℝ) := by
  obtain ⟨num,angle⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨et,ls,us,rt⟩:=of_decide_eq_true num
  have et' : (eccentricity:ℝ)≤T.lo:=by exact_mod_cast et
  have E0 : 0≤(eccentricity:ℝ):=by norm_num [eccentricity,B18.Classification.Eighteen.Chord.q]
  have sl : (0:ℝ)<S.lo:=by exact_mod_cast ls
  have ss:=sl.trans_le hs.1
  have sq:=Exact.Interval.sqrt rt (x:=1-s^2/4) (by
    constructor <;> dsimp [radicalIn] <;> push_cast <;> nlinarith only [pow_le_pow_left₀ sl.le hs.1 2,pow_le_pow_left₀ ss.le hs.2 2])
  have ac:=Exact.Interval.InverseTrigUpper.acos_sound angle (x:=s/2) (by push_cast;linarith only [hs.1])
  have within : -(eccentricity:ℝ)≤t-s ∧ t-s≤(eccentricity:ℝ):=by
    constructor
    · by_contra! h
      have bad:=mul_self_lt_mul_self E0 (show (eccentricity:ℝ)< -(t-s) by linarith)
      nlinarith only [bad,low,high]
    · by_contra! h
      have bad:=mul_self_lt_mul_self E0 h
      nlinarith only [bad,low,high]
  have first : Contains (gapRange T S) (t-s):=by
    constructor <;> dsimp [gapRange] <;> push_cast
    · exact max_le (by simpa only [eccentricity,Rat.cast_sub,Rat.cast_ofNat] using within.1) (by linarith only [ht.1,hs.2])
    · exact le_min (by simpa only [eccentricity,Rat.cast_sub,Rat.cast_ofNat] using within.2) (by linarith only [ht.2,hs.1])
  have last : Contains (projected T S) (projection (eccentricity:ℝ) t s):=by
    have l:=projection_mono E0 et' ht.1 ss hs.2
    have h:=projection_mono E0 (et'.trans ht.1) ht.2 sl hs.1
    simpa [Contains,projected,projection] using And.intro l h
  have H0:=corners_sound (by norm_num : (0:ℚ)≤1/2) ss.le hs first (e:=0)
  have H1:=corners_sound (by norm_num : (0:ℚ)≤1) ss.le hs last (e:=eccentricity^2/2)
  have product {v : ℝ} (h : v≤(peak T S:ℝ)) :
      Real.sqrt (1-s^2/4)*v≤(max ((radical S).lo*peak T S) ((radical S).hi*peak T S):ℝ) := by
    have step:=mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (1-s^2/4))
    by_cases sign : 0≤(peak T S:ℝ)
    · exact step.trans ((mul_le_mul_of_nonneg_right sq.2 sign).trans (le_max_right _ _))
    · exact step.trans ((mul_le_mul_of_nonpos_right sq.1 (le_of_not_ge sign)).trans (le_max_left _ _))
  have cap0 : (corners (1/2) 0 S (gapRange T S):ℝ)≤(peak T S:ℝ):=by unfold peak;push_cast;exact le_max_left _ _
  have cap1 : (corners 1 (eccentricity^2/2) S (projected T S):ℝ)≤(peak T S:ℝ):=by unfold peak;push_cast;exact le_max_right _ _
  let bound:ℝ:=(proposeAngle (S.lo/2):ℝ)+(max ((radical S).lo*peak T S) ((radical S).hi*peak T S):ℝ)
  have endpoint {z w k e : ℝ} (eq : (t^2-s^2-z)/(2*s)=w) (alg : w^2-z/2=k*w^2-e)
      (price : poly (linearPart:ℝ) (quadraticPart:ℝ) k e s w≤(peak T S:ℝ)) :
      capMass linearPart quadraticPart t s z≤bound := by
    unfold capMass;rw [eq,alg];exact add_le_add ac (product price)
  have amp : 0≤(amplitude:ℝ):=by
    unfold amplitude
    exact Rat.cast_nonneg.mpr (add_nonneg (price_checks.1 1).2.1 (price_checks.1 2).2.1)
  have E := Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints (b:=(linearPart:ℝ)) (c:=(quadraticPart:ℝ))
    quadratic_nonneg ss ⟨low,high⟩ (bound:=bound) (t:=t)
  have left:=endpoint (w:=t-s) (z:=(t-s)^2) (k:=1/2) (e:=0) (by field_simp [ss.ne']; ring) (by ring) (by simpa using H0.trans cap0)
  have right:=endpoint (w:=projection (eccentricity:ℝ) t s) (z:=(eccentricity:ℝ)^2) (k:=1) (e:=(eccentricity:ℝ)^2/2)
    rfl (by ring) (by simpa using H1.trans cap1)
  rw [combine]
  simpa [markedUpper,bound] using mul_le_mul_of_nonneg_left (E left right) amp

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark
