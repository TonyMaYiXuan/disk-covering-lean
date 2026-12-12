module

public import DiskCovering.N29.Lower.B18.OffsetData
public import DiskCovering.N29.Lower.Classification.TenInnerReplay

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset

open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCircleMass

/-- Enclose the projected component (t² − s² − y) / (2s). -/
def projectionBox (T S : Bounds) (y : ℚ) : Bounds :=
  mulBounds (subBounds (subBounds (mulBounds T T) (mulBounds S S)) (pointBounds y))
    ⟨(2 * S.hi)⁻¹, (2 * S.lo)⁻¹⟩

def gap (T S : Bounds) : ℚ := max 0 (max (T.lo - S.hi) (S.lo - T.hi))

theorem projection_mem {T S : Bounds} {t s : ℝ}
    (ht : Contains T t) (hs : Contains S s) (lo : 0 < S.lo) (y : ℚ) :
    Contains (projectionBox T S y) ((t^2 - s^2 - (y : ℝ))/(2*s)) := by
  let den : Bounds := ⟨2 * S.lo, 2 * S.hi⟩
  have denPos : 0 < den.lo := mul_pos (by norm_num) lo
  have denMem : Contains den (2 * s) := by
    simp only [Contains, den, Rat.cast_mul, Rat.cast_ofNat]
    exact ⟨mul_le_mul_of_nonneg_left hs.1 (by norm_num), mul_le_mul_of_nonneg_left hs.2 (by norm_num)⟩
  have numMem := subBounds_contains
    (subBounds_contains (mulBounds_contains ht ht) (mulBounds_contains hs hs)) (pointBounds_contains y)
  have denInv : Contains ⟨den.hi⁻¹, den.lo⁻¹⟩ (2*s)⁻¹ :=
    Exact.Interval.inv ⟨Or.inl denPos, le_rfl, le_rfl⟩ denMem
  simpa only [projectionBox, den, pow_two, div_eq_mul_inv] using
    mulBounds_contains numMem denInv

def offsetFloor : ℚ := 7/20
def offsetLimit : ℚ := 49/100

noncomputable def paidCap (t s y : ℝ) : ℝ := (lam:ℝ)*capMass ((b:ℝ)/lam) ((c:ℝ)/lam) t s y

def projection {K : Type*} [Field K] (e t s : K) : K := (t^2-s^2-e^2)/(2*s)
def bracket {K : Type*} [Field K] (b c k e s w : K) : K := b*w+c*s*(k*w^2-e)

def projected (e : ℚ) (T S : Bounds) : Bounds :=
  ⟨projection e T.lo S.hi,projection e T.hi S.lo⟩

def difference (T S : Bounds) (a z : ℚ) : Bounds :=
  ⟨max a (T.lo-S.hi),min z (T.hi-S.lo)⟩

def corners (k e : ℚ) (S W : Bounds) : ℚ :=
  let f := bracket b c k e
  max (max (f S.lo W.lo) (f S.hi W.lo)) (max (f S.lo W.hi) (f S.hi W.hi))

def fixedBracket (e : ℚ) (T S : Bounds) : ℚ := corners 1 (e^2/2) S (projected e T S)

@[inline] def nonemptyPrice (W : Bounds) (value fallback : ℚ) : ℚ :=
  if W.lo≤W.hi then value else fallback

/-- The lower physical endpoint uses the constant offset on the middle band
and the exact projection t−s on the two outer bands. -/
def peak (T S : Bounds) : ℚ :=
  let top := fixedBracket offsetLimit T S
  let negative := difference T S (-offsetLimit) (-offsetFloor)
  let positive := difference T S offsetFloor offsetLimit
  max (max top (nonemptyPrice (difference T S (-offsetFloor) offsetFloor) (fixedBracket offsetFloor T S) top))
    (max (nonemptyPrice negative (corners (1/2) 0 S negative) top)
         (nonemptyPrice positive (corners (1/2) 0 S positive) top))

def sqrtProduct (R : Bounds) (a : ℚ) : ℚ := if 0≤a then R.hi*a else R.lo*a

def movingPriceWith (T S R : Bounds) (angle : ℚ) : ℚ := lam*angle+sqrtProduct R (peak T S)

private theorem projection_le {e t u s v : ℝ} (e0 : 0≤e) (et : e≤t) (tu : t≤u)
    (v0 : 0<v) (vs : v≤s) : projection e t s≤projection e u v := by
  have nonnegative := sub_nonneg.mpr (pow_le_pow_left₀ e0 (et.trans tu) 2)
  have numerator := sub_le_sub_right (pow_le_pow_left₀ (e0.trans et) tu 2) (e^2)
  have ratio := div_le_div₀ nonnegative numerator (by linarith : 0<2*v) (by linarith : 2*v≤2*s)
  have expand (x d : ℝ) (d0 : 0<d) : projection e x d=(x^2-e^2)/(2*d)-d/2 := by
    unfold projection
    field_simp [d0.ne']; ring
  rw [expand _ _ (v0.trans_le vs),expand _ _ v0]
  linarith only [ratio,vs]

private theorem corners_bound {S W : Bounds} {k e : ℚ} {s w : ℝ} (hk : 0≤k) (s0 : 0≤s)
    (hs : Contains S s) (hw : Contains W w) :
    bracket (b:ℝ) (c:ℝ) (k:ℝ) (e:ℝ) s w≤(corners k e S W:ℝ) := by
  have c0 : 0≤(c:ℝ) := by norm_num [c]
  have k0 : 0≤(k:ℝ) := Rat.cast_nonneg.mpr hk
  let bound : ℝ := corners k e S W
  have ends (u : ℚ) (endpt : u=W.lo ∨ u=W.hi) :
      bracket (b:ℝ) (c:ℝ) (k:ℝ) (e:ℝ) (S.lo:ℝ) (u:ℝ)≤bound ∧
      bracket (b:ℝ) (c:ℝ) (k:ℝ) (e:ℝ) (S.hi:ℝ) (u:ℝ)≤bound := by
    rcases endpt with rfl|rfl <;> unfold bound corners <;> dsimp only [bracket] <;> push_cast <;> constructor <;>
      first | exact le_trans (le_max_left _ _) (le_max_left _ _)
            | exact le_trans (le_max_right _ _) (le_max_left _ _)
            | exact le_trans (le_max_left _ _) (le_max_right _ _)
            | exact le_trans (le_max_right _ _) (le_max_right _ _)
  have atEnd (u : ℚ) (endpt : u=W.lo ∨ u=W.hi) : bracket (b:ℝ) (c:ℝ) (k:ℝ) (e:ℝ) s (u:ℝ)≤bound := by
    obtain ⟨l,h⟩ := ends u endpt
    unfold bracket at l h ⊢
    by_cases sign : 0≤(k:ℝ)*(u:ℝ)^2-(e:ℝ)
    · have stop := mul_le_mul_of_nonneg_right hs.2 (mul_nonneg c0 sign)
      nlinarith only [h,stop]
    · have stop := mul_le_mul_of_nonpos_right hs.1 (mul_nonpos_of_nonneg_of_nonpos c0 (le_of_not_ge sign))
      nlinarith only [l,stop]
  have hlo := atEnd W.lo (Or.inl rfl)
  have hhi := atEnd W.hi (Or.inr rfl)
  unfold bracket at hlo hhi ⊢
  have value := Geometry.Circle.HarmonicCapEnvelope.quadratic_le_of_endpoints
    (a:=(c:ℝ)*s*(k:ℝ)) (b:=(b:ℝ)) (c:= -((c:ℝ)*s*(e:ℝ))) (bound:=bound)
    (mul_nonneg (mul_nonneg c0 s0) k0) hw (by linarith only [hlo]) (by linarith only [hhi])
  linarith only [value]

private theorem fixed_bracket_bound {e : ℚ} {T S : Bounds} {t s : ℝ}
    (he : 0≤e) (lo : (e:ℝ)≤T.lo) (ht : Contains T t) (hs : Contains S s) (hp : (0:ℝ)<S.lo) :
    bracket (b:ℝ) (c:ℝ) 1 ((e:ℝ)^2/2) s (projection (e:ℝ) t s)≤(fixedBracket e T S:ℝ) := by
  have e0 := (Rat.cast_nonneg (K:=ℝ)).mpr he
  have sp := hp.trans_le hs.1
  have range : Contains (projected e T S) (projection (e:ℝ) t s) := by
    constructor <;> dsimp [projected,projection] <;> push_cast
    · exact projection_le e0 lo ht.1 sp hs.2
    · exact projection_le e0 (lo.trans ht.1) ht.2 hp hs.1
  have paid := corners_bound (k:=1) (e:=e^2/2) (by norm_num) sp.le hs range
  have constant : ((e^2/2 : ℚ):ℝ) = (e:ℝ)^2/2 := by
    simp only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  rw [Rat.cast_one,constant] at paid
  exact paid

private theorem difference_mem {T S : Bounds} {a z : ℚ} {t s : ℝ} (ht : Contains T t) (hs : Contains S s)
    (ha : (a:ℝ)≤t-s) (hz : t-s≤(z:ℝ)) : Contains (difference T S a z) (t-s) := by
  constructor <;> dsimp [difference] <;> push_cast
  · exact max_le ha (by linarith only [ht.1,hs.2])
  · exact le_min hz (by linarith only [ht.2,hs.1])

private theorem price_of_mem {W : Bounds} {x : ℝ} (hx : Contains W x) (value fallback : ℚ) :
    nonemptyPrice W value fallback = value := by
  have nonempty := (Rat.cast_le (K:=ℝ)).mp (hx.1.trans hx.2)
  simp only [nonemptyPrice,ite_eq_left nonempty]

private theorem cap_of_bracket {T S R : Bounds} {a : ℚ} {t s y w k e : ℝ}
    (rootBound : Contains R (Real.sqrt (1-s^2/4))) (angle : Real.arccos (s/2)≤(a:ℝ))
    (projectEq : (t^2-s^2-y)/(2*s)=w) (shape : w^2-y/2=k*w^2-e)
    (value : bracket (b:ℝ) (c:ℝ) k e s w≤(peak T S:ℝ)) :
    paidCap t s y≤(movingPriceWith T S R a:ℝ) := by
  have same : paidCap t s y = (lam:ℝ)*Real.arccos (s/2)+
      Real.sqrt (1-s^2/4)*bracket (b:ℝ) (c:ℝ) k e s w := by
    unfold paidCap capMass
    rw [projectEq,shape]
    unfold bracket
    field_simp [show (lam:ℝ)≠0 by norm_num [lam]]
  rw [same,movingPriceWith,Rat.cast_add,Rat.cast_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left angle (by norm_num [lam]))
  refine (mul_le_mul_of_nonneg_left value (Real.sqrt_nonneg _)).trans ?_
  by_cases nonnegative : 0≤peak T S
  · rw [sqrtProduct,ite_eq_left nonnegative,Rat.cast_mul]
    exact mul_le_mul_of_nonneg_right rootBound.2 (Rat.cast_nonneg.mpr nonnegative)
  · rw [sqrtProduct,ite_eq_right nonnegative,Rat.cast_mul]
    exact mul_le_mul_of_nonpos_right rootBound.1 (Rat.cast_nonpos.mpr (le_of_not_ge nonnegative))

theorem moving_bound {T S R : Bounds} {a : ℚ} {t s y : ℝ}
    (lo : (offsetLimit:ℝ)≤T.lo) (pos : (0:ℝ)<S.lo) (ht : Contains T t) (hs : Contains S s)
    (small : (offsetFloor:ℝ)^2≤y) (large : y≤(offsetLimit:ℝ)^2) (radial : (t-s)^2≤y)
    (rootBound : Contains R (Real.sqrt (1-s^2/4))) (angle : Real.arccos (s/2)≤(a:ℝ)) :
    paidCap t s y≤(movingPriceWith T S R a:ℝ) := by
  have near : |t-s|≤(offsetLimit:ℝ) := abs_le_of_sq_le_sq (radial.trans large) (by norm_num [offsetLimit])
  have sp := pos.trans_le hs.1
  have fixedPay {e : ℚ} (hE : 0≤e) (elo : (e:ℝ)≤T.lo) (hpeak : fixedBracket e T S≤peak T S) :
      paidCap t s ((e:ℝ)^2)≤(movingPriceWith T S R a:ℝ) :=
    cap_of_bracket rootBound angle rfl (by ring)
      ((fixed_bracket_bound hE elo ht hs pos).trans (Rat.cast_le.mpr hpeak))
  have top : paidCap t s ((offsetLimit:ℝ)^2)≤(movingPriceWith T S R a:ℝ) :=
    fixedPay (by norm_num [offsetLimit]) lo ((le_max_left _ _).trans (le_max_left _ _))
  have bottom : paidCap t s (max ((offsetFloor:ℝ)^2) ((t-s)^2))≤(movingPriceWith T S R a:ℝ) := by
    by_cases close : |t-s|≤(offsetFloor:ℝ)
    · rw [max_eq_left (by rw [←sq_abs (t-s)]; exact pow_le_pow_left₀ (abs_nonneg _) close 2)]
      obtain ⟨neg,pos⟩ := _root_.abs_le.mp close
      have box : Contains (difference T S (-offsetFloor) offsetFloor) (t-s) :=
        difference_mem ht hs (by simpa only [Rat.cast_neg] using neg) pos
      apply fixedPay (by norm_num [offsetFloor]) ((by norm_num [offsetFloor,offsetLimit] : (offsetFloor:ℝ)≤offsetLimit).trans lo)
      simp only [peak,price_of_mem box]
      exact (le_max_right _ _).trans (le_max_left _ _)
    · have separated : (offsetFloor:ℝ)≤|t-s| := le_of_lt (lt_of_not_ge close)
      rw [max_eq_right (by rw [←sq_abs (t-s)]; exact pow_le_pow_left₀ (by norm_num [offsetFloor]) separated 2)]
      have horiz : (t^2-s^2-(t-s)^2)/(2*s)=t-s := by field_simp [sp.ne']; ring
      obtain ⟨neg,pos⟩ := _root_.abs_le.mp near
      apply cap_of_bracket rootBound angle horiz (k:=1/2) (e:=0) (by ring)
      by_cases nonnegative : 0≤t-s
      · rw [abs_of_nonneg nonnegative] at separated
        have box : Contains (difference T S offsetFloor offsetLimit) (t-s) := difference_mem ht hs separated pos
        have value : bracket (b:ℝ) (c:ℝ) (1/2) 0 s (t-s) ≤ (corners (1/2) 0 S (difference T S offsetFloor offsetLimit):ℝ) := by
          simpa using corners_bound (k:=1/2) (e:=0) (by norm_num) sp.le hs box
        refine value.trans (Rat.cast_le.mpr ?_)
        simp only [peak,price_of_mem box]
        exact (le_max_right _ _).trans (le_max_right _ _)
      · rw [abs_of_neg (lt_of_not_ge nonnegative)] at separated
        have negLow : t-s≤((-offsetFloor:ℚ):ℝ) := by push_cast; linarith only [separated]
        have box : Contains (difference T S (-offsetLimit) (-offsetFloor)) (t-s) :=
          difference_mem ht hs (by simpa only [Rat.cast_neg] using neg) negLow
        have value : bracket (b:ℝ) (c:ℝ) (1/2) 0 s (t-s) ≤ (corners (1/2) 0 S (difference T S (-offsetLimit) (-offsetFloor)):ℝ) := by
          simpa using corners_bound (k:=1/2) (e:=0) (by norm_num) sp.le hs box
        refine value.trans (Rat.cast_le.mpr ?_)
        simp only [peak,price_of_mem box]
        exact (le_max_left _ _).trans (le_max_right _ _)
  have Lp : (0:ℝ)<lam := by norm_num [lam]
  have take {z : ℝ} (hz : paidCap t s z≤(movingPriceWith T S R a:ℝ)) :
      capMass ((b:ℝ)/lam) ((c:ℝ)/lam) t s z≤(movingPriceWith T S R a:ℝ)/lam :=
    (le_div_iff₀ Lp).mpr (by simpa only [paidCap,mul_comm] using hz)
  have bound := Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints (b:=((b:ℝ)/lam)) (c:=((c:ℝ)/lam))
    (t:=t) (s:=s) (by norm_num [c,lam]) sp ⟨max_le small radial,large⟩ (take bottom) (take top)
  simpa only [paidCap,mul_comm] using (le_div_iff₀ Lp).mp bound

end DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset
