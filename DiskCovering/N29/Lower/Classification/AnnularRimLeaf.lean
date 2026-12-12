module

public import DiskCovering.N29.Lower.Classification.AnnularChordBand
public import DiskCovering.N29.Lower.Classification.OriginalAreaAngles
public import DiskCovering.Exact.Interval.IntervalArithmetic

public import DiskCovering.N29.Lower.Classification.IntegerRadianBounds

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.AnnularPrice
open Exact.Interval Geometry.Circle.HarmonicCapTree DiskCovering.N29.Lower.Classification.TenInnerRadial Exact.Interval.ScalarTrigInterval B17Unit22.OrdinaryFoot
open scoped Classical

structure Price where
  rate : ℚ
  slope : ℚ
  intercept : ℚ
deriving DecidableEq

/-- Five physical scalars for one SOO, its charge A, and the same
edge's common handover. The radial pair is shared by both prices. -/
structure Local (v w t d R β A : ℝ) : Prop where
  turn0 : 0≤t
  turnπ : t≤Real.pi
  common : t≤beta (q:ℝ) v+beta (q:ℝ) w
  dpos : 0<d
  R0 : 0≤R
  R1 : R≤1
  apex : β∈Set.Ioo 0 Real.pi
  sine : d=2*R*Real.sin β
  law : d^2=(v-w)^2+4*v*w*(Real.sin (t/2))^2
  area : A≤R^2*(Real.sin (2*β)/2+Real.sin β)

def pl (V W : Bounds) := V.lo*W.lo
def pu (V W : Bounds) := V.hi*W.hi
def dl (V W : Bounds) := max 0 (max (V.lo-W.hi) (W.lo-V.hi))
def du (V W : Bounds) := max (V.hi-W.lo) (W.hi-V.lo)
def sl (T : Bounds) := max 0 (Exact.Interval.RationalTrig.sinRadianBounds (T.lo/2)).1
def su (T : Bounds) := (Exact.Interval.RationalTrig.sinRadianBounds (T.hi/2)).2
def zl (V W T : Bounds) := (dl V W)^2+4*pl V W*(sl T)^2
def zu (V W T : Bounds) := (du V W)^2+4*pu V W*(su T)^2
def base (c : Price) (V W T : Bounds) :=
  (scaleBounds T (pl V W/2-c.slope)).lo+
    (pl V W/2)*((Exact.Interval.RationalTrig.sinRadianBounds T.hi).1-T.hi)
def turnStop (V W T : Bounds) :=
  let a := angleRow V q
  let b := angleRow W q
  (a.check V q && b.check W q) && decide (a.upper+b.upper<T.lo)
def leaf (c : Price) (V W T : Bounds) :=
  let v := propose (zl V W T) (zu V W T)
  decide (0≤V.lo ∧ 0≤W.lo ∧ 0≤T.lo ∧ T.hi≤1 ∧ 0≤c.rate) &&
    ((turnStop V W T || decide (4<zl V W T)) ||
      (valid v && decide (cost c.rate v+c.intercept≤base c V W T)))

theorem chord_range {V W T : Bounds} {v w t d : ℝ} (t0 : 0≤t) (tπ : t≤Real.pi)
    (law : d^2=(v-w)^2+4*v*w*(Real.sin (t/2))^2)
    (sv : Contains V v) (sw : Contains W w) (st : Contains T t)
    (hv : 0≤V.lo) (hw : 0≤W.lo) (hl : 0≤T.lo) (hh : T.hi≤3/2) :
    (zl V W T:ℝ)≤d^2 ∧ d^2≤(zu V W T:ℝ) := by
  have low : (dl V W:ℝ)≤|v-w| := by
    simp only [dl,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,max_le_iff]
    exact ⟨abs_nonneg _,(by linarith only [sv.1,sw.2,le_abs_self (v-w)]),
      (by linarith only [sv.2,sw.1,neg_le_abs (v-w)])⟩
  have high : |v-w|≤(du V W:ℝ) := by
    simp only [du,Rat.cast_max,Rat.cast_sub,_root_.abs_le]
    constructor
    · linarith only [sv.1,sw.2,le_max_right ((V.hi:ℝ)-W.lo) ((W.hi:ℝ)-V.lo)]
    · linarith only [sv.2,sw.1,le_max_left ((V.hi:ℝ)-W.lo) ((W.hi:ℝ)-V.lo)]
  have D0 : (0:ℝ)≤dl V W := by exact_mod_cast (le_max_left 0 _)
  have ds := pow_le_pow_left₀ D0 low 2
  have dS := pow_le_pow_left₀ (abs_nonneg _) high 2
  rw [sq_abs] at ds dS
  have vlo : (0:ℝ)≤V.lo := by exact_mod_cast hv
  have wlo : (0:ℝ)≤W.lo := by exact_mod_cast hw
  have pv := mul_le_mul sv.1 sw.1 wlo (vlo.trans sv.1)
  have pV := mul_le_mul sv.2 sw.2 (wlo.trans sw.1) (vlo.trans (sv.1.trans sv.2))
  have lo : (0:ℝ)≤T.lo := by exact_mod_cast hl
  have hi : (T.hi:ℝ)≤3/2 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hh
  have order : T.lo≤T.hi := by exact_mod_cast st.1.trans st.2
  have s1 := (Exact.Interval.RationalTrig.sinRadian_enclosed (T.lo/2) (by rw [abs_of_nonneg (by positivity)];linarith only [order,hh])).1
  have s2 := (Exact.Interval.RationalTrig.sinRadian_enclosed (T.hi/2)
    (by rw [abs_of_nonneg (by linarith only [hl,order])];linarith only [hh])).2
  push_cast at s1 s2
  have mono₁ := Real.sin_le_sin_of_le_of_le_pi_div_two (x:=(T.lo:ℝ)/2) (y:=t/2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three,st.2]) (by linarith [st.1])
  have mono₂ := Real.sin_le_sin_of_le_of_le_pi_div_two (x:=t/2) (y:=(T.hi:ℝ)/2)
    (by linarith [Real.pi_pos,t0]) (by linarith [Real.pi_gt_three]) (by linarith [st.2])
  have s0 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤t/2 by linarith [t0])
    (show t/2≤Real.pi by linarith [tπ,Real.pi_pos])
  have a : (sl T:ℝ)≤Real.sin (t/2) := by simpa [sl] using And.intro s0 (s1.trans mono₁)
  have b : Real.sin (t/2)≤(su T:ℝ) := mono₂.trans s2
  have la := pow_le_pow_left₀ (by simp [sl] : (0:ℝ)≤sl T) a 2
  have ua := pow_le_pow_left₀ s0 b 2
  have lcost := mul_le_mul pv la (sq_nonneg _) (mul_nonneg (vlo.trans sv.1) (wlo.trans sw.1))
  have ucost := mul_le_mul pV ua (sq_nonneg _) (mul_nonneg (vlo.trans (sv.1.trans sv.2)) (wlo.trans (sw.1.trans sw.2)))
  simp only [zl,zu,pl,pu,Rat.cast_add,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat]
  constructor <;> nlinarith only [law,lcost,ucost,ds,dS]

theorem sector_bound {c : Price} {V W T : Bounds} {v w t : ℝ}
    (sv : Contains V v) (sw : Contains W w) (st : Contains T t) (hv : 0≤V.lo) (hw : 0≤W.lo)
    (h0 : 0≤t) (ht : t≤Real.pi) (hh : T.hi≤3/2) :
    (base c V W T:ℝ)≤v*w*Real.sin t/2-(c.slope:ℝ)*t := by
  have vv : (0:ℝ)≤V.lo := by exact_mod_cast hv
  have ww : (0:ℝ)≤W.lo := by exact_mod_cast hw
  have p : (pl V W:ℝ)≤v*w := by simpa [pl] using mul_le_mul sv.1 sw.1 ww (vv.trans sv.1)
  have pp : (0:ℝ)≤pl V W := by simpa [pl] using mul_nonneg vv ww
  have hi0 : 0≤T.hi := by exact_mod_cast h0.trans st.2
  have sin := (Exact.Interval.RationalTrig.sinRadian_enclosed T.hi (by rw [abs_of_nonneg hi0];linarith only [hh])).1
  have lip := (le_abs_self _).trans (Real.abs_sin_sub_sin_le (T.hi:ℝ) t)
  rw [abs_of_nonneg (sub_nonneg.mpr st.2)] at lip
  have tax := mul_le_mul_of_nonneg_left (show ((Exact.Interval.RationalTrig.sinRadianBounds T.hi).1:ℝ)-T.hi≤Real.sin t-t by linarith) pp
  have rect := (scaleBounds_contains st (pl V W/2-c.slope)).1
  push_cast at rect
  have ps := mul_le_mul_of_nonneg_right p (Real.sin_nonneg_of_nonneg_of_le_pi h0 ht)
  unfold base; push_cast; nlinarith only [rect,tax,ps]

theorem leaf_sound {c : Price} {V W T : Bounds} {v w t d R β A : ℝ} (H : Local v w t d R β A)
    (sv : Contains V v) (sw : Contains W w) (st : Contains T t) (ok : leaf c V W T=true) :
    (c.slope:ℝ)*t+c.intercept≤v*w*Real.sin t/2-(A+(c.rate:ℝ)*β) := by
  obtain ⟨dom,res⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨v0,w0,l0,h1,rate⟩ := of_decide_eq_true dom
  obtain ⟨low,hi⟩ := chord_range H.turn0 H.turnπ H.law sv sw st v0 w0 l0 (by linarith only [h1])
  have top := calc
    d = 2*R*Real.sin β := H.sine
    _ ≤ 2*R*1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _) (by linarith [H.R0])
    _ ≤ 2 := by linarith only [H.R1]
  have four : d^2≤4 := (pow_le_pow_left₀ H.dpos.le top 2).trans_eq (by norm_num)
  rcases Bool.or_eq_true_iff.mp res with reject|yes
  · rcases Bool.or_eq_true_iff.mp reject with outside|long
    · obtain ⟨both,price⟩ := Bool.and_eq_true_iff.mp outside
      obtain ⟨u,v'⟩ := Bool.and_eq_true_iff.mp both
      have a := (angleRow V q).sound u sv
      have b := (angleRow W q).sound v' sw
      have cut : ((angleRow V q).upper:ℝ)+(angleRow W q).upper<T.lo := by exact_mod_cast of_decide_eq_true price
      linarith only [H.common,a,b,cut,st.1]
    · have : (4:ℝ)<zl V W T := by exact_mod_cast of_decide_eq_true long
      linarith
  · obtain ⟨cert,pr⟩ := Bool.and_eq_true_iff.mp yes
    let B := propose (zl V W T) (zu V W T)
    have bin : (B.loSq:ℝ)≤d^2 ∧ d^2≤(B.hiSq:ℝ) := by
      change ((max 0 (zl V W T) : ℚ):ℝ)≤d^2 ∧ d^2≤((min 4 (zu V W T) : ℚ):ℝ)
      simp only [Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_ofNat, max_le_iff, le_min_iff]
      exact ⟨⟨sq_nonneg d, low⟩, four, hi⟩
    have cap := band_sound rate cert H.dpos H.R0 H.R1 H.apex H.sine bin
    have eq : (cost c.rate B:ℝ)+c.intercept≤(base c V W T:ℝ) := by exact_mod_cast of_decide_eq_true pr
    linarith only [cap,H.area,eq,sector_bound (c:=c) sv sw st v0 w0 H.turn0 H.turnπ (by linarith only [h1])]

end DiskCovering.N29.Lower.Classification.AnnularPrice
