module

public import DiskCovering.N29.Lower.Residual.Nine.EarChordRange
public import DiskCovering.N29.Lower.Classification.TenInnerReplay
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open DiskCovering.N29.Lower.Classification Classification.OriginalArea Classification.TenInnerRadial Exact.Interval
open scoped BigOperators

/-- The sine at the upper endpoint prices the entire band by its Lipschitz bound. -/
structure Band where
  l : ℚ
  h : ℚ
  sine : ℚ
  cosL : ℚ
  cosH : ℚ

def valid (v : Band) := decide (0≤v.l ∧ v.l≤v.h ∧ v.h≤1 ∧
  v.sine≤(Exact.Interval.RationalTrig.sinRadianBounds v.h).1 ∧ (Exact.Interval.RationalTrig.cosRadianBounds v.l).2≤v.cosL ∧
  v.cosH≤(Exact.Interval.RationalTrig.cosRadianBounds v.h).1)

def gap (a b : Bounds) := subBounds a b
def zz (a b : Bounds) (v : Band) := addBounds (mulBounds (gap a b) (gap a b))
    (mulBounds (scaleBounds (mulBounds a b) 2) ⟨1-v.cosL,1-v.cosH⟩)
def peak (I : Bounds) : ℚ := if I.hi≤3 then max 0 I.hi else if 3≤I.lo then min 4 I.lo else 3
def upperRoot (q : ℚ) : ℚ := lowerRoot q+1/(rootScale:ℚ)
def roof (t : ℚ) := upperRoot t/2+upperRoot (4*t-t^2)/4
def squareOK (t : ℚ) : Prop := 0≤upperRoot t ∧ t≤(upperRoot t)^2
instance (t) : Decidable (squareOK t) := by unfold squareOK;infer_instance

def safe (a b : Bounds) (p : ℚ) (v : Band) : Prop :=
  0≤a.lo ∧ 0≤b.lo ∧ a.lo*b.lo/2≤p ∧ squareOK (peak (zz a b v)) ∧
  squareOK (4*peak (zz a b v)-(peak (zz a b v))^2)
instance (a b p v) : Decidable (safe a b p v) := by unfold safe;infer_instance

def net (a b : Bounds) (p : ℚ) (v : Band) := a.lo*b.lo/2*v.sine-p*v.h-roof (peak (zz a b v))

noncomputable section
private theorem roof_le {t : ℚ} (a : squareOK t) (b : squareOK (4*t-t^2)) : capacity (t:ℝ)≤(roof t:ℝ) := by
  have le (x : ℚ) (ok : squareOK x) : Real.sqrt (x:ℝ)≤(upperRoot x:ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by exact_mod_cast ok.1,by exact_mod_cast ok.2⟩
  have h1:=le t a;have h2:=le (4*t-t^2) b
  push_cast at h2;dsimp [capacity,roof];push_cast;linarith only [h1,h2]

theorem peak_sound (I : Bounds) {z : ℝ} (h : Contains I z) (nn : 0≤z) (le4 : z≤4) :
    capacity z≤capacity (peak I:ℝ) := by
  by_cases u : I.hi≤3
  · have hi : 0≤I.hi := by exact_mod_cast nn.trans h.2
    rw [peak,ite_eq_left u,max_eq_right hi];exact cap_mono nn h.2 (by exact_mod_cast u)
  · by_cases l : 3≤I.lo
    · have lo : I.lo≤4 := by exact_mod_cast h.1.trans le4
      rw [peak,ite_eq_right u,ite_eq_left l,min_eq_right lo];exact cap_anti (by exact_mod_cast l) h.1 le4
    · rw [peak,ite_eq_right u,ite_eq_right l,Rat.cast_ofNat]
      rcases le_total z 3 with s|s;exact cap_mono nn s (by norm_num);exact cap_anti (by norm_num) s le4

theorem net_sound {a b : Bounds} {x y t z : ℝ} {p : ℚ} (v : Band) (ok : valid v=true) (ok' : safe a b p v)
    (hx : Contains a x) (hy : Contains b y) (ht : (v.l:ℝ)≤t ∧ t≤(v.h:ℝ))
    (id : z=(x-y)^2+2*x*y*(1-Real.cos t)) (low : 0≤z) (high : z≤4) :
    (net a b p v:ℝ)≤x*y/2*Real.sin t-(p:ℝ)*t-capacity z := by
  obtain ⟨ll,lh,hh,sinH,cosL,cosH⟩:=of_decide_eq_true ok
  have l0 : 0≤(v.l:ℝ) := by exact_mod_cast ll
  have h1 : (v.h:ℝ)≤1 := by exact_mod_cast hh
  have t0:=l0.trans ht.1
  have pi : (v.h:ℝ)≤Real.pi := by linarith only [h1,Real.pi_gt_three]
  have L:=Exact.Interval.RationalTrig.cosRadian_enclosed v.l (by rw [abs_of_nonneg ll];linarith only [lh,hh])
  have H:=Exact.Interval.RationalTrig.cosRadian_enclosed v.h (by rw [abs_of_nonneg (ll.trans lh)];linarith only [hh])
  have S:=Exact.Interval.RationalTrig.sinRadian_enclosed v.h (by rw [abs_of_nonneg (ll.trans lh)];linarith only [hh])
  have l : (v.cosH:ℝ)≤Real.cos t :=
    ((by exact_mod_cast cosH : (v.cosH:ℝ)≤((Exact.Interval.RationalTrig.cosRadianBounds v.h).1:ℝ)).trans H.1).trans
    (Real.cos_le_cos_of_nonneg_of_le_pi t0 pi ht.2)
  have u : Real.cos t≤(v.cosL:ℝ) := ((Real.cos_le_cos_of_nonneg_of_le_pi l0 (ht.2.trans pi) ht.1).trans L.2).trans
    (by exact_mod_cast cosL)
  have realCos : Contains ⟨1-v.cosL,1-v.cosH⟩ (1-Real.cos t) := by constructor <;> push_cast <;> linarith only [u,l]
  have gapxy:=subBounds_contains hx hy
  have prod:=mulBounds_contains hx hy
  have zbox : Contains (zz a b v) z := by
    rw [id];simpa [zz,gap,pow_two,mul_assoc,mul_left_comm,mul_comm] using addBounds_contains (mulBounds_contains gapxy gapxy)
      (mulBounds_contains (scaleBounds_contains prod 2) realCos)
  have roofnum:=(peak_sound _ zbox low high).trans (roof_le ok'.2.2.2.1 ok'.2.2.2.2)
  have lowerSin : (v.sine:ℝ)≤Real.sin (v.h:ℝ) := (by exact_mod_cast sinH : _≤((Exact.Interval.RationalTrig.sinRadianBounds v.h).1:ℝ)).trans S.1
  have lips:=Real.abs_sin_sub_sin_le (v.h:ℝ) t
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at lips
  have diff:=(le_abs_self _).trans lips
  have sx : 0≤(a.lo:ℝ) := by exact_mod_cast ok'.1
  have sy : 0≤(b.lo:ℝ) := by exact_mod_cast ok'.2.1
  have nonneg:=Real.sin_nonneg_of_nonneg_of_le_pi t0 (ht.2.trans pi)
  have xy:=mul_le_mul hx.1 hy.1 sy (sx.trans hx.1)
  have budget : (a.lo:ℝ)*(b.lo:ℝ)/2≤(p:ℝ) := by exact_mod_cast ok'.2.2.1
  let s:ℝ:=(a.lo:ℝ)*(b.lo:ℝ)/2
  have ss : 0≤s := by dsimp [s];positivity
  have w:=mul_le_mul_of_nonneg_left (show (v.sine:ℝ)-Real.sin t≤(v.h:ℝ)-t by linarith only [lowerSin,diff]) ss
  have tstep:=mul_le_mul_of_nonneg_right budget (sub_nonneg.mpr ht.2)
  have strength:=mul_le_mul_of_nonneg_right xy nonneg
  dsimp only [s] at w
  unfold net;push_cast;nlinarith only [w,tstep,strength,roofnum]

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
