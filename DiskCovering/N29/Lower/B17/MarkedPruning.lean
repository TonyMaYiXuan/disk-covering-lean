module

public import DiskCovering.N29.Lower.B17.MarkedCartesian

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open Exact.Interval
structure VectorBox where
  x : Bounds
  y : Bounds
def VectorBox.mem (v : VectorBox) (p : Point) := Contains v.x p.1 ∧ Contains v.y p.2
def square (t : Bounds) : Bounds :=
  let p := mulBounds t t
  ⟨max 0 p.lo,p.hi⟩
theorem square_sound {t : Bounds} {v : ℝ} (m : Contains t v) : Contains (square t) (v^2) := by
  have p := mulBounds_contains m m
  constructor
  · change ((max 0 (mulBounds t t).lo:ℚ):ℝ)≤v^2
    rw [Rat.cast_max,Rat.cast_zero,max_le_iff]
    exact ⟨sq_nonneg v,by simpa only [pow_two] using p.1⟩
  · simpa only [square,pow_two] using p.2

def mid (v : Bounds) := (v.lo+v.hi)/2
def rad (v : Bounds) := (v.hi-v.lo)/2
def widen (pair : ℚ×ℚ) (v : Bounds) : Bounds :=
  ⟨max (-1) (pair.1-rad v),min 1 (pair.2+rad v)⟩
def rawSin (v : Bounds) := widen (Exact.Interval.RationalTrig.sinRadianBounds (mid v)) v
def rawCos (v : Bounds) := widen (Exact.Interval.RationalTrig.cosRadianBounds (mid v)) v
theorem raw_bands_sound {v : Bounds} {θ : ℝ} (m : Contains v θ) (wk : |mid v|≤7) :
    Contains (rawSin v) (Real.sin θ) ∧ Contains (rawCos v) (Real.cos θ) := by
  have near : |θ-(mid v:ℝ)|≤(rad v:ℝ) := by
    apply abs_le.mpr
    dsimp only [mid,rad];push_cast
    constructor <;> linarith only [m.1,m.2]
  have s := abs_le.mp ((Real.abs_sin_sub_sin_le θ (mid v:ℝ)).trans near)
  have c := abs_le.mp ((Real.abs_cos_sub_cos_le θ (mid v:ℝ)).trans near)
  have xs := Exact.Interval.RationalTrig.sinRadian_enclosed (mid v) wk
  have xc := Exact.Interval.RationalTrig.cosRadian_enclosed (mid v) wk
  dsimp only [Contains,rawSin,rawCos,widen];push_cast
  exact ⟨⟨max_le (Real.neg_one_le_sin θ) (by linarith only [xs.1,s.1]),le_min (Real.sin_le_one θ) (by linarith only [xs.2,s.2])⟩,
    ⟨max_le (Real.neg_one_le_cos θ) (by linarith only [xc.1,c.1]),le_min (Real.cos_le_one θ) (by linarith only [xc.2,c.2])⟩⟩

def outward (b : Bounds) : Bounds := ⟨Fan.B17Unit22.FanOrdinary.roundDown b.lo,Fan.B17Unit22.FanOrdinary.roundUp b.hi⟩
theorem outward_sound {b : Bounds} {x : ℝ} (h : Contains b x) : Contains (outward b) x :=
  ⟨le_trans (by exact_mod_cast Fan.B17Unit22.FanOrdinary.down b.lo) h.1,le_trans h.2 (by exact_mod_cast Fan.B17Unit22.FanOrdinary.up b.hi)⟩
def sinBand (v : Bounds) := outward (rawSin v)
def cosBand (v : Bounds) := outward (rawCos v)
theorem bands_sound {v : Bounds} {θ : ℝ} (m : Contains v θ) (wk : |mid v|≤7) :
    Contains (sinBand v) (Real.sin θ) ∧ Contains (cosBand v) (Real.cos θ) :=
  ⟨outward_sound (raw_bands_sound m wk).1,outward_sound (raw_bands_sound m wk).2⟩

def polarBox (v a : Bounds) : VectorBox := ⟨mulBounds v (cosBand a),mulBounds v (sinBand a)⟩
def axisBox (h : Bounds) : VectorBox := ⟨h,pointBounds 0⟩
def sid (u v : VectorBox) := addBounds (square (subBounds u.x v.x)) (square (subBounds u.y v.y))
def det (h u v : VectorBox) :=
  subBounds (mulBounds (subBounds u.x h.x) (subBounds v.y h.y)) (mulBounds (subBounds v.x h.x) (subBounds u.y h.y))

theorem polar_mem {v a : Bounds} {r θ : ℝ} (hr : Contains v r) (ha : Contains a θ) (w : |mid a|≤7) :
    (polarBox v a).mem (polar r θ) :=
  ⟨mulBounds_contains hr (bands_sound ha w).2,mulBounds_contains hr (bands_sound ha w).1⟩

theorem side_mem {P Q : VectorBox} {p q : Point} (hp : P.mem p) (hq : Q.mem q) : Contains (sid P Q) (sqDist p q) :=
  addBounds_contains (square_sound (subBounds_contains hp.1 hq.1)) (square_sound (subBounds_contains hp.2 hq.2))
theorem det_mem {H U V : VectorBox} {h u v : Point} (oh : H.mem h) (ou : U.mem u) (ov : V.mem v) :
    Contains (det H U V) (orient h u v) := by
  have a := mulBounds_contains (subBounds_contains ou.1 oh.1) (subBounds_contains ov.2 oh.2)
  have b := mulBounds_contains (subBounds_contains ov.1 oh.1) (subBounds_contains ou.2 oh.2)
  have e : orient h u v=(u.1-h.1)*(v.2-h.2)-(v.1-h.1)*(u.2-h.2) := by
    dsimp [orient,vsub,cross]
    ring
  rw [e]
  exact subBounds_contains a b

def infeasible (w : Window) : Bool :=
  let h := axisBox w.h
  let u := polarBox w.v w.α
  let v := polarBox w.y w.β
  let a := sid h u
  let b := sid h v
  let c := sid u v
  let d := det h u v
  decide (|mid w.α|≤7 ∧ |mid w.β|≤7 ∧
    (4<a.lo ∨ 4<b.lo ∨ 4<c.lo ∨ d.hi≤0 ∨ 4*(square d).hi<(mulBounds (mulBounds a b) c).lo))

def encloses (w : Window) (p : Coordinates) : Prop :=
  Contains w.h p.h ∧ Contains w.v p.v ∧ Contains w.y p.y ∧ Contains w.α p.α ∧ Contains w.β p.β

theorem prevents {w : Window} {p : Coordinates} (test : infeasible w=true) (located : encloses w p) : ¬cartesian p := by
  obtain ⟨wa,wb,cl⟩ := of_decide_eq_true test
  obtain ⟨hr,ur,vr,α,β⟩ := located
  have hy : Contains (pointBounds 0) (0:ℝ) := by
    simpa only [Rat.cast_zero] using pointBounds_contains (0:ℚ)
  have h : (axisBox w.h).mem (p.h,0) := ⟨hr,hy⟩
  have u := polar_mem ur α wa
  have v := polar_mem vr β wb
  have x := side_mem h u
  have y := side_mem h v
  have z := side_mem u v
  have d := det_mem h u v
  have tri := mulBounds_contains (mulBounds_contains x y) z
  have d2 := square_sound d
  intro geometry
  obtain ⟨ax,bx,cx,oriented,cap⟩ := geometry
  rcases cl with c|c|c|c|c
  · exact (not_lt_of_ge (x.1.trans ax)) (by exact_mod_cast c)
  · exact (not_lt_of_ge (y.1.trans bx)) (by exact_mod_cast c)
  · exact (not_lt_of_ge (z.1.trans cx)) (by exact_mod_cast c)
  · exact (not_lt_of_ge (d.2.trans (by exact_mod_cast c))) oriented
  · have cap' := mul_le_mul_of_nonneg_left d2.2 (by norm_num : (0:ℝ)≤4)
    have lie := tri.1.trans (cap.trans cap')
    exact (not_lt_of_ge lie) (by exact_mod_cast c)

end DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
