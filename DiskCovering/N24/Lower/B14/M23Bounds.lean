module

public import DiskCovering.N24.Lower.B14.M23Face
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

namespace DiskCovering.N24.Lower.B14.M23Edge
open DiskCovering.Geometry.Basic (dot)
open Exact.Interval

abbrev q0 : ℚ := 1000000000/245301651
abbrev q2 := pointBounds (q0^2)

def cappedSquared (v t : Bounds) : Bounds :=
  ⟨v.lo^2+t.lo^2,min 1 (v.hi^2+t.hi^2)⟩

def dotBounds (v t h : Bounds) : Bounds :=
  subBounds (subBounds q2 (cappedSquared v t)) (scaleBounds (mulBounds t h) 2)

def reciprocal (a : Bounds) : Bounds := ⟨a.hi⁻¹,a.lo⁻¹⟩

def ratioBounds (v t h : Bounds) : Bounds :=
  mulBounds (scaleBounds (mulBounds v h) 2) (reciprocal (dotBounds v t h))

def gain (x : Bounds) : ℚ := 1-x.lo^2/3+x.hi^4/5-x.lo^6/7+x.hi^8/9

def residual (C : ℚ) (v t h : Bounds) : Bounds :=
  let inv := reciprocal (dotBounds v t h)
  let a := gain (ratioBounds v t h)
  mulBounds (mulBounds v h) (subBounds (pointBounds 1) (scaleBounds inv (2*C*a)))

def directCost := (376687/50000 : ℚ)
def shortCost := (167/25 : ℚ)
def longCost := (366/25 : ℚ)
def directIntercept := (-2482/1000 : ℚ)
def shortIntercept := (-480/1000 : ℚ)
def longIntercept := (-3885/1000 : ℚ)

structure Prices (v h δ C : ℝ) : Prop where
  short : (shortIntercept:ℝ) ≤ v*h-(shortCost:ℝ)*δ
  long : (longIntercept:ℝ) ≤ v*h-(longCost:ℝ)*δ
  direct : (directIntercept:ℝ)+C ≤ v*h-(directCost:ℝ)*δ

def leaf (v t h : Bounds) (cap : ℚ) : Bool :=
  decide ((dotBounds v t h).lo > 0 ∧ 0 ≤ v.lo ∧ 0 ≤ t.lo ∧ 0 ≤ h.lo ∧
    0 ≤ (ratioBounds v t h).lo ∧
    shortIntercept ≤ (residual shortCost v t h).lo ∧
    longIntercept ≤ (residual longCost v t h).lo ∧
    directIntercept+cap ≤ (residual directCost v t h).lo)

noncomputable section

private theorem recp {a : Bounds} {s : ℝ} (hh : Contains a s) (h : 0<a.lo) :
    Contains (reciprocal a) s⁻¹ := inv ⟨Or.inl h,le_rfl,le_rfl⟩ hh

private theorem dbox {a b : Point} (F : Frame (q0:ℝ) a b)
    (v t h : Bounds) (V : Contains v F.v) (T : Contains t F.t) (H : Contains h F.h)
    (hv : 0≤v.lo) (ht : 0≤t.lo) : Contains (dotBounds v t h) (dot a b) := by
  have v' := nonnegativePowBounds_contains hv V 2
  have t' := nonnegativePowBounds_contains ht T 2
  have s : Contains (cappedSquared v t) (F.v^2+F.t^2) := by
    constructor
    · change ((v.lo^2+t.lo^2:ℚ):ℝ) ≤ _
      push_cast; exact add_le_add (by exact_mod_cast v'.1) (by exact_mod_cast t'.1)
    · change _ ≤ ((min 1 (v.hi^2+t.hi^2):ℚ):ℝ)
      push_cast
      exact le_min F.ball (add_le_add (by exact_mod_cast v'.2) (by exact_mod_cast t'.2))
  have e := subBounds_contains (subBounds_contains (pointBounds_contains (q0^2)) s)
    (scaleBounds_contains (mulBounds_contains T H) 2)
  change Contains (dotBounds v t h) _ at e
  convert e using 1
  rw [F.dot_eq]; push_cast; ring

private theorem majorant_box {x : ℝ} {X : Bounds} (hx : Contains X x) (h0 : 0≤X.lo) :
    Real.arctan x ≤ x*(gain X:ℝ) := by
  have hnn : (0:ℝ)≤X.lo := by exact_mod_cast h0
  have x0 := hnn.trans hx.1
  have E (k : ℕ) := nonnegativePowBounds_contains h0 hx k
  have H (k : ℕ) : (X.lo:ℝ)^k ≤ x^k ∧ x^k ≤ (X.hi:ℝ)^k := by
    simpa only [Contains,nonnegativePowBounds,Rat.cast_pow] using E k
  apply (atan_majorant x0).trans (mul_le_mul_of_nonneg_left _ x0)
  dsimp [gain]; push_cast
  linarith only [(H 2).1,(H 4).2,(H 6).1,(H 8).2]

private theorem cost_sound {a b : Point} (F : Frame (q0:ℝ) a b)
    (v t h : Bounds) (V : Contains v F.v) (T : Contains t F.t) (H : Contains h F.h)
    (hv : 0≤v.lo) (ht : 0≤t.lo) (hd : 0<(dotBounds v t h).lo)
    (hx : 0≤(ratioBounds v t h).lo) (C : ℚ) (hc : 0≤C) :
    ((residual C v t h).lo:ℝ) ≤ F.v*F.h-(C:ℝ)*Real.arctan ((2*F.v*F.h)/(dot a b)) := by
  let x := (2*F.v*F.h)/(dot a b)
  have d := dbox F v t h V T H hv ht
  have di := recp d hd
  have prod := mulBounds_contains V H
  have xx : Contains (ratioBounds v t h) x := by
    have bound := mulBounds_contains (scaleBounds_contains prod 2) di
    change Contains (ratioBounds v t h) _ at bound
    convert bound using 1
    unfold x
    push_cast
    rw [div_eq_mul_inv]
    ring
  have major := majorant_box xx hx
  have ee := (mulBounds_contains prod
    (subBounds_contains (pointBounds_contains 1) (scaleBounds_contains di
      (2*C*gain (ratioBounds v t h))))).1
  change ((residual C v t h).lo:ℝ) ≤ _ at ee
  push_cast at ee
  change ((residual C v t h).lo : ℝ) ≤ F.v*F.h - (C : ℝ)*Real.arctan x
  have same : F.v*F.h*(1-(dot a b)⁻¹*(2*(C:ℝ)*(gain (ratioBounds v t h):ℝ))) =
      F.v*F.h - (C:ℝ)*(x*(gain (ratioBounds v t h):ℝ)) := by
    unfold x
    rw [div_eq_mul_inv]
    ring
  rw [same] at ee
  exact ee.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left major (by exact_mod_cast hc)) _)

theorem leaf_sound {a b : Point} (F : Frame (q0:ℝ) a b) {v t h : Bounds} {cap : ℚ}
    (V : Contains v F.v) (T : Contains t F.t) (H : Contains h F.h) (ok : leaf v t h cap=true) :
    Prices F.v F.h (Real.arctan (2*F.v*F.h/dot a b)) (cap:ℝ) := by
  obtain ⟨hd,hv,ht,_,hx,hs,hl,hc⟩ := of_decide_eq_true ok
  have s := cost_sound F v t h V T H hv ht hd hx
  exact ⟨(show (shortIntercept:ℝ)≤((residual shortCost v t h).lo:ℝ) by exact_mod_cast hs).trans (s shortCost (by norm_num [shortCost])),
    (show (longIntercept:ℝ)≤((residual longCost v t h).lo:ℝ) by exact_mod_cast hl).trans (s longCost (by norm_num [longCost])),
    (show (directIntercept:ℝ)+(cap:ℝ)≤((residual directCost v t h).lo:ℝ) by exact_mod_cast hc).trans (s directCost (by norm_num [directCost]))⟩

end
end DiskCovering.N24.Lower.B14.M23Edge
