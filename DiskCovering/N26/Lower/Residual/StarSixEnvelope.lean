module

public import DiskCovering.N26.Lower.Residual.StarFive

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.Six

open DiskCovering.Exact.Interval DiskCovering.N26.Lower.Residual.Star.Radical DiskCovering.N26.Lower.Residual.Star.Envelope Geometry.Circle.HarmonicCapEnvelope Geometry.Circle.HarmonicCircleMass
noncomputable section

/-- A shell endpoint is tested against the same eccentricity slice on both
ends of the physically possible interval of squared deep radii. -/
inductive Pole where
  | fixed (radius : ℚ)
  | tangent

def Pole.squared (p : Pole) (T S : ℝ) : ℝ :=
  match p with
  | .fixed r => (r:ℝ)^2
  | .tangent => (T-S)^2

def Pole.box (p : Pole) (t s : Bounds) : Bounds :=
  match p with
  | .fixed r => pointBounds (r^2)
  | .tangent => productSquare (subBounds t s)

def Pole.projection (p : Pole) (t s : Bounds) : Bounds :=
  match p with
  | .fixed _ => mulBounds (subBounds (subBounds (productSquare t) (productSquare s)) (p.box t s))
      (scaleBounds (reciprocal s) (1/2))
  | .tangent => subBounds t s

private theorem scaled {a : Bounds} {x : ℝ} (hx : Contains a x) (q : ℚ) :
    Contains (scaleBounds a q) (x*(q:ℝ)) := mulBounds_contains hx (pointBounds_contains q)

private theorem square_mem {a : Bounds} {x : ℝ} (hx : Contains a x) :
    Contains (productSquare a) (x^2) := by simpa only [productSquare,pow_two] using mulBounds_contains hx hx

theorem Pole.box_sound (p : Pole) {t s : Bounds} {T S : ℝ} (ht : Contains t T) (hs : Contains s S) :
    Contains (p.box t s) (p.squared T S) := by
  cases p with
  | fixed r =>
    have h := pointBounds_contains (r^2)
    push_cast at h
    exact h
  | tangent => exact square_mem (subBounds_contains ht hs)

theorem Pole.projection_sound (p : Pole) {t s : Bounds} {T S : ℝ} (ht : Contains t T)
    (hs : Contains s S) (pos : 0<s.lo) :
    Contains (p.projection t s) ((T^2-S^2-p.squared T S)/(2*S)) := by
  have sPos : 0<S := (show (0:ℝ)<s.lo by exact_mod_cast pos).trans_le hs.1
  cases p with
  | fixed r =>
    have h := mulBounds_contains (subBounds_contains (subBounds_contains (square_mem ht) (square_mem hs))
      (Pole.box_sound (.fixed r) ht hs)) (scaled (reciprocal_sound pos hs) (1/2))
    unfold Pole.projection
    convert h using 1
    push_cast
    ring
  | tangent =>
    have e : (T^2-S^2-Pole.tangent.squared T S)/(2*S)=T-S := by
      dsimp [Pole.squared]; field_simp [sPos.ne']; ring
    rw [e]; exact subBounds_contains ht hs

def upperAt (β γ : ℚ) (t s : Bounds) (p : Pole) : ℚ :=
  let w := p.projection t s
  let u := mulBounds s (subBounds (productSquare w) (scaleBounds (p.box t s) (1/2)))
  let root := rootI (subBounds (pointBounds 1) (scaleBounds (productSquare s) (1/4)))
  arccosUp (s.lo/2)+(mulBounds root (addBounds (scaleBounds w β) (scaleBounds u γ))).hi

theorem upperAt_sound (β γ : ℚ) {t s : Bounds} {T S : ℝ} (ht : Contains t T) (hs : Contains s S)
    (pos : 0<s.lo) (p : Pole) :
    capMass (β:ℝ) (γ:ℝ) T S (p.squared T S)≤(upperAt β γ t s p:ℝ) := by
  have w := p.projection_sound ht hs pos
  have y := p.box_sound ht hs
  have u := mulBounds_contains hs (subBounds_contains (square_mem w) (scaled y (1/2)))
  have rad := rootI_sound (subBounds_contains (pointBounds_contains 1) (scaled (square_mem hs) (1/4)))
  have h1 := (mulBounds_contains rad (addBounds_contains (scaled w β) (scaled u γ))).2
  have h0 := arccosUp_sound (x:=s.lo/2) (y:=S/2) (by push_cast; linarith only [hs.1])
  unfold capMass upperAt
  push_cast at h1 ⊢
  convert add_le_add h0 h1 using 1
  ring_nf

def starCell (β γ xlo xhi : ℚ) (t : Bounds) (v l h : ℚ) : Bool :=
  let s : Bounds := ⟨l,h⟩
  let gap := productSquare (subBounds t s)
  decide (0<l ∧ upperAt β γ t s (.fixed xhi)≤v ∧
    (xlo^2<gap.lo ∨ upperAt β γ t s (.fixed xlo)≤v) ∧
    (gap.hi<xlo^2 ∨ upperAt β γ t s .tangent≤v))

def starCheck (β γ xlo xhi : ℚ) (t : Bounds) (v : ℚ) : Bool :=
  smallTree (starCell β γ xlo xhi t v) 21 (t.lo-xhi) (min 2 (t.hi+xhi))

theorem starCheck_sound {β γ xlo xhi v : ℚ} {t : Bounds}
    (hγ : 0≤γ) (xlpos : 0≤xlo) (ok : starCheck β γ xlo xhi t v=true)
    (a : Association) (ht : Contains t a.T) (hx : a.X∈Set.Icc (xlo:ℝ) (xhi:ℝ))
    (hn : a.near=true) : capMass (β:ℝ) (γ:ℝ) a.T a.S (a.X^2)≤(v:ℝ) := by
  obtain ⟨pos,cap⟩ := a.bridge hn
  obtain ⟨down,up⟩ := abs_le.mp a.projected
  have hs : Contains ⟨t.lo-xhi,min 2 (t.hi+xhi)⟩ a.S := by
    constructor <;> dsimp <;> push_cast
    · linarith only [ht.1,up,hx.2]
    · exact le_min cap (by linarith only [ht.2,down,hx.2])
  refine (smallTree_sound (P:=fun S => S=a.S → capMass (β:ℝ) (γ:ℝ) a.T S (a.X^2)≤(v:ℝ)) ?_ ok hs) rfl
  intro l h checked S hs heq
  subst S
  obtain ⟨sp,hhigh,hlo,hgap⟩ := of_decide_eq_true checked
  have gap := square_mem (subBounds_contains ht hs)
  have loc : a.X^2∈Set.Icc (max ((xlo:ℝ)^2) ((a.T-a.S)^2)) ((xhi:ℝ)^2) := by
    have xloPos : (0:ℝ)≤xlo := by exact_mod_cast xlpos
    exact ⟨max_le (by nlinarith only [mul_self_le_mul_self xloPos hx.1])
      (by nlinarith only [sq_abs (a.T-a.S),mul_self_le_mul_self (abs_nonneg _) a.projected]),
      by nlinarith only [mul_self_le_mul_self a.x_range.1 hx.2]⟩
  apply capMass_le_of_y_endpoints (by exact_mod_cast hγ) pos loc
  · by_cases comp : (xlo:ℝ)^2≤(a.T-a.S)^2
    · rw [max_eq_right comp]
      rcases hgap with impossible|bnd
      · have v : ((productSquare (subBounds t ⟨l,h⟩)).hi:ℝ)<(xlo:ℝ)^2 := by exact_mod_cast impossible
        linarith only [gap.2,comp,v]
      · exact (upperAt_sound β γ ht hs sp .tangent).trans (by exact_mod_cast bnd)
    · rw [max_eq_left (le_of_not_ge comp)]
      rcases hlo with impossible|bnd
      · have v : (xlo:ℝ)^2<((productSquare (subBounds t ⟨l,h⟩)).lo:ℝ) := by exact_mod_cast impossible
        linarith only [gap.1,le_of_not_ge comp,v]
      · exact (upperAt_sound β γ ht hs sp (.fixed xlo)).trans (by exact_mod_cast bnd)
  · exact (upperAt_sound β γ ht hs sp (.fixed xhi)).trans (by exact_mod_cast hhigh)

end
end DiskCovering.N26.Lower.Residual.Star.Six
