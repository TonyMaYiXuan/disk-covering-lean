module

public import DiskCovering.Geometry.Basic.CoverStability

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Lenses.B18Actual.PairLens

/-- Supporting a Euclidean disk in an arbitrary direction, using the determinant
square for Cauchy-Schwarz. The direction need not be normalized. -/
theorem disk {x y u v r d : ℝ} (hr : 0≤r) (hd : 0≤d)
    (inside : x^2+y^2≤r^2) (direction : u^2+v^2=d^2) :
    -(r*d)≤u*x+v*y := by
  have identity : (u*x+v*y)^2+(u*y-v*x)^2=(x^2+y^2)*(u^2+v^2):=by ring
  have product:=mul_le_mul_of_nonneg_right inside (sq_nonneg d)
  rw [direction] at identity
  have nn:=mul_nonneg hr hd
  have sq : |u*x+v*y|^2≤(r*d)^2:=by rw [sq_abs];nlinarith only [identity,product,sq_nonneg (u*y-v*x)]
  have le:=(sq_le_sq₀ (abs_nonneg _) nn).mp sq
  linarith only [le,neg_abs_le (u*x+v*y)]

/-- A centre lies in both radius-r disks about (c,+s) and (c,-s).
This is the one-endpoint support; the second support below is active when
the disk tangent instead meets the common chord. -/
theorem single {x y c s r q b : ℝ} (hr : 0≤r) (unit : q^2+b^2=1)
    (inside : (x-c)^2+(y-s)^2≤r^2) : c*q+s*b-r≤q*x+b*y := by
  have h:=disk hr (show (0:ℝ)≤1 by norm_num) inside (show q^2+b^2=(1:ℝ)^2 by simpa using unit)
  nlinarith only [h]

theorem intersection {x y c s r q b h : ℝ} (hr : 0≤r) (hs : 0≤s) (hq : 0≤q) (hb : 0≤b)
    (hh : 0≤h) (unit : q^2+b^2=1) (root : h^2+s^2=r^2) (cut : r*b≤s)
    (plus : (x-c)^2+(y-s)^2≤r^2) (minus : (x-c)^2+(y+s)^2≤r^2) :
    q*(c-h)≤q*x+b*y := by
  have w : 0≤x-c+h := by
    have sq : |x-c|^2≤h^2:=by rw [sq_abs];nlinarith only [plus,minus,root,sq_nonneg y]
    have le:=(sq_le_sq₀ (abs_nonneg _) hh).mp sq
    linarith only [le,neg_abs_le (x-c)]
  have tangent:=disk hr hr plus root
  have lower : 0≤h*(x-c+h)+s*y := by nlinarith only [tangent,root]
  have diff : (s*q)^2-(b*h)^2=s^2-(r*b)^2 := by
    nlinarith only [congrArg (fun v : ℝ=>s^2*v) unit,congrArg (fun v : ℝ=>b^2*v) root]
  have threshold : 0≤q*s-b*h := by
    have sq:=pow_le_pow_left₀ (mul_nonneg hr hb) cut 2
    have rearrange : (b*h)^2≤(q*s)^2:=by nlinarith only [sq,diff]
    linarith only [(sq_le_sq₀ (mul_nonneg hb hh) (mul_nonneg hq hs)).mp rearrange]
  by_cases positive : 0<s
  · have n:=add_nonneg (mul_nonneg threshold w) (mul_nonneg hb lower)
    have out : 0≤s*(q*(x-c+h)+b*y):=by nlinarith only [n]
    have := nonneg_of_mul_nonneg_right out positive
    nlinarith only [this]
  · have zero : s=0:=by linarith only [hs,positive]
    rw [zero] at cut plus
    rcases lt_or_eq_of_le hr with rp|r0
    · have b0 : b=0:=le_antisymm (nonpos_of_mul_nonpos_right cut rp) hb
      rw [b0]
      nlinarith only [mul_nonneg hq w]
    · rw [← r0] at plus
      have px : x=c:=by nlinarith only [plus,sq_nonneg y,sq_nonneg (x-c)]
      have py : y=0:=by nlinarith only [plus,sq_nonneg (x-c),sq_nonneg y]
      rw [px,py];nlinarith only [mul_nonneg hq hh]

/-- The same radius bounds both distinct endpoints, so even a rectangular
angle box having s>r contains no physical centre. -/
theorem vertical {x y c s r : ℝ} (hr : 0≤r)
    (plus : (x-c)^2+(y-s)^2≤r^2) (minus : (x-c)^2+(y+s)^2≤r^2) : s≤r := by
  have sq : |s|^2≤r^2:=by rw [sq_abs];nlinarith only [plus,minus,sq_nonneg (x-c),sq_nonneg y]
  exact (le_abs_self s).trans ((sq_le_sq₀ (abs_nonneg _) hr).mp sq)

end DiskCovering.N30.Lower.B18.Lenses.B18Actual.PairLens
