module

public import DiskCovering.N30.Lower.B17.Ears.EarMirror
public import DiskCovering.Exact.Interval.IntervalPositiveInverse

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.EarBox

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Exact.Interval

structure Box where
  x : Bounds
  y : Bounds
  deriving DecidableEq, Repr

def Has (b : Box) (p : Point) : Prop := Contains b.x p.1 ∧ Contains b.y p.2

def off (a b : Bounds) : ℚ := max 0 (max (a.lo-b.hi) (b.lo-a.hi))

theorem off_sound {a b : Bounds} {x y : ℝ} (h : Contains a x) (k : Contains b y) :
    (off a b : ℝ) ≤ |x-y| := by
  simp only [off,Rat.cast_max,Rat.cast_zero,Rat.cast_sub]
  refine max_le (abs_nonneg _) (max_le ?_ ?_)
  · exact (sub_le_sub h.1 k.2).trans (le_abs_self _)
  · exact (sub_le_sub k.1 h.2).trans (by rw [abs_sub_comm];exact le_abs_self _)

def sqBounds (b : Bounds) : Bounds := ⟨(off b (pointBounds 0))^2,(absUpper b)^2⟩

theorem sq_contains {b : Bounds} {x : ℝ} (hx : Contains b x) : Contains (sqBounds b) (x^2) := by
  have lo:=off_sound hx (pointBounds_contains 0)
  simp only [Rat.cast_zero,sub_zero] at lo
  have nn : (0:ℝ)≤off b (pointBounds 0):=by exact_mod_cast le_max_left (0:ℚ) _
  have hi:=absUpper_sound hx
  change (((off b (pointBounds 0))^2:ℚ):ℝ)≤x^2 ∧ x^2≤(((absUpper b)^2:ℚ):ℝ)
  simpa only [Rat.cast_pow,sq_abs] using
    And.intro (pow_le_pow_left₀ nn lo 2) (pow_le_pow_left₀ (abs_nonneg x) hi 2)

def den (a w : Box) : Bounds :=
  addBounds (sqBounds (subBounds a.x w.x)) (sqBounds (subBounds a.y w.y))

theorem den_sound {a w : Box} {p q : Point} (ha : Has a p) (hw : Has w q) :
    Contains (den a w) (sqDist p q) :=
  addBounds_contains (sq_contains (subBounds_contains ha.1 hw.1)) (sq_contains (subBounds_contains ha.2 hw.2))

def image (a w z : Box) : Box :=
  let dx:=subBounds a.x w.x
  let dy:=subBounds a.y w.y
  let ux:=subBounds z.x a.x
  let uy:=subBounds z.y a.y
  let det:=subBounds (mulBounds dx uy) (mulBounds dy ux)
  let ratio:=mulBounds (scaleBounds det 2) (positiveInvBounds (den a w))
  ⟨addBounds z.x (mulBounds ratio dy),subBounds z.y (mulBounds ratio dx)⟩

theorem image_sound {a w z : Box} {p q s : Point}
    (ha : Has a p) (hw : Has w q) (hz : Has z s) (h : 0<(den a w).lo) :
    Has (image a w z) (DiskCovering.N30.Lower.B17.Ears.EarMirror.image p q s) := by
  have dx:=subBounds_contains ha.1 hw.1
  have dy:=subBounds_contains ha.2 hw.2
  have det:=subBounds_contains (mulBounds_contains dx (subBounds_contains hz.2 ha.2))
    (mulBounds_contains dy (subBounds_contains hz.1 ha.1))
  have ratio:=mulBounds_contains (scaleBounds_contains det 2)
    (positiveInvBounds_contains h (den_sound ha hw))
  simpa only [DiskCovering.N30.Lower.B17.Ears.EarMirror.image,DiskCovering.N30.Lower.B17.Ears.EarMirror.perpendicular,image,Has,div_eq_mul_inv,Rat.cast_ofNat,
    mul_comm (2:ℝ)] using
    And.intro (addBounds_contains hz.1 (mulBounds_contains ratio dy))
      (subBounds_contains hz.2 (mulBounds_contains ratio dx))

def intersect (a b : Bounds) : Bounds := ⟨max a.lo b.lo,min a.hi b.hi⟩

theorem intersect_sound {a b : Bounds} {x : ℝ} (hx : Contains a x) (hy : Contains b x) :
    Contains (intersect a b) x := by
  simpa only [Contains,intersect,Rat.cast_max,Rat.cast_min] using
    And.intro (max_le hx.1 hy.1) (le_min hx.2 hy.2)

def upperRoot (v : ℚ) : ℚ :=
  ((Nat.sqrt (⌈v*(10^20)⌉ : ℤ).toNat + 1 : ℕ) : ℚ)/10^10

def shrink (axis other center otherCenter : Bounds) (r : ℚ) : Bounds :=
  let v:=r^2-(off other otherCenter)^2
  let d:=upperRoot v
  if v<0 then ⟨1,0⟩
  else if 0≤d ∧ v≤d^2 then intersect axis ⟨center.lo-d,center.hi+d⟩
  else axis

theorem shrink_sound {a b c e : Bounds} {x y u v : ℝ} {r : ℚ}
    (hx : Contains a x) (hy : Contains b y) (hu : Contains c u) (hv : Contains e v)
    (ball : (x-u)^2+(y-v)^2≤(r:ℝ)^2) : Contains (shrink a b c e r) x := by
  have nn : (0:ℝ)≤off b e:=by exact_mod_cast le_max_left (0:ℚ) _
  have bound:=pow_le_pow_left₀ nn (off_sound hy hv) 2
  rw [sq_abs] at bound
  have nonneg : 0≤r^2-(off b e)^2:=by
    exact_mod_cast (show (0:ℝ)≤(r:ℝ)^2-(off b e:ℝ)^2 by nlinarith only [ball,bound,sq_nonneg (x-u)])
  unfold shrink
  rw [ite_eq_right (not_lt.mpr nonneg)]
  split
  next chk =>
    obtain ⟨pos,safe⟩:=chk
    let d:=upperRoot (r^2-off b e^2)
    have dpos : (0:ℝ)≤d:=by exact_mod_cast pos
    have dsq : (r:ℝ)^2-(off b e:ℝ)^2≤(d:ℝ)^2:=by exact_mod_cast safe
    have near : |x-u|≤(d:ℝ):=by
      apply (sq_le_sq₀ (abs_nonneg _) dpos).mp
      rw [sq_abs]
      nlinarith only [ball,bound,dsq]
    apply intersect_sound hx
    change ((c.lo-d:ℚ):ℝ)≤x ∧ x≤((c.hi+d:ℚ):ℝ)
    push_cast
    have h:=abs_le.mp near
    constructor <;> linarith only [h.1,h.2,hu.1,hu.2]
  next => exact hx

def step (r : ℚ) (b c : Box) : Box :=
  let x:=shrink b.x b.y c.x c.y r
  ⟨x,shrink b.y x c.y c.x r⟩

theorem step_sound {r : ℚ} {b c : Box} {p q : Point}
    (hp : Has b p) (hq : Has c q) (ball : sqDist p q≤(r:ℝ)^2) : Has (step r b c) p := by
  have bx:=shrink_sound hp.1 hp.2 hq.1 hq.2 ball
  exact ⟨bx,shrink_sound hp.2 bx hq.2 hq.1 (by simpa only [add_comm,sqDist] using ball)⟩

def «repeat» (r : ℚ) (centers : List Box) (b : Box) : Nat → Box
  | 0 => b
  | n+1 => centers.foldl (step r) («repeat» r centers b n)

theorem fold_sound {r : ℚ} {cs : List Box} {p : Point}
    (fits : ∀ c∈cs,∃ q, Has c q ∧ sqDist p q≤(r:ℝ)^2) {b : Box} (hb : Has b p) :
    Has (cs.foldl (step r) b) p := by
  induction cs generalizing b with
  | nil => exact hb
  | cons c cs ih =>
    obtain ⟨q,hq,dist⟩:=fits c (List.mem_cons_self)
    exact ih (fun v h=>fits v (List.mem_cons_of_mem _ h)) (step_sound hb hq dist)

theorem repeat_sound {r : ℚ} {cs : List Box} {p : Point}
    (fits : ∀ c∈cs,∃ q, Has c q ∧ sqDist p q≤(r:ℝ)^2) {b : Box} (hb : Has b p) (n : Nat) :
    Has («repeat» r cs b n) p := by
  induction n with
  | zero => exact hb
  | succ n ih => exact fold_sound fits ih

def empty (p : Box) : Prop := p.x.hi<p.x.lo ∨ p.y.hi<p.y.lo
instance (p : Box) : Decidable (empty p) := by unfold empty;infer_instance

theorem occupied {b : Box} {p : Point} (h : Has b p) : ¬ empty b := by
  have hx : b.x.lo≤b.x.hi:=by exact_mod_cast h.1.1.trans h.1.2
  have hy : b.y.lo≤b.y.hi:=by exact_mod_cast h.2.1.trans h.2.2
  exact fun e=>e.elim (not_lt.mpr hx) (not_lt.mpr hy)

def farthest (p q : Box) : ℚ := (absUpper (subBounds p.x q.x))^2+(absUpper (subBounds p.y q.y))^2

theorem farthest_sound {b c : Box} {p q : Point} (hp : Has b p) (hq : Has c q) :
    sqDist p q≤(farthest b c:ℝ) :=
  (addBounds_contains (sq_contains (subBounds_contains hp.1 hq.1))
    (sq_contains (subBounds_contains hp.2 hq.2))).2

end DiskCovering.N30.Lower.B17.Ears.EarBox
