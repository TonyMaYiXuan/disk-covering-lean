module

public import DiskCovering.N29.Lower.B17.K10.Twin.Fan
public import DiskCovering.N29.Lower.B17.K10.RatioRows

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (far ratio testR)
open Geometry.Basic (cross dot length length_nonneg length_sq sqDist_pos sqNorm vsub)
open K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord

structure Box where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving Inhabited, DecidableEq

def Box.addOne (z : Box) : Box:=⟨z.a+1,z.b+1,z.c,z.d⟩
def Box.contains (z : Box) (v : Point) := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.InRectangle (z.a:ℝ) (z.b:ℝ) (z.c:ℝ) (z.d:ℝ) v
def floorSq (a b : ℚ) := (max (max 0 a) (-b))^2
def Box.floor (z : Box) := floorSq z.a z.b+floorSq z.c z.d
def Box.slope (z : Box) (u v : ℚ) := u*(if 0≤u then z.b else z.a)+v*(if 0≤v then z.d else z.c)

structure Ticket where
  code : Nat
  bounds : Box
  upper : ℚ
  u : ℚ
  v : ℚ
  deriving Inhabited

def outside (z : Box) (u v t : ℚ) : Prop :=
  1-testR^2 < z.floor*t^2-2*testR*z.slope u v*t

instance (z : Box) (u v t : ℚ) : Decidable (outside z u v t) := by
  unfold outside
  infer_instance

def base : Box:=⟨-1/2,24/25,-24/25,24/25⟩
def split (b : Box) (right : Bool) : Box:=
  if b.d-b.c≤b.b-b.a then
    if right then {b with a:=(b.a+b.b)/2} else {b with b:=(b.a+b.b)/2}
  else if right then {b with c:=(b.c+b.d)/2} else {b with d:=(b.c+b.d)/2}
def boxAt : Nat → Nat → Box
  | 0,_=>base
  | n+1,k=>if k≤1 then base else split (boxAt n (k/2)) (decide (k%2=1))

def Ticket.valid (s : Ticket) : Bool:=
  decide (s.bounds=boxAt 20 s.code ∧ 0<s.upper ∧ (s.upper=2 ∨
    (s.u^2+s.v^2=1 ∧ outside s.bounds s.u s.v s.upper ∧ outside s.bounds.addOne s.u s.v s.upper)))

noncomputable section
theorem floor_le (a b : ℚ) (x : ℝ) (ha : (a:ℝ)≤x) (hb : x≤(b:ℝ)) : (floorSq a b:ℝ)≤x^2:=by
  have low : (max (max 0 a) (-b):ℝ)≤|x|:=by
    exact max_le (max_le (abs_nonneg _) (ha.trans (le_abs_self x))) ((neg_le_neg hb).trans (neg_le_abs x))
  have non : (0:ℝ)≤(max (max 0 a) (-b):ℝ):=by exact (le_max_left _ _).trans (le_max_left _ _)
  have h:=pow_le_pow_left₀ non low 2
  simpa only [floorSq, Rat.cast_pow, Rat.cast_max, Rat.cast_zero, Rat.cast_neg, sq_abs] using h

theorem Box.wallet (z : Box) {s : Point} (h : z.contains s) (u v : ℚ) :
    (z.floor:ℝ)≤s.1^2+s.2^2 ∧ (u:ℝ)*s.1+(v:ℝ)*s.2≤(z.slope u v:ℝ) := by
  obtain ⟨a,b,c,d⟩:=h
  have component (a b w : ℚ) (t : ℝ) (left : (a:ℝ)≤t) (right : t≤(b:ℝ)) :
      (w:ℝ)*t≤(w*(if 0≤w then b else a):ℚ):=by
    by_cases pos:0≤w
    · simpa [pos] using mul_le_mul_of_nonneg_left right (show (0:ℝ)≤w by exact_mod_cast pos)
    · simpa [pos] using mul_le_mul_of_nonpos_left left (show (w:ℝ)≤0 by exact_mod_cast le_of_not_ge pos)
  exact ⟨by simpa [Box.floor] using add_le_add (floor_le _ _ _ a b) (floor_le _ _ _ c d),
    by simpa [Box.slope] using add_le_add (component _ _ u _ a b) (component _ _ v _ c d)⟩

def chart (e s : Point) : Point:=(e.1*s.1-e.2*s.2,e.2*s.1+e.1*s.2)
theorem represent (X e : Point) (pos : 0<length e) : chart e (ratio X e)=X:=by
  have non : sqNorm e≠0:=by rw [←length_sq];exact (sq_pos_of_pos pos).ne'
  apply Prod.ext <;> dsimp [chart,ratio,dot,cross] <;> field_simp [non] <;> dsimp [sqNorm] <;> ring

theorem far_representation (X Y : Point) (e : Point) (de : e=vsub Y X) (t : Point) (eq : chart e t=X) :
    chart e (t.1+1,t.2)=Y:=by
  have one:=congrArg Prod.fst eq
  have two:=congrArg Prod.snd eq
  subst e;apply Prod.ext <;> dsimp [chart,vsub] at * <;> linarith

theorem distance (e t : Point) (R u v : ℝ) (h : 0<length e) (unit : u^2+v^2=1) :
    sqDist (chart e (R/length e*u,R/length e*v)) (chart e t)=
      R^2+length e^2*(t.1^2+t.2^2)-2*R*length e*(u*t.1+v*t.2):=by
  have xy : ∀ a b : Point,sqDist (chart e a) (chart e b)=sqNorm e*((a.1-b.1)^2+(a.2-b.2)^2):=by
    intro a b;dsimp [sqDist,chart,sqNorm];ring
  rw [xy,←length_sq e]
  dsimp only
  calc
    _=R^2*(u^2+v^2)+length e^2*(t.1^2+t.2^2)-2*R*length e*(u*t.1+v*t.2):=by
      field_simp [h.ne']
      ring
    _=_:=by rw [unit,mul_one]

theorem point_radius (e : Point) (R u v : ℝ) (h : 0<length e) (non : 0≤R) (unit : u^2+v^2=1) :
    length (chart e (R/length e*u,R/length e*v))=R :=by
  have dim:=distance e (0,0) R u v h unit
  have id (w : Point) : sqDist w (chart e (0,0))=sqNorm w:=by simp [sqDist,sqNorm,chart]
  rw [id,←length_sq] at dim
  dsimp at dim
  nlinarith only [dim,length_nonneg (chart e (R/length e*u,R/length e*v)),non]

theorem monotone_outside {A b x t c : ℝ} (non : 0≤A) (start : 0<t) (positive : 0≤c)
    (atStart : c<A*t^2-b*t) (above : t≤x) : c<A*x^2-b*x := by
  have gradient : 0<A*t-b:=(pos_of_mul_pos_right
    (show 0<t*(A*t-b) by nlinarith only [atStart,positive]) start.le)
  have slope : 0≤A*x+(A*t-b):=add_nonneg (mul_nonneg non (start.le.trans above)) gradient.le
  nlinarith only [atStart,mul_nonneg (sub_nonneg.mpr above) slope]

theorem cap {X Y : Point} (s : Ticket) (accepted : s.valid=true) (near : X≠Y)
    (leg : length (vsub Y X)≤2)
    (covered : ∀ p : Point,length p≤(testR:ℝ) → sqDist p X<1 ∨ sqDist p Y<1)
    (actual : s.bounds.contains (ratio X (vsub Y X))) : length (vsub Y X)≤(s.upper:ℝ) :=by
  obtain ⟨_,upos,byEdge|⟨unit,close,far⟩⟩:=of_decide_eq_true accepted
  · simpa [byEdge] using leg
  let e:=vsub Y X
  let t:=ratio X e
  let w:=chart e ((testR:ℝ)/length e*s.u,(testR:ℝ)/length e*s.v)
  have ep : 0<length e:=Real.sqrt_pos.mpr (sqDist_pos near.symm)
  have range : (0:ℝ)<testR ∧ (testR:ℝ)<1:=by norm_num [testR,B18.Classification.Eighteen.Chord.q]
  have unitR : (s.u:ℝ)^2+(s.v:ℝ)^2=1:=by exact_mod_cast unit
  have rad : length w=(testR:ℝ):=point_radius _ _ _ _ ep range.1.le unitR
  have source:=covered w rad.le
  have x:=represent X e ep
  have y:=far_representation X Y e rfl t x
  have possible {z : Box} {v : Point} (hv : z.contains v) (price : outside z s.u s.v s.upper)
      (hit : sqDist w (chart e v)<1) : length e≤(s.upper:ℝ):=by
    by_contra! large
    have up : (0:ℝ)<s.upper:=by exact_mod_cast upos
    have room : (0:ℝ)≤1-(testR:ℝ)^2:=by nlinarith only [range.1,range.2,mul_nonneg (sub_nonneg.mpr range.2.le) (add_nonneg (show (0:ℝ)≤1 by norm_num) range.1.le)]
    have bound : 1-(testR:ℝ)^2<(z.floor:ℝ)*(s.upper:ℝ)^2-(2*(testR:ℝ)*(z.slope s.u s.v:ℝ))*(s.upper:ℝ):=by
      exact_mod_cast price
    have f : (0:ℝ)≤z.floor:=by dsimp [Box.floor,floorSq];positivity
    have aboveBound :=monotone_outside f up room bound large.le
    have ⟨sq,projection⟩:=z.wallet hv s.u s.v
    have norm:=mul_le_mul_of_nonneg_right sq (sq_nonneg (length e))
    have nonneg : (0 : ℝ) ≤ 2 * (testR : ℝ) * length e :=
      mul_nonneg (mul_nonneg (by norm_num) range.1.le) ep.le
    have cost := mul_le_mul_of_nonneg_left projection nonneg
    change sqDist (chart e ((testR:ℝ)/length e*s.u,(testR:ℝ)/length e*s.v)) (chart e v)<1 at hit
    rw [distance _ _ _ _ _ ep unitR] at hit
    nlinarith only [aboveBound,cost,norm,hit]
  rcases source with a|b
  · rw [←x] at a;exact possible actual close a
  · have translated : s.bounds.addOne.contains (t.1+1,t.2):=by
      obtain ⟨a,b,c,d⟩:=actual
      dsimp only [Box.addOne,Box.contains,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.InRectangle]
      push_cast
      exact ⟨by linarith only [a],by linarith only [b],c,d⟩
    rw [←y] at b;exact possible translated far b
end
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray
