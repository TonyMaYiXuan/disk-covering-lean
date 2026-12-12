module

public import DiskCovering.N30.Lower.B17.Ears.EarContraction

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.EarLens
open Root (radius)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.B17.Ears.EarBox DiskCovering.N30.Lower.B17.Ears.EarContraction Exact.Interval

structure Frame where
  cosine : ℝ
  sine : ℝ
  X : Point
  O : Point
  Y : Point
  W : Point
  A : Point
  B : Point
  r : ℝ
  s : ℝ
  r0 : 0≤r
  s0 : 0≤s
  small : s≤r
  sine0 : 0≤sine
  outer_left : sqDist (cosine,-sine) X≤r^2
  outer_right : sqDist (cosine,sine) Y≤r^2
  a_rod : sqDist A O≤r^2
  b_rod : sqDist B O≤r^2
  x_face : sqDist W X=s^2
  o_face : sqDist W O=s^2
  y_face : sqDist W Y=s^2
  a_bisects : sqDist A X=sqDist A O
  b_bisects : sqDist B Y=sqDist B O
  distinct_left : X≠O
  distinct_right : Y≠O
  wall : sqNorm O≤1-r^2

theorem slen (p q : Point) : length (vsub p q)^2=sqDist p q := by rw [length_sq];rfl

theorem symmetric (p q : Point) : sqDist p q=sqDist q p := by unfold sqDist;ring

theorem within {p q : Point} {t : ℝ} (positive : 0≤t) (rod : sqDist p q≤t^2) :
    length (vsub p q)≤t := by
  apply (sq_le_sq₀ (length_nonneg _) positive).mp
  rw [slen];exact rod

namespace Frame

theorem outer_distance (F : Frame) (e : Bool) :
    sqDist (F.cosine,if e then F.sine else -F.sine) F.W≤(F.r+F.s)^2 := by
  let p:Point:=(F.cosine,if e then F.sine else -F.sine)
  let v:=if e then F.Y else F.X
  have one : sqDist p v≤F.r^2:=by cases e <;> first | exact F.outer_left | exact F.outer_right
  have two : sqDist v F.W=F.s^2:=by
    rw [symmetric]
    cases e <;> first | exact F.x_face | exact F.y_face
  have h:=(length_vsub_triangle p v F.W).trans (add_le_add (within F.r0 one) (within F.s0 two.le))
  change sqDist p F.W≤_
  rw [←slen p F.W];exact pow_le_pow_left₀ (length_nonneg _) h 2

theorem coordinates (F : Frame) :
    (F.W.1-F.cosine)^2+F.sine^2≤(F.r+F.s)^2 ∧
    |F.W.2|+F.sine≤F.r+F.s := by
  have p:=F.outer_distance true
  have m:=F.outer_distance false
  simp only [ite_true,Bool.false_eq_true,ite_false,sqDist] at p m
  have pos:=add_nonneg F.r0 F.s0
  constructor
  · nlinarith only [p,m,sq_nonneg F.W.2]
  · rcases le_total F.W.2 0 with neg|nonneg
    · rw [abs_of_nonpos neg]
      apply (sq_le_sq₀ (by linarith only [neg,F.sine0]) pos).mp
      nlinarith only [p,sq_nonneg (F.cosine-F.W.1)]
    · rw [abs_of_nonneg nonneg]
      apply (sq_le_sq₀ (add_nonneg nonneg F.sine0) pos).mp
      nlinarith only [m,sq_nonneg (F.cosine-F.W.1)]

end Frame

def squareRootOK (q u : ℚ) : Prop := 0≤u ∧ q≤u^2

def wallUp (b : ℚ) := upperRoot (1-b^2/4)
def widthUp (r b : ℚ) := upperRoot (4*r^2-b^2)

def fitsNumbers (r b : ℚ) : Prop :=
  0≤b ∧ squareRootOK (1-b^2/4) (wallUp b) ∧ squareRootOK (4*r^2-b^2) (widthUp r b)
instance (r b : ℚ) : Decidable (fitsNumbers r b) := by unfold fitsNumbers squareRootOK;infer_instance

def root (c : Bounds) (r b : ℚ) : Box :=
  ⟨⟨c.lo-widthUp r b,c.hi+widthUp r b⟩,⟨-(2*r-b),2*r-b⟩⟩

noncomputable def realize (F : Frame) (D : Domain) (c : Bounds)
    (upper : F.r≤(D.radius:ℝ)) (low : (D.sine:ℝ)≤F.sine)
    (agree : D.wall=wallUp D.sine) (ok : fitsNumbers D.radius D.sine)
    (axis : Contains c F.cosine) (left : Has D.left (F.cosine,-F.sine))
    (right : Has D.right (F.cosine,F.sine)) (a : Has D.a F.A) (b : Has D.b F.B) :
    PProd (Has (root c D.radius D.sine) F.W) (Realizes D F.O F.W) := by
  obtain ⟨bnn,⟨wn,ws⟩,⟨dn,ds⟩⟩:=ok
  obtain ⟨hx,hy⟩:=F.coordinates
  have sr : F.sine≤F.r+F.s:=by linarith only [hy,abs_nonneg F.W.2]
  have pos : 0≤(D.sine:ℝ):=by exact_mod_cast bnn
  have lsq:=pow_le_pow_left₀ pos low 2
  have finite : F.r+F.s≤2*(D.radius:ℝ):=by linarith only [F.small,upper]
  have rsq:=pow_le_pow_left₀ (add_nonneg F.r0 F.s0) finite 2
  have dp : (0:ℝ)≤widthUp D.radius D.sine:=by exact_mod_cast dn
  have dsR : 4*(D.radius:ℝ)^2-(D.sine:ℝ)^2≤(widthUp D.radius D.sine:ℝ)^2:=by exact_mod_cast ds
  have xw : |F.W.1-F.cosine|≤(widthUp D.radius D.sine:ℝ):=by
    apply (sq_le_sq₀ (abs_nonneg _) dp).mp;rw [sq_abs]
    nlinarith only [lsq,rsq,hx,dsR]
  have yw:=abs_le.mp (show |F.W.2|≤2*(D.radius:ℝ)-(D.sine:ℝ) by linarith only [hy,low,finite])
  have xw':=abs_le.mp xw
  have rods:=pow_le_pow_left₀ F.r0 upper 2
  have srod:=pow_le_pow_left₀ F.s0 F.small 2
  have lower (h : D.radius<D.sine) : ((D.sine-D.radius:ℚ):ℝ)^2≤sqDist F.O F.W := by
    rw [symmetric,F.o_face]
    have ge : 0≤((D.sine-D.radius:ℚ):ℝ):=by exact_mod_cast sub_nonneg.mpr h.le
    apply pow_le_pow_left₀ ge
    push_cast
    linarith only [low,sr,upper]
  have rad : sqNorm F.O≤(D.wall:ℝ)^2:=by
    rw [agree]
    have h : (D.sine:ℝ)≤2*F.r:=by linarith only [low,sr,F.small]
    have sq:=pow_le_pow_left₀ pos h 2
    have w : 1-(D.sine:ℝ)^2/4≤(wallUp D.sine:ℝ)^2:=by exact_mod_cast ws
    nlinarith only [w,sq,F.wall]
  constructor
  · unfold Has root Contains
    push_cast
    exact ⟨⟨by linarith only [axis.1,xw'.1],by linarith only [axis.2,xw'.2]⟩,yw⟩
  · refine ⟨_,_,_,_,left,right,a,b,(by rw [symmetric];exact F.a_rod.trans rods),
      (by rw [symmetric];exact F.b_rod.trans rods),(by rw [symmetric,F.o_face];exact srod.trans rods),
      rad,(by rw [agree];exact wn),lower,?_,?_⟩
    · intro nz
      have flip:=DiskCovering.N30.Lower.B17.Ears.EarMirror.exchanges F.A F.W F.X F.O nz F.distinct_left F.a_bisects (F.x_face.trans F.o_face.symm)
      rw [←flip,DiskCovering.N30.Lower.B17.Ears.EarMirror.preserves _ _ _ _ nz,symmetric]
      exact F.outer_left.trans rods
    · intro nz
      have flip:=DiskCovering.N30.Lower.B17.Ears.EarMirror.exchanges F.B F.W F.Y F.O nz F.distinct_right F.b_bisects (F.y_face.trans F.o_face.symm)
      rw [←flip,DiskCovering.N30.Lower.B17.Ears.EarMirror.preserves _ _ _ _ nz,symmetric]
      exact F.outer_right.trans rods

end DiskCovering.N30.Lower.B17.Ears.EarLens
