module

public import DiskCovering.N30.Lower.B18.TwoEarsZeroFace

@[expose] public section

namespace DiskCovering.N30.Lower.B16.K12.TwelveAreaPrice
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B18.TwoEars.Fan DiskCovering.N30.Lower.B16.StarFaceGeometry
noncomputable section

/-- Signed squared-edge prices use the original radius at every corner of
the same triangle, including the negative prices transferred to its neighbours. -/
structure Fee where
  a : ℚ
  b : ℚ
  x : ℚ
  y : ℚ
  z : ℚ
  cap : ℚ

def sqFee (k l h : ℚ) : ℚ :=
  if 0≤k then 4*k*(hiSin l h)^2 else 4*k*(loSin l h)^2

def leaf (f : Fee) (l h a b : ℚ) : Bool :=
  decide (3.141593<l+a ∨ (|mid l h|≤7 ∧ |mid a b|≤7 ∧ |mid (l+a) (h+b)|≤7 ∧
    2*hiSin l h*hiSin a b*hiSin (l+a) (h+b)+f.a*l+f.b*a+
      sqFee f.x l h+sqFee f.y a b+sqFee f.z (l+a) (h+b)≤f.cap))

def tree (f : Fee) : ℕ→Bool→ℚ→ℚ→ℚ→ℚ→Bool
  | 0,_,l,h,a,b=>leaf f l h a b
  | n+1,splitX,l,h,a,b=>if leaf f l h a b then true else if splitX then
      tree f n false l (mid l h) a b && tree f n false (mid l h) h a b
    else tree f n true l h a (mid a b) && tree f n true l h (mid a b) b

theorem sq_bound (k l h : ℚ) (s : ℝ) (nonneg : 0≤s)
    (lo : (loSin l h:ℝ)≤s) (hi : s≤(hiSin l h:ℝ)) :
    4*(k:ℝ)*s^2≤(sqFee k l h:ℝ) := by
  by_cases pos : 0≤k
  · rw [sqFee,ite_eq_left pos];push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg hi 2) (mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr pos))
  · rw [sqFee,ite_eq_right pos];push_cast
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _)) lo 2)
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Rat.cast_nonpos.mpr (le_of_not_ge pos)))

theorem angle_bound (f : Fee) (pa : f.a≤0) (pb : f.b≤0)
    (check : tree f 32 true 0 3.1416 0 3.1416=true)
    {x y : ℝ} (x0 : 0≤x) (y0 : 0≤y) (total : x+y≤Real.pi) :
    2*Real.sin x*Real.sin y*Real.sin (x+y)+(f.a:ℝ)*x+(f.b:ℝ)*y+
      4*(f.x:ℝ)*(Real.sin x)^2+4*(f.y:ℝ)*(Real.sin y)^2+4*(f.z:ℝ)*(Real.sin (x+y))^2≤(f.cap:ℝ) := by
  let goal:=2*Real.sin x*Real.sin y*Real.sin (x+y)+(f.a:ℝ)*x+(f.b:ℝ)*y+
      4*(f.x:ℝ)*(Real.sin x)^2+4*(f.y:ℝ)*(Real.sin y)^2+4*(f.z:ℝ)*(Real.sin (x+y))^2≤(f.cap:ℝ)
  have sx:=Real.sin_nonneg_of_nonneg_of_le_pi x0 (by linarith)
  have sy:=Real.sin_nonneg_of_nonneg_of_le_pi y0 (by linarith)
  have st:=Real.sin_nonneg_of_nonneg_of_le_pi (add_nonneg x0 y0) total
  have accept (l h a b : ℚ) (xl : (l:ℝ)≤x) (xh : x≤(h:ℝ)) (yl : (a:ℝ)≤y) (yh : y≤(b:ℝ))
      (ok : leaf f l h a b=true) : goal := by
    dsimp only [leaf] at ok
    rcases of_decide_eq_true ok with bad|⟨bx,by',bt,cost⟩
    · have e : (3.141593:ℝ)<(l:ℝ)+(a:ℝ):=by
        have h := Rat.cast_lt (K := ℝ).mpr bad
        push_cast [Rat.cast_ofScientific] at h; exact h
      linarith only [e,total,xl,yl,Real.pi_lt_d6]
    have X:=enclosure l h bx xl xh sx
    have Y:=enclosure a b by' yl yh sy
    have T:=enclosure (l+a) (h+b) bt (by push_cast;linarith only [xl,yl] : ((l+a:ℚ):ℝ)≤x+y)
      (by push_cast;linarith only [xh,yh] : x+y≤((h+b:ℚ):ℝ)) st
    have det:=mul_le_mul (mul_le_mul X.2 Y.2 sy (sx.trans X.2)) T.2 st (mul_nonneg (sx.trans X.2) (sy.trans Y.2))
    have C : 2*(hiSin l h:ℝ)*(hiSin a b:ℝ)*(hiSin (l+a) (h+b):ℝ)+(f.a:ℝ)*(l:ℝ)+(f.b:ℝ)*(a:ℝ)+
      (sqFee f.x l h:ℝ)+(sqFee f.y a b:ℝ)+(sqFee f.z (l+a) (h+b):ℝ)≤(f.cap:ℝ) := by exact_mod_cast cost
    dsimp only [goal]
    linarith only [det,C,sq_bound f.x l h _ sx X.1 X.2,sq_bound f.y a b _ sy Y.1 Y.2,
      sq_bound f.z (l+a) (h+b) _ st T.1 T.2,mul_le_mul_of_nonpos_left xl (Rat.cast_nonpos.mpr pa),
      mul_le_mul_of_nonpos_left yl (Rat.cast_nonpos.mpr pb)]
  have run (n : ℕ) (s : Bool) (l h a b : ℚ) (xl : (l:ℝ)≤x) (xh : x≤(h:ℝ))
      (yl : (a:ℝ)≤y) (yh : y≤(b:ℝ)) (ok : tree f n s l h a b=true) : goal := by
    induction n generalizing s l h a b with
    | zero=>exact accept _ _ _ _ xl xh yl yh ok
    | succ n ih=>
      by_cases yes : leaf f l h a b=true
      · exact accept _ _ _ _ xl xh yl yh yes
      cases s
      · simp only [tree,yes,ite_false,Bool.false_eq_true,Bool.and_eq_true] at ok
        rcases le_total y (mid a b:ℝ) with left|right
        · exact ih true _ _ _ _ xl xh yl left ok.1
        · exact ih true _ _ _ _ xl xh right yh ok.2
      · simp only [tree,yes,Bool.false_eq_true,ite_false,ite_true,Bool.and_eq_true] at ok
        rcases le_total x (mid l h:ℝ) with left|right
        · exact ih false _ _ _ _ xl left yl yh ok.1
        · exact ih false _ _ _ _ right xh yl yh ok.2
  exact run 32 true 0 3.1416 0 3.1416 (by simpa) (by norm_num;linarith only [total,y0,Real.pi_lt_d6])
    (by simpa) (by norm_num;linarith only [total,x0,Real.pi_lt_d6]) check

theorem physical {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius)
    (f : Fee) (pa : f.a≤0) (pb : f.b≤0) (pc : 0≤f.cap) (check : tree f 32 true 0 3.1416 0 3.1416=true)
    (g : D.Face) {x y z : Fin D.m} (gx : x∈g.val) (gy : y∈g.val) (gz : z∈g.val)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area g upperRadius+(f.a:ℝ)*angleAt x g+(f.b:ℝ)*angleAt y g+
      (f.x:ℝ)*B18.TwoEars.Fan.Zero.sideSq D z y+(f.y:ℝ)*B18.TwoEars.Fan.Zero.sideSq D x z+(f.z:ℝ)*B18.TwoEars.Fan.Zero.sideSq D y x≤(f.cap:ℝ) := by
  obtain ⟨r,r0,r1,total,ar,zy,xz',yx⟩:=B18.TwoEars.Fan.Zero.circle_data D hU g gx gy gz xy xz yz
  have X:=angle_domain gx;have Y:=angle_domain gy;have Z:=angle_domain gz
  have cap:=angle_bound f pa pb check X.1 Y.1 (by linarith only [total,Z.1])
  rw [show angleAt x g+angleAt y g=Real.pi-angleAt z g by linarith only [total],Real.sin_pi_sub] at cap
  have small : (f.a:ℝ)*angleAt x g+(f.b:ℝ)*angleAt y g≤(f.cap:ℝ) :=
    (add_nonpos (mul_nonpos_of_nonpos_of_nonneg (Rat.cast_nonpos.mpr pa) X.1)
      (mul_nonpos_of_nonpos_of_nonneg (Rat.cast_nonpos.mpr pb) Y.1)).trans (Rat.cast_nonneg.mpr pc)
  have rr : r^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ r0 r1 2
  rw [ar,zy,xz',yx]
  linarith only [mul_le_mul_of_nonneg_left small (sub_nonneg.mpr rr),mul_le_mul_of_nonneg_left cap (sq_nonneg r)]

end
end DiskCovering.N30.Lower.B16.K12.TwelveAreaPrice
