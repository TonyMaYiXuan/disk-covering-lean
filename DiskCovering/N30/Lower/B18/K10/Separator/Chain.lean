module

public import DiskCovering.N30.Lower.B18.Caps.Quad.Square

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (cross dot sqNorm vsub)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi B16.StarFaceGeometry B16.TwoFiveStars
noncomputable section

def bend (u : ℝ) (w : Point) : Point:=(w.1+u*w.2,w.2-u*w.1)
def cut (a p s t b : Point) : ℝ:=(cross a p+cross p s+cross s t+cross t b-cross a b)/2
def charge (u : ℝ):ℝ:=(1-6*u^2+u^4)/(16*u*(1-u^2))

private theorem square (u d : ℝ) (pos : 0<d) (x y : Point) :
    0≤d*sqNorm x-2*dot x (bend u y)+(1+u^2)/d*sqNorm y:=by
  refine nonneg_of_mul_nonneg_right (show 0≤d*(d*sqNorm x-2*dot x (bend u y)+(1+u^2)/d*sqNorm y) from ?_) pos
  rw [show d*(d*sqNorm x-2*dot x (bend u y)+(1+u^2)/d*sqNorm y)=
    (d*x.1-(bend u y).1)^2+(d*x.2-(bend u y).2)^2 from by
      dsimp [bend,sqNorm,dot];field_simp [pos.ne'];ring]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The four true cut rods admit either orientation. Each of the three
squares is completed with the actual endpoint chord still present. -/
theorem directed (a p s t b : Point) {u : ℝ} (pos : 0<u) (hi : u^2<1) :
    cut a p s t b≤(sqDist a p+sqDist p s+sqDist s t+sqDist t b)/(4*u)-
      charge u*sqDist a b:=by
  let x:=vsub p a
  let y:=vsub s a
  let z:=vsub t a
  let w:=vsub b a
  let c:=(3-u^2)/2
  let d:=4*(1-u^2)/(3-u^2)
  have h1:0<1-u^2:=by linarith only [hi]
  have h3:0<3-u^2:=by linarith only [hi]
  have hc:0<c:=div_pos h3 (by norm_num)
  have hd:0<d:=div_pos (mul_pos (by norm_num) h1) h3
  have p1:=square u 2 (by norm_num) x y
  have p2:=square u c hc y z
  have p3:=square u d hd z w
  have first:(1+u^2)/2*sqNorm y+c*sqNorm y=2*sqNorm y:=by dsimp [c];ring
  have second:(1+u^2)/c*sqNorm z+d*sqNorm z=2*sqNorm z:=by
    dsimp [c,d];field_simp [h3.ne'];ring
  have last:(1+u^2)/d*sqNorm w+4*u*(charge u*sqNorm w)=sqNorm w:=by
    dsimp [d,charge];field_simp [h1.ne',h3.ne',pos.ne'];ring
  have endpoint:sqNorm w=sqDist a b:=by dsimp [w,vsub,sqNorm,sqDist];ring
  have identity :
      sqDist a p+sqDist p s+sqDist s t+sqDist t b-4*u*cut a p s t b=
      2*sqNorm x+2*sqNorm y+2*sqNorm z+sqNorm w-
        2*dot x (bend u y)-2*dot y (bend u z)-2*dot z (bend u w):=by
    dsimp [x,y,z,w,bend,cut,sqNorm,sqDist,dot,vsub,cross];ring
  apply (mul_le_mul_iff_right₀ (show 0<4*u by positivity)).mp
  rw [mul_sub,mul_div_cancel₀ _ (show 4*u≠0 by positivity),←endpoint]
  linarith only [identity,p1,p2,p3,first,second,last]

theorem envelope (a p s t b : Point) {u : ℝ} (pos : 0<u) (hi : u^2<1) :
    |cut a p s t b|≤(sqDist a p+sqDist p s+sqDist s t+sqDist t b)/(4*u)-charge u*sqDist a b:=by
  apply abs_le.mpr
  refine ⟨?_,directed a p s t b pos hi⟩
  have reverse:=directed b t s p a pos hi
  rw [show cut b t s p a= -cut a p s t b by dsimp [cut,cross];ring,
    sqDist_swap b t,sqDist_swap t s,sqDist_swap s p,sqDist_swap p a,sqDist_swap b a] at reverse
  rw [show sqDist t b + sqDist s t + sqDist p s + sqDist a p =
    sqDist a p + sqDist p s + sqDist s t + sqDist t b by ring] at reverse
  linarith only [reverse]

variable {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- Each cut edge charges one half of an actually adjacent exterior face. A face
may be used twice along consecutive cut rods; that spends exactly one face deficit. -/
theorem half_edge (f : D.Face) {a b : Fin D.m} (ne : a≠b) (ha : a∈f.val) (hb : b∈f.val)
    (u gain : ℚ) (pos : 0<u) (allow : 1/2+(1/4)*u/(4+u)+gain≤1299038/2000000) :
    sqDist (D.center a) (D.center b)/(4*(u:ℝ))-D.rho^2*(tax D.rho f)/2≤
      (1/(u:ℝ)-(gain:ℝ))*D.rho^2:=by
  have price:=Caps.Quad.B18Actual.QuadSquare.face_charge D f ne ha hb pos (by norm_num : (0:ℚ)<1/2)
  norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at price
  have limit : 1/2+(1/4:ℝ)*u/(4+u)+gain≤1299038/2000000:=by
    have lifted := (Rat.cast_le (K := ℝ)).mpr allow
    push_cast at lifted
    exact lifted
  have bound : 1/2+(1/2:ℝ)^2*u/(4+2*(1/2)*u)+gain≤maximumArea/2:=by
    rw [show 4+2*(1/2:ℝ)*u=4+u by ring,show (1/2:ℝ)^2=1/4 by norm_num]
    linarith only [limit,maximum_lower]
  have fee:=mul_le_mul_of_nonneg_right bound (sq_nonneg D.rho)
  unfold tax
  linarith only [price,fee]

def tick (i : Nat):ℚ:=((i:ℚ)+1)/100

private theorem tick_allowed {n : Nat} (gain : ℚ)
    (bound : 1/2+(1/4)*((n:ℚ)/100)/(4+(n:ℚ)/100)+gain≤1299038/2000000)
    (i : Fin n) : 0<tick i.val ∧
      1/2+(1/4)*tick i.val/(4+tick i.val)+gain≤1299038/2000000 := by
  have pos : 0 < tick i.val := by unfold tick; positivity
  have hi : tick i.val ≤ (n:ℚ)/100 := by
    unfold tick
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (show i.val + 1 ≤ n from i.isLt)) (by norm_num)
  have increased : (1/4)*tick i.val/(4+tick i.val) ≤ (1/4)*((n:ℚ)/100)/(4+(n:ℚ)/100) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hi]
  exact ⟨pos, (add_le_add (add_le_add (le_refl (1/2 : ℚ)) increased) (le_refl gain)).trans bound⟩

theorem three_ticks : ∀i : Fin 57,0<tick i.val ∧
    1/2+(1/4)*tick i.val/(4+tick i.val)+7/60≤1299038/2000000:=
  tick_allowed (7/60) (by norm_num)
theorem four_ticks : ∀i : Fin 41,0<tick i.val ∧
    1/2+(1/4)*tick i.val/(4+tick i.val)+1/8≤1299038/2000000:=
  tick_allowed (1/8) (by norm_num)

theorem three_credit (f : D.Face) {a b : Fin D.m} (ne : a≠b) (ha : a∈f.val) (hb : b∈f.val)
    (k : Fin 57) : sqDist (D.center a) (D.center b)/(4*(tick k.val:ℝ))-D.rho^2*tax D.rho f/2≤
      (1/(tick k.val:ℝ)-7/60)*D.rho^2:=by
  simpa using half_edge D f ne ha hb (tick k.val) (7/60) (three_ticks k).1 (three_ticks k).2

theorem four_credit (f : D.Face) {a b : Fin D.m} (ne : a≠b) (ha : a∈f.val) (hb : b∈f.val)
    (k : Fin 41) : sqDist (D.center a) (D.center b)/(4*(tick k.val:ℝ))-D.rho^2*tax D.rho f/2≤
      (1/(tick k.val:ℝ)-1/8)*D.rho^2:=by
  simpa using half_edge D f ne ha hb (tick k.val) (1/8) (four_ticks k).1 (four_ticks k).2

end
end DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain
