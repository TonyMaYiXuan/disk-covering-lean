module

public import DiskCovering.N30.Lower.B18.K9.Shell.Corners
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Unequal.Angular

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi B16.StarFaceGeometry Ears.TwoEars.Fan TwoEars.Fan

structure Band where
  lo : ℚ
  hi : ℚ
  sineLo : ℚ
  sineHi : ℚ
  cosHi : ℚ
  deriving Inhabited

def good (v : Band) : Bool :=
  let m:=mid v.lo v.hi
  let h:=half v.lo v.hi
  decide (v.lo≤v.hi ∧ |m|≤7 ∧ 0≤v.sineLo ∧ 0≤v.sineHi ∧ 0≤1+v.cosHi ∧
    v.sineLo≤loSin v.lo v.hi ∧ hiSin v.lo v.hi≤v.sineHi ∧
    min 1 ((Exact.Interval.RationalTrig.cosRadianBounds m).2+h)≤v.cosHi)

def radial (s t : Band) := if 0<s.sineLo then min 1 (t.sineHi/s.sineLo) else 1
def linear (q : ℚ) (s : Band) := max (q*s.lo) (q*s.hi)
def one (q : ℚ) (s t : Band) := (radial s t)^2*s.sineHi*(1+s.cosHi)+linear q s
def pair (q p : ℚ) (s t : Band) := one q s t+one p t s

noncomputable section

theorem range (s : Band) (ok : good s=true) {a : ℝ} (l : (s.lo:ℝ)≤a) (h : a≤(s.hi:ℝ))
    (sn : 0≤Real.sin a) : (s.sineLo:ℝ)≤Real.sin a ∧ Real.sin a≤(s.sineHi:ℝ) ∧ Real.cos a≤(s.cosHi:ℝ) := by
  obtain ⟨_,dom,_,_,_,sl,sh,ch⟩:=of_decide_eq_true ok
  obtain ⟨s0,s1⟩:=enclosure s.lo s.hi dom l h sn
  refine ⟨(show (s.sineLo:ℝ)≤(loSin s.lo s.hi:ℝ) by exact_mod_cast sl).trans s0,
    s1.trans (by exact_mod_cast sh),?_⟩
  have delta : |a-(mid s.lo s.hi:ℝ)|≤(half s.lo s.hi:ℝ):=by
    dsimp [mid,half];push_cast;rw [abs_le];constructor <;> linarith only [l,h]
  have deviation:=(abs_le.mp ((Real.abs_cos_sub_cos_le a (mid s.lo s.hi:ℝ)).trans delta)).2
  have cos:=(Exact.Interval.RationalTrig.cosRadian_enclosed _ dom).2
  have ceiling : min (1:ℝ) (((Exact.Interval.RationalTrig.cosRadianBounds (mid s.lo s.hi)).2:ℝ)+(half s.lo s.hi:ℝ))≤s.cosHi:=by exact_mod_cast ch
  exact (le_min (Real.cos_le_one _) (by linarith only [deviation,cos])).trans ceiling

theorem linear_bound (q : ℚ) (s : Band) {a : ℝ} (l : (s.lo:ℝ)≤a) (h : a≤(s.hi:ℝ)) :
    (q:ℝ)*a≤(linear q s:ℝ) := by
  simp only [linear,Rat.cast_max,Rat.cast_mul]
  by_cases sign : 0≤(q:ℝ)
  · exact (mul_le_mul_of_nonneg_left h sign).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left l (le_of_not_ge sign)).trans (le_max_left _ _)

theorem radius_bound (s t : Band) {R S a b : ℝ} (rs : R*Real.sin a=S*Real.sin b)
    (r0 : 0≤R) (r1 : R≤1) (s1 : S≤1) (b0 : 0≤Real.sin b)
    (sa : (s.sineLo:ℝ)≤Real.sin a) (tb : Real.sin b≤(t.sineHi:ℝ)) : R≤(radial s t:ℝ) := by
  by_cases h : 0<s.sineLo
  · have hR : 0<(s.sineLo:ℝ):=by exact_mod_cast h
    have capped:=mul_le_mul_of_nonneg_right s1 b0
    have floor:=mul_le_mul_of_nonneg_left sa r0
    rw [radial,ite_eq_left h,Rat.cast_min,Rat.cast_one,Rat.cast_div]
    exact le_min r1 ((le_div_iff₀ hR).mpr (by linarith only [floor,rs,capped,tb]))
  · simpa [radial,h] using r1

theorem bounded {R S a b A : ℝ} (q : ℚ) (s t : Band) (gs : good s=true) (gt : good t=true)
    (a0 : (s.lo:ℝ)≤a) (a1 : a≤(s.hi:ℝ)) (b0 : (t.lo:ℝ)≤b) (b1 : b≤(t.hi:ℝ))
    (sa : 0≤Real.sin a) (sb : 0≤Real.sin b) (r0 : 0≤R) (r1 : R≤1) (s1 : S≤1)
    (wire : R*Real.sin a=S*Real.sin b) (area : A≤R^2*Real.sin a*(1+Real.cos a)) :
    A+(q:ℝ)*a≤(one q s t:ℝ) := by
  obtain ⟨l,h,c⟩:=range s gs a0 a1 sa
  have b':=(range t gt b0 b1 sb).2.1
  have r':=radius_bound s t wire r0 r1 s1 sb l b'
  have prod:=mul_le_mul (pow_le_pow_left₀ r0 r' 2) h sa (sq_nonneg _)
  have positive:=mul_nonneg (sq_nonneg (radial s t : ℝ)) (sa.trans h)
  have lhs:=mul_le_mul prod (add_le_add_left c 1) (by linarith only [Real.neg_one_le_cos a]) positive
  have area' : A ≤ (radial s t : ℝ) ^ 2 * (s.sineHi : ℝ) * ((s.cosHi : ℝ) + 1) := by linarith only [area, lhs]
  exact (add_le_add area' (linear_bound q s a0 a1)).trans_eq (by unfold one; push_cast; ring)

theorem physical_face {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face)
    {x u v : Fin V.m} (xf : x∈f.val) (uf : u∈f.val) (vf : v∈f.val) (xu : x≠u) (xv : x≠v) (uv : u≠v) :
    ∃R : ℝ,0≤R ∧ R≤1 ∧ TwoEars.Fan.Zero.sideSq V v u=4*R^2*Real.sin (angleAt x f)^2 ∧
      area f upperRadius≤R^2*Real.sin (angleAt x f)*(1+Real.cos (angleAt x f)) := by
  obtain ⟨r,r0,r1,sum,ar,edge,_,_⟩:=TwoEars.Fan.Zero.circle_data V (V.rho_lt.trans radius_lt_upperRadius) f xf uf vf xu xv uv
  refine ⟨r,r0,r1,edge,?_⟩
  let A:=angleAt x f;let B:=angleAt u f;let C:=angleAt v f
  have eq : B+C=Real.pi-A:=by dsimp [A,B,C];linarith only [sum]
  have dc:=Real.cos_le_one (B-C)
  have plus:=Real.cos_add B C
  rw [eq,Real.cos_pi_sub] at plus
  rw [Real.cos_sub] at dc
  have half : 2*Real.sin B*Real.sin C≤1+Real.cos A:=by linarith only [dc,plus]
  have ap:=angle_domain xf
  have pa:=Real.sin_nonneg_of_nonneg_of_le_pi ap.1 ap.2
  have raw:=mul_le_mul_of_nonneg_left half (mul_nonneg (sq_nonneg r) pa)
  rw [ar];dsimp only [A,B,C] at raw;linarith only [raw]

/-- Price of both actual faces sharing the same two sites; circumradii are allowed to differ.
The shared side, measured in units of the N30 upper radius, enforces the radius transfer. -/
theorem shared {n : Nat} {V : RadialStrictVoronoiCover n radius} (f g : V.Face) {x y u v : Fin V.m}
    (xf : x∈f.val) (uf : u∈f.val) (vf : v∈f.val) (yg : y∈g.val) (ug : u∈g.val) (vg : v∈g.val)
    (xu : x≠u) (xv : x≠v) (yu : y≠u) (yv : y≠v) (uv : u≠v)
    (q p : ℚ) (s t : Band) (gs : good s=true) (gt : good t=true)
    (a0 : (s.lo:ℝ)≤angleAt x f) (a1 : angleAt x f≤(s.hi:ℝ))
    (b0 : (t.lo:ℝ)≤angleAt y g) (b1 : angleAt y g≤(t.hi:ℝ)) :
    area f upperRadius+(q:ℝ)*angleAt x f+(area g upperRadius+(p:ℝ)*angleAt y g)≤(pair q p s t:ℝ) := by
  obtain ⟨r,r0,r1,e1,fa⟩:=physical_face f xf uf vf xu xv uv
  obtain ⟨v',s0,s1,e2,ga⟩:=physical_face g yg ug vg yu yv uv
  have ax:=angle_domain xf;have ay:=angle_domain yg
  have pa:=Real.sin_nonneg_of_nonneg_of_le_pi ax.1 ax.2
  have pb:=Real.sin_nonneg_of_nonneg_of_le_pi ay.1 ay.2
  have wire : r*Real.sin (angleAt x f)=v'*Real.sin (angleAt y g):=by
    apply (sq_eq_sq₀ (mul_nonneg r0 pa) (mul_nonneg s0 pb)).mp
    rw [mul_pow,mul_pow];linarith only [e1,e2]
  exact (add_le_add (bounded q s t gs gt a0 a1 b0 b1 pa pb r0 r1 s1 wire fa)
    (bounded p t s gt gs b0 b1 a0 a1 pb pa s0 s1 r1 wire.symm ga)).trans_eq (by unfold pair; push_cast; rfl)

/-- A common angular price on all three named corners is exactly a multiple of pi.
The remaining two nonnegative and signed corner prices use the standard triangle kernel. -/
theorem triangle {n : Nat} {V : RadialStrictVoronoiCover n radius} (f : V.Face) {x y z : Fin V.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (q p w fee : ℚ) {depth : Nat} (positive : 0≤q-w)
    (checked : TwoEars.Fan.Zero.faceTree (q-w) (p-w) 0 0 fee depth true 0 3.1416 0 3.1416=true) :
    area f upperRadius+(q:ℝ)*angleAt x f+(p:ℝ)*angleAt y f+(w:ℝ)*angleAt z f≤(fee:ℝ)+w*Real.pi := by
  obtain ⟨r,r0,r1,sum,ar,_,_,_⟩:=TwoEars.Fan.Zero.circle_data V (V.rho_lt.trans radius_lt_upperRadius) f xf yf zf xy xz yz
  have ax:=angle_domain xf;have ay:=angle_domain yf;have az:=angle_domain zf
  have row:=TwoEars.Fan.Zero.supported (q-w) (p-w) 0 0 fee positive le_rfl le_rfl checked ax.1 ay.1 (by linarith only [sum,az.1])
  rw [show angleAt x f+angleAt y f=Real.pi-angleAt z f by linarith only [sum],Real.sin_pi_sub] at row
  have sr:=pow_le_pow_left₀ r0 r1 2
  have prod:=mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ax.1 ax.2)
    (Real.sin_nonneg_of_nonneg_of_le_pi ay.1 ay.2)) (Real.sin_nonneg_of_nonneg_of_le_pi az.1 az.2)
  have areaCap:=mul_le_mul_of_nonneg_right sr prod
  simp only [one_pow] at areaCap
  push_cast at row
  nlinarith only [ar,row,areaCap,congrArg (fun u : ℝ=>(w:ℝ)*u) sum]

end
end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice
