module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansDomains

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (gram)
open Geometry.Basic (cross dot length length_nonneg length_sq vsub)
open Geometry.Radial (sqDist_swap)
open DiskCovering.Exact.Interval DiskCovering.N29.Lower.B17.B17Unit22 Fan.B17Unit22.FanFine Fan.B17Unit22.FanOrdinary DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot B17Unit22.OrdinaryFoot

def sideBound (t:Leaf) (A:Bounds):ℚ:=(4-dLow t)*A.hi^2
def impossible (t:Leaf) (A:Bounds):Bool:=decide (0<slack t ∧ sideBound t A<(slack t)^2)
def normTest (t:Leaf) (A:Bounds) (k:Nat):Bool:=decide
  (0<slack t ∧ sideBound t A*((ray k).sin.hi)^2≤(slack t)^2)
def normIndex (t:Leaf) (A:Bounds):Nat:=
  let f:=normTest t A;let k:=bisect f 8 0 255
  if k<256 ∧ f k=true then k else 0

theorem angle_height {a b:Point} (F:Frame a b) (ab:0<cross a b):
    ∃ h c:ℝ,0<h ∧ 0≤c ∧ (2*c)^2=4-sqDist a b ∧
      (q:ℝ)^2-1-dot a b≤2*c*h ∧
      h=length a*Real.sin (corner a b (0,0)) ∧ h=length b*Real.sin (corner b a (0,0)):=by
  obtain ⟨s,c,h,sp,_,cp,c2,hp,_,dist,area,low,_⟩:=F.data
  have ns:=Geometry.Basic.VectorAngle.lengths_pos_of_cross_pos ab
  have left:= (polar a b ns.1).2
  have right:=(polar b a ns.2).2
  let L:=length (vsub b a)
  have leg:L=2*s:=(sq_eq_sq₀ (length_nonneg _) (by positivity)).mp (by rw [show L^2=sqDist b a from length_sq _,sqDist_swap,←dist];ring)
  have rev:length (vsub a b)=2*s:=(sq_eq_sq₀ (length_nonneg _) (by positivity)).mp (by rw [show length (vsub a b)^2=sqDist a b from length_sq _,←dist];ring)
  have sine:=Geometry.Basic.VectorAngle.cross_eq_of_nonneg ab.le
  rw [Geometry.Basic.VectorAngle.angle_symm b a] at right
  change L*Real.sin _=_ at left
  rw [leg] at left;rw [rev] at right
  refine ⟨h,c,hp,cp,by linarith only [c2,dist],by linarith only [low],?_,?_⟩
  · apply mul_left_cancel₀ (show 2*s≠0 by positivity);nlinarith only [area,sine,congrArg (fun v:ℝ=>length a*v) left]
  · apply mul_left_cancel₀ (show 2*s≠0 by positivity);nlinarith only [area,sine,congrArg (fun v:ℝ=>length b*v) right]

theorem altitude {t:Leaf} {a b:Point} (P:Domain t a b) (F:Frame a b) (ab:0<cross a b)
    (v u w:ℝ) (A:Bounds) (same:Contains A v) (vp:0≤v)
    (height:∀h _c:ℝ,h=length a*Real.sin (corner a b (0,0))→h=length b*Real.sin (corner b a (0,0))→h=v*Real.sin u)
    (ww:w=(slack t:ℝ)) (wp:0<w):w^2≤(sideBound t A:ℝ)*(Real.sin u)^2:=by
  obtain ⟨h,c,hp,cp,cc,low,hl,hr⟩:=angle_height F ab
  have B:=boxes P
  have j:w≤2*c*h:=by dsimp [slack] at ww;push_cast at ww;linarith only [ww,low,B.gram]
  have cbound:(2*c)^2≤4-(dLow t:ℝ):=by linarith only [cc,B.distLo]
  have f:=pow_le_pow_left₀ wp.le j 2
  have sq:=pow_le_pow_left₀ vp same.2 2
  rw [height h c hl hr] at f
  have bounds:=mul_le_mul cbound sq (sq_nonneg v) ((sq_nonneg _).trans cbound)
  dsimp only [sideBound];push_cast
  nlinarith only [f,mul_le_mul_of_nonneg_right bounds (sq_nonneg (Real.sin u))]

theorem normal_angle {t:Leaf} {A:Bounds} {u:ℝ} (scope:u∈Set.Icc (0:ℝ) Real.pi)
    (pos:0<(slack t:ℝ)→(slack t:ℝ)^2≤(sideBound t A:ℝ)*(Real.sin u)^2):
    impossible t A=false ∧ Real.pi*((normIndex t A:ℝ)/512)≤u:=by
  have feasible (wp:0<(slack t:ℝ)):(slack t:ℝ)^2≤(sideBound t A:ℝ):=by
    have p:=pos wp
    have sn:=Real.sin_nonneg_of_nonneg_of_le_pi scope.1 scope.2
    have bound:(Real.sin u)^2≤1:=by simpa using pow_le_pow_left₀ sn (Real.sin_le_one u) 2
    have positive:0<(sideBound t A:ℝ):=pos_of_mul_pos_left ((sq_pos_of_pos wp).trans_le p) (sq_nonneg _)
    nlinarith only [p,mul_le_mul_of_nonneg_left bound positive.le]
  constructor
  · apply Bool.eq_false_iff.mpr;intro yes
    obtain ⟨p,k⟩:=of_decide_eq_true yes
    have v:(sideBound t A:ℝ)<(slack t:ℝ)^2:=by exact_mod_cast k
    exact (not_lt_of_ge (feasible (by exact_mod_cast p))) v
  let f:=normTest t A;let k:=bisect f 8 0 255
  by_cases yes:k<256 ∧ f k=true
  · rw [show normIndex t A=k from ite_eq_left yes]
    let z:=Real.pi*((k:ℝ)/512)
    have up:z≤Real.pi/2:=by
      have rr:(k:ℝ)≤256:=by exact_mod_cast yes.1.le
      dsimp [z];nlinarith only [mul_le_mul_of_nonneg_left rr Real.pi_pos.le]
    have hv:= (ray_encloses k (by omega : k≤512)).1.2
    have si:0≤Real.sin z:=Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [z];positivity) (by linarith only [up,Real.pi_pos])
    obtain ⟨wp,price⟩:=of_decide_eq_true yes.2
    have positive:0<(slack t:ℝ):=by exact_mod_cast wp
    have ty:=pos positive
    have B:0<(sideBound t A:ℝ):=(sq_pos_of_pos positive).trans_le (feasible positive)
    have bound:(sideBound t A:ℝ)*((ray k).sin.hi:ℝ)^2≤(slack t:ℝ)^2:=by exact_mod_cast price
    have sinz:Real.sin z≤Real.sin u:=by
      apply (sq_le_sq₀ si (Real.sin_nonneg_of_nonneg_of_le_pi scope.1 scope.2)).mp
      apply (mul_le_mul_iff_of_pos_left B).mp
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ si hv 2) B.le).trans (bound.trans ty)
    by_contra! bad
    exact (not_lt_of_ge sinz) (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [scope.1,Real.pi_pos]) up bad)
  · simpa [normIndex,f,k,yes] using scope.1
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays
