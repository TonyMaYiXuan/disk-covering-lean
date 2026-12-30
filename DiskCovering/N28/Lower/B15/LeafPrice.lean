module

public import DiskCovering.N28.Lower.B15.ExteriorLeaves
meta import DiskCovering.N28.Lower.B15.ExteriorLeaves

@[expose] public section

namespace DiskCovering.N28.Lower.B15.LeafPrice
open Geometry.Basic (cross)
open Exact.Interval Minimality.OwnerEdgeTax.Scalar
open Minimality.FiveStar Minimality.OwnerEdgeTax

def M : ℚ := 343/100
def R : ℚ := 108/25
def cap : ℚ := 911/1000
def angleBox (b : Cell) : Bounds := ⟨Minimality.ThreeFan.L (b.v.lo/2),Minimality.ThreeChain.quarter (2*b.v.hi)⟩
def zBox (b : Cell) : Bounds :=
  let diff := subBounds b.s b.u
  addBounds (scaleBounds (mulBounds diff diff) (1/4))
    (mulBounds (mulBounds b.s b.u) (mulBounds (angleBox b) (angleBox b)))
def radiusRoom (b : Cell) := 2*(b.s.hi+b.u.hi-2*M)
def liftAngle (b : Cell) := max 0 (b.v.lo-cap/2)
def localCheck (b : Cell) := Id.run do
  let z := zBox b
  let lo := max 0 z.lo
  let hi := min 4 z.hi
  let g := R^2*hi
  let h := hi*(4-lo)
  let price := 357/100+(mulBounds b.s b.u).lo*Minimality.ThreeFan.L b.v.lo/2
  let eta := price^2-g-h
  return decide (b.u.hi<b.s.lo ∨ radiusRoom b<151/20*(liftAngle b)^2 ∨ 4<z.lo ∨
    (0≤Minimality.ThreeFan.L b.v.lo ∧ 0≤(mulBounds b.s b.u).lo ∧ 0<price ∧ 0<eta ∧ 4*g*h<eta^2))

def tree : Nat → Axis → Cell → Bool
  | 0,_,b => localCheck b
  | k+1,a,b => localCheck b || (tree k a.next (child b a false) && tree k a.next (child b a true))
def initial : Cell := ⟨⟨M,R⟩,⟨M,R⟩,⟨0,cap⟩⟩
set_option maxRecDepth 16384 in
private theorem passed : tree 30 .s initial=true := by native_decide

noncomputable section
structure Actual where
  x : ℝ
  y : ℝ
  d : ℝ
  z : ℝ
  ordered : x≤y
  xMin : (M:ℝ)≤x
  yMax : y≤(R:ℝ)
  d0 : 0≤d
  dMax : d≤(cap:ℝ)
  movement : 151/20*(max 0 (d-(cap:ℝ)/2))^2≤2*(x+y-2*(M:ℝ))
  span : z=(x-y)^2/4+x*y*Real.sin (d/2)^2
  z0 : 0≤z
  z4 : z≤4

private theorem inZ (D : Actual) {b : Cell} (mem : b.mem D.x D.y D.d)
    (lo : (0:ℝ)≤b.v.lo) (hi : (b.v.hi:ℝ)≤(cap:ℝ)) : Contains (zBox b) D.z := by
  obtain ⟨sx,sy,sd⟩ := mem
  have sin : Contains (angleBox b) (Real.sin (D.d/2)) := by
    constructor
    · exact Minimality.ThreeFan.sine_at (by push_cast; linarith) (by push_cast; linarith only [sd.1])
        (by norm_num [cap] at hi; linarith only [sd.2,hi])
    · have mon := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [D.d0,Real.pi_pos] : -(Real.pi/2)≤D.d/2)
          (by norm_num [cap] at hi; linarith only [hi,Real.pi_gt_three] : (b.v.hi:ℝ)/2≤Real.pi/2)
          (show D.d/2≤(b.v.hi:ℝ)/2 by linarith only [sd.2])
      have upper := Minimality.ThreeChain.quarter_upper (z:=2*(b.v.hi:ℝ))
        (by linarith only [D.d0,sd.2]) (by norm_num [cap] at hi; linarith only [hi])
      change Real.sin (D.d/2)≤((Minimality.ThreeChain.quarter (2*b.v.hi):ℚ):ℝ)
      push_cast [Minimality.ThreeChain.quarter]
      apply mon.trans
      convert upper using 1; ring_nf
  have df := subBounds_contains sx sy
  have enclosure := addBounds_contains (scaleBounds_contains (mulBounds_contains df df) (1/4))
    (mulBounds_contains (mulBounds_contains sx sy) (mulBounds_contains sin sin))
  rw [D.span]
  convert enclosure using 1
  · rfl
  · push_cast
    ring

private theorem accepted (D : Actual) {b : Cell} (mem : b.mem D.x D.y D.d)
    (lo : (0:ℝ)≤b.v.lo) (hi : (b.v.hi:ℝ)≤(cap:ℝ)) (pass : localCheck b=true) :
    (R:ℝ)*Real.sqrt D.z+Real.sqrt (D.z*(4-D.z))-D.x*D.y*Real.sin D.d/2<357/100 := by
  obtain ⟨hx,hy,hd⟩ := mem
  have zb := inZ D ⟨hx,hy,hd⟩ lo hi
  let Z := zBox b
  let l := max 0 Z.lo
  let u := min 4 Z.hi
  let g := R^2*u
  let h := u*(4-l)
  let p := 357/100+(mulBounds b.s b.u).lo*Minimality.ThreeFan.L b.v.lo/2
  let e := p^2-g-h
  have test : b.u.hi<b.s.lo ∨ radiusRoom b<151/20*(liftAngle b)^2 ∨ 4<Z.lo ∨
      (0≤Minimality.ThreeFan.L b.v.lo ∧ 0≤(mulBounds b.s b.u).lo ∧ 0<p ∧ 0<e ∧ 4*g*h<e^2) := of_decide_eq_true pass
  rcases test with order|angle|span|⟨sin0,prod0,pp,ep,win⟩
  · have bad : (b.u.hi:ℝ)<b.s.lo := by exact_mod_cast order
    linarith only [bad,D.ordered,hx.1,hy.2]
  · have bad : 2*((b.s.hi:ℝ)+b.u.hi-2*(M:ℝ))<151/20*(max 0 ((b.v.lo:ℝ)-(cap:ℝ)/2))^2 := by
      dsimp [radiusRoom,liftAngle] at angle
      have h := (Rat.cast_lt (K := ℝ)).2 angle
      push_cast at h
      exact h
    have sm := max_le_max_left 0 (sub_le_sub_right hd.1 ((cap:ℝ)/2))
    have sq := pow_le_pow_left₀ (le_max_left ..) sm 2
    linarith only [bad,sq,hx.2,hy.2,D.movement]
  · have bad : (4:ℝ)<Z.lo := by exact_mod_cast span
    linarith only [bad,zb.1,D.z4]
  · have zl : (l:ℝ)≤D.z := by
      change ((max 0 Z.lo:ℚ):ℝ)≤_
      exact_mod_cast (show max (0:ℝ) (Z.lo:ℝ)≤D.z from max_le D.z0 zb.1)
    have zu : D.z≤(u:ℝ) := by
      change _≤((min 4 Z.hi:ℚ):ℝ)
      exact_mod_cast (show D.z≤min (4:ℝ) (Z.hi:ℝ) from le_min D.z4 zb.2)
    let head := (R:ℝ)*Real.sqrt D.z
    let tail := Real.sqrt (D.z*(4-D.z))
    have head0 : 0≤head := by dsimp [head,R]; positivity
    have tail0 : 0≤tail := Real.sqrt_nonneg _
    have headSq : head^2≤(g:ℝ) := by
      dsimp [head,g]; push_cast
      rw [mul_pow,Real.sq_sqrt D.z0]
      exact mul_le_mul_of_nonneg_left zu (sq_nonneg _)
    have tailSq : tail^2≤(h:ℝ) := by
      dsimp [tail,h]; push_cast
      rw [Real.sq_sqrt (mul_nonneg D.z0 (by linarith only [D.z4]))]
      exact mul_le_mul zu (sub_le_sub_left zl 4) (by linarith only [D.z4]) (D.z0.trans zu)
    have gh := mul_le_mul headSq tailSq (sq_nonneg _) ((sq_nonneg _).trans headSq)
    have posP : (0:ℝ)<p := by exact_mod_cast pp
    have posE : (0:ℝ)<e := by exact_mod_cast ep
    have margin : 4*(g:ℝ)*(h:ℝ)<(e:ℝ)^2 := by exact_mod_cast win
    have cross : 2*head*tail<(e:ℝ) := by
      by_contra! fail
      nlinarith only [gh,margin,pow_le_pow_left₀ posE.le fail 2]
    have total : head+tail<(p:ℝ) := by
      have eq : (e:ℝ)=(p:ℝ)^2-g-h := by simp [e]
      by_contra! fail
      nlinarith only [eq,headSq,tailSq,cross,pow_le_pow_left₀ posP.le fail 2]
    have sin := Minimality.ThreeFan.sine_at lo hd.1 (by have upper := D.dMax; norm_num [cap] at upper; linarith)
    have posSin : (0:ℝ)≤(Minimality.ThreeFan.L b.v.lo:ℝ) := by exact_mod_cast sin0
    have posXY : (0:ℝ)≤((mulBounds b.s b.u).lo:ℝ) := by exact_mod_cast prod0
    have xy := (mulBounds_contains hx hy).1
    have amount := mul_le_mul xy sin posSin (posXY.trans xy)
    have price : (p:ℝ)=357/100+((mulBounds b.s b.u).lo:ℝ)*(Minimality.ThreeFan.L b.v.lo:ℝ)/2 := by simp [p]
    change head+tail-_<_
    linarith only [amount,price,total]

theorem strict (D : Actual) :
    (R:ℝ)*Real.sqrt D.z+Real.sqrt (D.z*(4-D.z))-D.x*D.y*Real.sin D.d/2<357/100 := by
  have walk (n : Nat) (a : Axis) (b : Cell) (mem : b.mem D.x D.y D.d)
      (lo : (0:ℝ)≤b.v.lo) (hi : (b.v.hi:ℝ)≤(cap:ℝ)) (pass : tree n a b=true) :
      (R:ℝ)*Real.sqrt D.z+Real.sqrt (D.z*(4-D.z))-D.x*D.y*Real.sin D.d/2<357/100 := by
    induction n generalizing a b with
    | zero => exact accepted D mem lo hi pass
    | succ n ih =>
      rcases Bool.or_eq_true_iff.mp pass with done|split
      · exact accepted D mem lo hi done
      obtain ⟨cl,cr⟩ := Bool.and_eq_true_iff.mp split
      have ends (k : Bool) : (0:ℝ)≤(child b a k).v.lo ∧ ((child b a k).v.hi:ℝ)≤(cap:ℝ) := by
        obtain ⟨_,_,l,r⟩ := mem
        cases a <;> cases k <;> simp only [child,half,Bool.false_eq_true,ite_false,ite_true]
        all_goals first | exact ⟨lo,hi⟩ | (push_cast; constructor <;> linarith only [lo,hi,l,r])
      rcases child_mem a mem with child|child
      · exact ih _ _ child (ends false).1 (ends false).2 cl
      · exact ih _ _ child (ends true).1 (ends true).2 cr
  have physical : initial.mem D.x D.y D.d := by
    unfold initial Minimality.OwnerEdgeTax.Scalar.Cell.mem
    exact ⟨⟨D.xMin,D.ordered.trans D.yMax⟩,⟨D.xMin.trans D.ordered,D.yMax⟩,
      by simpa only [Rat.cast_zero] using D.d0,D.dMax⟩
  exact walk 30 .s initial physical (by norm_num [initial]) le_rfl passed

end
end DiskCovering.N28.Lower.B15.LeafPrice
