module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCutPhysical
public import DiskCovering.N30.Lower.B17.FullStars.FullStarCutRange

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.Caps.EarCapTariff
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Switch.SeventeenProfile B18.Ears.B18Actual.TwoEars.Fan
open B18.Ears.B18Actual.TwoEars.Fan.Double (Box Fits)
open Unmarked.Model.ZeroCutPolar Unmarked.Model.ZeroCutSupport
open scoped Classical

structure Rate where
  span : Nat
  triple : Bool
  turn : ℚ
  left : ℚ
  right : ℚ
  ceiling : ℚ
deriving DecidableEq

def radiusCredit (x:ℚ):ℚ:=min (3/4) (max 0 (x-(q-1)))
def credit (a x X:ℚ):ℚ:=a*radiusCredit (if 0≤a then X else x)
def cost (v:Rate) (r:Box) (d:ℚ):ℚ:=v.turn*d-r.x*r.y*low d/2
def ends (v:Rate) (r:Box):ℚ:=max (cost v r r.t) (cost v r r.T)+credit v.left r.x r.X+credit v.right r.y r.Y
def trim (v:Rate) (r:Box):Box:={r with T:=min r.T (FullStars.FullStarCutRange.footHi r.x r.X+FullStars.FullStarCutRange.footHi r.y r.Y+v.span*0.44)}
def region (v:Rate):Box:=⟨q-1,q,q-1,q,0,if v.triple then 2 else 0.5654⟩
def zmax (v:Rate):ℚ:=if v.triple then 36 else 4
def coefficient (v:Rate) (p:Plane):ℚ:=if v.triple then p.slope else -p.t/4
def offset (v:Rate) (p:Plane):ℚ:=if v.triple then 3*C p.h p.v else C p.h p.v
def valid (v:Rate) (p:Plane):Prop:=0<p.h ∧ 0<p.v ∧ (v.triple=true → 0<p.t ∧ 1<3*p.t^2)
instance (v:Rate) (p:Plane):Decidable (valid v p):=by unfold valid;infer_instance
def line (v:Rate) (r:Box) (i:Nat):ℚ:=let p:=plane i;let t:=coefficient v p
  offset v p+t*(if 0≤t then min (zmax v) (upper r) else lower r)
def accept (v:Rate) (r:Box) (i:Nat):Bool:=decide (valid v (plane i) ∧ line v r i+ends v r≤v.ceiling)

-- Each proposal is checked on both ends of the same squared-chord interval.
-- Ternary search only orders candidate planes.
def select (v:Rate) (r:Box):Nat→Nat→Nat→Bool
  | 0,l,h=>(List.range (h+1-l)).any (fun j=>accept v r (l+j))
  | n+1,l,h=>if h≤l+5 then (List.range (h+1-l)).any (fun j=>accept v r (l+j))
    else let a:=(2*l+h)/3;let b:=(l+2*h)/3
         if line v r a≤line v r b then select v r n l b else select v r n a h

def good (v:Rate) (r:Box):Bool:=decide (0≤r.x ∧ 0≤r.y ∧ 0≤r.t ∧ r.T≤2) &&
  (decide (r.T<r.t ∨ zmax v<lower r) || select v r 18 0 (if v.triple then 94 else 511))
def check (v:Rate):Nat→Box→Bool
  | 0,r=>decide (FullStars.FullStarCutRange.certifiedFoot r.x r.X ∧ FullStars.FullStarCutRange.certifiedFoot r.y r.Y) && good v (trim v r)
  | n+1,r=>let s:=trim v r
    decide (FullStars.FullStarCutRange.certifiedFoot r.x r.X ∧ FullStars.FullStarCutRange.certifiedFoot r.y r.Y) &&
      (good v s || (check v n (s.children (Rings.FourStep.direction s)).1 &&
        check v n (s.children (Rings.FourStep.direction s)).2))

noncomputable section
def radial (x:ℝ):ℝ:=min (3/4) (max 0 (x-((q:ℝ)-1)))

theorem monotone_radial:Monotone radial:=by
  intro x y h
  exact min_le_min_left _ (max_le_max_left _ (sub_le_sub_right h _))

theorem paidCredit {a x X:ℚ} {s:ℝ} (lo:(x:ℝ)≤s) (hi:s≤(X:ℝ)):
    (a:ℝ)*radial s≤(credit a x X:ℝ):=by
  have cast (v:ℚ):radial (v:ℝ)=(radiusCredit v:ℝ):=by
    simp [radial,radiusCredit]
  by_cases pos:0≤a
  · simpa only [credit,ite_eq_left pos,Rat.cast_mul,←cast] using mul_le_mul_of_nonneg_left (monotone_radial hi) (Rat.cast_nonneg.mpr pos)
  · simpa only [credit,ite_eq_right pos,Rat.cast_mul,←cast] using mul_le_mul_of_nonpos_left (monotone_radial lo) (Rat.cast_nonpos.mpr (le_of_not_ge pos))

theorem selected {v:Rate} {r:Box} (n l h:ℕ) (pass:select v r n l h=true):
    ∃i,valid v (plane i) ∧ line v r i+ends v r≤v.ceiling:=by
  have tail (l h:Nat) (ok:(List.range (h+1-l)).any (fun j=>accept v r (l+j))=true):
      ∃i,valid v (plane i) ∧ line v r i+ends v r≤v.ceiling:=by
    obtain ⟨j,_,e⟩:=List.any_eq_true.mp ok
    exact ⟨_,of_decide_eq_true e⟩
  induction n generalizing l h with
  | zero=>exact tail l h pass
  | succ n ih=>
    simp only [select] at pass
    split at pass
    · exact tail _ _ pass
    · split at pass <;> exact ih _ _ pass

theorem total {v:Rate} {r:Box} {x y d:ℝ} (fit:Fits r x y d) (slope:0≤v.turn)
    (a:0≤r.x) (b:0≤r.y) (l:0≤r.t) (u:r.T≤2):
    (v.turn:ℝ)*d-x*y*Real.sin d/2+(v.left:ℝ)*radial x+(v.right:ℝ)*radial y≤(ends v r:ℝ):=by
  obtain ⟨⟨xl,xh⟩,⟨yl,yh⟩,dl,dh⟩:=fit
  have a0 : (0:ℝ)≤(r.x:ℝ):=Rat.cast_nonneg.mpr a;have b0 : (0:ℝ)≤(r.y:ℝ):=Rat.cast_nonneg.mpr b
  have l0 : (0:ℝ)≤(r.t:ℝ):=Rat.cast_nonneg.mpr l;have hu:(r.T:ℝ)≤2:=by exact_mod_cast u
  have lu:=Rat.cast_le.mp (dl.trans dh)
  let k:=(r.x:ℝ)*(r.y:ℝ)/2
  have k0:0≤k:=div_nonneg (mul_nonneg a0 b0) (by norm_num)
  have cv:ConvexOn ℝ (Set.Icc 0 Real.pi) (fun t:ℝ=>(v.turn:ℝ)*t-k*Real.sin t):=
    (ConvexOn.smul (Rat.cast_nonneg.mpr slope) (convexOn_id (convex_Icc _ _))).sub
      (ConcaveOn.smul k0 strictConcaveOn_sin_Icc.concaveOn)
  have line:=cv.le_max_of_mem_Icc (show (r.t:ℝ)∈Set.Icc 0 Real.pi from ⟨l0,by linarith only [dl,dh,hu,Real.pi_gt_three]⟩)
    (show (r.T:ℝ)∈Set.Icc 0 Real.pi from ⟨l0.trans (dl.trans dh),by linarith only [hu,Real.pi_gt_three]⟩)
    (show d∈Set.Icc (r.t:ℝ) (r.T:ℝ) from ⟨dl,dh⟩)
  have atEnd (t:ℚ) (pos:0≤t) (small:t≤2):(v.turn:ℝ)*(t:ℝ)-k*Real.sin (t:ℝ)≤(cost v r t:ℝ):=by
    have s:=mul_le_mul_of_nonneg_left (sine pos small).1 k0
    dsimp only [k,cost] at s ⊢
    push_cast
    linarith only [s]
  have h:=max_le_max (atEnd r.t l (lu.trans u)) (atEnd r.T (l.trans lu) u)
  have xy:=mul_le_mul_of_nonneg_right (mul_le_mul xl yl b0 (a0.trans xl))
    (Real.sin_nonneg_of_nonneg_of_le_pi (l0.trans dl) (by linarith only [dh,hu,Real.pi_gt_three]))
  have A:=paidCredit (a:=v.left) xl xh
  have B:=paidCredit (a:=v.right) yl yh
  dsimp only [ends,k] at *
  push_cast
  linarith only [line.trans h,xy,A,B]

/-- One scalar certificate with the same true endpoints, squared chord and area
throughout every child of its original domain. -/
theorem sound (v:Rate) (checked:check v 47 (region v)=true) (slope:0≤v.turn)
    {x y d z paid a b:ℝ} (fit:Fits (region v) x y d) (fa:B18.Ears.B18Actual.TwoEars.Fan.Single.Foot x a) (fb:B18.Ears.B18Actual.TwoEars.Fan.Single.Foot y b)
    (foot:d≤a+b+v.span*0.44) (law:z=(x-y)^2+4*x*y*Real.sin (d/2)^2) (cap:z≤(zmax v:ℝ))
    (faces:∀i,valid v (plane i)→paid≤(offset v (plane i):ℝ)+(coefficient v (plane i):ℝ)*z):
    paid+(v.turn:ℝ)*d-x*y*Real.sin d/2+(v.left:ℝ)*radial x+(v.right:ℝ)*radial y≤(v.ceiling:ℝ):=by
  let goal:=paid+(v.turn:ℝ)*d-x*y*Real.sin d/2+(v.left:ℝ)*radial x+(v.right:ℝ)*radial y≤(v.ceiling:ℝ)
  have cap36:z≤36:=by cases e:v.triple <;> simp [zmax,e] at cap <;> linarith
  have clipped (r:Box) (pos:Fits r x y d) (cx:FullStars.FullStarCutRange.certifiedFoot r.x r.X)
      (cy:FullStars.FullStarCutRange.certifiedFoot r.y r.Y):Fits (trim v r) x y d:=by
    refine ⟨pos.1,pos.2.1,pos.2.2.1,?_⟩
    simp only [trim,Rat.cast_min,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofScientific]
    exact le_min pos.2.2.2 (by linarith only [FullStars.FullStarCutRange.foot cx pos.1 fa,FullStars.FullStarCutRange.foot cy pos.2.1 fb,foot])
  have settled (r:Box) (pos:Fits r x y d) (ok:good v r=true):goal:=by
    obtain ⟨bounds,ok⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨rx,ry,l,h⟩:=of_decide_eq_true bounds
    obtain ⟨zl,zu⟩:=segment r pos rx ry l h law cap36
    rcases Bool.or_eq_true_iff.mp ok with out|proposed
    · rcases of_decide_eq_true out with bad|bad
      · exact False.elim (not_lt_of_ge (Rat.cast_le.mp (pos.2.2.1.trans pos.2.2.2)) bad)
      · exact False.elim (not_lt_of_ge (zl.trans cap) (Rat.cast_lt.mpr bad))
    obtain ⟨i,vi,e⟩:=selected _ _ _ proposed
    let p:=plane i
    have price:=faces i vi
    have zmaxBound:z≤((min (zmax v) (upper r):ℚ):ℝ):=by rw [Rat.cast_min];exact le_min cap zu
    have S:(coefficient v p:ℝ)*z≤((coefficient v p*(if 0≤coefficient v p then min (zmax v) (upper r) else lower r):ℚ):ℝ):=by
      by_cases nonneg:0≤coefficient v p
      · rw [ite_eq_left nonneg,Rat.cast_mul];exact mul_le_mul_of_nonneg_left zmaxBound (Rat.cast_nonneg.mpr nonneg)
      · rw [ite_eq_right nonneg,Rat.cast_mul];exact mul_le_mul_of_nonpos_left zl (Rat.cast_nonpos.mpr (le_of_not_ge nonneg))
    have bill:((offset v p:ℝ)+((coefficient v p*(if 0≤coefficient v p then min (zmax v) (upper r) else lower r):ℚ):ℝ))+(ends v r:ℝ)≤(v.ceiling:ℝ):=by exact_mod_cast e
    have endPaid:=total pos slope rx ry l h
    change paid≤(offset v p:ℝ)+(coefficient v p:ℝ)*z at price
    dsimp only [goal]
    linarith only [price,S,bill,endPaid]
  have go (n:Nat) (r:Box) (pos:Fits r x y d) (ok:check v n r=true):goal:=by
    induction n generalizing r with
    | zero=>
      obtain ⟨feet,yes⟩:=Bool.and_eq_true_iff.mp ok
      obtain ⟨fx,fy⟩:=of_decide_eq_true feet
      exact settled _ (clipped r pos fx fy) yes
    | succ n ih=>
      obtain ⟨feet,more⟩:=Bool.and_eq_true_iff.mp ok
      obtain ⟨fx,fy⟩:=of_decide_eq_true feet
      have here:=clipped r pos fx fy
      rcases Bool.or_eq_true_iff.mp more with yes|both
      · exact settled _ here yes
      · obtain ⟨L,R⟩:=Bool.and_eq_true_iff.mp both
        rcases B18.Ears.B18Actual.TwoEars.Fan.Double.choose_half _ _ here with left|right
        · exact ih _ left L
        · exact ih _ right R
  exact go 47 (region v) fit checked

def atStart (v:Rate) (back:Bool):ℚ:=if back then v.right else v.left
def atEnd (v:Rate) (back:Bool):ℚ:=if back then v.left else v.right

theorem oriented (v:Rate) (back:Bool) (checked:check v 47 (region v)=true) (slope:0≤v.turn)
    {x y d z paid a b:ℝ} (fit:Fits (region v) x y d) (fa:B18.Ears.B18Actual.TwoEars.Fan.Single.Foot x a) (fb:B18.Ears.B18Actual.TwoEars.Fan.Single.Foot y b)
    (foot:d≤a+b+v.span*0.44) (law:z=(x-y)^2+4*x*y*Real.sin (d/2)^2) (cap:z≤(zmax v:ℝ))
    (faces:∀i,valid v (plane i)→paid≤(offset v (plane i):ℝ)+(coefficient v (plane i):ℝ)*z):
    paid+(v.turn:ℝ)*d-x*y*Real.sin d/2+(atStart v back:ℝ)*radial x+(atEnd v back:ℝ)*radial y≤(v.ceiling:ℝ):=by
  cases back with
  | false=>exact sound v checked slope fit fa fb foot law cap faces
  | true=>
    have rev:Fits (region v) y x d:=⟨fit.2.1,fit.1,fit.2.2⟩
    have L:z=(y-x)^2+4*y*x*Real.sin (d/2)^2:=by rw [law];ring
    have pay:=sound v checked slope rev fb fa (by linarith only [foot]) L cap faces
    change paid+_ -_+(v.right:ℝ)*radial x+(v.left:ℝ)*radial y≤_
    linarith only [pay]

end
end DiskCovering.N30.Lower.B17.Ears.Caps.EarCapTariff
