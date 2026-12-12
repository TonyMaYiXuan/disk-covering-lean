module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners
public import DiskCovering.N30.Lower.B17.Rings.FourStep.FourStepPrice
meta import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners
meta import DiskCovering.N30.Lower.B17.Rings.FourStep.FourStepPrice

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutPolar
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Switch.SeventeenProfile B18.TwoEars.Fan B18.Ears.B18Actual.TwoEars.Fan
open B18.Ears.B18Actual.TwoEars.Fan.Double (Box Fits)
open DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutSupport
noncomputable section

def low (x : ℚ):=max 0 (((⌊10^7*(Exact.Interval.RationalTrig.sinRadianBounds x).1⌋:ℤ):ℚ)/10^7)
def high (x : ℚ):=(((⌈10^7*(Exact.Interval.RationalTrig.sinRadianBounds x).2⌉:ℤ):ℚ)/10^7)
def lower (r : Box):=r.gap^2+4*r.x*r.y*(low (r.t/2))^2
def upper (r : Box):=min 36 ((max (r.X-r.y) (r.Y-r.x))^2+4*r.X*r.Y*(high (r.T/2))^2)
def side (r : Box) (d : ℚ):=19.99*d-r.x*r.y*low d/2
def bill (r : Box):=max (side r r.t) (side r r.T)+DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners.creditQ (r.X^2)+DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners.creditQ (r.Y^2)

structure Plane where
  h : ℚ
  v : ℚ
def plane (i : ℕ): Plane:=let p:ℚ:=(2*i+1:ℕ)/1024;⟨(1-p^2)/(1+p^2),2*p/(1+p^2)⟩
def Plane.t (p : Plane):=T p.h p.v
def Plane.slope (p : Plane):= -(p.t^3-3*p.t)/(4*(3*p.t^2-1))
def Plane.line (p : Plane) (r : Box):=3*C p.h p.v+p.slope*(if 0≤p.slope then upper r else lower r)
def Plane.valid (p : Plane):=0<p.h ∧ 0<p.v ∧ 0<p.t ∧ 1<3*p.t^2
instance (p : Plane) : Decidable p.valid:=by unfold Plane.valid;infer_instance
def Planes (r : Box) (i : ℕ):=let p:=plane i;decide (p.valid ∧ p.line r+bill r≤37.8754)
def accepted (r : Box):=decide (0≤r.x ∧ 0≤r.y ∧ 0≤r.t ∧ r.T≤2) &&
  (decide (36<lower r) || (List.range 182).any (Planes r))
def region : Box:=⟨q-1,q,q-1,q,0,2⟩

theorem sine {x : ℚ} (lo : 0≤x) (up : x≤2) : (low x:ℝ)≤Real.sin (x:ℝ) ∧ Real.sin (x:ℝ)≤(high x:ℝ):=by
  obtain ⟨l,h⟩:=Exact.Interval.RationalTrig.sinRadian_enclosed x (by rw [abs_of_nonneg lo];linarith)
  have floor : (((⌊10^7*(Exact.Interval.RationalTrig.sinRadianBounds x).1⌋:ℤ):ℚ)/10^7)≤(Exact.Interval.RationalTrig.sinRadianBounds x).1:=
    (div_le_iff₀ (show (0:ℚ)<10^7 by norm_num)).mpr (by linarith only [Int.floor_le (10^7*(Exact.Interval.RationalTrig.sinRadianBounds x).1)])
  have ceil : (Exact.Interval.RationalTrig.sinRadianBounds x).2≤(((⌈10^7*(Exact.Interval.RationalTrig.sinRadianBounds x).2⌉:ℤ):ℚ)/10^7):=
    (le_div_iff₀ (show (0:ℚ)<10^7 by norm_num)).mpr (by linarith only [Int.le_ceil (10^7*(Exact.Interval.RationalTrig.sinRadianBounds x).2)])
  rw [low,Rat.cast_max,Rat.cast_zero]
  have pos:=(Rat.cast_nonneg (K:=ℝ)).mpr lo
  have small:(x:ℝ)≤2:=by exact_mod_cast up
  exact ⟨max_le (Real.sin_nonneg_of_nonneg_of_le_pi pos (by linarith only [small,Real.pi_gt_three])) ((Rat.cast_le.mpr floor).trans l),
    h.trans (Rat.cast_le.mpr ceil)⟩

theorem segment (r : Box) {x y d z : ℝ} (fit : Fits r x y d) (a : 0≤r.x) (b : 0≤r.y)
    (l : 0≤r.t) (u : r.T≤2) (chord : z=(x-y)^2+4*x*y*Real.sin (d/2)^2) (cap : z≤36) :
    (lower r:ℝ)≤z ∧ z≤(upper r:ℝ):=by
  obtain ⟨⟨xl,xh⟩,⟨yl,yh⟩,dl,dh⟩:=fit
  have a0:=(Rat.cast_nonneg (K:=ℝ)).mpr a
  have b0:=(Rat.cast_nonneg (K:=ℝ)).mpr b
  have l0:=(Rat.cast_nonneg (K:=ℝ)).mpr l
  have u0:(r.T:ℝ)≤2:=by exact_mod_cast u
  have lu:=Rat.cast_le.mp (dl.trans dh)
  have left:= (sine (show 0≤r.t/2 by positivity) (show r.t/2≤2 by linarith)).1
  have right:= (sine (show 0≤r.T/2 by linarith) (show r.T/2≤2 by linarith)).2
  push_cast at left right
  have m1:=Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi/2)≤(r.t:ℝ)/2 by linarith [Real.pi_pos])
    (show d/2≤Real.pi/2 by linarith only [dh,u0,Real.pi_gt_three]) (show (r.t:ℝ)/2≤d/2 by linarith only [dl])
  have m2:=Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi/2)≤d/2 by linarith [Real.pi_pos])
    (show (r.T:ℝ)/2≤Real.pi/2 by linarith only [u0,Real.pi_gt_three]) (show d/2≤(r.T:ℝ)/2 by linarith only [dh])
  have sm0 : 0≤(low (r.t/2):ℝ):=(Rat.cast_nonneg (K:=ℝ)).mpr (le_max_left _ _)
  have k1:=left.trans m1
  have k2:=m2.trans right
  have gap : (r.gap:ℝ)≤|x-y|:=by
    simp only [B18.Ears.B18Actual.TwoEars.Fan.Double.Box.gap,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,max_le_iff]
    exact ⟨abs_nonneg _,⟨(by linarith only [xl,yh,le_abs_self (x-y)]),
      (by linarith only [yl,xh,neg_le_abs (x-y)])⟩⟩
  have upperGap : |x-y|≤max ((r.X:ℝ)-(r.y:ℝ)) ((r.Y:ℝ)-(r.x:ℝ)):=by
    apply abs_le.mpr
    constructor
    · linarith only [xl,yh,le_max_right ((r.X:ℝ)-(r.y:ℝ)) ((r.Y:ℝ)-(r.x:ℝ))]
    · linarith only [xh,yl,le_max_left ((r.X:ℝ)-(r.y:ℝ)) ((r.Y:ℝ)-(r.x:ℝ))]
  have d1:=pow_le_pow_left₀ ((Rat.cast_nonneg (K:=ℝ)).mpr (le_max_left _ _):0≤(r.gap:ℝ)) gap 2
  have d2:=pow_le_pow_left₀ (abs_nonneg _) upperGap 2
  rw [sq_abs] at d1 d2
  have p1:=mul_le_mul (mul_le_mul xl yl b0 (a0.trans xl)) (pow_le_pow_left₀ sm0 k1 2)
    (sq_nonneg _) (mul_nonneg (a0.trans xl) (b0.trans yl))
  have p2:=mul_le_mul (mul_le_mul xh yh (b0.trans yl) (a0.trans (xl.trans xh)))
    (pow_le_pow_left₀ (sm0.trans k1) k2 2) (sq_nonneg _) (mul_nonneg (a0.trans (xl.trans xh)) (b0.trans (yl.trans yh)))
  simp only [lower,upper,Rat.cast_min,Rat.cast_max,Rat.cast_pow,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,
    Rat.cast_ofNat,le_min_iff]
  exact ⟨by linarith only [d1,p1,chord],⟨cap,by linarith only [d2,p2,chord]⟩⟩

theorem support (r : Box) {x y d : ℝ} (fit : Fits r x y d) (a : 0≤r.x) (b : 0≤r.y)
    (l : 0≤r.t) (u : r.T≤2) :
    19.99*d-x*y*Real.sin d/2+DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners.credit (x^2)+DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners.credit (y^2)≤(bill r:ℝ):=by
  obtain ⟨⟨xl,xh⟩,⟨yl,yh⟩,dl,dh⟩:=fit
  have a0:=(Rat.cast_nonneg (K:=ℝ)).mpr a;have b0:=(Rat.cast_nonneg (K:=ℝ)).mpr b
  have l0:=(Rat.cast_nonneg (K:=ℝ)).mpr l;have hu:(r.T:ℝ)≤2:=by exact_mod_cast u
  have lu:=Rat.cast_le.mp (dl.trans dh)
  let k:=(r.x:ℝ)*(r.y:ℝ)/2
  have k0:0≤k:=div_nonneg (mul_nonneg a0 b0) (by norm_num)
  have cv:ConvexOn ℝ (Set.Icc 0 Real.pi) (fun t:ℝ=>19.99*t-k*Real.sin t):=
    (ConvexOn.smul (by norm_num : (0:ℝ)≤19.99) (convexOn_id (convex_Icc _ _))).sub
      (ConcaveOn.smul k0 strictConcaveOn_sin_Icc.concaveOn)
  have line:=cv.le_max_of_mem_Icc (show (r.t:ℝ)∈Set.Icc 0 Real.pi from ⟨l0,by linarith only [dl,dh,hu,Real.pi_gt_three]⟩)
    (show (r.T:ℝ)∈Set.Icc 0 Real.pi from ⟨l0.trans (dl.trans dh),by linarith only [hu,Real.pi_gt_three]⟩)
    (show d∈Set.Icc (r.t:ℝ) (r.T:ℝ) from ⟨dl,dh⟩)
  have atEnd (t:ℚ) (pos:0≤t) (small:t≤2):19.99*(t:ℝ)-k*Real.sin (t:ℝ)≤(side r t:ℝ):=by
    have s:=mul_le_mul_of_nonneg_left (sine pos small).1 k0
    dsimp only [k,side] at s ⊢
    push_cast
    linarith only [s]
  have h:=max_le_max (atEnd r.t l (lu.trans u)) (atEnd r.T (l.trans lu) u)
  have xy:=mul_le_mul_of_nonneg_right (mul_le_mul xl yl b0 (a0.trans xl))
    (Real.sin_nonneg_of_nonneg_of_le_pi (l0.trans dl) (by linarith only [dh,hu,Real.pi_gt_three]))
  have cx:=DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners.mono (pow_le_pow_left₀ (a0.trans xl) xh 2)
  have cy:=DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners.mono (pow_le_pow_left₀ (b0.trans yl) yh 2)
  rw [←Rat.cast_pow,DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners.copy] at cx cy
  dsimp only [bill,k] at *
  push_cast
  linarith only [line.trans h,xy,cx,cy]

def inspect : ℕ→Box→Bool
  | 0,r=>accepted r
  | n+1,r=>accepted r || (inspect n (r.children (Rings.FourStep.direction r)).1 &&
    inspect n (r.children (Rings.FourStep.direction r)).2)

set_option maxRecDepth 100000 in
private theorem checked : inspect 48 region=true:=by native_decide

theorem bound {x y d z area : ℝ} (fit : Fits region x y d)
    (chord : z=(x-y)^2+4*x*y*Real.sin (d/2)^2) (limit : z≤36)
    (planes : ∀p : Plane,p.valid → area≤3*(C p.h p.v:ℝ)+(p.slope:ℝ)*z) :
    area+19.99*d-x*y*Real.sin d/2+DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners.credit (x^2)+DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners.credit (y^2)≤37.8754:=by
  let goal:=area+19.99*d-x*y*Real.sin d/2+DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners.credit (x^2)+DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners.credit (y^2)≤37.8754
  have leaf (r : Box) (pos : Fits r x y d) (ok : accepted r=true) : goal:=by
    obtain ⟨bounds,gate⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨rx,ry,lo,hi⟩:=of_decide_eq_true bounds
    have range:=segment r pos rx ry lo hi chord limit
    rcases Bool.or_eq_true_iff.mp gate with far|sel
    · have frac:=of_decide_eq_true far
      have wall:(36:ℝ)<(lower r:ℝ):=by exact_mod_cast frac
      exact False.elim (not_lt_of_ge (range.1.trans limit) wall)
    obtain ⟨i,_,hit⟩:=List.any_eq_true.mp sel
    let p:=plane i
    obtain ⟨valid,price⟩:=of_decide_eq_true hit
    have pl:=planes p valid
    have slope:(p.slope:ℝ)*z≤(p.slope:ℝ)*((if 0≤p.slope then upper r else lower r : ℚ):ℝ):=by
      by_cases q:0≤p.slope
      · rw [ite_eq_left q];exact mul_le_mul_of_nonneg_left range.2 ((Rat.cast_nonneg (K:=ℝ)).mpr q)
      · rw [ite_eq_right q];exact mul_le_mul_of_nonpos_left range.1 (Rat.cast_nonpos.mpr (le_of_not_ge q))
    have used : (p.line r:ℝ)+(bill r:ℝ)≤37.8754:=by
      have c:=(Rat.cast_le (K:=ℝ)).mpr price
      simpa only [Rat.cast_add,Rat.cast_ofScientific] using c
    have dom:=support r pos rx ry lo hi
    dsimp only [Plane.line] at used
    push_cast at used
    dsimp only [goal]
    linarith only [pl,slope,used,dom]
  have run (n : Nat) (r : Box) (pos : Fits r x y d) (pass : inspect n r=true) : goal:=by
    induction n generalizing r with
    | zero=>exact leaf r pos pass
    | succ k ih=>
      rcases Bool.or_eq_true_iff.mp pass with here|more
      · exact leaf r pos here
      have children:=Bool.and_eq_true_iff.mp more
      rcases B18.Ears.B18Actual.TwoEars.Fan.Double.choose_half r (Rings.FourStep.direction r) pos with l|u
      · exact ih _ l children.1
      · exact ih _ u children.2
  exact run 48 region fit checked

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutPolar
