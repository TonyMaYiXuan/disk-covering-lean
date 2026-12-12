module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Sine
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Balance
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Boundary
open Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan
open TwoEars.Fan.Double (Box)
noncomputable section

def lo (x : ℚ):=max 0 (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Sine.bounds x).1
def hi (x : ℚ):=min 1 (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Sine.bounds x).2

theorem lower (x : ℚ) (pos : 0≤Real.sin (x:ℝ)) : (lo x:ℝ)≤Real.sin (x:ℝ):=by
  simp only [lo,Rat.cast_max,Rat.cast_zero,max_le_iff]
  exact ⟨pos,(DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Sine.sound x).1⟩

theorem upper (x : ℚ) : Real.sin (x:ℝ)≤(hi x:ℝ):=by
  simp only [hi,Rat.cast_min,Rat.cast_one,le_min_iff]
  exact ⟨Real.sin_le_one _,(DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Sine.sound x).2⟩

def near (r : Box) := r.gap^2/4+r.x*r.y*(lo (r.t/2))^2
def far (r : Box) := min 1 ((max |r.x-r.Y| |r.X-r.y|)^2/4+r.X*r.Y*(hi (r.T/2))^2)

structure Price where
  slope : ℚ
  first : ℚ
  last : ℚ
  side : ℚ
  cap : ℚ
  deriving DecidableEq

def curve (p : Price) (r : Box) (t : ℚ):=(p.slope+p.last)*t-r.x*r.y*lo t/2
def amount (p : Price) (r : Box):=
  max (curve p r r.t) (curve p r r.T)+piBill (-p.last)-
    p.side*(if 0≤p.side then near r else far r)

def footMiss (cut : Bool) (r : Box):Prop:=
  let t:=r.t-(if cut then 0.44 else 0)
  let x:=TwoEars.Fan.Single.footSq r.x r.X;let y:=TwoEars.Fan.Single.footSq r.y r.Y
  let s:=t^2-x-y
  0<t ∧ 0<s ∧ 4*x*y<s^2

instance (c : Bool) (r : Box) : Decidable (footMiss c r):=by unfold footMiss;infer_instance

def box (cut commonLeft commonRight : Bool) : Box:=
  ⟨Classification.B17Profile.Switch.SeventeenProfile.q-1,if commonLeft then 3.805 else Classification.B17Profile.Switch.SeventeenProfile.q,Classification.B17Profile.Switch.SeventeenProfile.q-1,if commonRight then 3.805 else Classification.B17Profile.Switch.SeventeenProfile.q,
    0,if cut then 0.5654 else 0.44⟩

def axis (r : Box) : Fin 3:=
  if 1.9*(r.T-r.t)≥r.X-r.x ∧ 1.9*(r.T-r.t)≥r.Y-r.y then 0
  else if r.Y-r.y>r.X-r.x then 1 else 2

def needed (p : Price) (r : Box):=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.ceil5 ((amount p r-p.cap)/(p.first-p.last))

def leaf (cut : Bool) (p : Price) (r : Box):Bool:=
  let h:=needed p r
  decide (0<r.x ∧ 0<r.y ∧ r.X≤Classification.B17Profile.Switch.SeventeenProfile.q ∧ r.Y≤Classification.B17Profile.Switch.SeventeenProfile.q ∧ 0≤r.t ∧ r.T≤0.566 ∧
    (1<near r ∨ footMiss cut r ∨ amount p r≤p.cap ∨
      (p.last<p.first ∧ 0<h ∧ r.T+h≤3.141592 ∧ r.X*hi h<r.y*min (lo (r.t+h)) (lo (r.T+h)))))

def tree (cut : Bool) (p : Price):ℕ→Box→Bool
  | 0,r=>leaf cut p r
  | n+1,r=>leaf cut p r || (tree cut p n (r.children (axis r)).1 && tree cut p n (r.children (axis r)).2)

private theorem curve_convex (s k : ℝ) (kp : 0≤k) :
    ConvexOn ℝ (Set.Icc 0 Real.pi) (fun x=>s*x-k*Real.sin x):=by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb sum
  have sign:=strictConcaveOn_sin_Icc.concaveOn.2 hx hy ha hb sum
  simp only [smul_eq_mul] at sign ⊢
  linarith only [mul_le_mul_of_nonneg_left sign kp]

theorem box_bounds {c : Bool} {g a b V d x y : ℝ} (e : Edge c g a b V d x y) (r : Box)
    (fit : TwoEars.Fan.Double.Fits r x y g) (x0 : 0<r.x) (y0 : 0<r.y) (t0 : 0≤r.t) (t1 : r.T≤0.566) :
    (near r:ℝ)≤d ∧ d≤(far r:ℝ) ∧ ∀p : Price,
      ((p.slope:ℝ)+(p.last:ℝ))*g-V-(p.last:ℝ)*Real.pi-(p.side:ℝ)*d≤(amount p r:ℝ):=by
  obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩,gl,gu⟩:=fit
  obtain ⟨S,X,Y,dist,formula⟩:=e.located
  have xlo : (0:ℝ)≤r.x:=(Rat.cast_pos.mpr x0).le;have ylo : (0:ℝ)≤r.y:=(Rat.cast_pos.mpr y0).le
  have posX:=xlo.trans xl;have posY:=ylo.trans yl
  have tp : (0:ℝ)≤r.t:=Rat.cast_nonneg.mpr t0
  have tu : (r.T:ℝ)≤0.566:=by
    have h : (r.T:ℝ)≤((0.566:ℚ):ℝ):=by exact_mod_cast t1
    norm_num at h ⊢; linarith only [h]
  have less : (r.T:ℝ)≤Real.pi/2:=by linarith only [tu,Real.pi_gt_d6]
  have low := mul_le_mul xl yl ylo posX
  have high:=mul_le_mul xu yu posY (posX.trans xu)
  have ordered:=gl.trans gu
  have ltpi {u : ℝ} (h : u≤(r.T:ℝ)) : u≤Real.pi:=by linarith only [tu,h,Real.pi_gt_d6]
  have halfLo:=lower (r.t/2) (Real.sin_nonneg_of_nonneg_of_le_pi (by push_cast;linarith only [tp])
    (by push_cast;linarith only [ordered,tu,Real.pi_gt_d6]))
  have halfHi:=upper (r.T/2)
  push_cast at halfLo halfHi
  have incL:=Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [tp,Real.pi_pos] : -(Real.pi/2)≤(r.t:ℝ)/2)
    (by linarith only [gu,less,Real.pi_pos] : g/2≤Real.pi/2) (by linarith only [gl])
  have incH:=Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [S.tx,Real.pi_pos] : -(Real.pi/2)≤g/2)
    (by linarith only [less,Real.pi_pos] : (r.T:ℝ)/2≤Real.pi/2) (by linarith only [gu])
  have sinPos:=Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [S.tx] : 0≤g/2)
    (by linarith only [gu,tu,Real.pi_gt_d6])
  have lb:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _) : (0:ℝ)≤lo (r.t/2)) (halfLo.trans incL) 2
  have ub:=pow_le_pow_left₀ sinPos (incH.trans halfHi) 2
  have g1 : (r.gap:ℝ)≤|x-y|:=by
    simp only [TwoEars.Fan.Double.Box.gap,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,max_le_iff]
    exact ⟨abs_nonneg _,by linarith only [xl,yu,le_abs_self (x-y)],by linarith only [yl,xu,neg_le_abs (x-y)]⟩
  have g2 : |x-y|≤max |(r.x:ℝ)-(r.Y:ℝ)| |(r.X:ℝ)-(r.y:ℝ)|:=by
    rw [abs_le]
    constructor
    · linarith only [xl,yu,neg_le_abs ((r.x:ℝ)-r.Y),le_max_left |(r.x:ℝ)-(r.Y:ℝ)| |(r.X:ℝ)-(r.y:ℝ)|]
    · linarith only [xu,yl,le_abs_self ((r.X:ℝ)-r.y),le_max_right |(r.x:ℝ)-(r.Y:ℝ)| |(r.X:ℝ)-(r.y:ℝ)|]
  have L:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _) : (0:ℝ)≤r.gap) g1 2
  have H:=pow_le_pow_left₀ (abs_nonneg _) g2 2
  rw [sq_abs] at L H
  have nearD : (near r:ℝ)≤d:=by
    dsimp only [near];push_cast
    linarith only [dist,formula,L,mul_le_mul low lb (sq_nonneg _) (mul_nonneg posX posY)]
  have farD : d≤(far r:ℝ):=by
    simp only [far,Rat.cast_min,Rat.cast_one,le_min_iff]
    refine ⟨by linarith only [dist,pow_le_pow_left₀ S.rod_pos.le S.rod_hi 2],?_⟩
    push_cast
    linarith only [dist,formula,H,mul_le_mul high ub (sq_nonneg _) (mul_nonneg (posX.trans xu) (posY.trans yu))]
  refine ⟨nearD,farD,?_⟩
  intro p
  let m:=(p.slope:ℝ)+(p.last:ℝ)
  let k:=(r.x:ℝ)*(r.y:ℝ)/2
  have value : k*Real.sin g≤V:=by
    have A:=S.measured
    rw [X,Y] at A
    dsimp only [k]
    linarith only [A,mul_le_mul_of_nonneg_right low (Real.sin_nonneg_of_nonneg_of_le_pi S.tx.le (ltpi gu))]
  have endpoints (t : ℚ) (h : 0≤(t:ℝ) ∧ (t:ℝ)≤Real.pi) :
      m*(t:ℝ)-k*Real.sin (t:ℝ)≤(curve p r t:ℝ):=by
    dsimp only [m,k,curve]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (lower t (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2)) (mul_nonneg xlo ylo)]
  have tL:=show (r.t:ℝ)∈Set.Icc 0 Real.pi from ⟨tp,ltpi ordered⟩
  have tR:=show (r.T:ℝ)∈Set.Icc 0 Real.pi from ⟨tp.trans ordered,ltpi le_rfl⟩
  have cv:=((curve_convex m k (div_nonneg (mul_nonneg xlo ylo) (by norm_num))).le_max_of_mem_Icc tL tR ⟨gl,gu⟩).trans
    (max_le_max (endpoints _ tL) (endpoints _ tR))
  have π:=pi_bound (-p.last)
  push_cast at π
  by_cases sign : 0≤p.side
  · simp only [amount,ite_eq_left sign,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_max]
    linarith only [cv,value,π,mul_le_mul_of_nonneg_left nearD (Rat.cast_nonneg.mpr sign)]
  · simp only [amount,ite_eq_right sign,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_max]
    linarith only [cv,value,π,mul_le_mul_of_nonpos_left farD (Rat.cast_nonpos.mpr (le_of_lt (lt_of_not_ge sign)))]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Boundary
