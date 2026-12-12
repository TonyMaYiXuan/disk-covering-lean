module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.Footprint

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeEdge.Price
open Root (upperRadius upperRadiusQ)

open DiskCovering.N30.Lower.Classification.ShortCaps (RodPrice)
open scoped BigOperators
noncomputable section

def sine (l : ℚ) : ℚ := max 0 (Exact.Interval.RationalTrig.sinRadianBounds (l/2)).1
def cosine (u : ℚ) : ℚ := max 0 (Exact.Interval.RationalTrig.cosRadianBounds (u/2)).1

def leaf (w : RodPrice) (l u : ℚ) : Bool :=
  let c:=w.cosUpper l
  let b:=DiskCovering.N30.Lower.Classification.AngleSupport.lowerRoot c 21 0 c
  let z:=2*b*sine l
  let y:=w.loss-w.slope*u+2*b^2*sine l*cosine u
  decide (c^2<1-upperRadiusQ^2 ∨
    (0≤b ∧ b≤c ∧ 2*c*b<b^2+1-upperRadiusQ^2 ∧ 0<y ∧
      (108*upperRadiusQ^4<y^2 ∨
       (4*upperRadiusQ≤z ∧ (z+2*upperRadiusQ)^3*(6*upperRadiusQ-z)<4*y^2))))

def check (w : RodPrice) : ℕ → ℚ → ℚ → Bool
  | 0,l,u => leaf w l u
  | n+1,l,u => leaf w l u || (check w n l ((l+u)/2) && check w n ((l+u)/2) u)

private theorem decreasing {r z x : ℝ} (hr : 0≤r) (hz : 4*r≤z) (hx : z≤x) :
    (x+2*r)^3*(6*r-x)≤(z+2*r)^3*(6*r-z) := by
  let t:=z-4*r
  let g:=x-z
  have tn : 0≤t:=sub_nonneg.mpr hz
  have gn : 0≤g:=sub_nonneg.mpr hx
  have id : (z+2*r)^3*(6*r-z)-(x+2*r)^3*(6*r-x)=
      g^4+16*g^3*r+4*g^3*t+72*g^2*r^2+48*g^2*r*t+6*g^2*t^2+
        144*g*r^2*t+48*g*r*t^2+4*g*t^3:=by dsimp [t,g]; ring
  exact sub_nonneg.mp (by rw [id]; positivity)

theorem lower_radius {h d : ℝ} {l : ℚ} (w : RodPrice)
    (h0 : 0≤h) (_l0 : 0≤l) (lo : (l:ℝ)≤d) (hi : d≤2)
    (foot : h^2+1-upperRadius^2≤2*h*Real.cos (max 0 (d/2-(w.span-1:ℕ)*(11/50)))) :
    let c:=w.cosUpper l
    let b:=DiskCovering.N30.Lower.Classification.AngleSupport.lowerRoot c 21 0 c
    ¬c^2<1-upperRadiusQ^2 ∧
      (b≤c → 2*c*b<b^2+1-upperRadiusQ^2 → (b:ℝ)≤h) := by
  let t : ℚ:=max 0 (l/2-(w.span-1:ℕ)*(11/50))
  let a : ℝ:=max 0 (d/2-(w.span-1:ℕ)*(11/50))
  let c:=w.cosUpper l
  let b:=DiskCovering.N30.Lower.Classification.AngleSupport.lowerRoot c 21 0 c
  have t0 : 0≤t:=le_max_left _ _
  have ta : (t:ℝ)≤a:=by
    dsimp [a,t]; push_cast
    exact max_le_max_left _ (by linarith only [lo])
  have au : a≤2:=max_le (by norm_num) (by have:=Nat.cast_nonneg (α:=ℝ) (w.span-1); linarith only [this,hi])
  have t7 : |t|≤7:=by rw [abs_of_nonneg t0]; exact_mod_cast (show (t:ℝ)≤7 by linarith only [ta,au])
  have cs:=(Real.cos_le_cos_of_nonneg_of_le_pi (Rat.cast_nonneg.mpr t0) (au.trans (by linarith [Real.pi_gt_three])) ta).trans
    (Exact.Interval.RationalTrig.cosRadian_enclosed t t7).2
  have hh : h^2+1-(upperRadiusQ:ℝ)^2≤2*h*(c:ℝ):=foot.trans (mul_le_mul_of_nonneg_left cs (by linarith))
  constructor
  · intro bad
    have bb : (c:ℝ)^2<1-(upperRadiusQ:ℝ)^2:=by exact_mod_cast bad
    nlinarith only [hh,bb,sq_nonneg (h-(c:ℝ))]
  · intro bc strict
    have bc':=(Rat.cast_le.mpr bc : (b:ℝ)≤(c:ℝ))
    have st : 2*(c:ℝ)*(b:ℝ)<(b:ℝ)^2+1-(upperRadiusQ:ℝ)^2:=by exact_mod_cast strict
    by_contra! bad
    nlinarith only [hh,st,mul_nonneg (sub_nonneg.mpr bad.le) (show 0≤2*(c:ℝ)-h-(b:ℝ) by linarith)]

theorem half_angles {l u : ℚ} {d : ℝ} (l0 : 0≤l) (hi : u≤2)
    (dl : (l:ℝ)≤d) (du : d≤(u:ℝ)) :
    (sine l:ℝ)≤Real.sin (d/2) ∧ (cosine u:ℝ)≤Real.cos (d/2) := by
  have a:=(Rat.cast_nonneg.mpr l0 : 0≤(l:ℝ))
  have b : (u:ℝ)≤2:=by exact_mod_cast hi
  have lu:=Rat.cast_le.mp (dl.trans du)
  have su:=Exact.Interval.RationalTrig.sinRadian_enclosed (l/2) (by rw [abs_of_nonneg (by linarith)]; linarith : |l/2|≤7)
  have cu:=Exact.Interval.RationalTrig.cosRadian_enclosed (u/2) (by rw [abs_of_nonneg (by linarith)]; linarith : |u/2|≤7)
  have s:=Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi/2)≤(l:ℝ)/2 by linarith [Real.pi_pos])
    (show d/2≤Real.pi/2 by linarith [Real.pi_gt_three]) (show (l:ℝ)/2≤d/2 by linarith)
  have c:=Real.cos_le_cos_of_nonneg_of_le_pi (show 0≤d/2 by linarith)
    (show (u:ℝ)/2≤Real.pi by linarith [Real.pi_gt_three]) (show d/2≤(u:ℝ)/2 by linarith)
  unfold sine cosine
  push_cast
  constructor
  · apply max_le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three]))
    exact (by simpa only [Rat.cast_div,Rat.cast_ofNat] using su.1 : _≤Real.sin ((l:ℝ)/2)).trans s
  · apply max_le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩)
    exact (by simpa only [Rat.cast_div,Rat.cast_ofNat] using cu.1 : _≤Real.cos ((u:ℝ)/2)).trans c

structure Geometry (w : RodPrice) (d x K C : ℝ) where
  h : ℝ
  nonneg : 0≤h
  foot : h^2+1-upperRadius^2≤2*h*Real.cos (max 0 (d/2-(w.span-1:ℕ)*(11/50)))
  cross_eq : C=h^2*(2*Real.sin (d/2)*Real.cos (d/2))
  chord : 2*h*Real.sin (d/2)≤x
  cap : (2*upperRadius≤x → 16*K^2≤(x+2*upperRadius)^3*(6*upperRadius-x)) ∧ K^2≤27*upperRadius^4

private theorem leaf_sound {w : RodPrice} {l u : ℚ} {d x K C : ℝ}
    (G : Geometry w d x K C) (hm : 0≤w.slope) (ok : leaf w l u=true)
    (l0 : 0≤l) (hi : u≤2) (dl : (l:ℝ)≤d) (du : d≤(u:ℝ)) :
    -2*K<(w.loss:ℝ)-(w.slope:ℝ)*d+C := by
  let c:=w.cosUpper l
  let b:=DiskCovering.N30.Lower.Classification.AngleSupport.lowerRoot c 21 0 c
  let z:=2*b*sine l
  let y:=w.loss-w.slope*u+2*b^2*sine l*cosine u
  have hi' : (u:ℝ)≤2:=by exact_mod_cast hi
  have R:=lower_radius w G.nonneg l0 dl (du.trans hi') G.foot
  have data : c^2<1-upperRadiusQ^2 ∨ (0≤b ∧ b≤c ∧ 2*c*b<b^2+1-upperRadiusQ^2 ∧ 0<y ∧
      (108*upperRadiusQ^4<y^2 ∨ (4*upperRadiusQ≤z ∧ (z+2*upperRadiusQ)^3*(6*upperRadiusQ-z)<4*y^2))):=of_decide_eq_true ok
  obtain ⟨b0,bc,st,yp,choice⟩:=data.resolve_left R.1
  have bh:=R.2 bc st
  have b0' : (0:ℝ)≤(b:ℝ):=Rat.cast_nonneg.mpr b0
  have sl : 0≤(sine l:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
  have cu : 0≤(cosine u:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
  obtain ⟨hs,hc⟩:=half_angles l0 hi dl du
  have product:=mul_le_mul (mul_le_mul (pow_le_pow_left₀ b0' bh 2) hs sl (sq_nonneg G.h))
    hc cu (mul_nonneg (sq_nonneg G.h) (sl.trans hs))
  have edge:=mul_le_mul bh hs sl G.nonneg
  have zx : (z:ℝ)≤x:=by dsimp [z]; push_cast; linarith only [edge,G.chord]
  have price : (y:ℝ)≤(w.loss:ℝ)-(w.slope:ℝ)*d+C:=by
    dsimp [y]; push_cast
    linarith only [product,G.cross_eq,mul_le_mul_of_nonneg_left du (Rat.cast_nonneg.mpr hm)]
  have yp' : (0:ℝ)<(y:ℝ):=Rat.cast_pos.mpr yp
  apply lt_of_lt_of_le _ price
  rcases choice with coarse|⟨late,bill⟩
  · have H : 108*upperRadius^4<(y:ℝ)^2:=by unfold upperRadius; exact_mod_cast coarse
    by_contra! bad
    have q:=pow_le_pow_left₀ yp'.le bad 2
    linarith only [H,G.cap.2,q]
  · have H : 4*upperRadius≤(z:ℝ):=by unfold upperRadius; exact_mod_cast late
    have J : ((z:ℝ)+2*upperRadius)^3*(6*upperRadius-(z:ℝ))<4*(y:ℝ)^2:=by unfold upperRadius; exact_mod_cast bill
    have s:=decreasing (show 0≤upperRadius by norm_num [upperRadius,upperRadiusQ]) H zx
    have p:=G.cap.1 (by have:=H.trans zx; linarith [show 0≤upperRadius by norm_num [upperRadius,upperRadiusQ]])
    have k : 4*K^2<(y:ℝ)^2:=by linarith only [J,s,p]
    by_contra! bad
    have q:=pow_le_pow_left₀ yp'.le bad 2
    linarith only [k,q]

theorem sound {w : RodPrice} {d x K C : ℝ} (G : Geometry w d x K C) (hm : 0≤w.slope)
    (depth : ℕ) {l u : ℚ} (h : check w depth l u=true)
    (l0 : 0≤l) (hi : u≤2) (dl : (l:ℝ)≤d) (du : d≤(u:ℝ)) :
    -2*K<(w.loss:ℝ)-(w.slope:ℝ)*d+C := by
  induction depth generalizing l u with
  | zero => exact leaf_sound G hm h l0 hi dl du
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp h with direct|kids
    · exact leaf_sound G hm direct l0 hi dl du
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp kids
    have lu:=Rat.cast_le.mp (dl.trans du)
    by_cases e : d≤(((l+u)/2:ℚ):ℝ)
    · exact ih left l0 (by linarith) dl e
    · exact ih right (by linarith) hi (le_of_not_ge e) du

end
end DiskCovering.N30.Lower.Classification.ThreeEdge.Price
