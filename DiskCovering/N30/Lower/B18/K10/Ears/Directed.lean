module

public import DiskCovering.N30.Lower.B18.K10.Ears.ArcAtlas
public import DiskCovering.N30.Lower.B18.K10.Ears.Box
public import DiskCovering.N30.Lower.B18.K10.Ears.Ordinary

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarDirected
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile K9.Shell.Ears.NinePath K9.Shell.Ears.TwoEars.Fan TwoEars.Fan K9.Shell.Ears.NinePath.Ring
open DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarVariance DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarBox

def partUpper (j : Fin 4) (i : Nat) (l u : ℚ) := max (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.blend j i l) (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.blend j i u)
def partLower (j : Fin 4) (i : Nat) (l u : ℚ) := min (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.blend j i l) (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.blend j i u)
def need (cut : Bool) (j : Fin 3) (i k : Nat) (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) : ℚ:=
  if cut then -2.3345-partLower 3 i r.x r.X-partLower 3 k r.y r.Y
  else -1.65146+partUpper j.succ i r.x r.X-partLower j.castSucc k r.y r.Y

def demand (cut : Bool) (i k : Nat) (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) : ℚ:=
  max (need cut 0 i k r) (max (need cut 1 i k r) (need cut 2 i k r))

def trimmed (cut : Bool) (b : K9.Shell.Ears.TwoEars.Fan.Double.Box) : K9.Shell.Ears.TwoEars.Fan.Double.Box:= {b with T:=min b.T (footCap cut b)}
def gapSq (b : K9.Shell.Ears.TwoEars.Fan.Double.Box) := b.gap^2
def farSq (b : K9.Shell.Ears.TwoEars.Fan.Double.Box) :=
  min (K9.Shell.Ears.NinePath.Ring.Boundary.far b) (81/400+b.X*b.Y*(K9.Shell.Ears.NinePath.Ring.Boundary.hi (b.T/2))^2)
def essential (cut : Bool) (i k : Nat) (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) : Bool:=
  let E:=demand cut i k r
  let B:=trimmed cut (image r)
  decide (0≤r.x ∧ r.X≤2 ∧ 0≤r.y ∧ r.Y≤2 ∧ 0< B.x ∧ 0<B.y ∧ B.X≤Classification.B17Profile.Switch.SeventeenProfile.q ∧ B.Y≤Classification.B17Profile.Switch.SeventeenProfile.q ∧
    0≤B.t ∧ B.T≤0.566) &&
  (decide (B.T<B.t ∨ B.X<B.x ∨ B.Y<B.y ∨ 81/100<gapSq B ∨ 1<K9.Shell.Ears.NinePath.Ring.Boundary.near B ∨ (cut=false ∧ E≤ -1.65146)) ||
    DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcAtlas.accepted (K9.Shell.Ears.NinePath.Ring.Boundary.near B) (farSq B) (-E-K9.Shell.Ears.NinePath.Ring.Boundary.amount curve B))

def axis (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) : Fin 3 :=
  if 5*(r.T-r.t)≥max (r.X-r.x) (r.Y-r.y) then 0
  else if r.Y-r.y≥r.X-r.x then 1 else 2

def tree (cut : Bool) (i k : Nat) : Nat→K9.Shell.Ears.TwoEars.Fan.Double.Box→Bool
  | 0,r=>essential cut i k r
  | n+1,r=>essential cut i k r || (tree cut i k n (r.children (axis r)).1 && tree cut i k n (r.children (axis r)).2)

def box (cut : Bool) (i k : Nat) : K9.Shell.Ears.TwoEars.Fan.Double.Box:=
  ⟨i/50,(i+1)/50,k/50,(k+1)/50,0,if cut then 0.5654 else 0.44⟩

noncomputable section
def ask (cut : Bool) (j : Fin 3) (x y : ℝ) : ℝ:=
  if cut then -2.3345-potential 3 x-potential 3 y
  else -1.65146+potential j.succ x-potential j.castSucc y

theorem posted {cut : Bool} {x y g : ℝ} (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) (fit : K9.Shell.Ears.TwoEars.Fan.Double.Fits r (coordinate x) (coordinate y) g)
    (i k : Nat) (ix : ⌊50*coordinate x⌋₊=i) (iy : ⌊50*coordinate y⌋₊=k)
    (j : Fin 3) : ask cut j x y≤(demand cut i k r:ℝ):=by
  have a (j : Fin 4) : (partLower j i r.x r.X:ℝ)≤potential j x ∧
      potential j x≤(partUpper j i r.x r.X:ℝ):=by
    simpa only [potential,ix,partLower,partUpper,Rat.cast_min,Rat.cast_max] using
      blade (j:=j) (i:=i) fit.1.1 fit.1.2
  have b (j : Fin 4) : (partLower j k r.y r.Y:ℝ)≤potential j y ∧
      potential j y≤(partUpper j k r.y r.Y:ℝ):=by
    simpa only [potential,iy,partLower,partUpper,Rat.cast_min,Rat.cast_max] using
      blade (j:=j) (i:=k) fit.2.1.1 fit.2.1.2
  have bound:ask cut j x y≤(need cut j i k r:ℝ):=by
    cases cut
    · simp only [ask,need,Bool.false_eq_true,↓reduceIte]
      push_cast; norm_num; linarith only [(a j.succ).2,(b j.castSucc).1]
    · simp only [ask,need,↓reduceIte]
      push_cast; norm_num; linarith only [(a 3).1,(b 3).1]
  apply bound.trans
  simp only [demand,Rat.cast_max]
  fin_cases j
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem tighter {c : Bool} {g a b V d x y : ℝ} (e : Edge c g a b V d x y)
    (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) (fit : K9.Shell.Ears.TwoEars.Fan.Double.Fits r x y g) (xl : 0<r.x) (yl : 0<r.y)
    (gl : 0≤r.t) (gh : r.T≤0.566) (variance : (x-y)^2≤81/100) :
    (gapSq r:ℝ)≤81/100 ∧ d≤(farSq r:ℝ):=by
  obtain ⟨⟨lx,hx⟩,⟨ly,hy⟩,ltp,htp⟩:=fit
  have x0:0≤x:=(Rat.cast_pos.mpr xl).le.trans lx
  have y0:0≤y:=(Rat.cast_pos.mpr yl).le.trans ly
  have L : (0:ℝ)≤(r.t:ℝ):=Rat.cast_nonneg.mpr gl
  have H:(r.T:ℝ)≤0.566:=by
    have h : (r.T:ℝ)≤((0.566:ℚ):ℝ):=Rat.cast_le.mpr gh
    norm_num at h ⊢; linarith only [h]
  have G:0≤g:=L.trans ltp
  obtain ⟨S,_,_,dist,formula⟩:=e.located
  have h:=K9.Shell.Ears.NinePath.Ring.Boundary.upper (r.T/2)
  push_cast at h
  have sin:=Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [G,Real.pi_pos]:-(Real.pi/2)≤g/2)
    (by linarith only [H,Real.pi_gt_d6]:(r.T:ℝ)/2≤Real.pi/2) (by linarith only [htp])
  have sq:=pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [G]:0≤g/2)
    (by linarith only [htp,H,Real.pi_gt_d6])) (sin.trans h) 2
  have mult:=mul_le_mul (mul_le_mul hx hy y0 (x0.trans hx)) sq (sq_nonneg _)
    (mul_nonneg (x0.trans hx) (y0.trans hy))
  have ag : (r.gap:ℝ)≤|x-y|:=by
    simp only [K9.Shell.Ears.TwoEars.Fan.Double.Box.gap,Rat.cast_max,Rat.cast_sub,Rat.cast_zero,max_le_iff]
    exact ⟨abs_nonneg _,by linarith only [lx,hy,le_abs_self (x-y)],by linarith only [hx,ly,neg_le_abs (x-y)]⟩
  have diff:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _) : 0≤(r.gap:ℝ)) ag 2
  rw [sq_abs] at diff
  refine ⟨by simpa only [gapSq,Rat.cast_pow] using diff.trans variance,?_⟩
  simp only [farSq,Rat.cast_min,le_min_iff]
  refine ⟨(K9.Shell.Ears.NinePath.Ring.Boundary.box_bounds e r ⟨⟨lx,hx⟩,⟨ly,hy⟩,ltp,htp⟩ xl yl gl gh).2.1,?_⟩
  push_cast
  nlinarith only [dist,formula,mult,variance]

theorem leaf_sound {cut : Bool} {g a b V d x y : ℝ} (e : Edge cut g a b V d x y)
    (variance : (x-y)^2≤81/100)
    (F : ∃t u : ℝ,Foot x t ∧ Foot y u ∧ g≤t+u+(if cut then 0.44 else 0))
    (base : cut=false → 7.85*g-1.65146≤V-chordCapacity (9/20) (Real.sqrt d))
    (i k : Nat) (ix : ⌊50*coordinate x⌋₊=i) (iy : ⌊50*coordinate y⌋₊=k)
    (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) (fit : K9.Shell.Ears.TwoEars.Fan.Double.Fits r (coordinate x) (coordinate y) g)
    (acc : essential cut i k r=true) (j : Fin 3) :
    7.85*g+ask cut j x y≤V-chordCapacity (9/20) (Real.sqrt d):=by
  let E:=demand cut i k r
  let A:=image r
  let B:=trimmed cut A
  have term:=posted (cut:=cut) r fit i k ix iy j
  obtain ⟨limits,yes⟩:=Bool.and_eq_true_iff.mp acc
  obtain ⟨x0,X,y0,Y,lx,ly,hx,hy,gl,gh⟩:=of_decide_eq_true limits
  have measured:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarBox.measured e r fit x0 X y0 Y
  have bound:=foot_bound A measured lx hx ly hy F
  have atB : K9.Shell.Ears.TwoEars.Fan.Double.Fits B x y g:=
    ⟨measured.1,measured.2.1,measured.2.2.1,by
      change g≤((min A.T (footCap cut A):ℚ):ℝ)
      rw [Rat.cast_min];exact le_min measured.2.2.2 bound⟩
  obtain ⟨S,_,_,dd,_⟩:=e.located
  have d0:0≤d:=by linarith only [dd,sq_nonneg S.rod]
  have d1:d≤1:=by linarith only [dd,pow_le_pow_left₀ S.rod_pos.le S.rod_hi 2]
  have squared:=Real.sq_sqrt d0
  have root1:Real.sqrt d≤1:=(sq_le_sq₀ (Real.sqrt_nonneg d) (by norm_num : (0:ℝ)≤1)).mp (by simpa only [squared,one_pow] using d1)
  have tight:=tighter e B atB lx ly gl gh variance
  obtain ⟨near,_,raw⟩:=K9.Shell.Ears.NinePath.Ring.Boundary.box_bounds e B atB lx ly gl gh
  rcases Bool.or_eq_true_iff.mp yes with dead|ok
  · rcases of_decide_eq_true dead with gbad|xbad|ybad|var|rod|⟨ordinary,small⟩
    · exact False.elim ((not_lt_of_ge (atB.2.2.1.trans atB.2.2.2)) (Rat.cast_lt.mpr gbad))
    · exact False.elim ((not_lt_of_ge (atB.1.1.trans atB.1.2)) (Rat.cast_lt.mpr xbad))
    · exact False.elim ((not_lt_of_ge (atB.2.1.1.trans atB.2.1.2)) (Rat.cast_lt.mpr ybad))
    · have flag:(81:ℝ)/100<(gapSq B:ℝ):=by
        have h : ((81/100:ℚ):ℝ)<(gapSq B:ℝ):=Rat.cast_lt.mpr var
        push_cast at h; exact h
      exact False.elim ((not_lt_of_ge tight.1) flag)
    · have flag:1<(K9.Shell.Ears.NinePath.Ring.Boundary.near B:ℝ):=by exact_mod_cast rod
      exact False.elim ((not_lt_of_ge (near.trans d1)) flag)
    · have paid:=base ordinary
      have free:(E:ℝ)≤ -1.65146:=by
        have h : (E:ℝ)≤((-1.65146:ℚ):ℝ):=Rat.cast_le.mpr small
        norm_num at h ⊢; linarith only [h]
      linarith only [term,free,paid]
  · have payment:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcAtlas.sound (K9.Shell.Ears.NinePath.Ring.Boundary.near B) (farSq B) (-E-K9.Shell.Ears.NinePath.Ring.Boundary.amount curve B) ok
      (Real.sqrt d) (Real.sqrt_nonneg _) root1 (by rwa [squared]) (by rw [squared];exact tight.2)
    have angle:=raw curve
    have h1 : (curve.slope:ℝ)=7.85:=by norm_num [curve]
    have h2 : (curve.last:ℝ)=0:=by norm_num [curve]
    have h3 : (curve.side:ℝ)=0:=by norm_num [curve]
    rw [h1,h2,h3] at angle
    dsimp only [DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcPrice.price] at payment
    push_cast at payment
    linarith only [angle,payment,term]

theorem sound {cut : Bool} {g a b V d x y : ℝ} (e : Edge cut g a b V d x y)
    (variance : (x-y)^2≤81/100)
    (F : ∃t u : ℝ,Foot x t ∧ Foot y u ∧ g≤t+u+(if cut then 0.44 else 0))
    (base : cut=false → 7.85*g-1.65146≤V-chordCapacity (9/20) (Real.sqrt d))
    (i k : Nat) (ix : ⌊50*coordinate x⌋₊=i) (iy : ⌊50*coordinate y⌋₊=k)
    (depth : Nat) (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) (fit : K9.Shell.Ears.TwoEars.Fan.Double.Fits r (coordinate x) (coordinate y) g)
    (acc : tree cut i k depth r=true) (j : Fin 3) :
    7.85*g+ask cut j x y≤V-chordCapacity (9/20) (Real.sqrt d):=by
  induction depth generalizing r with
  | zero=>exact leaf_sound e variance F base i k ix iy r fit acc j
  | succ n ih=>
    simp only [tree,Bool.or_eq_true,Bool.and_eq_true] at acc
    rcases acc with top|⟨lower,upper⟩
    · exact leaf_sound e variance F base i k ix iy r fit top j
    rcases K9.Shell.Ears.TwoEars.Fan.Double.choose_half r (axis r) fit with placement|placement
    · exact ih _ placement lower
    · exact ih _ placement upper

theorem root {cut : Bool} {g a b V d x y : ℝ} (e : Edge cut g a b V d x y)
    (variance : (x-y)^2≤81/100)
    (F : ∃t u : ℝ,Foot x t ∧ Foot y u ∧ g≤t+u+(if cut then 0.44 else 0))
    (base : cut=false → 7.85*g-1.65146≤V-chordCapacity (9/20) (Real.sqrt d))
    (depth : Nat) (acc : ∀i k : Fin 79,tree cut i.val k.val depth (box cut i.val k.val)=true)
    (j : Fin 3) : 7.85*g+ask cut j x y≤V-chordCapacity (9/20) (Real.sqrt d):=by
  have locate (z : ℝ) (h : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤z ∧ z≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)) :
      ∃i : Fin 79,⌊50*coordinate z⌋₊=i.val ∧ (i.val:ℝ)/50≤coordinate z ∧ coordinate z≤(i.val+1)/50:=by
    have bounds:=original h.1 h.2
    let v:=⌊50*coordinate z⌋₊
    have L:(v:ℝ)≤50*coordinate z:=Nat.floor_le (mul_nonneg (by norm_num) bounds.1)
    have H:50*coordinate z<(v:ℝ)+1:=Nat.lt_floor_add_one _
    have num:(v:ℝ)<79:=by linarith only [L,bounds.2.1,Real.pi_lt_d6]
    have valid:v<79:=by exact_mod_cast num
    exact ⟨⟨v,valid⟩,rfl,by linarith only [L],by linarith only [H]⟩
  obtain ⟨i,withI,I,J⟩:=locate x e.xrange
  obtain ⟨k,withK,K,L⟩:=locate y e.yrange
  obtain ⟨S,_,_,_,_⟩:=e.located
  have fit:K9.Shell.Ears.TwoEars.Fan.Double.Fits (box cut i.val k.val) (coordinate x) (coordinate y) g:=by
    dsimp only [box,K9.Shell.Ears.TwoEars.Fan.Double.Fits]
    push_cast
    refine ⟨⟨I,J⟩,⟨K,L⟩,S.tx.le,?_⟩
    cases cut
    · have hs:=e.short; simp only [Bool.false_eq_true,↓reduceIte] at hs ⊢; norm_num at hs ⊢; exact hs
    · have hs:=e.short; simp only [↓reduceIte] at hs ⊢; norm_num at hs ⊢; exact hs
  exact sound e variance F base i.val k.val withI withK depth _ fit (acc i k) j

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarDirected
