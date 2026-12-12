module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.BoundaryBoxes

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Boundary
open Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan
open TwoEars.Fan.Double (Box)
noncomputable section

theorem miss {cut : Bool} {g a b V d x y : ℝ} (e : Edge cut g a b V d x y) (r : Box)
    (fit : TwoEars.Fan.Double.Fits r x y g) (xp : 0<r.x) (yp : 0<r.y) (X : r.X≤Classification.B17Profile.Switch.SeventeenProfile.q) (Y : r.Y≤Classification.B17Profile.Switch.SeventeenProfile.q)
    (bad : footMiss cut r) : False:=by
  obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩,tl,_⟩:=fit
  obtain ⟨u,v,F,G,span⟩:=e.footprint
  let slack : ℚ:=if cut then 0.44 else 0
  let U:=TwoEars.Fan.Single.footSq r.x r.X;let W:=TwoEars.Fan.Single.footSq r.y r.Y
  let t:=r.t-slack;let s:=t^2-U-W
  change 0<t ∧ 0<s ∧ 4*U*W<s^2 at bad
  have tp : (0:ℝ)<t:=Rat.cast_pos.mpr bad.1
  have sp : (0:ℝ)<s:=Rat.cast_pos.mpr bad.2.1
  have tight : 4*(U:ℝ)*(W:ℝ)<(s:ℝ)^2:=by exact_mod_cast bad.2.2
  have u2:=TwoEars.Fan.Single.foot_sq F xp X xl xu
  have v2:=TwoEars.Fan.Single.foot_sq G yp Y yl yu
  have same : (slack:ℝ)=(if cut then 0.44 else 0 : ℝ):=by cases cut <;> norm_num [slack]
  have bound : (t:ℝ)≤u+v:=by dsimp only [t];push_cast;rw [same];linarith only [tl,span]
  have sq:=pow_le_pow_left₀ tp.le bound 2
  have st : (s:ℝ)≤2*u*v:=by dsimp only [s];push_cast;linarith only [sq,u2,v2]
  have sq2:=pow_le_pow_left₀ sp.le st 2
  have mult:=mul_le_mul u2 v2 (sq_nonneg _) ((sq_nonneg _).trans u2)
  linarith only [tight,sq2,mult]

theorem leaf_sound {cut : Bool} {g a b V d x y : ℝ} (e : Edge cut g a b V d x y) (p : Price)
    (order : p.last≤p.first) (r : Box) (fit : TwoEars.Fan.Double.Fits r x y g) (ok : leaf cut p r=true) :
    (p.slope:ℝ)*g-V-(p.first:ℝ)*a-(p.last:ℝ)*b-(p.side:ℝ)*d≤(p.cap:ℝ):=by
  obtain ⟨xp,yp,X,Y,tl,tu,hit⟩:=of_decide_eq_true ok
  obtain ⟨low,_,raw⟩:=box_bounds e r fit xp yp tl tu
  have budget:=raw p
  obtain ⟨S,Sx,Sy,dist,_⟩:=e.located
  have total:=congrArg (fun z : ℝ=>(p.last:ℝ)*z) e.angles
  have q0 : 0≤(p.first:ℝ)-(p.last:ℝ):=sub_nonneg.mpr (Rat.cast_le.mpr order)
  have final (h : (amount p r:ℝ)-(p.cap:ℝ)≤((p.first:ℝ)-(p.last:ℝ))*a) :
      (p.slope:ℝ)*g-V-(p.first:ℝ)*a-(p.last:ℝ)*b-(p.side:ℝ)*d≤(p.cap:ℝ):=by
    linarith only [budget,total,h]
  rcases hit with no|no|done|⟨gt,pos,within,strict⟩
  · have up : d≤1:=by linarith only [dist,pow_le_pow_left₀ S.rod_pos.le S.rod_hi 2]
    have big : 1<(near r:ℝ):=by exact_mod_cast no
    linarith only [up,big,low]
  · exact (miss e r fit xp yp X Y no).elim
  · exact final (le_trans (sub_nonpos.mpr (Rat.cast_le.mpr done)) (mul_nonneg q0 S.ax.le))
  · let h:=needed p r
    have pp : (0:ℝ)<(h:ℝ):=Rat.cast_pos.mpr pos
    have limit : (r.T:ℝ)+(h:ℝ)≤3.141592:=by
      have hw : ((r.T+h:ℚ):ℝ)≤((3.141592:ℚ):ℝ):=by exact_mod_cast within
      push_cast at hw; norm_num at hw ⊢; linarith only [hw]
    have gl:=fit.2.2.1;have gu:=fit.2.2.2;have start : (0:ℝ)≤r.t:=Rat.cast_nonneg.mpr tl
    have hp : (h:ℝ)<Real.pi:=by linarith only [limit,S.tx,gu,Real.pi_gt_d6]
    have head := upper h
    have I : (r.t:ℝ)+(h:ℝ)∈Set.Icc 0 Real.pi:=⟨by linarith only [start,pp],by linarith only [gl,gu,limit,Real.pi_gt_d6]⟩
    have J : (r.T:ℝ)+(h:ℝ)∈Set.Icc 0 Real.pi:=⟨by linarith only [gu,S.tx,pp],by linarith only [limit,Real.pi_gt_d6]⟩
    have loT:=lower (r.t+h) (by push_cast;exact Real.sin_nonneg_of_nonneg_of_le_pi I.1 I.2)
    have hiT:=lower (r.T+h) (by push_cast;exact Real.sin_nonneg_of_nonneg_of_le_pi J.1 J.2)
    push_cast at loT hiT
    have floor:=(min_le_min loT hiT).trans (strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc I J
      ⟨(by linarith only [gl] : (r.t:ℝ)+(h:ℝ)≤g+(h:ℝ)),by linarith only [gu]⟩)
    have lower0 : 0≤min (lo (r.t+h):ℝ) (lo (r.T+h):ℝ):=le_min
      (Rat.cast_nonneg.mpr (le_max_left _ _)) (Rat.cast_nonneg.mpr (le_max_left _ _))
    have fee : (r.X:ℝ)*(hi h:ℝ)<(r.y:ℝ)*min (lo (r.t+h):ℝ) (lo (r.T+h):ℝ):=by exact_mod_cast strict
    have xpR : (0:ℝ)≤r.x:=(Rat.cast_pos.mpr xp).le
    have ypR : (0:ℝ)≤r.y:=(Rat.cast_pos.mpr yp).le
    have positive:=Real.sin_nonneg_of_nonneg_of_le_pi pp.le hp.le
    have compare : S.x*Real.sin (h:ℝ)<S.y*Real.sin (g+(h:ℝ)):=by
      rw [Sx,Sy]
      exact (mul_le_mul fit.1.2 head positive ((xpR.trans fit.1.1).trans fit.1.2)).trans_lt
        (fee.trans_le (mul_le_mul fit.2.1.1 floor lower0 (ypR.trans fit.2.1.1)))
    have atA:=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.angle_floor S pp hp compare
    have gap : 0<p.first-p.last:=sub_pos.mpr gt
    have hh : amount p r-p.cap≤(p.first-p.last)*h:=by
      have z:=Int.le_ceil (100000*((amount p r-p.cap)/(p.first-p.last)))
      rw [mul_comm (p.first-p.last) h]
      apply (div_le_iff₀ gap).mp
      dsimp only [h,needed,DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.ceil5]
      linarith only [z]
    have HH : (amount p r:ℝ)-(p.cap:ℝ)≤((p.first:ℝ)-(p.last:ℝ))*(h:ℝ):=by exact_mod_cast hh
    exact final (HH.trans (mul_le_mul_of_nonneg_left atA q0))

theorem paid {cut : Bool} {g a b V d x y : ℝ} (e : Edge cut g a b V d x y) (p : Price)
    (order : p.last≤p.first) (cl cr : Bool) (X : cl=true → x≤3.805) (Y : cr=true → y≤3.805)
    (n : ℕ) (check : tree cut p n (box cut cl cr)=true) :
    (p.slope:ℝ)*g-V-(p.first:ℝ)*a-(p.last:ℝ)*b-(p.side:ℝ)*d≤(p.cap:ℝ):=by
  have visit (k : ℕ) (r : Box) (fit : TwoEars.Fan.Double.Fits r x y g) (yes : tree cut p k r=true) :
      (p.slope:ℝ)*g-V-(p.first:ℝ)*a-(p.last:ℝ)*b-(p.side:ℝ)*d≤(p.cap:ℝ):=by
    induction k generalizing r with
    | zero=>exact leaf_sound e p order r fit yes
    | succ k ih=>
      simp only [tree,Bool.or_eq_true,Bool.and_eq_true] at yes
      rcases yes with done|⟨left,right⟩
      · exact leaf_sound e p order r fit done
      rcases TwoEars.Fan.Double.choose_half r (axis r) fit with h|h
      · exact ih _ h left
      · exact ih _ h right
  obtain ⟨S,_,_,_,_⟩:=e.located
  apply visit n (box cut cl cr) _ check
  refine ⟨⟨by simpa only [box,Rat.cast_sub,Rat.cast_one] using e.xrange.1,?_⟩,
    ⟨by simpa only [box,Rat.cast_sub,Rat.cast_one] using e.yrange.1,?_⟩,
    by simpa only [box,Rat.cast_zero] using S.tx.le,?_⟩
  · cases cl <;> simp only [box,Bool.false_eq_true,ite_false,ite_true,Rat.cast_ofScientific]
    · exact e.xrange.2
    · exact X rfl
  · cases cr <;> simp only [box,Bool.false_eq_true,ite_false,ite_true,Rat.cast_ofScientific]
    · exact e.yrange.2
    · exact Y rfl
  · cases cut <;> simpa only [box,Bool.false_eq_true,ite_false,ite_true,Rat.cast_ofScientific] using e.short

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Boundary
