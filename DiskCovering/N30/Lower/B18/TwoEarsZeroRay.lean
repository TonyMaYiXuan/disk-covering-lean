module

public import DiskCovering.N30.Lower.B18.TwoEarsWidths
meta import DiskCovering.N30.Lower.B18.TwoEarsWidths

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.B18.TwoEars.Endpoints
open scoped BigOperators
noncomputable section

def ceil5 (t : ℚ):=((⌈100000*t⌉:ℤ):ℚ)/100000
def large (i : Fin 8):=min (high i) 3.76
def lowerCost (i j : Fin 8) (l u : ℚ):=low i*low j*(loSin l u/2+4/3*(loSin (l/2) (u/2))^2)
def target (i j : Fin 8) (l u : ℚ):=ceil5 ((1.19+9.5*u-lowerCost i j l u-allowance j)/(5/4))
def leaf (i j : Fin 8) (l u : ℚ):Bool:=
  let t:=target i j l u
  decide (large i<low i ∨ (|mid l u|≤7 ∧ |mid (l/2) (u/2)|≤7 ∧
    (t≤0 ∨ (t≤3.1415 ∧ u+t≤3.1415 ∧ |t|≤7 ∧ |mid (l+t) (u+t)|≤7 ∧
      large i*hiSin t t<low j*loSin (l+t) (u+t)))))

def tree (i j : Fin 8) : ℕ→ℚ→ℚ→Bool
  | 0,l,u=>leaf i j l u
  | n+1,l,u=>leaf i j l u || (tree i j n l (mid l u) && tree i j n (mid l u) u)

theorem cut_checked : ∀ i j : Fin 8,tree i j 18 0.064 0.5654=true:=by native_decide

private theorem ceil_bound (t : ℚ) : t≤ceil5 t:=by
  have v:=Int.le_ceil (100000*t)
  dsimp only [ceil5]
  linarith only [v]

theorem angle_floor {t a v h : ℝ} (S : CutAngles t a v) (pos : 0<h) (small : h<Real.pi)
    (compare : S.x*Real.sin h<S.y*Real.sin (t+h)) : h≤a:=by
  let _:=pos
  have st:=Real.sin_pos_of_pos_of_lt_pi S.tx (by linarith only [S.sum,S.ax])
  have sa:=Real.sin_pos_of_pos_of_lt_pi S.ax (by linarith only [S.sum,S.tx])
  have y0 : 0<S.y:=(by norm_num [floorR] : (0:ℝ)<(floorR:ℝ)).trans_le S.flr
  have ratio : S.x*Real.sin a=S.y*Real.sin (t+a):=by
    apply mul_left_cancel₀ S.rod_pos.ne'
    linear_combination S.y*S.atE-S.x*S.atC
  have bigger:=mul_lt_mul_of_pos_right compare sa
  have id : (S.y*Real.sin (t+h)-S.x*Real.sin h)*Real.sin a=S.y*Real.sin t*Real.sin (a-h):=by
    rw [Real.sin_add] at ratio
    rw [Real.sin_add,Real.sin_sub]
    linear_combination -Real.sin h*ratio
  have sign : 0<Real.sin (a-h):=pos_of_mul_pos_right (show 0<S.y*Real.sin t*Real.sin (a-h) by linarith only [id,bigger]) (mul_pos y0 st).le
  by_contra! nope
  have neg:=Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr nope.le) (by linarith only [S.ax,small])
  linarith only [sign,neg]

theorem paid {t a v : ℝ} (S : CutAngles t a v) (i j : Fin 8)
    (xl : (low i:ℝ)≤S.x) (xu : S.x≤(large i:ℝ)) (yl : (low j:ℝ)≤S.y)
    (tmin : 0.064≤t) (chord : 4*S.x*S.y*(Real.sin (t/2))^2≤S.rod^2) :
    1.19+9.5*t≤v+1.25*a+S.rod^2/3+(allowance j:ℝ):=by
  have xx : 0≤(low i:ℝ):=Rat.cast_nonneg.mpr (low_nonneg i)
  have yy : 0≤(low j:ℝ):=Rat.cast_nonneg.mpr (low_nonneg j)
  have xy:=mul_le_mul xl yl yy (xx.trans xl)
  have xp:=xx.trans xl
  have yp:=yy.trans yl
  have leafProof (l u : ℚ) (loc : (l:ℝ)≤t ∧ t≤(u:ℝ)) (yes : leaf i j l u=true) :
      1.19+9.5*t≤v+1.25*a+S.rod^2/3+(allowance j:ℝ):=by
    dsimp only [leaf] at yes
    rcases of_decide_eq_true yes with bad|⟨wt,wh,cut⟩
    · have e : (large i:ℝ)<(low i:ℝ):=by exact_mod_cast bad
      linarith only [e,xl,xu]
    have st:= (enclosure l u wt loc.1 loc.2 (Real.sin_nonneg_of_nonneg_of_le_pi S.tx.le (by linarith only [S.sum,S.ax]))).1
    have sh:=(enclosure (l/2) (u/2) (a:=t/2) wh (by push_cast;linarith only [loc.1]) (by push_cast;linarith only [loc.2])
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [S.tx]) (by linarith only [S.sum,S.ax,Real.pi_pos]))).1
    have l0 : 0≤(loSin l u:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
    have h0 : 0≤(loSin (l/2) (u/2):ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
    have tax : (lowerCost i j l u:ℝ)≤v+S.rod^2/3:=by
      have first:=mul_le_mul xy st l0 (mul_nonneg xp yp)
      have second:=mul_le_mul xy (pow_le_pow_left₀ h0 sh 2) (sq_nonneg _) (mul_nonneg xp yp)
      dsimp only [lowerCost];push_cast
      linarith only [first,second,S.measured,chord]
    let h:=target i j l u
    have bound : 1.19+9.5*(u:ℝ)-(lowerCost i j l u:ℝ)-(allowance j:ℝ)≤(5/4)*(h:ℝ):=by
      have e:=ceil_bound ((1.19+9.5*u-lowerCost i j l u-allowance j)/(5/4))
      change _≤h at e
      have r : 1.19+9.5*u-lowerCost i j l u-allowance j≤(5/4)*h:=by linarith only [e]
      have rc:=Rat.cast_le (K:=ℝ).mpr r
      push_cast at rc
      norm_num at rc ⊢
      linarith only [rc]
    have good : (h:ℝ)≤a:=by
      rcases cut with done|⟨cap,wcap,w₁,w₂,cond⟩
      · exact (Rat.cast_nonpos.mpr done).trans S.ax.le
      by_cases neg : (h:ℝ)≤0
      · exact neg.trans S.ax.le
      have pos:=lt_of_not_ge neg
      have max : (h:ℝ)<Real.pi:=by
        have e : (h:ℝ)≤3.1415:=by
          have c:=Rat.cast_le (K:=ℝ).mpr cap
          norm_num at c ⊢
          exact c
        linarith only [e,Real.pi_gt_d6]
      have same : mid h h=h:=by unfold mid;ring
      have boundH:=(enclosure h h (by rw [same];exact w₁) le_rfl le_rfl (Real.sin_nonneg_of_nonneg_of_le_pi pos.le max.le)).2
      have rlo : ((l+h:ℚ):ℝ)≤t+(h:ℝ):=by push_cast;linarith only [loc.1]
      have rhi : t+(h:ℝ)≤((u+h:ℚ):ℝ):=by push_cast;linarith only [loc.2]
      have capBoth : (u:ℝ)+(h:ℝ)≤3.1415:=by
        have c:=Rat.cast_le (K:=ℝ).mpr wcap
        push_cast at c
        norm_num at c ⊢
        exact c
      have upper:=Real.sin_nonneg_of_nonneg_of_le_pi (add_pos S.tx pos).le
        (show t+(h:ℝ)≤Real.pi by linarith only [loc.2,capBoth,Real.pi_gt_d6])
      have L:=(enclosure (l+h) (u+h) w₂ rlo rhi upper).1
      have lh : 0≤(loSin (l+h) (u+h):ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
      have conv : (large i:ℝ)*(hiSin h h:ℝ)<(low j:ℝ)*(loSin (l+h) (u+h):ℝ):=by exact_mod_cast cond
      exact angle_floor S pos max ((mul_le_mul xu boundH (Real.sin_nonneg_of_nonneg_of_le_pi pos.le max.le) (xp.trans xu)).trans_lt
        (conv.trans_le (mul_le_mul yl L lh yp)))
    linarith only [good,bound,tax,loc.2]
  have all (k : ℕ) (l u : ℚ) (loc : (l:ℝ)≤t ∧ t≤(u:ℝ)) (yes : tree i j k l u=true) :
      1.19+9.5*t≤v+1.25*a+S.rod^2/3+(allowance j:ℝ):=by
    induction k generalizing l u with
    | zero=>exact leafProof l u loc yes
    | succ k ih=>
      simp only [tree,Bool.or_eq_true,Bool.and_eq_true] at yes
      rcases yes with ok|⟨one,two⟩
      · exact leafProof l u loc ok
      rcases le_total t (mid l u:ℝ) with left|right
      · exact ih _ _ ⟨loc.1,left⟩ one
      · exact ih _ _ ⟨right,loc.2⟩ two
  exact all 18 0.064 0.5654 ⟨by exact_mod_cast tmin,by exact_mod_cast S.tu⟩ (cut_checked i j)

end
end DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero
