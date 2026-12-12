module

public import DiskCovering.N30.Lower.Classification.B17Profile.Switch.QuadraticStrip

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Switch.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (chordCapacity)
open Root (upperRadiusQ)

noncomputable section

variable {t : Tariff} {fine : Bool}

structure Fits (r : Strip t fine) (a b : ℝ) : Prop where
  a0 : r.a≤Grid.ticks fine
  a1 : r.A≤Grid.ticks fine
  b0 : r.b≤Grid.ticks fine
  b1 : r.B≤Grid.ticks fine
  al : (Grid.radAt fine r.a:ℝ)≤a
  au : a≤(Grid.radAt fine r.A:ℝ)
  bl : (Grid.radAt fine r.b:ℝ)≤b
  bu : b≤(Grid.radAt fine r.B:ℝ)

private theorem compare_turn (fine : Bool) {g G L d h y : ℝ} (g0 : 0≤g) (gu : g≤1/2)
    (G0 : 0<G) (Gu : G<1/2) (L0 : 0<L) (d0 : 0≤d) (h0 : 0≤h)
    (hs : L*Real.sin g=2*d*h) (hc : L*Real.cos g=y) (eq : 2*d*h*(1-G^2/2+G^4/24)≤y*(G-G^3/6+(if fine then G^5/192 else 0))) :
    g≤G := by
  have y0 : 0≤y:=by
    rw [←hc]; exact mul_nonneg L0.le (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩)
  have B:=mul_le_mul_of_nonneg_left (cos_poly G0.le Gu.le) (show 0≤2*d*h by positivity)
  have C:=mul_le_mul_of_nonneg_left (sine_floor fine G0.le Gu.le) y0
  have sign : L*(Real.sin g*Real.cos G-Real.cos g*Real.sin G)≤0 := by
    rw [mul_sub,←mul_assoc,←mul_assoc,hs,hc]
    linarith only [B,C,eq]
  rw [←Real.sin_sub] at sign
  by_contra! bad
  have positive:=Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr bad) (by linarith [Real.pi_gt_three])
  exact (mul_pos L0 positive).not_ge sign

private theorem chord_bounds {d g A : ℝ} (D : Domain d g A) (weight : 0≤t.angle) (r : Strip t fine) (fit : Fits r D.a D.b)
    (hi : d≤(r.D:ℝ)) (v : Real.cos D.a≤(r.v:ℝ)) (c : (Grid.cosLoAt fine r.A:ℝ)≤Real.cos D.a) :
    chordCapacity (t.angle:ℝ) d ≤ (r.price:ℝ) := by
  have ca0 := Real.cos_nonneg_of_mem_Icc (show D.a∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [D.a_range.1,Real.pi_pos],D.a_range.2⟩)
  have d0 : 0≤d := by rw [D.d_eq]; exact Real.sin_nonneg_of_nonneg_of_le_pi D.a_range.1 (by linarith [D.a_range.2,Real.pi_pos])
  have sqrt : Real.sqrt (1-d^2)=Real.cos D.a := by
    have e:=Real.sin_sq_add_cos_sq D.a
    conv_lhs => rw [D.d_eq]
    rw [show 1-Real.sin D.a^2=Real.cos D.a^2 by linarith only [e],Real.sqrt_sq_eq_abs,abs_of_nonneg ca0]
  have arc : Real.arcsin d=D.a := by
    conv_lhs => rw [D.d_eq]
    exact Real.arcsin_sin (by linarith [D.a_range.1,Real.pi_pos]) D.a_range.2
  have B:=mul_le_mul hi (by linarith only [v] : 1+Real.cos D.a≤1+(r.v:ℝ)) (by linarith : 0≤1+Real.cos D.a) (d0.trans hi)
  have C:=mul_le_mul hi (sub_le_sub_left c 1) (sub_nonneg.mpr (Real.cos_le_one _)) (d0.trans hi)
  rw [chordCapacity,sqrt,arc,Strip.price,Rat.cast_max]
  push_cast
  have p : (0:ℝ)≤(t.angle:ℝ) := Rat.cast_nonneg.mpr weight
  have left:=mul_le_mul_of_nonneg_left fit.au p
  have right:=mul_le_mul_of_nonneg_left (sub_le_sub (le_of_lt Real.pi_lt_d6) fit.al) p
  apply max_le_max <;> linarith only [B,C,left,right]

theorem accepted {d g area : ℝ} (D : Domain d g area) (weight : 0≤t.angle) (rate : 0<t.m) (r : Strip t fine) (fit : Fits r D.a D.b)
    (ok : r.ok) : (t.m:ℝ)*g-(t.b:ℝ)≤area-chordCapacity (t.angle:ℝ) d := by
  obtain ⟨dlo,dhi,clo,chi⟩:=Grid.enclosesAt fine fit.a0 fit.a1 D.a_range fit.al fit.au
  rw [←D.d_eq] at dlo dhi
  change (r.d:ℝ)≤d at dlo
  change d≤(r.D:ℝ) at dhi
  change Real.cos D.a≤(r.v:ℝ) at chi
  have dL : 0≤(r.d:ℝ):=Rat.cast_nonneg.mpr (Grid.sinLoAt_nonneg fine _)
  have d0:=dL.trans dlo
  have q0 : 0≤(q:ℝ):=by norm_num [q,upperRadiusQ]
  let W:=(q:ℝ)*Real.sin D.b
  let C:=(q:ℝ)*Real.cos D.b
  obtain ⟨wl,_,cl,cu⟩:=Grid.enclosesAt fine fit.b0 fit.b1 D.b_range fit.bl fit.bu
  have wle : (r.w:ℝ)≤W:=by
    exact_mod_cast (show ((q*Grid.sinLoAt fine r.b:ℚ):ℝ)≤W by simpa [Strip.w,W] using mul_le_mul_of_nonneg_left wl q0)
  have cle : C≤(r.C:ℝ):=by simpa [C,Strip.C] using mul_le_mul_of_nonneg_left cu q0
  have hle : (r.h:ℝ)≤D.h:=by
    rw [Strip.h,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_mul]
    exact max_le D.h_nonneg ((sub_le_sub (mul_le_mul_of_nonneg_left cl q0) chi).trans D.h_lower)
  have h0 : 0≤(r.h:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
  have w0 : 0≤(r.w:ℝ):=by
    rw [Strip.w,Rat.cast_mul]; exact mul_nonneg q0 (Rat.cast_nonneg.mpr (Grid.sinLoAt_nonneg fine _))
  have c0 : 0≤C:=D.h_nonneg.trans D.h_upper
  have v0 : 0≤Real.cos D.a:=Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [D.a_range.1,Real.pi_pos],D.a_range.2⟩
  have ww:=mul_le_mul dlo (add_le_add dlo wle) (add_nonneg dL w0) d0
  have wd:=D.wall_quadratic
  have wlin:=D.wall_linear
  change 4*d*(d+W)≤C^2 at wd
  change d*(d+W)≤C*Real.cos D.a at wlin
  rcases ok with no|no|passed
  · have impossible : (r.C:ℝ)^2<4*(r.d:ℝ)*((r.d:ℝ)+(r.w:ℝ)):=by exact_mod_cast no
    linarith only [impossible,wd,ww,pow_le_pow_left₀ c0 cle 2]
  · have impossible : (r.C:ℝ)*(r.v:ℝ)<(r.d:ℝ)*((r.d:ℝ)+(r.w:ℝ)):=by exact_mod_cast no
    linarith only [impossible,wlin,ww,mul_le_mul cle chi v0 (c0.trans cle)]
  have price:=chord_bounds D weight r fit dhi chi clo
  have areaL:=mul_le_mul dlo hle h0 d0
  rw [←D.area_eq] at areaL
  have gBound : g≤(r.g:ℝ) := by
    rcases passed with high|⟨pos,sp,cp,check⟩
    · exact D.g_range.2.trans (by
        have hq : ((1/2 : ℚ) : ℝ) ≤ (r.g : ℝ) := Rat.cast_le.mpr high
        norm_num at hq ⊢; exact hq)
    by_cases high : (1/2:ℝ)≤(r.g:ℝ)
    · exact D.g_range.2.trans high
    have sg : (0:ℝ)<(r.s:ℝ) := Rat.cast_pos.mpr sp
    have csign : (0:ℝ)≤(r.c:ℝ) := Rat.cast_nonneg.mpr cp
    have hmin : 2*(r.D:ℝ)*(r.c:ℝ)*D.h ≤(r.s:ℝ)*(D.h^2+(r.w:ℝ)^2-(r.D:ℝ)^2) := by
      apply minimum sg hle (D.h_upper.trans cle)
      unfold Strip.p at check
      exact_mod_cast check
    have dotlo : D.h^2+(r.w:ℝ)^2-(r.D:ℝ)^2 ≤ D.h^2+W^2-d^2 := by
      linarith only [pow_le_pow_left₀ w0 wle 2,pow_le_pow_left₀ d0 dhi 2]
    have X:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dhi csign) D.h_nonneg
    have Y:=mul_le_mul_of_nonneg_left dotlo sg.le
    have v : 2*d*D.h*(r.c:ℝ)≤(D.h^2+W^2-d^2)*(r.s:ℝ) := by linarith only [X,Y,hmin]
    apply compare_turn fine D.g_range.1 D.g_range.2 (Rat.cast_pos.mpr pos) (lt_of_not_ge high)
      D.product_pos d0 D.h_nonneg D.sine D.cosine
    cases fine <;> simpa [Strip.c,Strip.s,W] using v
  have m0 : 0<(t.m:ℝ):=Rat.cast_pos.mpr rate
  rw [Strip.g,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_mul] at gBound
  have pay:=(le_div_iff₀ m0).mp gBound
  linarith only [price,pay,areaL]

end
end DiskCovering.N30.Lower.Classification.B17Profile.Switch.SeventeenProfile
