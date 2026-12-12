module

public import DiskCovering.N30.Lower.B18.Fans.Three.Located

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanCell
open Root (radius upperRadiusQ)
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanBounds DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanLocated K9.Shell.Ears.TwoEars.Fan TwoEars.Fan

structure Box where
  l : ℚ
  u : ℚ
  p : ℚ
  q : ℚ
  deriving Inhabited
def Box.left (B : Box) (radius : Bool) : Box :=
  if radius then {B with u:=mid B.l B.u} else {B with q:=mid B.p B.q}
def Box.right (B : Box) (radius : Bool) : Box :=
  if radius then {B with l:=mid B.l B.u} else {B with p:=mid B.p B.q}
structure Encloses (B : Box) (g d : ℝ) : Prop where
  gl : (B.l:ℝ)≤g
  gu : g≤(B.u:ℝ)
  dl : (B.p:ℝ)≤d
  du : d≤(B.q:ℝ)

def origin : Box:=⟨Classification.B17Profile.Switch.SeventeenProfile.q-1,Classification.B17Profile.Switch.SeventeenProfile.q,0,1.32⟩

structure Values where
  u : ℚ
  a : ℚ
  A : ℚ
  H : ℚ
  c : ℚ
  C : ℚ
  w : ℚ
  m : ℚ
  N : ℚ
def quot (t₀ : Classification.B17Profile.Switch.SeventeenProfile.Tariff) (B : Box) : Values:=
  let t:=band B.p B.q
  let e:=band (B.p/2) (B.q/2)
  let g0:=Classification.B17Profile.Switch.SeventeenProfile.q-1
  let u:=up (min ((B.u^2/g0-g0)/2) ((Classification.B17Profile.Switch.SeventeenProfile.q-B.l^2/Classification.B17Profile.Switch.SeventeenProfile.q)/2))
  let a:=down (B.l*max 0 e.s)
  let A:=min 2 (root ((B.u*max 0 e.S)^2+u^2))
  let H:=root (4-a^2)
  let c:=down (B.l^2*max 0 t.s/(2*A))
  let C:=up (B.u*max 0 e.C)
  let w:=up (u*root (B.u^2+u^2)/a)
  let m:=up ((B.u*max 0 e.C)^2+u^2)
  let N:=down (B.l^2*max 0 t.s/2-t₀.m*B.q+t₀.b)
  ⟨u,a,A,H,c,C,w,m,N⟩

noncomputable section
variable {g d θ : ℝ} (T : DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanLocated.Geometry g d θ)

structure Bounds (t₀ : Classification.B17Profile.Switch.SeventeenProfile.Tariff) (v : Values) : Prop where
  nonneg : 0≤v.a
  low : (v.a:ℝ)≤T.a
  high : T.a≤(v.A:ℝ)
  hmax : T.h≤(v.H:ℝ)
  hpos : 0≤v.H
  budget : (v.N:ℝ)≤g^2*Real.sin d/2-(t₀.m:ℝ)*d+t₀.b
  c_low : (v.c:ℝ)≤T.c
  c_high : T.c≤(v.C:ℝ)
  m_high : T.w^2+T.c^2≤(v.m:ℝ)
  w_high : 0<v.a → |T.w|≤(v.w:ℝ)

theorem bounded (t₀ : Classification.B17Profile.Switch.SeventeenProfile.Tariff) (m0 : 0≤t₀.m) {B : Box} (here : Encloses B g d) (bl : 0≤B.l)
    (sl : |mid B.p B.q|≤7) (sh : |mid (B.p/2) (B.q/2)|≤7) : Bounds T t₀ (quot t₀ B):=by
  let t:=band B.p B.q
  let e:=band (B.p/2) (B.q/2)
  let U:=quot t₀ B
  let q:=(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)
  let r:=q-1
  have q0 : 0<r:=by norm_num [r,q,Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  have qp : 0<q:=by linarith only [q0]
  have g0:=q0.le.trans T.radial.1
  have B0 : (0:ℝ)≤(B.l:ℝ):=Rat.cast_nonneg.mpr bl
  have Bh:=g0.trans here.gu
  have sqL:=pow_le_pow_left₀ B0 here.gl 2
  have sqR:=pow_le_pow_left₀ g0 here.gu 2
  have bi:=DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles.enclosed sl here.dl here.du
  have ei:=DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles.enclosed (θ:=d/2) sh (by push_cast;linarith only [here.dl]) (by push_cast;linarith only [here.du])
  have half0 : 0≤d/2:=by linarith only [T.gap.1]
  have halfpi : d/2≤Real.pi/2:=by linarith only [T.gap.2,Real.pi_gt_three]
  have s0:=Real.sin_nonneg_of_nonneg_of_le_pi T.gap.1.le (by linarith only [T.gap.2,Real.pi_gt_three])
  have t0:=Real.sin_nonneg_of_nonneg_of_le_pi half0 (by linarith only [halfpi,Real.pi_pos])
  have c0:=Real.cos_nonneg_of_mem_Icc (show d/2∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith only [half0,Real.pi_pos],halfpi⟩)
  have sLow : max 0 (t.s:ℝ)≤Real.sin d:=max_le s0 bi.sl
  have tLow : max 0 (e.s:ℝ)≤Real.sin (d/2):=max_le t0 ei.sl
  have tHigh : Real.sin (d/2)≤max 0 (e.S:ℝ):=ei.sh.trans (le_max_right _ _)
  have cHigh : Real.cos (d/2)≤max 0 (e.C:ℝ):=ei.ch.trans (le_max_right _ _)
  have uq : |T.u|≤(U.u:ℝ):=by
    apply le_trans ?_ (Rat.cast_le.mpr (le_up _))
    push_cast
    apply le_min
    · linarith only [T.range.1,div_le_div_of_nonneg_right sqR q0.le]
    · linarith only [T.range.2,div_le_div_of_nonneg_right sqL qp.le]
  have ua0 : 0≤U.a:=by
    apply (div_nonneg _ (by decide : 0≤(scale:ℚ)))
    exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (mul_nonneg bl (le_max_left _ _)) (by decide : 0≤(scale:ℚ)))
  have ga : g*Real.sin (d/2)≤T.a:=by
    apply (sq_le_sq₀ (mul_nonneg g0 t0) T.a0.le).mp
    nlinarith only [T.half,sq_nonneg T.u]
  have aL : (U.a:ℝ)≤T.a:=by
    apply (Rat.cast_le.mpr (down_le _)).trans
    push_cast
    exact (mul_le_mul here.gl tLow (le_max_left _ _) g0).trans ga
  have u2 : T.u^2≤(U.u:ℝ)^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg T.u) uq 2
  have aU : T.a≤(U.A:ℝ):=by
    change _≤((min 2 (root ((B.u*max 0 e.S)^2+U.u^2)) : ℚ):ℝ)
    rw [Rat.cast_min,Rat.cast_ofNat]
    apply le_min
    · apply (sq_le_sq₀ T.a0.le (by norm_num : (0:ℝ)≤2)).mp
      nlinarith only [T.feet.2,sq_nonneg T.h]
    · rw [←Real.sqrt_sq T.a0.le]
      apply root_upper
      push_cast
      have h:=mul_le_mul here.gu tHigh t0 Bh
      nlinarith only [pow_le_pow_left₀ (mul_nonneg g0 t0) h 2,T.half,u2]
  have hU : T.h≤(U.H:ℝ):=by
    have le : T.h^2≤(4-U.a^2:ℚ):=by push_cast;nlinarith only [T.feet.2,pow_le_pow_left₀ (Rat.cast_nonneg.mpr ua0) aL 2]
    exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (root_upper le))
  have N : (U.N:ℝ)≤g^2*Real.sin d/2-(t₀.m:ℝ)*d+t₀.b:=by
    apply (Rat.cast_le.mpr (down_le _)).trans
    push_cast
    nlinarith only [mul_le_mul sqL sLow (le_max_left _ _) (sq_nonneg g),mul_le_mul_of_nonneg_left here.du (Rat.cast_nonneg.mpr m0)]
  have C0 : 0≤T.c:=by
    by_contra! neg
    have h:=mul_neg_of_pos_of_neg (show 0<2*T.a by linarith only [T.a0]) neg
    have n:=mul_nonneg (sq_nonneg g) s0
    linarith only [h,n,T.normal]
  have cL : (U.c:ℝ)≤T.c:=by
    apply (Rat.cast_le.mpr (down_le _)).trans
    change ((B.l^2*max 0 t.s/(2*U.A):ℚ):ℝ)≤T.c
    push_cast
    apply (div_le_iff₀ (show 0<2*(U.A:ℝ) by linarith only [T.a0,aU])).mpr
    nlinarith only [mul_le_mul sqL sLow (le_max_left _ _) (sq_nonneg g),T.normal,
      mul_le_mul_of_nonneg_right aU C0]
  have cG : T.c≤g*Real.cos (d/2):=by
    have h:=T.normal
    have hsin : Real.sin d = 2 * Real.sin (d/2) * Real.cos (d/2) := by
      simpa only [show 2*(d/2) = d by ring] using Real.sin_two_mul (d/2)
    rw [hsin] at h
    apply (mul_le_mul_iff_right₀ T.a0).mp
    nlinarith only [h,mul_le_mul_of_nonneg_right ga (mul_nonneg g0 c0)]
  have cU := (mul_le_mul here.gu cHigh c0 Bh)
  have capC : T.c≤(U.C:ℝ):=by
    apply (cG.trans cU).trans
    exact_mod_cast le_up (B.u*max 0 e.C)
  have capM : T.w^2+T.c^2≤(U.m:ℝ):=by
    apply le_trans ?_ (Rat.cast_le.mpr (le_up _))
    change T.w^2+T.c^2≤(((B.u*max 0 e.C)^2+U.u^2:ℚ):ℝ)
    push_cast
    nlinarith only [T.middle,pow_le_pow_left₀ (mul_nonneg g0 c0) cU 2,u2]
  refine ⟨ua0,aL,aU,hU,(root_ok _).1,N,cL,capC,capM,?_⟩
  intro a0
  apply le_trans ?_ (Rat.cast_le.mpr (le_up _))
  change |T.w|≤((U.u*root (B.u^2+U.u^2)/U.a:ℚ):ℝ)
  push_cast
  apply (le_div_iff₀ (Rat.cast_pos.mpr a0)).mpr
  have rt : Real.sqrt (g^2+T.u^2)≤(root (B.u^2+U.u^2):ℝ):=root_upper (by push_cast;linarith only [sqR,u2])
  nlinarith only [T.along,mul_le_mul_of_nonneg_right aL (abs_nonneg T.w),
    mul_le_mul uq rt (Real.sqrt_nonneg _) ((abs_nonneg _).trans uq)]

end
end DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanCell
