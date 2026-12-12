module

public import DiskCovering.N30.Lower.B18.Fans.Three.Cell

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitnessCell
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanBounds DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanCell

def lateral (v : Values) (h : ℚ):=root (4-h^2)-v.a
def delta (v : Values) (h : ℚ):=max (v.H-v.c) (v.C-h)
def shell (v : Values) (h : ℚ):=root ((v.w+lateral v h)^2+(delta v h)^2)
def lowerRoot (x : ℚ) :=
  let k:=(⌊x*(scale:ℚ)^2⌋:ℤ).toNat.sqrt
  let r:=(k:ℚ)/(scale:ℚ)
  if r^2≤x then r else 0
def den (v : Values) (h : ℚ):=lowerRoot ((max 0 (v.a-lateral v h))^2+h^2)
def det (v : Values) (h : ℚ):=root ((v.A*delta v h)^2+(v.w*v.H+v.C*lateral v h)^2)
def spread (v : Values) (h : ℚ):=
  if 0<den v h ∧ det v h/den v h≤shell v h then det v h/den v h else shell v h
def cost (v : Values) (h : ℚ):=1+v.m+v.w*lateral v h-v.c*h+
  root (4-v.a^2-h^2)*spread v h
def rejects (B : Box) (v : Values) (h : ℚ):=decide (
  0<v.a ∧ 0≤h ∧ (lateral v h<0 ∨ cost v h<0 ∨ 2*foot B.u+4*foot (1+root (cost v h))<B.p))

noncomputable section
variable {g d θ : ℝ} (T : DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanLocated.Geometry g d θ)
variable {B : Box} (dom : Encloses B g d) {v : Values} {t₀ : Classification.B17Profile.Switch.SeventeenProfile.Tariff} (bounds : Bounds T t₀ v)

include dom bounds in
theorem rejects_sound {h : ℚ} (hp : (h:ℝ)≤T.h) (no : rejects B v h=true) : False:=by
  obtain ⟨a0,h0,bad⟩:=of_decide_eq_true no
  have hP : (0:ℝ)≤(h:ℝ):=Rat.cast_nonneg.mpr h0
  have H0:=hP.trans hp
  have hSq:=pow_le_pow_left₀ hP hp 2
  have aSq:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr bounds.nonneg) bounds.low 2
  have ab : |T.b|≤(lateral v h:ℝ):=by
    have left : T.a+|T.b|≤(root (4-h^2):ℝ):=by
      rw [←Real.sqrt_sq (add_nonneg T.a0.le (abs_nonneg T.b))]
      apply root_upper
      push_cast
      nlinarith only [hSq,T.feet.1]
    dsimp only [lateral];push_cast;linarith only [left,bounds.low]
  have w:=bounds.w_high a0
  have wl : 0≤(v.w:ℝ):=(abs_nonneg _).trans w
  have bl : 0≤(lateral v h:ℝ):=(abs_nonneg _).trans ab
  have dr : |T.h-T.c|≤(delta v h:ℝ):=by
    dsimp only [delta];push_cast
    apply abs_le.mpr
    constructor
    · linarith only [le_max_right ((v.H:ℝ)-v.c) ((v.C:ℝ)-h),bounds.c_high,hp]
    · linarith only [le_max_left ((v.H:ℝ)-v.c) ((v.C:ℝ)-h),bounds.hmax,bounds.c_low]
  have wb:=add_le_add w ab
  have wbs:=pow_le_pow_left₀ (abs_nonneg (T.w+T.b)) ((abs_add_le ..).trans wb) 2
  have cc:=pow_le_pow_left₀ (abs_nonneg (T.h-T.c)) dr 2
  rw [sq_abs] at wbs cc
  have shellSq : Real.sqrt ((T.w+T.b)^2+(T.h-T.c)^2)≤(shell v h:ℝ):=by
    apply root_upper
    push_cast
    linarith only [wbs,cc]
  have eta : Real.sqrt (4-(T.a^2+T.b^2+T.h^2))≤(root (4-v.a^2-h^2):ℝ):=by
    apply root_upper
    push_cast
    nlinarith only [aSq,hSq,sq_nonneg T.b]
  have along : T.w*T.b≤(v.w:ℝ)*(lateral v h:ℝ):=by
    calc
      T.w*T.b ≤ |T.w*T.b| := le_abs_self _
      _ = |T.w| * |T.b| := abs_mul _ _
      _ ≤ _ := mul_le_mul w ab (abs_nonneg _) wl
  have cp : 0≤T.c:=by
    by_contra! neg
    have q:=Real.sin_nonneg_of_nonneg_of_le_pi T.gap.1.le (by linarith only [T.gap.2,Real.pi_gt_three])
    linarith only [T.normal,mul_neg_of_pos_of_neg (show 0<2*T.a by linarith only [T.a0]) neg,mul_nonneg (sq_nonneg g) q]
  have ch:= (mul_le_mul_of_nonneg_right bounds.c_low hP).trans (mul_le_mul_of_nonneg_left hp cp)
  let E:=4-(T.a^2+T.b^2+T.h^2)
  let base:=1+(T.w^2+T.c^2)+T.w*T.b-T.c*T.h
  let V:=base+(spread v h:ℝ)*Real.sqrt E
  have envelope : 0≤(spread v h:ℝ) ∧ 0≤V ∧ T.m≤1+Real.sqrt V:=by
    dsimp only [V,spread]
    split
    next switch=>
      have dR : (0:ℝ)<(den v h:ℝ):=Rat.cast_pos.mpr switch.1
      have d2 : (den v h)^2≤(max 0 (v.a-lateral v h))^2+h^2:=by
        unfold den lowerRoot; dsimp only
        split
        next yes=>exact yes
        next _=>positivity
      let t:=max 0 ((v.a:ℝ)-(lateral v h:ℝ))
      have leg (x : ℝ) (low : T.a-|T.b|≤x) : (den v h:ℝ)^2≤x^2+T.h^2:=by
        have l : t≤|x|:=max_le (abs_nonneg _) (by linarith only [bounds.low,ab,low,le_abs_self x])
        have q:=pow_le_pow_left₀ (le_max_left 0 _) l 2
        rw [sq_abs] at q
        have dy : (den v h:ℝ)^2 ≤ t^2+(h:ℝ)^2:=by dsimp only [t];exact_mod_cast d2
        linarith only [dy,q,hSq]
      have la:=leg (T.a+T.b) (by linarith only [neg_abs_le T.b])
      have le:=leg (T.a-T.b) (by linarith only [le_abs_self T.b])
      have delta0 : 0≤(delta v h:ℝ):=(abs_nonneg _).trans dr
      have alongD : |T.w*T.h+T.c*T.b| ≤ (v.w:ℝ)*(v.H:ℝ)+(v.C:ℝ)*(lateral v h:ℝ):=by
        apply (abs_add_le ..).trans
        rw [abs_mul,abs_of_nonneg H0,abs_mul,abs_of_nonneg cp]
        exact add_le_add (mul_le_mul w bounds.hmax H0 wl) (mul_le_mul bounds.c_high ab (abs_nonneg _) (cp.trans bounds.c_high))
      have aa:=pow_le_pow_left₀ (abs_nonneg _) alongD 2
      have hh:=pow_le_pow_left₀ (abs_nonneg (T.a*(T.h-T.c))) (show |T.a*(T.h-T.c)|≤(v.A:ℝ)*(delta v h:ℝ) by
        rw [abs_mul,abs_of_nonneg T.a0.le];exact mul_le_mul bounds.high dr (abs_nonneg _) (T.a0.le.trans bounds.high)) 2
      rw [sq_abs] at aa hh
      let t':=(det v h:ℝ)/(den v h:ℝ)
      have t0 : 0≤t':=div_nonneg (Rat.cast_nonneg.mpr (root_ok _).1) dR.le
      have detBill : (T.w*T.h+T.c*T.b)^2+T.a^2*(T.h-T.c)^2≤t'^2*(den v h:ℝ)^2:=by
        have rootBound:= (root_ok ((v.A*delta v h)^2+(v.w*v.H+v.C*lateral v h)^2)).2
        have sq : ((v.A:ℝ)*(delta v h:ℝ))^2+((v.w:ℝ)*v.H+(v.C:ℝ)*(lateral v h:ℝ))^2≤(det v h:ℝ)^2:=by
          exact_mod_cast rootBound
        have inv : t'^2*(den v h:ℝ)^2=(det v h:ℝ)^2:=by dsimp [t'];field_simp [dR.ne']
        rw [inv];nlinarith only [aa,hh,sq]
      have right:=T.perpendicular (den v h:ℝ) t' dR t0 la le detBill
      simpa only [Rat.cast_div,t',E,base] using And.intro t0 right
    next _=>
      obtain ⟨_,v0,mid⟩:=T.middle_radius
      have same : 1+(T.w^2+T.c^2)+T.w*T.b-T.c*T.h+
          Real.sqrt ((T.w+T.b)^2+(T.h-T.c)^2)*Real.sqrt E ≤ base+(shell v h:ℝ)*Real.sqrt E:=by
        dsimp only [base]
        linarith only [mul_le_mul_of_nonneg_right shellSq (Real.sqrt_nonneg E)]
      exact ⟨(Real.sqrt_nonneg _).trans shellSq,v0.trans same,by linarith only [mid,Real.sqrt_le_sqrt same]⟩
  have costU:=mul_le_mul_of_nonneg_left eta envelope.1
  have VU : V≤(cost v h:ℝ):=by
    dsimp only [V,E,base,cost];push_cast
    nlinarith only [bounds.m_high,along,ch,costU]
  obtain ⟨_,v0,mid⟩:=envelope
  rcases bad with lat|negative|phase
  · exact (not_lt_of_ge bl) (by exact_mod_cast lat)
  · exact (not_lt_of_ge (v0.trans VU)) (by exact_mod_cast negative)
  · have upper : T.m≤((1+root (cost v h):ℚ):ℝ):=by push_cast;linarith only [mid,root_upper VU]
    obtain ⟨e,j,k,ef,jf,kf,span⟩:=T.middle_foot
    have bound : 2*(foot B.u:ℝ)+4*(foot (1+root (cost v h)):ℝ)<(B.p:ℝ):=by exact_mod_cast phase
    linarith only [span,dom.dl,bound,toe ef dom.gu,toe jf upper,toe kf upper]

end
end DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitnessCell
