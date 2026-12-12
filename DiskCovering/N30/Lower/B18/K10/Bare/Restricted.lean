module

public import DiskCovering.N30.Lower.B18.Fans.Three.Decision
public import DiskCovering.N30.Lower.B18.Fans.Three.Gain

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRestricted
open Root (radius)
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile K9.Shell.Ears.TwoEars.Fan TwoEars.Fan Fans.Three.B18Actual.ThreeFanAngles Fans.Three.B18Actual.ThreeFanBounds Fans.Three.B18Actual.ThreeFanCell Fans.Three.B18Actual.ThreeFanLocated Fans.Three.B18Actual.ThreeFanDecision Fans.Three.B18Actual.ThreeFanWitnessCell

def cost (r : ℚ) (v : Values) (h : ℚ):=1+v.m+v.w*lateral v h-v.c*h+root (4-v.a^2-h^2)*r

def rejected (r : ℚ) (B : Box) (v : Values) (h : ℚ):=decide (0<v.a ∧ 0≤h ∧
    (r<v.c-v.H ∨ cost r v h<0 ∨ 2*foot B.u+4*foot (1+root (cost r v h))<B.p))

def check (r midCap : ℚ) (rate : Classification.B17Profile.Switch.SeventeenProfile.Tariff) : Choice→Box→Bool
  | .divide along l t,B=>check r midCap rate l (B.left along) && check r midCap rate t (B.right along)
  | .foot,B=>decide (2*foot B.u+midCap<B.p)
  | .witness k,B=>let v:=quot rate B
                     let h:=(k:ℚ)/Fans.Three.B18Actual.ThreeFanAngles.scale
                     domain B && (rejects B v h || rejected r B v h) && Fans.Three.B18Actual.ThreeFanAngles.test rate.angle v.a v.A h v.N fine
  | t,B=>accepted rate t B

def accept (r midCap : ℚ) (rate : Classification.B17Profile.Switch.SeventeenProfile.Tariff) (tokens : List Nat):=(whole tokens).any fun t=>check r midCap rate t origin

noncomputable section
variable {g d θ : ℝ} (T : Geometry g d θ) {B : Box} {v : Values} {r : ℚ} {rate : Classification.B17Profile.Switch.SeventeenProfile.Tariff}
local notation "R" => Real.sqrt ((T.w+T.b)^2+(T.h-T.c)^2)

theorem radius_reject (dom : Encloses B g d) (bounds : Bounds T rate v) (small : R≤(r:ℝ))
    {h : ℚ} (paid : rejected r B v h=true) (height : (h:ℝ)≤T.h) : False:=by
  obtain ⟨pos,h0,bad⟩:=of_decide_eq_true paid
  have rad : (0:ℝ)≤r:=(Real.sqrt_nonneg _).trans small
  have hP : (0:ℝ)≤(h:ℝ):=Rat.cast_nonneg.mpr h0
  have hSq:=pow_le_pow_left₀ hP height 2
  have aSq:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr bounds.nonneg) bounds.low 2
  have dr : |T.h-T.c|≤R:=by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,Real.sq_sqrt (by positivity)]
    linarith only [sq_nonneg (T.w+T.b)]
  rcases bad with far|costbad
  · have z:(r:ℝ)<(v.c:ℝ)-v.H:=by exact_mod_cast far
    have lower:=neg_abs_le (T.h-T.c)
    linarith only [z,bounds.c_low,bounds.hmax,dr,small,lower]
  have b : |T.b|≤(lateral v h:ℝ):=by
    have left : T.a+|T.b|≤(root (4-h^2):ℝ):=by
      rw [←Real.sqrt_sq (add_nonneg T.a0.le (abs_nonneg _))]
      apply root_upper
      push_cast
      nlinarith only [hSq,T.feet.1]
    dsimp only [lateral];push_cast;linarith only [left,bounds.low]
  have w:=bounds.w_high pos
  have along : T.w*T.b≤(v.w:ℝ)*lateral v h:=by
    calc
      T.w*T.b ≤ |T.w*T.b|:=le_abs_self _
      _=|T.w| * |T.b|:=abs_mul _ _
      _≤_:=mul_le_mul w b (abs_nonneg _) ((abs_nonneg _).trans w)
  have cp:0≤T.c:=by
    by_contra! neg
    have sn:=Real.sin_nonneg_of_nonneg_of_le_pi T.gap.1.le (by linarith only [T.gap.2,Real.pi_gt_three])
    linarith only [T.normal,mul_neg_of_pos_of_neg (show 0<2*T.a by linarith only [T.a0]) neg,mul_nonneg (sq_nonneg g) sn]
  have ch:=(mul_le_mul_of_nonneg_right bounds.c_low hP).trans (mul_le_mul_of_nonneg_left height cp)
  let E:=4-(T.a^2+T.b^2+T.h^2)
  have eta : Real.sqrt E≤(root (4-v.a^2-h^2):ℝ):=by
    apply root_upper
    dsimp [E];push_cast;nlinarith only [aSq,hSq,sq_nonneg T.b]
  have addend:=mul_le_mul small eta (Real.sqrt_nonneg E) rad
  let V:=1+(T.w^2+T.c^2)+T.w*T.b-T.c*T.h+R*Real.sqrt E
  have upperCost : V≤(cost r v h:ℝ):=by
    dsimp only [V,cost];push_cast;linarith only [bounds.m_high,along,ch,addend,mul_comm (r:ℝ) (root (4-v.a^2-h^2):ℝ)]
  obtain ⟨_,positive,mid⟩:=T.middle_radius
  change 0≤V at positive
  change T.m≤1+Real.sqrt V at mid
  rcases costbad with below|phase
  · exact (not_lt_of_ge (positive.trans upperCost)) (by exact_mod_cast below)
  · have upper : T.m≤((1+root (cost r v h):ℚ):ℝ):=by push_cast;linarith only [mid,root_upper upperCost]
    obtain ⟨e,j,k,ef,jf,kf,span⟩:=T.middle_foot
    have fl : 2*(foot B.u:ℝ)+4*(foot (1+root (cost r v h)):ℝ)<(B.p:ℝ):=by exact_mod_cast phase
    linarith only [span,dom.dl,fl,toe ef dom.gu,toe jf upper,toe kf upper]

theorem sound (radius : R≤(r:ℝ)) {midCap : ℚ} (middle : ∃e : ℝ,K9.Shell.Ears.TwoEars.Fan.Single.Foot g e ∧ d≤2*e+(midCap:ℝ)) (m : 0≤rate.m) (p : 0≤rate.angle) (t : Choice) (B : Box)
    (dom : Encloses B g d) (proof : check r midCap rate t B=true) :
    (rate.m:ℝ)*d-rate.b≤g^2*Real.sin d/2-(T.a*T.h+(rate.angle:ℝ)*θ):=by
  induction t generalizing B with
  | divide axis l t ih jh=>
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp proof
    cases axis
    · rcases le_total d (mid B.p B.q:ℝ) with h|h
      · exact ih (B.left false) ⟨dom.gl,dom.gu,dom.dl,h⟩ left
      · exact jh (B.right false) ⟨dom.gl,dom.gu,h,dom.du⟩ right
    · rcases le_total g (mid B.l B.u:ℝ) with h|h
      · exact ih (B.left true) ⟨dom.gl,h,dom.dl,dom.du⟩ left
      · exact jh (B.right true) ⟨h,dom.gu,dom.dl,dom.du⟩ right
  | foot=>
    obtain ⟨e,source,gap⟩:=middle
    have price : 2*(foot B.u:ℝ)+(midCap:ℝ)<(B.p:ℝ):=by exact_mod_cast (of_decide_eq_true proof)
    linarith only [price,gap,toe source dom.gu,dom.dl]
  | rod=>exact Fans.Three.B18Actual.ThreeFanDecision.sound T rate m p _ B dom proof
  | angular=>exact Fans.Three.B18Actual.ThreeFanDecision.sound T rate m p _ B dom proof
  | witness k=>
    obtain ⟨both,angle⟩:=Bool.and_eq_true_iff.mp proof
    obtain ⟨valid,refused⟩:=Bool.and_eq_true_iff.mp both
    obtain ⟨b,s,h⟩:=of_decide_eq_true valid
    have data:=bounded T rate m dom b s h
    let v:=(k:ℚ)/(Fans.Three.B18Actual.ThreeFanAngles.scale:ℚ)
    rcases le_total T.h (v:ℝ) with low|high
    · have bill:=Fans.Three.B18Actual.ThreeFanAngles.sound p T.turns data.nonneg data.low data.high low (by dsimp [v,Fans.Three.B18Actual.ThreeFanAngles.scale];positivity)
          T.shell.1 T.shell.2 12 angle
      linarith only [data.budget,bill]
    · rcases Bool.or_eq_true_iff.mp refused with a|a
      · exact (rejects_sound T dom data high a).elim
      · exact (radius_reject T dom data radius a high).elim

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRestricted
