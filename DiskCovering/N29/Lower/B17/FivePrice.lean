module

public import DiskCovering.N29.Lower.B17.K11.Windows
public import DiskCovering.N29.Lower.B17.CompoundPrice
meta import DiskCovering.N29.Lower.B17.CompoundPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenFivePrice
open Geometry.Basic (cross dot length length_nonneg length_sq sqDist_eq sqNorm vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Domain SeventeenEleven.Domain SeventeenEleven.Ear.Compound Geometry.Circle.HarmonicCapTree Exact.Interval
open scoped Classical

def r0 : ℚ := B18.Classification.Eighteen.Chord.q-1
def limit : ℚ := 607/500
def debit : ℚ := 29/2
def lowerD (B : Bounds) := 2*r0^2*(1-(trig true B).hi)
def room (B : Bounds) := debit-SeventeenEleven.Ear.Compound.Price.rate*B.hi+r0^2/2*(trig false B).lo
def test (B : Bounds) := decide (2≤room B ∨ (0≤room B ∧ 8≤lowerD B ∧
  lowerD B*(16-lowerD B)≤16*(room B)^2))
def run (B : Bounds) : ℕ → Bool
  | 0 => test B
  | k+1 => test B || (run (leftHalf B) k && run (rightHalf B) k)

theorem rectangle : run ⟨0,limit⟩ 11=true := by native_decide
theorem cutoff : Exact.Interval.InverseTrigUpper.asinCheck (2/r0) (limit/2)=true := by native_decide

noncomputable section
theorem leg_area {A B x : Point} (u : sqDist x A≤4) (v : sqDist x B≤4) :
    16*(orient x A B/2)^2≤sqDist A B*(16-sqDist A B) := by
  have D : 0≤sqDist A B := by dsimp [sqDist];positivity
  have alc : 16*(orient x A B/2)^2=
      2*sqDist A B*(sqDist x A+sqDist x B)-(sqDist A B)^2-(sqDist x A-sqDist x B)^2 := by
    dsimp [orient,cross,vsub,sqDist];ring
  rw [alc]
  nlinarith only [mul_nonneg D (show 0≤8-(sqDist x A+sqDist x B) by linarith only [u,v]),sq_nonneg (sqDist x A-sqDist x B)]

theorem sound {T : Bounds} {g D A : ℝ} (_ok0 : 0≤g) (_ok1 : g≤(limit:ℝ))
    (range : Contains T g) (chord : 2*(r0:ℝ)^2*(1-Real.cos g)≤D)
    (trueA : 16*A^2≤D*(16-D)) (n : ℕ) (ok : run T n=true) :
    (SeventeenEleven.Ear.Compound.Price.rate:ℝ)*g-(r0:ℝ)^2/2*Real.sin g+A≤(debit:ℝ) := by
  have leaf {B : Bounds} (h : Contains B g) (ck : test B=true) :
      (SeventeenEleven.Ear.Compound.Price.rate:ℝ)*g-(r0:ℝ)^2/2*Real.sin g+A≤(debit:ℝ) := by
    have co := (trig_sound true h).2
    have si := (trig_sound false h).1
    change Real.cos g≤((trig true B).hi:ℝ) at co
    change ((trig false B).lo:ℝ)≤Real.sin g at si
    have d : (lowerD B:ℝ)≤D := by
      unfold lowerD;push_cast
      nlinarith only [chord,mul_nonneg (sq_nonneg (r0:ℝ)) (sub_nonneg.mpr co)]
    have fits : A≤(room B:ℝ) := by
      rcases of_decide_eq_true ck with enough|⟨pos,hi,small⟩
      · have two : (2:ℝ)≤(room B:ℝ) := by exact_mod_cast enough
        have val : A≤2 := by nlinarith only [trueA,sq_nonneg (D-8),sq_nonneg (A-2)]
        exact val.trans two
      · have high : (8:ℝ)≤(lowerD B:ℝ) := by exact_mod_cast hi
        have r : 0≤(room B:ℝ) := by exact_mod_cast pos
        have x : (lowerD B:ℝ)*(16-(lowerD B:ℝ))≤16*(room B:ℝ)^2 := by exact_mod_cast small
        have down := mul_nonneg (sub_nonneg.mpr d) (show 0≤D+(lowerD B:ℝ)-16 by linarith only [d,high])
        by_contra! fail
        have greater := mul_pos (sub_pos.mpr fail) (show 0<A+(room B:ℝ) by linarith only [r,fail])
        nlinarith only [greater,down,x,trueA]
    have move := mul_le_mul_of_nonneg_left h.2 (show 0≤(SeventeenEleven.Ear.Compound.Price.rate:ℝ) by norm_num [SeventeenEleven.Ear.Compound.Price.rate])
    have arc := mul_le_mul_of_nonneg_left si (show 0≤(r0:ℝ)^2/2 by positivity)
    unfold room at fits
    push_cast at fits
    linarith only [fits,move,arc]
  induction n generalizing T with
  | zero => exact leaf range ok
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp ok with stop|branch
    · exact leaf range stop
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp branch
    rcases midpoint_cases range with left|right
    · exact ih left x
    · exact ih right y

theorem bounded_angle {A B x : Point} {g : ℝ} (ga : Geometry.Basic.SignedAngle.value A B=g) (_nn : 0≤g)
    (ra : (r0:ℝ)≤length A) (rb : (r0:ℝ)≤length B)
    (u : sqDist x A≤4) (v : sqDist x B≤4) :
    g≤(limit:ℝ) := by
  have rpos : (2:ℝ)<r0 := by norm_num [r0,B18.Classification.Eighteen.Chord.q]
  have l := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=2) (by norm_num) (rpos.trans_le ra) (by simpa only [show (2:ℝ)^2=4 by norm_num] using u)
  have h := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=2) (by norm_num) (rpos.trans_le rb) (by simpa only [show (2:ℝ)^2=4 by norm_num] using v)
  have x0 : 0<dot x x := by simpa [dot,sqNorm,pow_two] using Geometry.Basic.SignedAngle.norm_pos_of_dot_pos l
  have add := Geometry.Basic.SignedAngle.value_add_of_halfPlane l x0 h
  have la := le_abs_self (Geometry.Basic.SignedAngle.value A x)
  have lb := le_abs_self (Geometry.Basic.SignedAngle.value x B)
  rw [Geometry.Basic.SignedAngle.abs_value] at la;rw [Geometry.Basic.SignedAngle.abs_value,Geometry.Basic.VectorAngle.angle_symm x _] at lb
  have atMost {z : Point} (sz : (r0:ℝ)≤length z) (near : sqDist x z≤4) :
      Geometry.Basic.VectorAngle.angle z x≤(limit/2:ℚ) := by
    apply (Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : 0≤(2:ℝ)) (rpos.trans_le sz) (by simpa only [show (2:ℝ)^2=4 by norm_num] using near)).trans
    apply Exact.Interval.InverseTrigUpper.asin_sound cutoff
    push_cast
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith only [rpos]) sz
  have upper : g≤(limit:ℝ) := by have a:=atMost ra u;have b:=atMost rb v;push_cast at a b;linarith only [a,b,ga,add,la,lb]
  exact upper

/-- Debit of the signed virtual chord with its same physical two-leg corner. -/
theorem physical {A B x : Point} {g : ℝ} (ga : Geometry.Basic.SignedAngle.value A B=g) (nn : 0≤g)
    (ra : (r0:ℝ)≤length A) (rb : (r0:ℝ)≤length B)
    (u : sqDist x A≤4) (v : sqDist x B≤4) :
    (SeventeenEleven.Ear.Compound.Price.rate:ℝ)*g≤cross A B/2-orient x A B/2+(debit:ℝ) := by
  have upper := bounded_angle ga nn ra rb u v
  have rpos : (2:ℝ)<r0 := by norm_num [r0,B18.Classification.Eighteen.Chord.q]
  have xy : (r0:ℝ)^2≤length A*length B := by
    rw [pow_two];exact mul_le_mul ra rb (by linarith only [rpos]) (length_nonneg _)
  have chord : 2*(r0:ℝ)^2*(1-Real.cos g)≤sqDist A B := by
    rw [sqDist_eq,←length_sq,←length_sq,Geometry.Basic.SignedAngle.gram_value,ga]
    nlinarith only [sq_nonneg (length A-length B),
      mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr (Real.cos_le_one g))]
  have price := sound nn upper (show Contains ⟨0,limit⟩ g from ⟨by simpa using nn,upper⟩)
    chord (leg_area u v) 11 rectangle
  have lg : (limit:ℝ)<2 := by norm_num [limit]
  have gs : 0≤Real.sin g := Real.sin_nonneg_of_nonneg_of_le_pi nn (by linarith only [lg,upper,Real.pi_gt_three])
  rw [Geometry.Basic.SignedAngle.cross_value,ga]
  nlinarith only [price,mul_nonneg (sub_nonneg.mpr xy) gs]
end
end DiskCovering.N29.Lower.B17.Classification.SeventeenFivePrice
