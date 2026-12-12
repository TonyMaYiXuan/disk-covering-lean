module

public import DiskCovering.N29.Lower.Classification.EightShellPrice
public import DiskCovering.N29.Lower.Classification.RadialPairReplay

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.SharpShell
open Exact.Interval Geometry.Circle.HarmonicCapTree DiskCovering.N29.Lower.Classification.TenInnerRadial
abbrev Price := DiskCovering.N29.Lower.Classification.EightPrice.Price
abbrev Face := DiskCovering.N29.Lower.Classification.EightPrice.Face

/-- Rational radius used by the original shell-area and block-size certificates. -/
def scale : ℚ := 3609/800
noncomputable def Charge (P : Price) (x v δ : ℝ) :=
  beta scale v + (P.angular:ℝ)*δ-(P.area:ℝ)/2*x^2*Real.sin δ < (P.ceiling:ℝ)

def sinLow (a : ℚ) := 2*DiskCovering.N29.Lower.Classification.EightPrice.sinLow (a/2)*DiskCovering.N29.Lower.Classification.EightPrice.cosLow (a/2)
def cosLow (b : ℚ) := 2*(DiskCovering.N29.Lower.Classification.EightPrice.cosLow (b/2))^2-1

structure Model where
  sin : ℚ→ℚ
  cos : ℚ→ℚ

namespace Model
variable (m : Model)
def Sound : Prop :=
  (∀ (x : ℚ) (t : ℝ),0≤(x:ℝ) → (x:ℝ)≤t → t≤1 → (m.sin x:ℝ)≤Real.sin t) ∧
  (∀ (x : ℚ) (t : ℝ),0≤t → t≤(x:ℝ) → (x:ℝ)≤1 → (m.cos x:ℝ)≤Real.cos t)

structure AnglePrices where
  halfSin : ℚ
  halfCos : ℚ
  sin : ℚ

def angularPrices (A : Bounds) : AnglePrices :=
  ⟨m.sin (A.lo/2),m.cos (A.hi/2),m.sin A.lo⟩

def allowedWith (V A : Bounds) (prices : AnglePrices) : Bool := decide
  (1 ≤ V.lo ∧ 0 ≤ A.lo ∧ A.lo ≤ A.hi ∧ A.hi ≤ 1 ∧
   0 ≤ prices.halfSin ∧ 0 ≤ prices.halfCos ∧ 0 ≤ prices.sin)

def allowed (V A : Bounds) : Bool := allowedWith V A (m.angularPrices A)

def remainder (V A : Bounds) := 1-((V.lo-1)*m.sin (A.lo/2))^2
def rootUp (V A : Bounds) := lowerRoot (m.remainder V A) + 1/rootScale
def xmin (V A : Bounds) := max 0 ((V.lo-1)*m.cos (A.hi/2)-m.rootUp V A)

@[noinline] def radialPrice (V : Bounds) : ℚ × Bool :=
  let row := angleRow V scale
  (row.upper, row.check V scale)

def paidWith (P : Price) (V A : Bounds) (radial : ℚ × Bool) (angles : AnglePrices) : Bool :=
  let rem := 1-((V.lo-1)*angles.halfSin)^2
  let root := lowerRoot rem + 1/rootScale
  let x := max 0 ((V.lo-1)*angles.halfCos-root)
  decide (0 ≤ root ∧ rem ≤ root^2 ∧
    radial.1+P.angular*A.hi-P.area/2*x^2*angles.sin < P.ceiling) && radial.2

def paid (P : Price) (V A : Bounds) : Bool := paidWith P V A (radialPrice V) (m.angularPrices A)

def goodWith (P : Price) (V A : Bounds) (radial : ℚ × Bool) (angles : AnglePrices) : Bool :=
  allowedWith V A angles && (decide (1-((V.lo-1)*angles.halfSin)^2 < 0) || paidWith P V A radial angles)

def good (P : Price) (V A : Bounds) : Bool :=
  goodWith P V A (radialPrice V) (m.angularPrices A)

def run (m : Model) (P : Price) (V A : Bounds) : Nat → Bool
  | 0 => m.good P V A
  | k+1 => m.good P V A || (if A.hi-A.lo < V.hi-V.lo then
        run m P (leftHalf V) A k && run m P (rightHalf V) A k
      else run m P V (leftHalf A) k && run m P V (rightHalf A) k)

def noEmpty (_ _ : Bounds) : Bool := false
def splitRadial (V A : Bounds) : Bool := decide (A.hi-A.lo < V.hi-V.lo)

def runCached (P : Price) : Bounds → Bounds → Nat → Bool :=
  DiskCovering.N29.Lower.Classification.RadialPairReplay.cachedWith noEmpty splitRadial radialPrice m.angularPrices (goodWith P)

@[csimp] theorem run_eq_cached : @run = @runCached := by
  funext m P V A fuel
  unfold runCached
  rw [← DiskCovering.N29.Lower.Classification.RadialPairReplay.runWith_eq_cached]
  induction fuel generalizing V A with
  | zero => simp only [run,DiskCovering.N29.Lower.Classification.RadialPairReplay.runWith,noEmpty,Bool.false_or,good]
  | succ fuel ih =>
    simp only [run,DiskCovering.N29.Lower.Classification.RadialPairReplay.runWith,noEmpty,Bool.false_or,splitRadial,decide_eq_true_eq,good,ih]

theorem good_sound (bounds : m.Sound) {P : Price} (hg : 0 ≤ P.angular) (hη : 0 ≤ P.area) {V A : Bounds} {x W v δ : ℝ} (check : m.good P V A=true)
    (hv : Contains V v) (ha : Contains A δ) (F : Face x W v δ) : Charge P x v δ := by
  obtain ⟨valid,branch⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨lo,a0,_,a1,s0,c0,m0⟩ := of_decide_eq_true valid
  let L : ℝ := (V.lo:ℝ)-1
  let S : ℝ := m.sin (A.lo/2)
  let C : ℝ := m.cos (A.hi/2)
  let B : ℝ := m.sin A.lo
  have hL : 0 ≤ L := by dsimp [L]; exact sub_nonneg.mpr (by exact_mod_cast lo)
  have hS : 0 ≤ S := Rat.cast_nonneg.mpr s0
  have hC : 0 ≤ C := Rat.cast_nonneg.mpr c0
  have hB : 0 ≤ B := Rat.cast_nonneg.mpr m0
  have ha0 : 0 ≤ (A.lo:ℝ) := by exact_mod_cast a0
  have ha1 : (A.hi:ℝ) ≤ 1 := by exact_mod_cast a1
  have sd : 0 ≤ δ := ha0.trans ha.1
  have hW : L ≤ W := (sub_le_sub_right hv.1 1).trans F.2.1
  have hs : S ≤ Real.sin (δ/2) := by
    apply bounds.1
    all_goals push_cast; linarith [ha.1,ha.2]
  have hc : C ≤ Real.cos (δ/2) := by
    apply bounds.2
    all_goals push_cast; linarith [ha.2]
  have hb : B ≤ Real.sin δ := bounds.1 _ _ ha0 ha.1 (ha.2.trans ha1)
  have hsW := mul_le_mul hW hs hS (hL.trans hW)
  have hcW := mul_le_mul hW hc hC (hL.trans hW)
  have sq := pow_le_pow_left₀ (mul_nonneg hL hS) hsW 2
  have rem : (m.remainder V A:ℝ) = 1-(L*S)^2 := by simp [remainder,L,S]
  have dist : (x-W*Real.cos (δ/2))^2 ≤ (m.remainder V A:ℝ) := by
    rw [rem]
    linarith only [sq,F.2.2]
  rcases Bool.or_eq_true_iff.mp branch with empty | ok
  · have neg : (m.remainder V A:ℝ) < 0 := by exact_mod_cast (of_decide_eq_true empty)
    linarith [sq_nonneg (x-W*Real.cos (δ/2))]
  obtain ⟨hc',angle⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨up0,re,price⟩ := of_decide_eq_true hc'
  let U : ℝ := m.rootUp V A
  have hU : 0 ≤ U := Rat.cast_nonneg.mpr up0
  have hU2 : (m.remainder V A:ℝ) ≤ U^2 := by
    simpa only [U, rootUp, remainder, angularPrices, Rat.cast_pow] using (Rat.cast_le (K := ℝ)).mpr re
  have hdist : |x-W*Real.cos (δ/2)| ≤ U :=
    (abs_le_of_sq_le_sq (dist.trans hU2) hU)
  have hlow : (m.xmin V A:ℝ) ≤ x := by
    have h := (_root_.abs_le.mp hdist).1
    dsimp [xmin]
    push_cast
    exact max_le F.1 (by change L*C-U ≤ x; linarith only [h,hcW])
  have hx0 : 0 ≤ (m.xmin V A:ℝ) := by exact_mod_cast (le_max_left (0:ℚ) _)
  have harea := mul_le_mul (pow_le_pow_left₀ hx0 hlow 2) hb hB (sq_nonneg x)
  have hprice : ((angleRow V scale).upper:ℝ)+(P.angular:ℝ)*A.hi-(P.area:ℝ)/2*(m.xmin V A:ℝ)^2*B < (P.ceiling:ℝ) := by
    simpa only [B, radialPrice, angularPrices, xmin, rootUp, remainder, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
      Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr price
  have hangle := (angleRow V scale).sound angle hv
  have htime := mul_le_mul_of_nonneg_left ha.2 (by exact_mod_cast hg : 0 ≤ (P.angular:ℝ))
  have hweight : 0 ≤ (P.area:ℝ)/2 := div_nonneg (Rat.cast_nonneg.mpr hη) (by norm_num)
  have hpaid := mul_le_mul_of_nonneg_left harea hweight
  unfold Charge
  linarith only [hprice,hangle,htime,hpaid]

theorem run_sound (bounds : m.Sound) {P : Price} (hg : 0 ≤ P.angular) (hη : 0 ≤ P.area) {V A : Bounds} {x W v δ : ℝ} (fuel : Nat)
    (ck : m.run P V A fuel=true) (hv : Contains V v) (ha : Contains A δ)
    (F : Face x W v δ) : Charge P x v δ := by
  induction fuel generalizing V A with
  | zero => exact m.good_sound bounds hg hη ck hv ha F
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp ck with done | step
    · exact m.good_sound bounds hg hη done hv ha F
    · split at step
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp step
        rcases midpoint_cases hv with h | h
        · exact ih l h ha
        · exact ih r h ha
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp step
        rcases midpoint_cases ha with h | h
        · exact ih l hv h
        · exact ih r hv h

end Model

def basic : Model := ⟨sinLow,cosLow⟩
abbrev allowed := basic.allowed
abbrev remainder := basic.remainder
abbrev rootUp := basic.rootUp
abbrev xmin := basic.xmin
abbrev paid := basic.paid
abbrev good := basic.good
abbrev run := basic.run

private theorem cosine {t : ℝ} (lo : 0≤t) (hi : t≤1) :
    2*(1-(t/2)^2/2)^2-1≤Real.cos t := by
  have square := pow_le_pow_left₀ (by linarith : 0≤t/2) (by linarith : t/2≤1/2) 2
  have z : 0≤1-(t/2)^2/2 := by linarith only [square]
  have est := pow_le_pow_left₀ z (Real.one_sub_sq_div_two_le_cos (x:=t/2)) 2
  have eqn := Real.cos_two_mul (t/2)
  rw [show 2*(t/2)=t by ring] at eqn
  nlinarith only [est,eqn]

private theorem sine {t : ℝ} (lo : 0≤t) (hi : t≤1) :
    2*(t/2-(t/2)^3/6)*(1-(t/2)^2/2)≤Real.sin t := by
  have h0 : 0≤t/2 := by linarith
  have square := pow_le_pow_left₀ h0 (by linarith only [hi] : t/2≤1/2) 2
  have hB : 0≤1-(t/2)^2/2 := by linarith only [square]
  have cube := mul_le_mul_of_nonneg_right square h0
  have hA : 0≤t/2-(t/2)^3/6 := by nlinarith only [cube,h0]
  have prod := mul_le_mul (Real.sin_ge_sub_cube h0) (Real.one_sub_sq_div_two_le_cos (x:=t/2))
    hB (hA.trans (Real.sin_ge_sub_cube h0))
  have eqn := Real.sin_two_mul (t/2)
  rw [show 2*(t/2)=t by ring] at eqn
  nlinarith only [prod,eqn]

private theorem sin_bound {a t : ℝ} (ha : 0≤a) (hat : a≤t) (ht : t≤1) :
    2*(a/2-(a/2)^3/6)*(1-(a/2)^2/2)≤Real.sin t :=
  (sine ha (hat.trans ht)).trans (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]) hat)

theorem basic_bounds : basic.Sound := by
  constructor
  · intro x t lo le hi
    change ((sinLow x:ℚ):ℝ)≤Real.sin t
    dsimp [sinLow,DiskCovering.N29.Lower.Classification.EightPrice.sinLow,DiskCovering.N29.Lower.Classification.EightPrice.cosLow]
    push_cast
    exact sin_bound lo le hi
  · intro x t lo le hi
    change ((cosLow x:ℚ):ℝ)≤Real.cos t
    dsimp [cosLow,DiskCovering.N29.Lower.Classification.EightPrice.cosLow]
    push_cast
    exact (cosine (lo.trans le) hi).trans (Real.cos_le_cos_of_nonneg_of_le_pi lo (by linarith [Real.pi_gt_three]) le)

theorem good_sound {P : Price} (hg : 0 ≤ P.angular) (hη : 0 ≤ P.area) {V A : Bounds} {x W v δ : ℝ} (check : good P V A=true)
    (hv : Contains V v) (ha : Contains A δ) (F : Face x W v δ) : Charge P x v δ := basic.good_sound basic_bounds hg hη check hv ha F

theorem run_sound {P : Price} (hg : 0 ≤ P.angular) (hη : 0 ≤ P.area) {V A : Bounds} {x W v δ : ℝ} (fuel : Nat)
    (ck : run P V A fuel=true) (hv : Contains V v) (ha : Contains A δ)
    (F : Face x W v δ) : Charge P x v δ := basic.run_sound basic_bounds hg hη fuel ck hv ha F

def vDomain : Bounds := ⟨scale-1,scale⟩
def dDomain : Bounds := ⟨0,41/50⟩
end DiskCovering.N29.Lower.Classification.SharpShell
