module

public import DiskCovering.N29.Lower.B17.Fan.NormalTrig

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary
open Exact.Interval Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot

def polyQ (x : ℚ) := x-x^3/3+x^5/5-x^7/7+x^9/9

structure Params where
  sLow : ℚ
  sHigh : ℚ
  cLow : ℚ
  cHigh : ℚ

def support (a : Band) : Params :=
  let first := atPoint a.lo
  let last := atPoint a.hi
  ⟨first.sin.lo,last.sin.hi,last.cos.lo,first.cos.hi⟩

def denominator (z : Params) (N : Band) := max (q^2-1-2*z.cHigh*N.hi) (N.lo^2-z.sHigh^2)
def rayBound (z : Params) (N : Band) := roundUp (2*z.sHigh*N.hi/denominator z N)
def faceCap (z : Params) (a : Band) := max
  (z.sHigh*(1+z.cHigh)+eta*piBounds.hi*a.hi)
  (z.sHigh*(1-z.cLow)+eta*piBounds.hi*(1-a.lo))
def cost (z : Params) (a N : Band) := z.sLow*N.lo-(price-eta)*polyQ (rayBound z N)-faceCap z a

def leaf (a N : Band) : Bool :=
  let z := support a
  decide (0≤a.lo ∧ a.lo≤a.hi ∧ a.hi≤1/2 ∧ 0≤N.lo ∧ N.lo≤N.hi ∧
    0≤z.sLow ∧ 0≤z.sHigh ∧ 0≤z.cHigh ∧ 0<denominator z N ∧ -(231/100)≤cost z a N)

noncomputable def actual (t N : ℝ) :=
  let s := Real.sin (Real.pi*t)
  let c := Real.cos (Real.pi*t)
  s*N-((price:ℝ)-(eta:ℝ))*Real.arctan (2*s*N/denom s c N)-
    max (s*(1+c)+(eta:ℝ)*(Real.pi*t)) (s*(1-c)+(eta:ℝ)*(Real.pi-Real.pi*t))

theorem leaf_sound {a ns : Band} {t N : ℝ} (ok : leaf a ns=true) (ht : a.has t) (hn : ns.has N) :
    -(231/100:ℝ)≤actual t N := by
  let z := support a
  unfold leaf at ok
  obtain ⟨a0,ao,atop,n0,no,sl,sh,ch,dp,quota⟩ := of_decide_eq_true ok
  obtain ⟨firstS,firstC⟩ := sample_sound (t:=a.lo) ⟨a0,ao.trans atop⟩
  obtain ⟨lastS,lastC⟩ := sample_sound (t:=a.hi) ⟨a0.trans ao,atop⟩
  let s := Real.sin (Real.pi*t)
  let c := Real.cos (Real.pi*t)
  have low := mul_nonneg Real.pi_pos.le (show (0:ℝ)≤a.lo by exact_mod_cast a0)
  have A := mul_le_mul_of_nonneg_left ht.1 Real.pi_pos.le
  have B := mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le
  have hi : (a.hi:ℝ)≤1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 atop
  have C := mul_le_mul_of_nonneg_left hi Real.pi_pos.le
  have top : Real.pi*(a.hi:ℝ)≤Real.pi/2 := by linarith only [C]
  have sb : (z.sLow:ℝ)≤s ∧ s≤(z.sHigh:ℝ) := ⟨firstS.1.trans
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [low,Real.pi_pos]) (B.trans top) A),
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [A,low,Real.pi_pos]) top B).trans lastS.2⟩
  have cb : (z.cLow:ℝ)≤c ∧ c≤(z.cHigh:ℝ) := ⟨lastC.1.trans
    (Real.cos_le_cos_of_nonneg_of_le_pi (low.trans A) (by linarith only [top,Real.pi_pos]) B),
    (Real.cos_le_cos_of_nonneg_of_le_pi low (by linarith only [B,top,Real.pi_pos]) A).trans firstC.2⟩
  have l0 : (0:ℝ)≤z.sLow := by exact_mod_cast sl
  have s0 := l0.trans sb.1
  have ns0 : (0:ℝ)≤ns.lo := by exact_mod_cast n0
  have nn := ns0.trans hn.1
  have c0 : 0≤c := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [low,A,Real.pi_pos],B.trans top⟩
  have denUpper : (denominator z ns:ℝ)≤denom s c N := by
    dsimp only [denom,denominator];push_cast
    apply max_le_max
    · have m := mul_le_mul cb.2 hn.2 nn (c0.trans cb.2)
      nlinarith only [m]
    · have n := (sq_le_sq₀ ns0 nn).mpr hn.1
      have u := (sq_le_sq₀ s0 (s0.trans sb.2)).mpr sb.2
      linarith only [n,u]
  have d0 : (0:ℝ)<denominator z ns := by exact_mod_cast dp
  have den := d0.trans_le denUpper
  have SN := mul_le_mul sb.2 hn.2 nn (s0.trans sb.2)
  have loSN := mul_le_mul sb.1 hn.1 ns0 s0
  have quot := div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (s0.trans sb.2)) (nn.trans hn.2))
    (show 2*s*N≤2*(z.sHigh:ℝ)*(ns.hi:ℝ) by linarith only [SN]) d0 denUpper
  have upper : 2*(z.sHigh:ℝ)*(ns.hi:ℝ)/(denominator z ns:ℝ)≤(rayBound z ns:ℝ) := by
    exact_mod_cast up (2*z.sHigh*ns.hi/denominator z ns)
  have slope0 := div_nonneg (mul_nonneg (by linarith only [s0] : 0≤2*s) nn) den.le
  have ray := (Real.arctan_mono (quot.trans upper)).trans (arctan_upper (slope0.trans (quot.trans upper)))
  have poly : atanPoly (rayBound z ns:ℝ)=(polyQ (rayBound z ns):ℝ) := by dsimp [atanPoly,polyQ];push_cast;ring
  rw [poly] at ray
  have e0 : (0:ℝ)≤eta := by norm_num [eta]
  have w0 : 0≤(price:ℝ)-(eta:ℝ) := by norm_num [price,eta]
  have ehi : 0≤(a.hi:ℝ) := by exact_mod_cast a0.trans ao
  have elow : (0:ℝ)≤1-(a.lo:ℝ) := by
    have h : (a.lo:ℝ)≤(a.hi:ℝ) := (Rat.cast_le (K:=ℝ)).2 ao
    have h := h.trans hi
    linarith only [h]
  have atHigh : Real.pi*t≤(piBounds.hi:ℝ)*(a.hi:ℝ) := B.trans (mul_le_mul_of_nonneg_right pi_contains.2 ehi)
  have atLow : Real.pi-Real.pi*t≤(piBounds.hi:ℝ)*(1-(a.lo:ℝ)) := by
    nlinarith only [A,mul_le_mul_of_nonneg_right pi_contains.2 elow]
  have acute := mul_le_mul sb.2 (add_le_add_left cb.2 1) (by linarith only [c0]) (s0.trans sb.2)
  have obtuse := mul_le_mul sb.2 (sub_le_sub_left cb.1 1) (sub_nonneg.mpr (Real.cos_le_one _)) (s0.trans sb.2)
  have cover : max (s*(1+c)+(eta:ℝ)*(Real.pi*t)) (s*(1-c)+(eta:ℝ)*(Real.pi-Real.pi*t))≤(faceCap z a:ℝ) := by
    dsimp [faceCap];push_cast
    apply max_le_max <;> nlinarith only [acute,obtuse,mul_le_mul_of_nonneg_left atHigh e0,mul_le_mul_of_nonneg_left atLow e0]
  have fixed : -(231/100:ℝ)≤(z.sLow:ℝ)*(ns.lo:ℝ)-((price:ℝ)-(eta:ℝ))*(polyQ (rayBound z ns):ℝ)-(faceCap z a:ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).2 quota
    simpa only [cost,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_mul] using h
  change _≤s*N-((price:ℝ)-(eta:ℝ))*Real.arctan (2*s*N/denom s c N)-_
  linarith only [fixed,loSN,cover,mul_le_mul_of_nonneg_left ray w0]

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary
end

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary
open DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar

def angular : Band := ⟨0,1/2⟩
def radial : Band := ⟨0,441631/100000⟩
def join (a b : Nat) := if a=0 ∨ b=0 then 0 else 1+a+b

def walk : Nat→Band→Band→Nat
  | 0,a,b => if leaf a b then 1 else 0
  | k+1,a,b => if leaf a b then 1 else
    if 19*a.width>b.width then join (walk k a.lower b) (walk k a.upper b)
    else join (walk k a b.lower) (walk k a b.upper)

private theorem split (v : Band) {x : ℝ} (h : v.has x) : v.lower.has x ∨ v.upper.has x := by
  by_cases side : x≤(v.mid:ℝ)
  · exact Or.inl ⟨h.1,side⟩
  · exact Or.inr ⟨le_of_not_ge side,h.2⟩

theorem walk_sound {k : Nat} {a b : Band} {x n : ℝ} (ok : walk k a b≠0) (xv : a.has x) (nv : b.has n) :
    -(231/100:ℝ)≤actual x n := by
  induction k generalizing a b with
  | zero =>
    by_cases l : leaf a b=true
    · exact leaf_sound l xv nv
    · simp [walk,l] at ok
  | succ k ih =>
    by_cases l : leaf a b=true
    · exact leaf_sound l xv nv
    · simp only [walk,l,Bool.false_eq_true,↓reduceIte] at ok
      by_cases cut : 19*a.width>b.width
      · rw [ite_eq_left cut] at ok
        have two : walk k a.lower b≠0 ∧ walk k a.upper b≠0 := by
          constructor <;> intro h <;> simp [join,h] at ok
        rcases split a xv with h|h
        · exact ih two.1 h nv
        · exact ih two.2 h nv
      · rw [ite_eq_right cut] at ok
        have two : walk k a b.lower≠0 ∧ walk k a b.upper≠0 := by
          constructor <;> intro h <;> simp [join,h] at ok
        rcases split b nv with h|h
        · exact ih two.1 xv h
        · exact ih two.2 xv h

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary
