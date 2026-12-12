module

public import DiskCovering.N29.Lower.Classification.AnnularScale
public import DiskCovering.N29.Lower.Classification.OverlapPrice
public import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.N29.Lower.Classification.AnnularScale
meta import DiskCovering.N29.Lower.Classification.OverlapPrice

@[expose] public section

/-! A two-coordinate price on the actual inward and tangential components
of each end of an ordinary outer edge. The two-dimensional subdivision
is recomputed from its rule, including the nonpositive tangential half. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot
open Classification.B17Unit22.OrdinaryFoot (q)
open Exact.Interval DiskCovering.N29.Lower.Classification

structure Tariff where
  beta : ℚ
  slope : ℚ
  extra : ℚ
  budget : ℚ
  deriving Repr

def paid : Tariff := ⟨537/1000,17/15,533/1000,12659/10000⟩
def bare : Tariff := ⟨0,177/200,566/1000,1⟩

def quota (b : Bounds) : ℚ := max (b.lo^2) (b.hi^2)

private theorem quota_sound {b : Bounds} {x : ℝ} (h : Contains b x) : x^2≤(quota b:ℝ) := by
  simp only [quota, Rat.cast_max, Rat.cast_pow]
  by_cases hx : 0≤x
  · exact ((sq_le_sq₀ hx (hx.trans h.2)).mpr h.2).trans (le_max_right _ _)
  · have upper := (sq_le_sq₀ (by linarith : 0≤ -x)
      (by linarith [h.1] : 0≤ -(b.lo:ℝ))).mpr (neg_le_neg h.1)
    simp only [neg_sq] at upper
    exact upper.trans (le_max_left _ _)

def floorSq (b : Bounds) : ℚ := if 0≤b.lo then b.lo^2 else if b.hi≤0 then b.hi^2 else 0

private theorem floorSq_sound {b : Bounds} {x : ℝ} (h : Contains b x) : (floorSq b:ℝ)≤x^2 := by
  by_cases lo : 0≤b.lo
  · have hl : (0:ℝ)≤b.lo := by exact_mod_cast lo
    simpa [floorSq,lo] using (sq_le_sq₀ hl (hl.trans h.1)).mpr h.1
  by_cases hi : b.hi≤0
  · have hh : (b.hi:ℝ)≤0 := by exact_mod_cast hi
    have hs := (sq_le_sq₀ (neg_nonneg.mpr hh) (neg_nonneg.mpr (h.2.trans hh))).mpr (neg_le_neg h.2)
    simpa [floorSq,lo,hi] using hs
  · simpa [floorSq,lo,hi] using sq_nonneg x

def tangentHi (c s : Bounds) : ℚ :=
  if 0≤s.hi then s.hi/(q-c.hi) else s.hi/(q-c.lo)

private theorem tangentHi_sound {c s : Bounds} {x y : ℝ} (cx : Contains c x) (sy : Contains s y)
    (cap : c.hi<q) : y/((q:ℝ)-x) ≤ (tangentHi c s:ℝ) := by
  have pos : (0:ℝ)<(q:ℝ)-c.hi := by exact_mod_cast (sub_pos.mpr cap)
  have den : (0:ℝ)<(q:ℝ)-x := by linarith [cx.2]
  have high : (0:ℝ)<(q:ℝ)-c.lo := by linarith [cx.1]
  by_cases non : 0≤s.hi
  · have hs : (0:ℝ)≤s.hi := by exact_mod_cast non
    simp only [tangentHi,ite_eq_left non,Rat.cast_div,Rat.cast_sub]
    exact (div_le_div_iff₀ den pos).mpr ((mul_le_mul_of_nonneg_right sy.2 pos.le).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left cx.2 _) hs))
  · have hs : (s.hi:ℝ)≤0 := by exact_mod_cast (le_of_not_ge non)
    simp only [tangentHi,ite_eq_right non,Rat.cast_div,Rat.cast_sub]
    exact (div_le_div_iff₀ den high).mpr ((mul_le_mul_of_nonneg_right sy.2 high.le).trans
      (mul_le_mul_of_nonpos_left (sub_le_sub_left cx.1 _) hs))

def atanHi (y : ℚ) : ℚ := y-y^3/3+(if 0≤y then y^5/5 else 0)

private theorem atan_lower {x : ℝ} (hx : 0≤x) : x-x^3/3≤Real.arctan x := by
  have deriv (t : ℝ) : HasDerivAt (fun y => Real.arctan y-(y-y^3/3)) (t^4/(1+t^2)) t := by
    have dt := (Real.hasDerivAt_arctan t).sub ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 3))
    convert dt using 1 <;> first | rfl | (dsimp; field_simp [show 1+t^2≠0 by positivity]; ring)
  have mono := monotone_of_hasDerivAt_nonneg deriv (fun t => by positivity)
  have a := mono hx
  simpa using (sub_nonneg.mp (show 0≤Real.arctan x-(x-x^3/3) by simpa using a))

private theorem atanHi_sound (v : ℚ) : Real.arctan (v:ℝ)≤(atanHi v:ℝ) := by
  by_cases positive : 0≤v
  · simpa [atanHi,positive,Classification.Overlap.upperAtan] using Classification.Overlap.atan_le_upper (show (0:ℝ)≤v by exact_mod_cast positive)
  · have n : 0≤ -(v:ℝ) := by exact_mod_cast (neg_nonneg.mpr (le_of_not_ge positive))
    have l := atan_lower n
    rw [Real.arctan_neg] at l
    simp [atanHi,positive]
    linarith only [l]

noncomputable def charge (P : Tariff) (c s : ℝ) : ℝ :=
  (q:ℝ)*s-20*Real.arctan (s/((q:ℝ)-c))-c*s-(P.beta:ℝ)*s^2-(P.extra:ℝ)*(s-(P.slope:ℝ)*c)^2

def score (P : Tariff) (c s : Bounds) : ℚ :=
  q*s.lo-20*atanHi (tangentHi c s)-(mulBounds c s).hi-P.beta*quota s-
    P.extra*quota (subBounds s (scaleBounds c P.slope))

def pass (P : Tariff) (c s : Bounds) : Bool :=
  decide (1<floorSq c+floorSq s ∨ (c.hi<q ∧ 0≤P.beta ∧ 0≤P.extra ∧ -P.budget≤score P c s))

private theorem pass_sound (P : Tariff) (c s : Bounds) {x y : ℝ} (cx : Contains c x) (sy : Contains s y)
    (disk : x^2+y^2≤1) (ok : pass P c s=true) : -(P.budget:ℝ)≤charge P x y := by
  rcases of_decide_eq_true ok with e | ⟨pos,beta,extra,scoreOK⟩
  · have gt : (1:ℝ)<(floorSq c:ℝ)+(floorSq s:ℝ) := by exact_mod_cast e
    linarith only [gt,floorSq_sound cx,floorSq_sound sy,disk]
  · have s0 := mul_le_mul_of_nonneg_left sy.1 (by norm_num [q] : 0≤(q:ℝ))
    have a := (Real.arctan_mono (tangentHi_sound cx sy pos)).trans (atanHi_sound _)
    have cs := (mulBounds_contains cx sy).2
    have sq := mul_le_mul_of_nonneg_left (quota_sound sy) (show (0:ℝ)≤P.beta by exact_mod_cast beta)
    have raw := quota_sound (subBounds_contains sy (scaleBounds_contains cx P.slope))
    have sq' := mul_le_mul_of_nonneg_left raw (show (0:ℝ)≤P.extra by exact_mod_cast extra)
    have h : -(P.budget:ℝ)≤(score P c s:ℝ) := by exact_mod_cast scoreOK
    simp only [score,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat] at h
    dsimp only [charge]
    rw [mul_comm (P.slope:ℝ) x]
    linarith only [s0,a,cs,sq,sq',h]

def run (P : Tariff) : Nat → Bounds → Bounds → Bool
  | 0,c,s => pass P c s
  | n+1,c,s =>
    if pass P c s then true else
      if s.hi-s.lo≤c.hi-c.lo then
        let m := (c.lo+c.hi)/2
        run P n ⟨c.lo,m⟩ s && run P n ⟨m,c.hi⟩ s
      else
        let m := (s.lo+s.hi)/2
        run P n c ⟨s.lo,m⟩ && run P n c ⟨m,s.hi⟩

private theorem split {b : Bounds} {x : ℝ} (h : Contains b x) (m : ℚ) :
    Contains ⟨b.lo,m⟩ x ∨ Contains ⟨m,b.hi⟩ x := by
  rcases le_total x (m:ℝ) with l | r
  · exact Or.inl ⟨h.1,l⟩
  · exact Or.inr ⟨r,h.2⟩

theorem run_sound (P : Tariff) (n : Nat) (c s : Bounds) {x y : ℝ} (cx : Contains c x)
    (sy : Contains s y) (disk : x^2+y^2≤1) (ok : run P n c s=true) : -(P.budget:ℝ)≤charge P x y := by
  induction n generalizing c s with
  | zero => exact pass_sound P c s cx sy disk ok
  | succ n ih =>
    by_cases done : pass P c s=true
    · exact pass_sound P c s cx sy disk done
    by_cases axis : s.hi-s.lo≤c.hi-c.lo
    · simp only [run,ite_eq_right done,ite_eq_left axis,Bool.and_eq_true] at ok
      rcases split cx ((c.lo+c.hi)/2) with l | r
      · exact ih _ s l sy ok.1
      · exact ih _ s r sy ok.2
    · simp only [run,ite_eq_right done,ite_eq_right axis,Bool.and_eq_true] at ok
      rcases split sy ((s.lo+s.hi)/2) with l | r
      · exact ih c _ cx l ok.1
      · exact ih c _ cx r ok.2

theorem rows : run paid 28 ⟨0,1⟩ ⟨-1,1⟩=true ∧ run bare 28 ⟨0,1⟩ ⟨-1,1⟩=true := by native_decide

theorem actual (P : Tariff) (which : P=paid ∨ P=bare) (c s : ℝ) (c0 : 0≤c) (disk : c^2+s^2≤1) :
    -(P.budget:ℝ)≤charge P c s := by
  have co : Contains ⟨0,1⟩ c := by
    simp only [Contains, Rat.cast_zero, Rat.cast_one]
    exact ⟨c0,by nlinarith [sq_nonneg s]⟩
  have si : Contains ⟨-1,1⟩ s := by
    simp only [Contains, Rat.cast_neg, Rat.cast_one]
    constructor <;> nlinarith [sq_nonneg c]
  rcases which with rfl | rfl
  · exact run_sound paid 28 _ _ co si disk rows.1
  · exact run_sound bare 28 _ _ co si disk rows.2

end DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot
