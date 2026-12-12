module

public import DiskCovering.N29.Lower.B17.K11.Moments
meta import DiskCovering.N29.Lower.B17.K11.Moments

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FarMoment
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open K11.Classification.SeventeenEleven B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCapTree
open B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical

def cut : ℚ := 3/2
def limit : ℚ := 73/20
def skip (T S : Bounds) := decide (eccentricity<T.lo-S.hi ∨ eccentricity<S.lo-T.hi)
def leaf (T S : Bounds) (cap : ℚ) := skip T S ||
  (decide (∀ i : Fin 2,(angleRow T (R (i.castAdd 1))).check T (R (i.castAdd 1))=true) &&
    momentLeaf T S (cap-shellCap T))
def run (T S : Bounds) (cap : ℚ) : ℕ→Bool
  | 0 => leaf T S cap
  | f+1 => leaf T S cap || (if S.hi-S.lo≤T.hi-T.lo then
    run (leftHalf T) S cap f && run (rightHalf T) S cap f else
    run T (leftHalf S) cap f && run T (rightHalf S) cap f)

def T0 : Bounds := ⟨cut,2+eccentricity⟩
def S0 : Bounds := ⟨cut-eccentricity,2⟩
/-- Genuine complete zero-ear reference rectangle. It uses the actual
price and convex moving-circle endpoints of the 152-source proof. -/
theorem checked : run T0 S0 limit 18=true := by native_decide

noncomputable section
private theorem leaf_sound {T S : Bounds} {t s y : ℝ} (ht : Contains T t) (hs : Contains S s)
    (low : (t-s)^2≤y) (high : y≤(eccentricity:ℝ)^2) {cap : ℚ} (ck : leaf T S cap=true) :
    shellPay t+markPay t s y≤(cap:ℝ) := by
  rcases Bool.or_eq_true_iff.mp ck with no|pass
  · have ab : |t-s|≤(eccentricity:ℝ) := (sq_le_sq₀ (abs_nonneg _) (by norm_num [eccentricity,B18.Classification.Eighteen.Chord.q])).mp
        (by rw [sq_abs];exact low.trans high)
    obtain ⟨l,r⟩ := _root_.abs_le.mp ab
    rcases of_decide_eq_true no with left|right
    · have v : (eccentricity:ℝ)<(T.lo:ℝ)-(S.hi:ℝ) := by exact_mod_cast left
      linarith only [v,ht.1,hs.2,r]
    · have v : (eccentricity:ℝ)<(S.lo:ℝ)-(T.hi:ℝ) := by exact_mod_cast right
      linarith only [v,hs.1,ht.2,l]
  obtain ⟨row,mom⟩ := Bool.and_eq_true_iff.mp pass
  have rows := of_decide_eq_true row
  have first := mul_le_mul_of_nonneg_left ((angleRow T (R 0)).sound (rows 0) ht)
    (show 0≤(w 0:ℝ) by exact_mod_cast (price_checks.1 0).1)
  have second := mul_le_mul_of_nonneg_left ((angleRow T (R 1)).sound (rows 1) ht)
    (show 0≤(w 1:ℝ) by exact_mod_cast (price_checks.1 1).1)
  have fixed : shellPay t≤(shellCap T:ℝ) := by unfold shellPay shellCap bound;push_cast;exact add_le_add first second
  have moving := moment_sound 0 (show momentRun T (cap-shellCap T) S 0=true from mom) ht hs low high
  push_cast at moving;linarith only [fixed,moving]

theorem sound {T S : Bounds} {t s y : ℝ} (ht : Contains T t) (hs : Contains S s)
    (low : (t-s)^2≤y) (high : y≤(eccentricity:ℝ)^2) {cap : ℚ} (fuel : ℕ) (ck : run T S cap fuel=true) :
    shellPay t+markPay t s y≤(cap:ℝ) := by
  induction fuel generalizing T S with
  | zero => exact leaf_sound ht hs low high ck
  | succ f ih =>
    rcases Bool.or_eq_true_iff.mp ck with stop|tree
    · exact leaf_sound ht hs low high stop
    split_ifs at tree
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp tree
      rcases midpoint_cases ht with a|b
      · exact ih a hs l
      · exact ih b hs r
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp tree
      rcases midpoint_cases hs with a|b
      · exact ih ht a l
      · exact ih ht b r

theorem physical {X Y : Point} (ecc : length X≤(eccentricity:ℝ)) (far : (cut:ℝ)≤length Y)
    (edge : length (vsub Y X)≤2) : shellPay (length Y)+markPay (length Y) (length (vsub Y X)) (sqNorm X)≤(limit:ℝ) := by
  let y := length Y
  let s := length (vsub Y X)
  have a := length_vsub_triangle Y X (0,0)
  have b := length_vsub_triangle Y (0,0) X
  rw [length_vsub_zero,length_vsub_zero] at a;rw [length_vsub_zero,length_zero_vsub] at b
  have triangle : |y-s|≤length X := _root_.abs_le.mpr ⟨by linarith only [b],by linarith only [a]⟩
  have lo := pow_le_pow_left₀ (abs_nonneg _) triangle 2
  rw [sq_abs,length_sq] at lo
  have hi := pow_le_pow_left₀ (length_nonneg _) ecc 2;rw [length_sq] at hi
  norm_num [eccentricity] at ecc
  refine sound (T:=T0) (S:=S0) (t:=y) (s:=s) ?_ ?_ lo hi 18 checked
  · constructor
    · exact far
    · change y≤((2+eccentricity:ℚ):ℝ);push_cast;linarith only [a,edge,ecc]
  · constructor
    · change ((cut-eccentricity:ℚ):ℝ)≤s;push_cast;linarith only [a,far,ecc]
    · exact edge

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FarMoment
