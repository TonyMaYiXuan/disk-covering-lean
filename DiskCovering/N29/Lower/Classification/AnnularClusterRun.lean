module

public import DiskCovering.Geometry.Circle.HarmonicCapTree
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open Exact.Interval Geometry.Circle.HarmonicCapTree
noncomputable section

def g (x : ℝ) := Real.sin x+Real.sin (2*x)/2

def factor (x : ℝ) := if Real.pi/2≤2*x then Real.sin (2*x) else 1

def term (two : Bool) (x : ℝ) (rate : ℚ) :=
  2*g x-(if two then 2 else 1)*(rate:ℝ)*x+
    if two then 2*(Real.sin x)^2*factor x else 0

end

def sineTop (T : Bounds) (k : ℚ) :=
  (Exact.Interval.RationalTrig.sinRadianBounds (k*midpoint T)).2+k*(T.hi-T.lo)/2

def leaf (two : Bool) (rate unit : ℚ) (T : Bounds) : Bool :=
  let s := sineTop T 1
  let t := sineTop T 2
  let m := if 11/14≤T.lo then max 0 t else 1
  let k : ℚ := if two then 2 else 1
  decide (0≤T.lo ∧ T.hi≤11/7 ∧ 0≤rate ∧
    2*s+t-k*rate*T.lo+(if two then 2*s^2*m else 0)≤13/10+k*unit)

def run (two : Bool) (rate unit : ℚ) (T : Bounds) : ℕ→Bool
  | 0 => leaf two rate unit T
  | k+1 => leaf two rate unit T || (run two rate unit (leftHalf T) k && run two rate unit (rightHalf T) k)

theorem sine_le {T : Bounds} {x : ℝ} {k : ℚ} (hx : Contains T x)
    (l : 0≤T.lo) (h : T.hi≤11/7) (k0 : 0≤k) (k2 : k≤2) :
    Real.sin ((k:ℝ)*x)≤(sineTop T k:ℝ) := by
  let m := midpoint T
  have ord : T.lo≤T.hi := by exact_mod_cast hx.1.trans hx.2
  have ml : 0≤m := by dsimp [m,Geometry.Circle.HarmonicCapTree.midpoint];linarith
  have mh : m≤11/7 := by dsimp [m,Geometry.Circle.HarmonicCapTree.midpoint];linarith
  have v := (Exact.Interval.RationalTrig.sinRadian_enclosed (k*m) (by
    rw [abs_of_nonneg (mul_nonneg k0 ml)]
    exact (mul_le_mul k2 mh ml (by norm_num)).trans (by norm_num))).2
  have rad : |x-(m:ℝ)|≤((T.hi:ℝ)-T.lo)/2 := by
    dsimp [m,Geometry.Circle.HarmonicCapTree.midpoint];push_cast;rw [_root_.abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  have d := (le_abs_self _).trans (Real.abs_sin_sub_sin_le ((k:ℝ)*x) ((k:ℝ)*m))
  rw [←mul_sub,abs_mul,abs_of_nonneg (show (0:ℝ)≤k by exact_mod_cast k0)] at d
  have prod := mul_le_mul_of_nonneg_left rad (show (0:ℝ)≤k by exact_mod_cast k0)
  push_cast at v
  dsimp only [sineTop];push_cast
  linarith only [prod,d,v]

theorem leaf_sound {T : Bounds} {two : Bool} {rate unit : ℚ} {x : ℝ} (hx : Contains T x)
    (x0 : 0≤x) (xh : x≤Real.pi/2) (ok : leaf two rate unit T=true) :
    term two x rate≤13/10+(if two then 2 else 1)*(unit:ℝ) := by
  obtain ⟨lo,hi,hr,checked⟩ := of_decide_eq_true ok
  have s := sine_le hx lo hi (k:=1) (by norm_num) (by norm_num)
  have t := sine_le hx lo hi (k:=2) (by norm_num) (by norm_num)
  norm_num only [Rat.cast_one,one_mul,Rat.cast_ofNat] at s t
  have non := Real.sin_nonneg_of_nonneg_of_le_pi x0 (le_trans xh (by linarith only [Real.pi_pos]))
  let m : ℚ := if 11/14≤T.lo then max 0 (sineTop T 2) else 1
  have m0 : 0≤m := by dsimp only [m];split <;> first | exact le_max_left _ _ | norm_num
  have fm : factor x≤(m:ℝ) := by
    dsimp only [m]
    split
    next closed =>
      have c : (11/14:ℝ)≤T.lo := by
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr closed
      rw [factor,ite_eq_left (show Real.pi/2≤2*x by linarith only [Real.pi_lt_d6,hx.1,c]),Rat.cast_max]
      exact t.trans (le_max_right _ _)
    next _ =>
      unfold factor
      split
      · simpa using Real.sin_le_one (2*x)
      · norm_num
  have up := mul_le_mul_of_nonneg_left fm (show 0≤2*(Real.sin x)^2 by positivity)
  have sq := pow_le_pow_left₀ non s 2
  have up2 := mul_le_mul_of_nonneg_right sq (show (0:ℝ)≤m by exact_mod_cast m0)
  have tax := mul_le_mul_of_nonneg_left hx.1 (show (0:ℝ)≤rate by exact_mod_cast hr)
  cases two
  · have e : 2*(sineTop T 1:ℝ)+(sineTop T 2:ℝ)-(rate:ℝ)*T.lo≤13/10+(unit:ℝ) := by
      have paid : 2*sineTop T 1+sineTop T 2-rate*T.lo≤13/10+unit := by simpa using checked
      simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
        using (Rat.cast_le (K := ℝ)).mpr paid
    simp [term,g];linarith only [s,t,tax,e]
  · have e : 2*(sineTop T 1:ℝ)+(sineTop T 2:ℝ)-2*(rate:ℝ)*T.lo+
        2*(sineTop T 1:ℝ)^2*(m:ℝ)≤13/10+2*(unit:ℝ) := by
      have paid : 2*sineTop T 1+sineTop T 2-2*rate*T.lo+2*(sineTop T 1)^2*m≤13/10+2*unit := by
        simpa [m] using checked
      simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow]
        using (Rat.cast_le (K := ℝ)).mpr paid
    simp [term,g];nlinarith only [s,t,tax,e,up,up2]

theorem run_sound {T : Bounds} {two : Bool} {rate unit : ℚ} {x : ℝ}
    (k : ℕ) (hx : Contains T x) (x0 : 0≤x) (xh : x≤Real.pi/2)
    (ok : run two rate unit T k=true) : term two x rate≤13/10+(if two then 2 else 1)*(unit:ℝ) := by
  induction k generalizing T with
  | zero => exact leaf_sound hx x0 xh ok
  | succ k ih =>
    rw [run,Bool.or_eq_true_iff] at ok
    rcases ok with h|both
    · exact leaf_sound hx x0 xh h
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp both
      exact (midpoint_cases hx).elim (fun h => ih h l) (fun h => ih h r)

end DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
