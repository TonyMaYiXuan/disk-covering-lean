module

public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenStarPrice

def ceiling : ℚ := 18733/10000

def leaf (slope price l u : ℚ) : Bool :=
  let m := (l+u)/2
  decide (|m| ≤ 7 ∧ |2*m| ≤ 7 ∧
    (Exact.Interval.RationalTrig.sinRadianBounds m).2 + (Exact.Interval.RationalTrig.sinRadianBounds (2*m)).2/2 +
    (-slope)*m + (2+|slope|)*(u-l)/2 ≤ price)

def replay (slope price : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0,l,u => leaf slope price l u
  | depth+1,l,u => if leaf slope price l u then true else
      let m := (l+u)/2
      replay slope price depth l m && replay slope price depth m u

theorem leaf_sound {slope price l u : ℚ} (ok : leaf slope price l u=true) {y:ℝ} (hy : (l:ℝ)≤y ∧ y≤u) :
    Real.sin y + Real.sin (2*y)/2-(slope:ℝ)*y ≤ (price:ℝ) := by
  let m := (l+u)/2
  obtain ⟨h1,h2,check⟩ := of_decide_eq_true ok
  have A := (Exact.Interval.RationalTrig.sinRadian_enclosed m h1).2
  have B := (Exact.Interval.RationalTrig.sinRadian_enclosed (2*m) h2).2
  push_cast at A B
  have P : ((Exact.Interval.RationalTrig.sinRadianBounds m).2:ℝ)+
      ((Exact.Interval.RationalTrig.sinRadianBounds (2*m)).2:ℝ)/2+(-(slope:ℝ))*(m:ℝ)+
        (2+|(slope:ℝ)|)*((u:ℝ)-l)/2≤(price:ℝ) := by
    exact_mod_cast check
  have M : (m:ℝ)=((l:ℝ)+u)/2 := by
    dsimp [m]
    push_cast
    rfl
  have H : |y-(m:ℝ)|≤((u:ℝ)-l)/2 := by rw [abs_le,M]; constructor <;> linarith [hy.1,hy.2]
  have H' : |2*y-2*(m:ℝ)|≤(u:ℝ)-l := by rw [abs_le,M]; constructor <;> linarith [hy.1,hy.2]
  have step := (le_abs_self _).trans (Real.abs_sin_sub_sin_le y m)
  have step' := (le_abs_self _).trans (Real.abs_sin_sub_sin_le (2*y) (2*m))
  have linear : -(slope:ℝ)*(y-m) ≤ |(slope:ℝ)| * (((u:ℝ)-l)/2) := by
    calc
      _ ≤ |-(slope:ℝ)*(y-m)| := le_abs_self _
      _ = |(slope:ℝ)| * |y-m| := by rw [abs_mul,abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left H (abs_nonneg _)
  nlinarith only [A,B,P,step.trans H,step'.trans H',linear]

theorem replay_sound {k:ℕ} {slope price l u : ℚ} (ok : replay slope price k l u=true) {y:ℝ}
    (hy : (l:ℝ)≤y ∧ y≤u) : Real.sin y+Real.sin (2*y)/2-(slope:ℝ)*y≤(price:ℝ) := by
  induction k generalizing l u with
  | zero => exact leaf_sound ok hy
  | succ k ih =>
    by_cases test : leaf slope price l u=true
    · exact leaf_sound test hy
    · have hh : replay slope price k l ((l+u)/2)=true ∧ replay slope price k ((l+u)/2) u=true := by
        simpa only [replay,test,Bool.false_eq_true,ite_false,Bool.and_eq_true] using ok
      by_cases pos : y ≤ (((l+u)/2:ℚ):ℝ)
      · exact ih hh.1 ⟨hy.1,pos⟩
      · exact ih hh.2 ⟨le_of_not_ge pos,hy.2⟩

theorem all_angles {y:ℝ} (hy : y∈Set.Icc (0:ℝ) Real.pi) :
    Real.sin y*(1+Real.cos y)+y/2 ≤ (ceiling:ℝ) := by
  have hp := replay_sound (k:=18) (slope:= -1/2) (price:=ceiling) (l:=0) (u:=22/7) (by native_decide)
    (y:=y) (by
      constructor
      · simpa using hy.1
      · push_cast; linarith [hy.2,Real.pi_lt_d4])
  rw [Real.sin_two_mul] at hp
  norm_num at hp
  linarith only [hp]

/-- The normalized face price on the complete interior angle domain of the
original eleven-shell high-degree star. -/
theorem eleven_high_angles {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) Real.pi) :
    Real.sin y*(1+Real.cos y) ≤ 12/25+47/50*y := by
  have cap : y ≤ ((22/7 : ℚ) : ℝ) := by
    push_cast
    linarith only [hy.2,Real.pi_lt_d4]
  have price := replay_sound (k:=18) (slope:=47/50) (price:=12/25) (l:=0) (u:=22/7)
    (by native_decide) (y:=y) ⟨by simpa using hy.1, cap⟩
  rw [Real.sin_two_mul] at price
  norm_num at price
  linarith only [price]

/-- Normalized area budget when a deep star contains at least nine of the
fifteen original faces. The exposed shell sides are paid at the ordinary
price and the other sides retain the joint price. -/
theorem eleven_high_budget {d e : ℕ} (high : 9 ≤ d) (faces : d ≤ 15)
    (shell : e ≤ 11) (exposed : e ≤ d) :
    (((15 - d : ℕ) : ℝ) * (13/10)) + (d:ℝ)*(12/25) + (47/50)*(2*Real.pi) +
      (e:ℝ)*(6032/10000) + ((11 - e : ℕ) : ℝ)*(2743/5000) < 49143/2000 := by
  rw [Nat.cast_sub faces, Nat.cast_sub shell]
  have h : (9:ℝ) ≤ d := by exact_mod_cast high
  have he : (e:ℝ) ≤ d := by exact_mod_cast exposed
  norm_num
  linarith only [h, he, Real.pi_lt_d4]

end DiskCovering.N29.Lower.B15.Classification.FifteenStarPrice
