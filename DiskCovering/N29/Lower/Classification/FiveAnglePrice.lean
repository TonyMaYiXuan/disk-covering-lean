module

public import DiskCovering.N29.Lower.B15.StarPrice
meta import DiskCovering.N29.Lower.B15.StarPrice

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.FivePrice
open Exact.Interval.RationalTrig
def rate : ℚ := 77/125
def single : ℚ := 1264/625
def pair : ℚ := 4101/1250
def s : ℚ := 921/1000
def t : ℚ := 717/1000
def w : ℚ := 1697/2000
def intercept : ℚ := s/2+t/4+w^2/t
def slope : ℚ := 1/(2*s)+(1-2*w)/t

/-- A common physical side has half-length u. The apex on the opposite
side has radius T, giving the signed projection v with u²+v²=T². -/
theorem chord_support {u v T : ℝ} (lo : 0≤u) (rad : T≤1) (unit : u^2+v^2≤1) :
    u*(T+v)≤(intercept:ℝ)+(slope:ℝ)*u^2 := by
  have uu := sq_nonneg (u-(s:ℝ))
  have uv := sq_nonneg (2*u*v-(t:ℝ))
  have q := mul_le_mul_of_nonneg_left unit (sq_nonneg u)
  have tangent := sq_nonneg (u^2-(w:ℝ))
  have ub := mul_le_mul_of_nonneg_left rad lo
  norm_num [intercept,slope,s,t,w] at *
  nlinarith only [uu,uv,q,tangent,ub]

noncomputable def f (y : ℝ) := Real.sin y+Real.sin (2*y)/2
def upper (l u : ℚ) : ℚ :=
  (sinRadianBounds ((l+u)/2)).2+(sinRadianBounds (l+u)).2/2+u-l
def cosUpper (l u : ℚ) : ℚ := (cosRadianBounds (l+u)).2+u-l

def leaf (l u : ℚ) : Bool :=
  decide (|(l+u)/2|≤7 ∧ |l+u|≤7 ∧ upper l u+rate*u≤single ∧
    (13/10+upper l u+rate*u≤pair ∨
     (intercept+rate*u≤pair ∧ intercept+upper l u+slope/2+(-slope/2)*cosUpper l u+rate*u≤pair)))

def replay : ℕ→ℚ→ℚ→Bool
  | 0,l,u => leaf l u
  | k+1,l,u => if leaf l u then true else
      replay k l ((l+u)/2) && replay k ((l+u)/2) u

def Charges (y : ℝ) : Prop :=
  f y+(rate:ℝ)*y≤(single:ℝ) ∧ (13/10+f y+(rate:ℝ)*y≤(pair:ℝ) ∨
  ((intercept:ℝ)+(rate:ℝ)*y≤(pair:ℝ) ∧ (intercept:ℝ)+f y+(slope:ℝ)*(Real.sin y)^2+(rate:ℝ)*y≤(pair:ℝ)))

theorem leaf_sound {l u : ℚ} (ok : leaf l u=true) {y : ℝ} (hy : (l:ℝ)≤y ∧ y≤u) : Charges y := by
  obtain ⟨h1,h2,h3,h4⟩ := of_decide_eq_true ok
  have A := (sinRadian_enclosed ((l+u)/2) h1).2
  have B := (sinRadian_enclosed (l+u) h2).2
  have C := (cosRadian_enclosed (l+u) h2).2
  push_cast at A B C
  let m := ((l:ℝ)+u)/2
  have diff : |y-m|≤((u:ℝ)-l)/2 := by rw [abs_le]; dsimp [m]; constructor <;> linarith [hy.1,hy.2]
  have diff' : |2*y-((l:ℝ)+u)|≤(u:ℝ)-l := by rw [abs_le]; constructor <;> linarith [hy.1,hy.2]
  have a := (le_abs_self _).trans ((Real.abs_sin_sub_sin_le y m).trans diff)
  have b := (le_abs_self _).trans ((Real.abs_sin_sub_sin_le (2*y) ((l:ℝ)+u)).trans diff')
  have c := (le_abs_self _).trans ((Real.abs_cos_sub_cos_le (2*y) ((l:ℝ)+u)).trans diff')
  have fu : f y≤(upper l u:ℝ) := by unfold f upper; push_cast; dsimp [m] at a; linarith only [A,B,a,b]
  have cu : Real.cos (2*y)≤(cosUpper l u:ℝ) := by unfold cosUpper; push_cast; linarith only [C,c]
  have price := mul_le_mul_of_nonneg_left hy.2 (by norm_num [rate] : (0:ℝ)≤rate)
  have pos : (0:ℝ)≤-(slope:ℝ)/2 := by norm_num [slope,s,t,w]
  have line := mul_le_mul_of_nonneg_left cu pos
  have tr := Real.cos_two_mul_eq_one_sub (x:=y)
  have id : (slope:ℝ)*(Real.sin y)^2=(slope:ℝ)/2+(-(slope:ℝ)/2)*Real.cos (2*y) := by rw [tr];ring
  constructor
  · have k : (upper l u:ℝ)+(rate:ℝ)*(u:ℝ)≤(single:ℝ) := by exact_mod_cast h3
    linarith only [k,fu,price]
  · rcases h4 with capped|⟨c₁,c₂⟩
    · left
      have k : 13/10+(upper l u:ℝ)+(rate:ℝ)*(u:ℝ)≤(pair:ℝ) := by
        simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using
          (Rat.cast_le (K:=ℝ)).mpr capped
      linarith only [k,fu,price]
    · right
      have k : (intercept:ℝ)+(rate:ℝ)*(u:ℝ)≤(pair:ℝ) := by exact_mod_cast c₁
      have k' : (intercept:ℝ)+(upper l u:ℝ)+(slope:ℝ)/2+(-(slope:ℝ)/2)*(cosUpper l u:ℝ)+(rate:ℝ)*(u:ℝ)≤(pair:ℝ) := by exact_mod_cast c₂
      rw [id]
      constructor <;> linarith only [k,k',fu,price,line]

theorem replay_sound {k : ℕ} {l u : ℚ} (ok : replay k l u=true) {y : ℝ} (hy : (l:ℝ)≤y ∧ y≤u) : Charges y := by
  induction k generalizing l u with
  | zero => exact leaf_sound ok hy
  | succ k ih =>
    by_cases hit : leaf l u=true
    · exact leaf_sound hit hy
    · have h : replay k l ((l+u)/2)=true ∧ replay k ((l+u)/2) u=true := by
        rw [replay,ite_eq_right hit] at ok
        exact Bool.and_eq_true_iff.mp ok
      by_cases left : y≤(((l+u)/2:ℚ):ℝ)
      · exact ih h.1 ⟨hy.1,left⟩
      · exact ih h.2 ⟨le_of_not_ge left,hy.2⟩

theorem charges {y : ℝ} (hy : y∈Set.Icc 0 Real.pi) : Charges y :=
  replay_sound (k:=20) (l:=0) (u:=22/7) (by native_decide) ⟨by simpa using hy.1,by push_cast; linarith [hy.2,Real.pi_lt_d4]⟩

end DiskCovering.N29.Lower.Classification.FivePrice
