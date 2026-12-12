module

public import DiskCovering.N30.Lower.B17.OneDeep.ElevenPaid

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.MixedRim.Rate
open DiskCovering.N30.Lower.B17.OneDeep.Eleven Eleven.Scalar

def row (r s cap l h : ℚ) : Bool :=
  let u:=allowed Q l h
  let a:=(cap-u)/(9/4)
  cut Q l h u && decide (s<l ∧ 0≤a ∧ a≤1 ∧ r≤(l-s)*(a-a^3/6))

def check (r s cap : ℚ) : ℕ→ℚ→ℚ→Bool
  | 0,l,h=>row r s cap l h
  | n+1,l,h=>if row r s cap l h then true
    else let m:=(l+h)/2
         check r s cap n l m && check r s cap n m h

theorem row_sound {r s cap l h : ℚ} {o : ℝ} (op : 0<o)
    (mem : o∈Set.Icc (l:ℝ) (h:ℝ)) (yes : row r s cap l h=true) :
    (9/4:ℝ)*Real.arcsin ((r:ℝ)/(o-s))+beta Q o≤cap := by
  let u:=allowed Q l h
  let a:=(cap-u)/(9/4)
  obtain ⟨cut0,t⟩:=Bool.and_eq_true_iff.mp yes
  have data : s<l ∧ 0≤a ∧ a≤1 ∧ r≤(l-s)*(a-a^3/6):=of_decide_eq_true t
  have arcs:=cut_sound op mem cut0
  have dl : (s:ℝ)<l:=by exact_mod_cast data.1
  have a0 : (0:ℝ)≤a:=by exact_mod_cast data.2.1
  have a1 : (a:ℝ)≤1:=by exact_mod_cast data.2.2.1
  have num : (r:ℝ)≤((l:ℝ)-s)*((a:ℝ)-(a:ℝ)^3/6):=by exact_mod_cast data.2.2.2
  have den : 0<o-s:=by linarith only [dl,mem.1]
  have cub:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a0 a1 2) a0
  have base : 0≤(a:ℝ)-(a:ℝ)^3/6:=by nlinarith only [cub,a0]
  have sine : (r:ℝ)/(o-s)≤Real.sin a:=by
    apply (div_le_iff₀ den).mpr
    rw [mul_comm (Real.sin _)]
    exact num.trans ((mul_le_mul_of_nonneg_right (sub_le_sub_right mem.1 _) base).trans
      (mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube a0) den.le))
  have capAngle:=(Real.arcsin_le_iff_le_sin' (y:=(a:ℝ))
    (by constructor <;> linarith only [a0,a1,Real.pi_gt_three])).mpr sine
  have pay : (9/4:ℝ)*(a:ℝ)+(u:ℝ)=cap:=by
    dsimp only [a]
    push_cast
    ring
  linarith only [capAngle,arcs,pay]

theorem sound {r s cap l h : ℚ} {o : ℝ} (op : 0<o) (n : ℕ) (mem : o∈Set.Icc (l:ℝ) (h:ℝ))
    (yes : check r s cap n l h=true) : (9/4:ℝ)*Real.arcsin ((r:ℝ)/(o-s))+beta Q o≤cap := by
  induction n generalizing l h with
  | zero=>exact row_sound op mem yes
  | succ n ih=>
    simp only [check] at yes
    split at yes
    next b=>exact row_sound op mem b
    next =>
      rcases le_total o ((((l+h)/2:ℚ):ℝ)) with lo|hi
      · exact ih ⟨mem.1,lo⟩ (Bool.and_eq_true_iff.mp yes).1
      · exact ih ⟨hi,mem.2⟩ (Bool.and_eq_true_iff.mp yes).2

end DiskCovering.N30.Lower.B17.OneDeep.MixedRim.Rate
