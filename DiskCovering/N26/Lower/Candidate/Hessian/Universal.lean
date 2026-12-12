module

public import DiskCovering.N26.Lower.Candidate.Hessian.Assembly
public import DiskCovering.N26.Lower.Candidate.Hessian.Domain
public import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Hessian
open scoped BigOperators
open DiskCovering.Exact.Interval

def taylorWeight (s : Bool) (k : Nat) : ℚ :=
  if (k%2==1)=s then (-1:ℚ)^(k/2)/(k.factorial:ℚ) else 0

def pw (k j : Nat) : ℚ :=
  if 2*j≤k then (k.choose j:ℚ)/2^k*(if k=2*j then 1 else 2) else 0

def R (r : Nat) : ℚ :=
  DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.lo*(16*(37705402307/500000000000:ℚ)-1)*r

def chebCoeff (s : Bool) (r b : Nat) : ℚ :=
  ∑ k : Fin 17, ∑ j : Fin 9, if k.val-2*j.val=b then
    (taylorWeight s k.val*(R r)^k.val)*pw k.val j.val else 0

def monoCoeff (s : Bool) (r : Nat) : Fin 5 → ℚ :=
  let a := chebCoeff s r
  ![a 0-a 2+a 4, a 1-3*a 3, 2*a 2-8*a 4, 4*a 3, 8*a 4]

def tailBound (s : Bool) (r : Nat) : ℚ :=
  (∑ b : Fin 17, if 4<b.val then |chebCoeff s r b.val| else 0) +
    (R r)^17/355687428096000 + 1/10^18

noncomputable section

theorem pw_cast (k j : Nat) : (pw k j:ℝ)=powerWeight k j := by
  dsimp [pw,powerWeight]
  split_ifs <;> push_cast <;> rfl

def trig (s : Bool) (y : ℝ) := if s then Real.sin y else Real.cos y

private theorem taylor_value (s : Bool) (r : Nat) (y : ℝ) :
    (∑ k : Fin 17, (taylorWeight s k.val:ℝ)*(R r:ℝ)^k.val*y^k.val) =
      if s then sinPoly16 ((R r:ℝ)*y) else cosPoly16 ((R r:ℝ)*y) := by
  cases s <;> norm_num [Fin.sum_univ_succ,taylorWeight,cosPoly16,sinPoly16,Nat.factorial] <;> ring

private theorem cheb_value (s : Bool) (r : Nat) (y : ℝ) :
    (∑ k : Fin 17, (taylorWeight s k.val:ℝ)*(R r:ℝ)^k.val*y^k.val) =
      ∑ b : Fin 17, (chebCoeff s r b.val:ℝ)*cheb b.val y := by
  simp_rw [power_cheb _ y,Finset.mul_sum]
  simp only [chebCoeff,Rat.cast_sum,apply_ite,Rat.cast_zero,Rat.cast_mul,Rat.cast_pow,
    pw_cast,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let i : Fin 17 := ⟨k.val-2*j.val,by omega⟩
  have ht (b : Fin 17) : (k.val-2*j.val=b.val) ↔ b=i := by simp [i,Fin.ext_iff,eq_comm]
  simp_rw [ht]
  simp [i,ite_mul]
  ring

private theorem quartic_value (s : Bool) (r : Nat) (y : ℝ) :
    (∑ b : Fin 17, if b.val≤4 then (chebCoeff s r b.val:ℝ)*cheb b.val y else 0) =
      ∑ i : Fin 5, (monoCoeff s r i:ℝ)*y^i.val := by
  simp [Fin.sum_univ_succ,monoCoeff,cheb]
  ring

private theorem radius_gap (r : Nat) (hr : r=1 ∨ r=2) :
    |Real.pi*surplus*r-(R r:ℝ)|≤1/10^18 ∧ 0≤(R r:ℝ) := by
  have hp := DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains
  obtain ⟨hlo,hhi⟩ := hp
  norm_num [DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds] at hlo hhi
  rcases hr with rfl|rfl <;> norm_num [surplus,gapCap,R,DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds] <;>
    apply _root_.abs_le.mpr <;> constructor <;> linarith

private theorem tailBound_real (s : Bool) (r : Nat) :
    (tailBound s r : ℝ) =
      (∑ b : Fin 17, if 4 < b.val then |(chebCoeff s r b.val : ℝ)| else 0) +
      (R r : ℝ)^17 / 355687428096000 + 1 / 10^18 := by
  simp only [tailBound,Rat.cast_add,Rat.cast_sum,Rat.cast_div,Rat.cast_pow,
    Rat.cast_ofNat,Rat.cast_one,apply_ite,Rat.cast_abs,Rat.cast_zero]

/-- Uniform scalar error on the whole width-one or width-two signed simplex
    coordinate, after economizing the degree-sixteen Taylor polynomial. -/
theorem universal_error (s : Bool) (r : Nat) (hr : r=1 ∨ r=2) (y : ℝ) (hy : |y|≤1) :
    |trig s ((Real.pi*surplus*r)*y) - ∑ i : Fin 5, (monoCoeff s r i:ℝ)*y^i.val| ≤ tailBound s r := by
  obtain ⟨hgap,hpos⟩ := radius_gap r hr
  let q := (R r:ℝ)*y
  have hqq : |q| ≤ (R r:ℝ) := by
    unfold q
    rw [abs_mul,abs_of_nonneg hpos]
    exact mul_le_of_le_one_right hpos hy
  have ht : |trig s q - (if s then sinPoly16 q else cosPoly16 q)| ≤ (R r:ℝ)^17/355687428096000 := by
    have hp := pow_le_pow_left₀ (abs_nonneg q) hqq 17
    cases s
    · exact (cos_error16 q).trans (div_le_div_of_nonneg_right hp (by norm_num))
    · exact (sin_error16 q).trans (div_le_div_of_nonneg_right hp (by norm_num))
  have hin : |(Real.pi*surplus*r)*y-q| ≤ 1/10^18 := by
    dsimp [q]
    rw [←sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hgap
  have hs : |trig s ((Real.pi*surplus*r)*y)-trig s q| ≤ 1/10^18 := by
    cases s
    · exact (Real.abs_cos_sub_cos_le _ _).trans hin
    · exact (Real.abs_sin_sub_sin_le _ _).trans hin
  let A := fun b : Fin 17 => (chebCoeff s r b.val:ℝ)
  have hc := cheb_tail A hy
  dsimp only [A] at hc
  rw [← cheb_value s r y, taylor_value s r y, quartic_value s r y] at hc
  have e := abs_sub_le (trig s ((Real.pi*surplus*r)*y)) (trig s q)
    (∑ i : Fin 5, (monoCoeff s r i:ℝ)*y^i.val)
  have d := abs_sub_le (trig s q) (if s then sinPoly16 q else cosPoly16 q)
    (∑ i : Fin 5, (monoCoeff s r i:ℝ)*y^i.val)
  rw [tailBound_real]
  exact (e.trans (add_le_add hs (d.trans (add_le_add ht hc)))).trans_eq (by ac_rfl)

end
end DiskCovering.N26.Lower.Candidate.Hessian
