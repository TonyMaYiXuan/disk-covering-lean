module

public import DiskCovering.N29.Lower.B17.Valence.RefitExit
public import DiskCovering.N29.Lower.B17.AnglePort

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate
open Valence.B17Unit22.ValenceBudget (weight)
open Fan.B17Unit22.FanLedger Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.FanRate Valence.B17Unit22.ValenceBudget.FanRate Exact.Interval.ScalarTrigInterval
structure Quote where
  delta : ℚ
  cost : Matrix 31
  deriving Inhabited,DecidableEq
def row (q : Quote) (a b : Fin 32) : Int := value q.cost a b
def mix (d : ℚ) (u v : Quote) (a b : Fin 32) : Int :=
  if u.delta=v.delta then row u a b+min 0 ⌊(d-u.delta)*piBounds.hi*unit⌋
  else ⌊(((v.delta-d)*(row u a b:ℚ)+(d-u.delta)*(row v a b:ℚ))/(v.delta-u.delta))⌋
def covers (d : ℚ) (u v : Quote) := u.delta=v.delta ∨ u.delta≤d ∧ d≤v.delta
theorem valid (u v : Quote) (d : ℚ) (a b : Fin 32) {f x : ℝ} (dx : x∈Set.Icc (0:ℝ) Real.pi)
    (range : covers d u v) (lo : (row u a b:ℝ)≤(unit:ℝ)*(f+(u.delta:ℝ)*x))
    (hi : (row v a b:ℝ)≤(unit:ℝ)*(f+(v.delta:ℝ)*x)) :
    (mix d u v a b:ℝ)≤(unit:ℝ)*(f+(d:ℝ)*x) := by
  by_cases eq : u.delta=v.delta
  · unfold mix
    rw [ite_eq_left eq,Int.cast_add,eq]
    rw [eq] at lo
    have nonnegUnit : 0 ≤ (unit:ℝ) := by norm_num [unit]
    by_cases cheap : v.delta≤d
    · have coeff : (v.delta:ℝ) ≤ d := by exact_mod_cast cheap
      have discount : ((min 0 ⌊(d-v.delta)*piBounds.hi*unit⌋:Int):ℝ)≤0 := by
        exact_mod_cast min_le_left 0 _
      calc
        _ ≤ (unit:ℝ)*(f+(v.delta:ℝ)*x)+0 := add_le_add lo discount
        _ ≤ (unit:ℝ)*(f+(d:ℝ)*x) := by
          rw [add_zero]
          exact mul_le_mul_of_nonneg_left
            (add_le_add (le_refl f) (mul_le_mul_of_nonneg_right coeff dx.1)) nonnegUnit
    · have low : (d:ℝ)-(v.delta:ℝ)≤0 := sub_nonpos.mpr (by exact_mod_cast le_of_not_ge cheap)
      have shift := mul_le_mul_of_nonpos_left (dx.2.trans pi_contains.2) low
      have «partial» : ((min (0:Int) ⌊(d-v.delta)*piBounds.hi*unit⌋:Int):ℝ)≤(⌊(d-v.delta)*piBounds.hi*unit⌋:Int) := by
        exact_mod_cast min_le_right (0:Int) _
      have floor : ((⌊(d-v.delta)*piBounds.hi*unit⌋:Int):ℝ)≤((d:ℝ)-v.delta)*(piBounds.hi:ℝ)*unit := by
        exact_mod_cast Int.floor_le ((d-v.delta)*piBounds.hi*unit)
      calc
        _ ≤ (unit:ℝ)*(f+(v.delta:ℝ)*x)+((d:ℝ)-v.delta)*(piBounds.hi:ℝ)*unit :=
          add_le_add lo («partial».trans floor)
        _ ≤ (unit:ℝ)*(f+(v.delta:ℝ)*x)+((d:ℝ)-v.delta)*x*unit :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_right shift nonnegUnit)
        _ = (unit:ℝ)*(f+(d:ℝ)*x) := by ring
  · obtain ⟨ud,dv⟩:=range.resolve_left eq
    have left : 0≤(v.delta:ℝ)-d := sub_nonneg.mpr (by exact_mod_cast dv)
    have right : 0≤(d:ℝ)-u.delta := sub_nonneg.mpr (by exact_mod_cast ud)
    have span : 0<(v.delta:ℝ)-u.delta := sub_pos.mpr (by exact_mod_cast lt_of_le_of_ne (ud.trans dv) eq)
    have floor : (mix d u v a b:ℝ)≤(((v.delta:ℝ)-d)*row u a b+((d:ℝ)-u.delta)*row v a b)/(v.delta-u.delta) := by
      simp only [mix,ite_eq_right eq];exact_mod_cast (Int.floor_le _)
    have weight:=(le_div_iff₀ span).mp floor
    have one:=mul_le_mul_of_nonneg_left lo left
    have two:=mul_le_mul_of_nonneg_left hi right
    exact (le_of_mul_le_mul_right (by nlinarith only [weight,one,two]) span :
      (mix d u v a b:ℝ)≤(unit:ℝ)*(f+(d:ℝ)*x))
end DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate
