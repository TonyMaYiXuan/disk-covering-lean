module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Budget
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Budget

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Capped
open DiskCovering.N30.Lower.Classification.EighteenFan.Five
open scoped BigOperators
abbrev Column := I×I
def shift (r : Role) (i : I) (p : Column) : ℚ :=
  fraction r*moved r i p.1+(1-fraction r)*moved r i p.2
def quote (r : Role) (i : I) (p : Column) : ℚ :=
  if p.1=p.2 then lo r i p.1 else 1-(2*3.141593*shift r i p)^2/2

theorem bottom_le : ∀r : Role,∀i : I,∀p : Column,bottom r≤quote r i p:=by native_decide

noncomputable section
theorem projection {g : I→ℝ} {r : Role} (D : DiskCovering.N30.Lower.Combinatorics.CappedSimplex.Distribution (fraction r:ℝ) (residualWeight r g)) (i : I) :
    (∑p,D.weight p*(quote r i p:ℝ))≤Real.cos (2*Real.pi*(base i+deviation g i-(axis r i:ℝ))) := by
  let f:=fun j=>2*Real.pi*(moved r i j:ℝ)
  let x:=DiskCovering.N30.Lower.Combinatorics.CappedSimplex.mix (fraction r:ℝ) f
  have value (p : Column) : x p=2*Real.pi*(shift r i p:ℝ):=by
    dsimp only [x,f,DiskCovering.N30.Lower.Combinatorics.CappedSimplex.mix,shift];push_cast;ring
  have dom (p : Column) : x p∈Set.Icc (-(Real.pi/2)) (Real.pi/2):=by
    have all : ∀r : Role,∀i : I,∀p : Column,-(1/4:ℚ)≤shift r i p ∧ shift r i p≤1/4:=by native_decide
    have low : -(1/4:ℝ)≤(shift r i p:ℝ):=by have h:=Rat.cast_le (K:=ℝ).mpr (all r i p).1;push_cast at h;exact h
    have high : (shift r i p:ℝ)≤1/4:=by have h:=Rat.cast_le (K:=ℝ).mpr (all r i p).2;push_cast at h;exact h
    rw [value]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left low Real.pi_pos.le],
      by linarith only [mul_le_mul_of_nonneg_left high Real.pi_pos.le]⟩
  have point (p : Column) : (quote r i p:ℝ)≤Real.cos (x p):=by
    rw [value]
    by_cases same:p.1=p.2
    · have one : shift r i p=moved r i p.1:=by unfold shift;rw [←same];ring
      simpa only [quote,ite_eq_left same,one] using values r i p.1
    · have sq : Real.pi^2≤(3.141593:ℝ)^2 :=
        sq_le_sq' (by linarith only [Real.pi_pos]) Real.pi_lt_d6.le
      have prod:=mul_le_mul_of_nonneg_right sq (sq_nonneg (shift r i p:ℝ))
      simp only [quote,ite_eq_right same]
      push_cast
      nlinarith only [prod,Real.one_sub_sq_div_two_le_cos (x:=2*Real.pi*(shift r i p:ℝ))]
  have avg : (∑p,D.weight p*x p)=2*Real.pi*(base i+deviation g i-(axis r i:ℝ)):=by
    rw [show (∑p,D.weight p*x p)=∑j,residualWeight r g j*f j from D.moment f,center,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _;dsimp only [f];ring
  have J:=strictConcaveOn_cos_Icc.concaveOn.le_map_sum (t:=Finset.univ)
    (fun p _=>D.positive p) D.mass (fun p _=>dom p)
  simp only [smul_eq_mul,avg] at J
  exact (Finset.sum_le_sum (fun p _=>mul_le_mul_of_nonneg_left (point p) (D.positive p))).trans J

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Capped
