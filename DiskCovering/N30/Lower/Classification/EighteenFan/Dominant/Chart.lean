module

public import DiskCovering.N30.Lower.Combinatorics.DominantSimplex
public import DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Remaining
public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.N30.Lower.Combinatorics.DominantSimplex
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Remaining
meta import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Dominant
open DiskCovering.N30.Lower.Classification.EighteenFan.Five TwoFan.Prices.Radial TwoFan.Radial.Prices
open scoped BigOperators

def centerDirection (r : Role) (p : I) (b : ℚ) (i : I) := axis r i+b*moved r i p
def turn (r : Role) (p : I) (b : ℚ) (i : I) (A : Finset I) :=
  DiskCovering.N30.Lower.Combinatorics.DominantSimplex.mean (moved r i) A-b*moved r i p
def lower (r : Role) (p : I) (b : ℚ) (i : I) (A : Finset I) : ℚ :=
  1-(2*3.141593*turn r p b i A)^2/2

private theorem magnitude (r : Role) (p : I) (b : ℚ) (b0 : 0≤b) (b1 : b≤1) (i : I) (A : Finset I) :
    -(1/4:ℚ)≤turn r p b i A ∧ turn r p b i A≤1/4:=by
  have grid : ∀r : Role,∀i j : I,-(1/16:ℚ)≤moved r i j ∧ moved r i j≤1/16:=by native_decide
  have avg : -(1/16:ℚ)≤DiskCovering.N30.Lower.Combinatorics.DominantSimplex.mean (moved r i) A ∧ DiskCovering.N30.Lower.Combinatorics.DominantSimplex.mean (moved r i) A≤1/16:=by
    by_cases zero:A=∅
    · subst A;norm_num [DiskCovering.N30.Lower.Combinatorics.DominantSimplex.mean]
    · have c : 0<(A.card:ℚ):=by exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr zero))
      have lo:=Finset.sum_le_sum (s:=A) (fun j _=>(grid r i j).1)
      have hi:=Finset.sum_le_sum (s:=A) (fun j _=>(grid r i j).2)
      simp only [Finset.sum_const,nsmul_eq_mul] at lo hi
      exact ⟨(le_div_iff₀ c).mpr (by linarith only [lo]),(div_le_iff₀ c).mpr (by linarith only [hi])⟩
  have L:=mul_le_mul_of_nonneg_left (grid r i p).1 b0
  have H:=mul_le_mul_of_nonneg_left (grid r i p).2 b0
  unfold turn;constructor <;> linarith only [avg.1,avg.2,L,H,b1]

noncomputable section
theorem projection {r : Role} {g : I→ℝ} {p : I} (D : DiskCovering.N30.Lower.Combinatorics.DominantSimplex.Distribution p (residualWeight r g))
    (b : ℚ) (b0 : 0≤b) (b1 : b≤1) (floorAt : I→ℚ) (i : I) :
    (∑A,D.weight A*((if p∈A then lower r p b i A else floorAt i:ℚ):ℝ))≤
      Real.cos (2*Real.pi*(base i+deviation g i-(centerDirection r p b i:ℝ))) := by
  let f:=fun j=>(moved r i j:ℝ)
  let x:=fun A : Finset I=>2*Real.pi*(turn r p b i A:ℝ)
  have dom (A : Finset I) : x A∈Set.Icc (-(Real.pi/2)) (Real.pi/2):=by
    have lo : -(1/4:ℝ)≤(turn r p b i A:ℝ):=by
      have h := Rat.cast_le (K := ℝ).mpr (magnitude r p b b0 b1 i A).1
      push_cast at h
      exact h
    have hi : (turn r p b i A:ℝ)≤1/4:=by
      have h := Rat.cast_le (K := ℝ).mpr (magnitude r p b b0 b1 i A).2
      push_cast at h
      exact h
    exact ⟨by dsimp [x];linarith only [mul_le_mul_of_nonneg_left lo Real.pi_pos.le],
      by dsimp [x];linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le]⟩
  have J:=strictConcaveOn_cos_Icc.concaveOn.le_map_sum (t:=Finset.univ)
    (fun A _=>D.positive A) D.unit (fun A _=>dom A)
  simp only [smul_eq_mul] at J
  have expanded (A : Finset I) : D.weight A*x A=2*Real.pi*
      (D.weight A*DiskCovering.N30.Lower.Combinatorics.DominantSimplex.mean f A-D.weight A*((b:ℝ)*f p)):=by
    dsimp [x,turn,DiskCovering.N30.Lower.Combinatorics.DominantSimplex.mean,f];push_cast; ring
  have meanEq : (∑A,D.weight A*x A)=2*Real.pi*(base i+deviation g i-(centerDirection r p b i:ℝ)):=by
    simp_rw [expanded]
    rw [←Finset.mul_sum,Finset.sum_sub_distrib,D.moment,←Finset.sum_mul,D.unit,one_mul]
    have h:=center r g i
    dsimp only [f,centerDirection]
    push_cast
    rw [←h]
    ring
  rw [meanEq] at J
  refine (Finset.sum_le_sum (fun A _=>?_)).trans J
  by_cases active:p∈A
  · rw [ite_eq_left active]
    apply mul_le_mul_of_nonneg_left _ (D.positive A)
    have sq : Real.pi^2≤(3.141593:ℝ)^2:=sq_le_sq' (by linarith only [Real.pi_pos]) Real.pi_lt_d6.le
    have val:=mul_le_mul_of_nonneg_right sq (sq_nonneg (turn r p b i A:ℝ))
    dsimp only [lower,x];push_cast
    nlinarith only [val,Real.one_sub_sq_div_two_le_cos (x:=2*Real.pi*(turn r p b i A:ℝ))]
  · rw [show D.weight A=0 from Classical.not_not.mp (fun ne=>active (D.active A ne))]
    simp

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Dominant
