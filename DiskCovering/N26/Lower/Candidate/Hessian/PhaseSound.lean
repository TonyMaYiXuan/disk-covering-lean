module

public import DiskCovering.N26.Lower.Candidate.Hessian.ModeChecks
public import DiskCovering.N26.Lower.Candidate.Hessian.Ordered
meta import DiskCovering.N26.Lower.Candidate.Hessian.ModeChecks
meta import DiskCovering.N26.Lower.Candidate.Hessian.Ordered

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Hessian
open scoped BigOperators
open Energy.Simplex.QuarticSimplex Energy.Harmonic.HarmonicFourier

private theorem mode_list : actual.modes=List.ofFn record := by native_decide

private theorem same_row : ∀ j : Active, ∀ i : Fin 15,
    component (entries (record j)) i=alpha j i.succ := by native_decide

noncomputable section

def power (j : Active) (v : Fin 15 → ℝ) : ℝ := (∑ i, (alpha j i.succ:ℝ)*v i)^2
def normSq (v : Fin 15 → ℝ) := ∑ i, v i^2
def projected (j : Active) (x : Anchor → ℝ) :=
  -(amp j:ℝ)*Real.cos (integerPhase (alpha j) (cappedAngles gapCap surplus x))

private theorem true_quadratic (x h : Anchor → ℝ) :
    groupedSecond proposalCoeffs (cappedAngles gapCap surplus x) (anchoredDirection h) =
      ∑ j, projected j x*power j (reducedDirection h) := by
  rw [←packed_sum,Fin.sum_univ_castSucc]
  have z : directionalFactor (frequency (Fin.last 7380)) (cappedAngles gapCap surplus x)
      (anchoredDirection h)=0 := by simp [directionalFactor,frequency,integerPhase]
  rw [z,mul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro j _
  have hseq : frequency (Fin.castSucc j)=alpha j := by
    funext i
    simp [frequency,record,alpha,j.isLt]
  have hphase : integerPhase (alpha j) (anchoredDirection h) =
      ∑ i : Fin 15, (alpha j i.succ:ℝ)*reducedDirection h i := by
    unfold integerPhase
    rw [Fin.sum_univ_succ]
    simp [anchoredDirection,reducedDirection]
  simp only [directionalFactor,hseq,hphase,projected,power,amp,bucket]
  ring

private theorem directional_tuple (t : Tuple) (v : Fin 15 → ℝ) :
    directionValue (word t) v =
      10^18*(∑ j, coarse j t*power j v)-(actual.safety:ℝ)*normSq v := by
  rw [direction_expand,mode_list,List.map_ofFn,List.sum_ofFn]
  change _ - (actual.safety:ℝ)*normSq v = _ - (actual.safety:ℝ)*normSq v
  apply congrArg (fun z : ℝ => z - (actual.safety:ℝ)*normSq v)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [power,coarse,word,vector,same_row]
  ring

private theorem average_mul_const (x : Anchor → ℝ) (f : Tuple → ℝ) (a : ℝ) :
    average x (fun t => f t*a)=average x f*a := by
  unfold average
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  ring

private theorem finite_average (x : Anchor → ℝ) (hs : ∑ i, x i=1) (v : Fin 15 → ℝ) :
    checkedQuartic x v = 10^18*(∑ j, average x (coarse j)*power j v) -
      (actual.safety:ℝ)*normSq v := by
  rw [checked_ordered]
  simp_rw [directional_tuple]
  rw [average_sub,average_smul,average_const x hs]
  have ex : average x (fun t => ∑ j, coarse j t*power j v) =
      ∑ j, average x (fun t => coarse j t*power j v) :=
    average_sum Finset.univ x (fun j t => coarse j t * power j v)
  rw [ex]
  simp_rw [average_mul_const]

private theorem paid (v : Fin 15 → ℝ) : (∑ j, (cost j:ℝ)*power j v)+10^12*normSq v ≤
    (actual.safety:ℝ)*normSq v := by
  let n := fun j : Active => ∑ i : Fin 15, ((alpha j i.succ:ℤ):ℝ)^2
  have hs : (∑ j, (cost j:ℝ)*n j)+10^12 ≤ (actual.safety:ℝ) := by
    dsimp [n]
    exact_mod_cast safety_paid
  have bound (j : Active) : power j v ≤ n j*normSq v := by
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin 15 => (alpha j i.succ:ℝ)) v
  have account : (∑ j, (cost j:ℝ)*power j v) ≤ (∑ j, (cost j:ℝ)*n j)*normSq v := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound j) (Nat.cast_nonneg _)
  have nn : 0≤normSq v := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have enough := mul_le_mul_of_nonneg_right hs nn
  rw [add_mul] at enough
  linarith

/-- The integer Bernstein lower form, including both exceptional edges, lies
    below the true grouped Fourier Hessian throughout the complete simplex.
    The retained safety amount also pays for the variation of the root and
    Dirichlet response away from their dyadic proposals. -/
theorem full_phase_bound (x : Anchor → ℝ) (hx : ∀ i, 0≤x i) (hS : ∑ i,x i=1) (h : Anchor → ℝ) :
    checkedQuartic x (reducedDirection h) + 10^12*(∑ j, (reducedDirection h j)^2) ≤
      10^18*groupedSecond proposalCoeffs (cappedAngles gapCap surplus x) (anchoredDirection h) := by
  let v := reducedDirection h
  have hbound (j : Active) :
      10^18*(average x (coarse j)*power j v)-(cost j:ℝ)*power j v ≤
      10^18*(projected j x*power j v) := by
    have sc := one_mode j x hx hS
    change average x (coarse j)-(cost j:ℝ)/10^18 ≤ projected j x at sc
    have hj : 0≤power j v := sq_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_right sc hj]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hbound j)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum] at total
  rw [finite_average x hS,true_quadratic]
  change 10^18*(∑ j, average x (coarse j)*power j v) - (actual.safety:ℝ)*normSq v +
      10^12*normSq v ≤ 10^18*(∑ j, projected j x*power j v)
  linarith [paid v]

end
end DiskCovering.N26.Lower.Candidate.Hessian
