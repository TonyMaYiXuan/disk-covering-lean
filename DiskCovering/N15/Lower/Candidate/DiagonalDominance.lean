module

public import DiskCovering.N15.Lower.Candidate.IntegerInterval
public import DiskCovering.Exact.Matrix.FiniteQuadraticForm

@[expose] public section

namespace DiskCovering.N15.Lower.Candidate

open scoped BigOperators Matrix
open Exact.Matrix.FiniteQuadraticForm

def offAbs {n : Nat} (b : Fin n → Fin n → IntInterval) (i j : Fin n) : Int :=
  if i = j then 0 else (b i j).absUpper

/-- Symmetrized row-and-column budget. It proves positivity even when the
interval endpoints have been evaluated in different summation orders. -/
def dominanceCheck {n : Nat} (b : Fin n → Fin n → IntInterval) : Bool :=
  decide (∀ i, 0 < 2*(b i i).lo - ∑ j,(offAbs b i j+offAbs b j i))

private theorem two_product_lower {m x y a : ℝ}
    (hm : |m| ≤ a) (ha : 0 ≤ a) :
    -a*(x^2+y^2) ≤ 2*m*x*y := by
  have hxy : 2*|x*y| ≤ x^2+y^2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  have hprod : |m*(x*y)| ≤ a*|x*y| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  have hlow := neg_le_of_abs_le hprod
  have hscale := mul_le_mul_of_nonneg_left hxy ha
  nlinarith

private theorem off_sum_rearrange {n : Nat}
    (a : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i, ∑ j,a i j*((x i)^2+(x j)^2)) =
      ∑ i,(∑ j,(a i j+a j i))*(x i)^2 := by
  calc
    _ = (∑ i, ∑ j,a i j*(x i)^2)+(∑ i,∑ j,a i j*(x j)^2) := by
      simp only [mul_add,Finset.sum_add_distrib]
    _ = (∑ i,(∑ j,a i j)*(x i)^2)+(∑ j,(∑ i,a i j)*(x j)^2) := by
      congr 1
      · simp only [Finset.sum_mul]
      · rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_add_distrib]
      ring

/-- No symmetry hypothesis is hidden in this interval positivity theorem. -/
theorem dominance_sound {n : Nat}
    (b : Fin n → Fin n → IntInterval) (M : Fin n → Fin n → ℝ)
    (hcheck : dominanceCheck b = true)
    (hbound : ∀ i j,(b i j).Contains (M i j))
    (x : Fin n → ℝ) (hx : x ≠ 0) : 0 < quad M x := by
  have hdom := of_decide_eq_true hcheck
  let a : Fin n → Fin n → ℝ := fun i j => (offAbs b i j : ℝ)
  let delta : Fin n → ℝ := fun i =>
    2*((b i i).lo : ℝ) - ∑ j,(a i j+a j i)
  have ha (i j : Fin n) : 0 ≤ a i j := by
    dsimp [a,offAbs]
    split
    · norm_num
    · exact_mod_cast IntInterval.absUpper_nonneg (b i j)
  have hdelta (i : Fin n) : 0 < delta i := by
    have hi := hdom i
    dsimp [delta,a]
    exact_mod_cast hi
  have hterm (i j : Fin n) :
      (if i = j then 2*((b i i).lo : ℝ)*(x i)^2 else 0) -
        a i j*((x i)^2+(x j)^2) ≤ 2*M i j*x i*x j := by
    by_cases hij : i = j
    · subst j
      have hd := mul_le_mul_of_nonneg_right (hbound i i).1 (sq_nonneg (x i))
      have haa : a i i = 0 := by simp [a,offAbs]
      simp only [ite_true,haa,zero_mul,sub_zero]
      nlinarith
    · have hm : |M i j| ≤ a i j := by
        simpa only [a,offAbs,hij,ite_false] using IntInterval.absUpper_sound (hbound i j)
      simpa only [ite_eq_right hij,zero_sub,neg_mul] using
        (two_product_lower (x := x i) (y := x j) hm (ha i j))
  have hsum :
      (∑ i,∑ j,((if i = j then 2*((b i i).lo : ℝ)*(x i)^2 else 0) -
        a i j*((x i)^2+(x j)^2))) ≤ 2*quad M x := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
      Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hterm i j))
    simpa only [quad,Finset.mul_sum,mul_assoc] using h
  have hleft :
      (∑ i,∑ j,((if i = j then 2*((b i i).lo : ℝ)*(x i)^2 else 0) -
        a i j*((x i)^2+(x j)^2))) = ∑ i,delta i*(x i)^2 := by
    simp only [Finset.sum_sub_distrib]
    rw [off_sum_rearrange,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    dsimp [delta]
    ring
  rw [hleft] at hsum
  obtain ⟨j,hj⟩ : ∃ j,x j ≠ 0 := by
    by_contra! h
    apply hx
    funext i
    exact h i
  have hpositive : 0 < ∑ i,delta i*(x i)^2 := by
    apply (Finset.sum_pos_iff_of_nonneg
      (fun i _ => mul_nonneg (hdelta i).le (sq_nonneg (x i)))).2
    exact ⟨j,Finset.mem_univ j,mul_pos (hdelta j) (sq_pos_of_ne_zero hj)⟩
  linarith

def congruence {n : Nat} (R H : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k, ∑ l,R k i*H k l*R l j

theorem quad_congruence {n : Nat} (R H : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    quad (congruence R H) x = quad H (Matrix.mulVec R x) := by
  unfold quad congruence
  simp_rw [Finset.sum_mul]
  calc
    (∑ i,∑ j,∑ k,∑ l,R k i*H k l*R l j*x i*x j) =
        ∑ i,∑ k,∑ j,∑ l,R k i*H k l*R l j*x i*x j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k,∑ i,∑ j,∑ l,R k i*H k l*R l j*x i*x j := Finset.sum_comm
    _ = ∑ k,∑ i,∑ l,∑ j,R k i*H k l*R l j*x i*x j := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k,∑ l,∑ i,∑ j,R k i*H k l*R l j*x i*x j := by
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm
    _ = _ := by
      simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

def upperInvertibleCheck {n : Nat} (R : Fin n → Fin n → Int) : Bool :=
  decide ((∀ i,R i i ≠ 0) ∧ (∀ i j,j < i → R i j = 0))

theorem upperSurjective_sound {n : Nat} (R : Fin n → Fin n → Int)
    (h : upperInvertibleCheck R = true) :
    Function.Surjective (Matrix.mulVec (fun i j => (R i j : ℝ))) := by
  have hh := of_decide_eq_true h
  apply upper_mulVec_surjective
  · intro i
    exact_mod_cast hh.1 i
  · intro i j hij
    rw [hh.2 i j hij]
    norm_num

/-- Invertible congruence transports the checked positivity back to H. -/
theorem coercive_of_congruence {n : Nat}
    (R : Fin n → Fin n → Int) (H : Fin n → Fin n → ℝ)
    (b : Fin n → Fin n → IntInterval)
    (hR : upperInvertibleCheck R = true)
    (hC : dominanceCheck b = true)
    (hbound : ∀ i j,(b i j).Contains
      (congruence (fun k l => (R k l : ℝ)) H i j))
    (d : Fin n → ℝ) (hd : d ≠ 0) : 0 < quad H d := by
  let RR : Matrix (Fin n) (Fin n) ℝ := fun i j => (R i j : ℝ)
  have hsurj : Function.Surjective (Matrix.mulVec RR) :=
    upperSurjective_sound R hR
  obtain ⟨x, hrecover⟩ := hsurj d
  have hx : x ≠ 0 := by
    intro hx
    apply hd
    rw [← hrecover,hx]
    simp
  have hpos := dominance_sound b (congruence RR H) hC hbound x hx
  rwa [quad_congruence,hrecover] at hpos

end DiskCovering.N15.Lower.Candidate
