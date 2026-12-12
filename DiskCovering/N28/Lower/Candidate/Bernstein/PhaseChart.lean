module

public import DiskCovering.N28.Lower.Candidate.Bernstein.GroupingData
public import DiskCovering.N28.Lower.Candidate.GapChart
public import DiskCovering.Energy.Analytic.GapSimplex
meta import DiskCovering.N28.Lower.Candidate.Bernstein.GroupingData
meta import DiskCovering.N28.Lower.Candidate.GapChart
meta import DiskCovering.Energy.Analytic.GapSimplex

@[expose] public section

/-! Coordinates of the actual angle phase on the outer gap simplex.
The first anchor may have any angle. Each frequency has total mass zero,
so this common rotation cancels exactly. -/
namespace DiskCovering.N28.Lower.Candidate.Bernstein.PhaseChart
open scoped BigOperators
open DiskCovering.N28.Lower.Candidate.Bernstein.Grouping DiskCovering.N28.Lower.Candidate.ChordBudget DiskCovering.N28.Lower.Candidate.GapChart
def tail (m : Mode) (j : Fin 16) : Int :=
  (m.frequency.map fun t => if j < t.1 then t.2 else 0).sum
def lo (m : Mode) : Int := ((List.finRange 16).map (tail m)).foldl min 0
def hi (m : Mode) : Int := ((List.finRange 16).map (tail m)).foldl max 0
def mid2 (m : Mode) := lo m+hi m
def rad (m : Mode) := hi m-lo m
def moment (m : Mode) : Int := (m.frequency.map fun t => t.2*(t.1.val : Int)).sum
def sign (m : Mode) (j : Fin 16) : Int :=
  ((m.posMask.testBit j.val).toNat : Int) - ((m.negMask.testBit j.val).toNat : Int)

private theorem weighted_sum (m : Mode) (w : Fin 16 → Int) :
    (∑ i : Fin 16, atCoord m i * w i) = (m.frequency.map fun t => t.2 * w t.1).sum := by
  unfold atCoord
  generalize m.frequency = terms
  induction terms with
  | nil => simp
  | cons a ts ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih, ite_mul, zero_mul]
    simp

private theorem tail_eq (m : Mode) (j : Fin 16) :
    tail m j = ∑ i : Fin 16, if j < i then atCoord m i else 0 := by
  simpa only [tail, mul_ite, mul_one, mul_zero] using
    (weighted_sum m fun i => if j < i then 1 else 0).symm

private theorem checked : actualModes.all (fun m => decide (
    (m.frequency.map Prod.snd).sum = 0 ∧
    (∑ i : Fin 16, tail m i) = moment m ∧
    (rad m = 1 ∨ rad m = 2) ∧
    ∀ i : Fin 16, 2*tail m i = mid2 m-rad m*sign m i ∧ |sign m i|≤1)) = true := by native_decide

theorem facts (m : Mode) (hm : m∈actualModes) :
    (∑ i : Fin 16, atCoord m i) = 0 ∧ (∑ i : Fin 16, tail m i) = moment m ∧
    (rad m = 1 ∨ rad m = 2) ∧
    ∀ i : Fin 16, 2*tail m i = mid2 m-rad m*sign m i ∧ |sign m i|≤1 := by
  have h := of_decide_eq_true (List.all_eq_true.mp checked m hm)
  refine ⟨?_,h.2⟩
  calc
    (∑ i : Fin 16, atCoord m i) = (m.frequency.map Prod.snd).sum := by
      simpa only [mul_one] using weighted_sum m (fun _ => 1)
    _ = 0 := h.1

noncomputable section

def surplus : ℝ := 16*cap-2*Real.pi
def center (m : Mode) : ℝ := cap*((moment m : ℝ)-8*(mid2 m : ℝ))+Real.pi*(mid2 m : ℝ)
def R (m : Mode) : ℝ := (rad m : ℝ)*surplus/2
def z (m : Mode) (i : Fin 16) : ℝ := sign m i
def coordinate (g : Fin 16 → ℝ) := DiskCovering.Energy.Analytic.GapSimplex.coordinate cap surplus g

theorem surplus_pos : 0 < surplus := by
  dsimp [surplus,cap]
  linarith [Real.pi_lt_d2]

theorem radius_nonneg (m : Mode) (hm : m∈actualModes) : 0 ≤ R m := by
  have hp := surplus_pos
  rcases (facts m hm).2.2.1 with h | h <;> dsimp [R] <;> rw [h] <;> positivity

theorem abs_z (m : Mode) (hm : m∈actualModes) (i : Fin 16) : |z m i| ≤ 1 := by
  change |((sign m i : Int) : ℝ)| ≤ 1
  exact_mod_cast ((facts m hm).2.2.2 i).2

theorem coordinates (g : Fin 16 → ℝ) (hg : ∀ i, g i≤cap) (hs : ∑ i, g i=2*Real.pi) :
    (∀ i, 0 ≤ coordinate g i) ∧ (∑ i, coordinate g i)=1 ∧
    ∀ i, g i=cap-surplus*coordinate g i :=
  ⟨DiskCovering.Energy.Analytic.GapSimplex.coordinate_nonneg _ _ g surplus_pos hg,
   DiskCovering.Energy.Analytic.GapSimplex.coordinate_sum _ _ _ g surplus_pos (by norm_num [surplus]) hs,
   DiskCovering.Energy.Analytic.GapSimplex.gap_reconstruct _ _ g surplus_pos⟩

theorem phase_eq (m : Mode) (hm : m ∈ actualModes) (a : ℝ) (g x : Fin 16 → ℝ)
    (hsum : ∑ j, x j=1) (hg : ∀ j, g j=cap-surplus*x j) :
    modePhase m (lift a g) = center m + R m * ∑ j, x j*z m j := by
  have h := facts m hm
  have hzero : (∑ i : Fin 16, (atCoord m i : ℝ)) = 0 := by exact_mod_cast h.1
  have hmoment : (∑ i : Fin 16, (tail m i : ℝ)) = (moment m : ℝ) := by exact_mod_cast h.2.1
  have pair (j : Fin 16) : (∑ i : Fin 16, (atCoord m i : ℝ)*(if j < i then g j else 0)) =
      (tail m j : ℝ)*g j := by
    rw [tail_eq, Int.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : j < i <;> simp [h]
  have htail : modePhase m (lift a g) = ∑ j, (tail m j : ℝ)*g j := by
    unfold modePhase DiskCovering.Energy.Harmonic.HarmonicFourier.integerPhase lift
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hzero,zero_mul,zero_add]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => pair j)
  have row (j : Fin 16) : (tail m j : ℝ)*g j = cap*(tail m j : ℝ) -
      surplus*(mid2 m:ℝ)/2*x j + R m*(x j*z m j) := by
    have ht : 2*(tail m j:ℝ) = (mid2 m:ℝ)-(rad m:ℝ)*z m j := by
      unfold z
      exact_mod_cast (h.2.2.2 j).1
    rw [hg]
    dsimp only [R]
    linear_combination -(surplus*x j/2)*ht
  rw [htail]
  simp_rw [row,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hsum,hmoment]
  unfold center surplus
  ring

end
end DiskCovering.N28.Lower.Candidate.Bernstein.PhaseChart
