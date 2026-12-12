module

public import DiskCovering.N24.Lower.Candidate.Bernstein.ScalarGrouping
public import DiskCovering.N24.Lower.Candidate.Bernstein.PhaseChart
public import DiskCovering.Exact.Interval.HighPrecisionTrig
meta import DiskCovering.N24.Lower.Candidate.Bernstein.ScalarGrouping
meta import DiskCovering.N24.Lower.Candidate.Bernstein.PhaseChart
meta import DiskCovering.Exact.Interval.HighPrecisionTrig

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.Bernstein
open scoped BigOperators
open DiskCovering.Energy.Analytic.CosinePolynomial

def tail (m : HessianMode) (j : Anchor) : Int := ∑ i : Anchor, if j < i then atCoord m i else 0
def weightedIndex (m : HessianMode) : Int := ∑ i : Anchor, (i.val : Int)*atCoord m i

def twiceMean (m : HessianMode) : Int :=
  let T := (List.finRange 15).map (tail m)
  T.foldl min (tail m 0) + T.foldl max (tail m 0)

def rationalAngle (m : HessianMode) : ℚ :=
  (247831/500000:ℚ)*(2*(weightedIndex m : ℚ)-15*(twiceMean m : ℚ))/2

def signAt (p : Phase) (j : Anchor) : Int :=
  if p.positive.testBit j.val then 1 else if p.negative.testBit j.val then -1 else 0

def correctPhase (m : HessianMode) : Prop :=
  (∑ i : Anchor, atCoord m i) = 0 ∧ |rationalAngle m| ≤ 7 ∧
  m.phase.amplitude ≤ 2 ∧
  ∀ i : Anchor, twiceMean m - 2*tail m i = (m.phase.amplitude:Int)*signAt m.phase i

instance (m : HessianMode) : Decidable (correctPhase m) := by unfold correctPhase; infer_instance

theorem phases_checked : hModes.all (fun m => decide (correctPhase m))=true := by native_decide

theorem correct_of_mem {m : HessianMode} (hm : m∈hModes) : correctPhase m :=
  of_decide_eq_true (List.all_eq_true.mp phases_checked m hm)

noncomputable section

def angleCenter (m : HessianMode) : ℝ := (rationalAngle m:ℝ)+(twiceMean m:ℝ)*Real.pi
def halfWidth (p : Phase) : ℝ := DiskCovering.N24.Lower.Candidate.GapChart.deficit*(p.amplitude:ℝ)/2
def offset (p : Phase) (j : Anchor) : ℝ := halfWidth p*(signAt p j:ℝ)

private theorem vertex_closed (i j : Anchor) (a : ℝ) :
    vertexAngle a j i = a+(i.val:ℝ)*DiskCovering.N24.Lower.Candidate.GapChart.cap-(if j < i then DiskCovering.N24.Lower.Candidate.GapChart.deficit else 0) := by
  unfold vertexAngle DiskCovering.N24.Lower.Candidate.GapChart.lift vertexGap
  have count : (∑ k : Anchor, if k < i then (1:ℝ) else 0) = i.val := by
    have hfilter : (Finset.univ.filter (fun k : Anchor => k < i)) = Finset.Iio i := by
      ext k
      simp
    rw [←Finset.sum_filter, hfilter, Finset.sum_const, Fin.card_Iio]
    simp
  have hsum : (∑ k : Anchor, if k < i then DiskCovering.N24.Lower.Candidate.GapChart.cap else 0) = (i.val:ℝ)*DiskCovering.N24.Lower.Candidate.GapChart.cap := by
    rw [←count,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _; split_ifs <;> ring
  have cell (k : Anchor) :
      (if k < i then DiskCovering.N24.Lower.Candidate.GapChart.cap-(if k=j then DiskCovering.N24.Lower.Candidate.GapChart.deficit else 0) else 0) =
      (if k < i then DiskCovering.N24.Lower.Candidate.GapChart.cap else 0) -
        (if k=j then (if j < i then DiskCovering.N24.Lower.Candidate.GapChart.deficit else 0) else 0) := by
    by_cases hh : k=j
    · subst k; simp; split_ifs <;> ring
    · simp [hh]
  simp only [cell,Finset.sum_sub_distrib,hsum,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem true_vertex (m : HessianMode) (hm : m∈hModes) (a : ℝ) (j : Anchor) :
    modePhase m (vertexAngle a j) = angleCenter m + offset m.phase j := by
  obtain ⟨sum0,_,_,hs⟩ := correct_of_mem hm
  have h0 : (∑ i : Anchor, (atCoord m i:ℝ))=0 := by exact_mod_cast sum0
  have hw : (∑ i : Anchor, (atCoord m i:ℝ)*i.val) = (weightedIndex m:ℝ) := by
    push_cast [weightedIndex]
    simp [mul_comm]
  have ht : (∑ i : Anchor, (atCoord m i:ℝ)*(if j < i then DiskCovering.N24.Lower.Candidate.GapChart.deficit else 0)) =
      (tail m j:ℝ)*DiskCovering.N24.Lower.Candidate.GapChart.deficit := by
    push_cast [tail]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  have sign : (twiceMean m:ℝ)-2*(tail m j:ℝ) = (m.phase.amplitude:ℝ)*(signAt m.phase j:ℝ) := by
    exact_mod_cast hs j
  unfold modePhase DiskCovering.Energy.Analytic.CosinePolynomial.phase
  simp only [vertex_closed,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,ht]
  simp_rw [show ∀ i : Anchor, (atCoord m i:ℝ)*((i.val:ℝ)*DiskCovering.N24.Lower.Candidate.GapChart.cap) =
    ((atCoord m i:ℝ)*i.val)*DiskCovering.N24.Lower.Candidate.GapChart.cap from fun _ => (mul_assoc _ _ _).symm]
  rw [←Finset.sum_mul,←Finset.sum_mul,h0,hw]
  unfold angleCenter offset halfWidth rationalAngle DiskCovering.N24.Lower.Candidate.GapChart.deficit DiskCovering.N24.Lower.Candidate.GapChart.cap
  push_cast
  linear_combination ((15*(247831/500000:ℝ)-2*Real.pi)/2)*sign

theorem phase_lift (m : HessianMode) (hm : m∈hModes) (a : ℝ) (x : Anchor → ℝ) (hx : ∑ i, x i=1) :
    modePhase m (DiskCovering.N24.Lower.Candidate.GapChart.lift a (fun j => DiskCovering.N24.Lower.Candidate.GapChart.cap-DiskCovering.N24.Lower.Candidate.GapChart.deficit*x j)) =
      angleCenter m+∑ j, x j*offset m.phase j := by
  change DiskCovering.Energy.Analytic.CosinePolynomial.phase (fun i => (atCoord m i:ℝ)) _ = _
  rw [←phase_combination _ _ _ hx]
  change (∑ j, x j * modePhase m (vertexAngle a j)) = _
  simp only [true_vertex _ hm,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hx,one_mul]

theorem offset_bound (p : Phase) (j : Anchor) : |offset p j|≤halfWidth p := by
  have hp : 0 ≤ halfWidth p := div_nonneg (mul_nonneg DiskCovering.N24.Lower.Candidate.GapChart.deficit_pos.le (Nat.cast_nonneg _)) (by norm_num)
  unfold offset signAt
  split_ifs <;> push_cast <;> simp [hp,abs_of_nonneg hp]

end
end DiskCovering.N24.Lower.Candidate.Bernstein
