module

public import DiskCovering.N29.Lower.Candidate.FlowRootModes
public import DiskCovering.N29.Lower.Candidate.FlowRootPolar
public import DiskCovering.N29.Lower.Candidate.FlowRootAngles
meta import DiskCovering.N29.Lower.Candidate.FlowRootModes
meta import DiskCovering.N29.Lower.Candidate.FlowRootPolar
meta import DiskCovering.N29.Lower.Candidate.FlowRootAngles

@[expose] public section

/-! Global modal substitution of the actual 17 closed turn gaps. The signs,
centres, unwrapping integers and barycentric surplus are computed from the
same original frequencies used to build the seven colex matrices. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot
open DiskCovering.N29.Lower.Candidate.FlowVariance
open scoped BigOperators

abbrev Active := Fin 9452
def freq (m : Active) := frequency m.succ
def rawTail (m : Active) (j : Anchor) : Int := ∑ i : Anchor, if j < i then freq m i else 0
def tailRows := Exact.Certificate.FiniteTable.materialize rawTail
def tail := tailRows.get
private theorem tail_sum (m : Active) (j : Anchor) :
    tail m j = ∑ i : Anchor, if j < i then freq m i else 0 := by
  rw [tail,tailRows,Exact.Certificate.FiniteTable.materialize_get]
  rfl

def tailRange : Vector (Int × Int) 9452 := Vector.ofFn fun m =>
  let row := (List.finRange 17).map (tail m)
  (row.foldl min 0,row.foldl max 0)
def twiceMiddle (m : Active) : Int := (tailRange.get m).1+(tailRange.get m).2
def span (m : Active) : Polar.Span :=
  if (tailRange.get m).2-(tailRange.get m).1=1 then 0 else 1
def sign (m : Active) (j : Anchor) : Polar.Sign :=
  if twiceMiddle m-2*tail m j>0 then 1 else if twiceMiddle m-2*tail m j<0 then 2 else 0
def meanTurn (m : Active) : ℚ :=
  capQ * (∑ j : Anchor, tail m j : Int) - (17*capQ-1)*(twiceMiddle m:ℚ)/2
def wholeWinding (m : Active) : Int := ⌊meanTurn m⌋
def selectedRows : Vector (Fin 47) 9452 := Vector.ofFn fun m =>
  let u := meanTurn m
  let t := u-(⌊u⌋:Int)
  ((List.finRange 47).find? (fun j => Polar.turn j=t)).getD 0
def phaseRow (m : Active) : Fin 47 := selectedRows.get m

def Actual : Prop :=
  (∀ i : Anchor, frequency 0 i=0) ∧ ∀ m : Active, (∑ j, freq m j)=0 ∧
    Polar.turn (phaseRow m)=meanTurn m-wholeWinding m ∧
    ∀ j : Anchor, ((span m).val+1:Int)*Polar.signed (sign m j) = twiceMiddle m-2*tail m j
instance : Decidable Actual := by unfold Actual; infer_instance
theorem actual_angles : decide Actual=true := by native_decide

theorem zero_frequency (i : Anchor) : frequency 0 i=0 :=
  (of_decide_eq_true actual_angles : Actual).1 i

noncomputable section
def center (m : Active) : ℝ := 2*Real.pi*(Polar.turn (phaseRow m):ℝ)
def displacement (m : Active) (g : V) : ℝ := ∑ j, DiskCovering.N29.Lower.Candidate.FlowBlock.bary g j*(Polar.signed (sign m j):ℝ)

private theorem phase_tail (m : Active) (base : ℝ) (g : V) :
    Energy.Analytic.CosinePolynomial.phase (fun i => (freq m i:ℝ)) (lifted base g) =
      2*Real.pi*∑ j, (tail m j:ℝ)*g j := by
  have hz : (∑ i, (freq m i:ℝ))=0 := by exact_mod_cast ((of_decide_eq_true actual_angles : Actual).2 m).1
  have product (i : Anchor) : (freq m i:ℝ)*Energy.Graph.Exact.ClosedTurnGaps.prefixSum g i.val =
      ∑ j : Anchor, if j < i then (freq m i:ℝ)*g j else 0 := by
    unfold Energy.Graph.Exact.ClosedTurnGaps.prefixSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simp only [Fin.lt_def]
    by_cases hj : j.val < i.val <;> simp [hj]
  calc
    _ = base*(∑ i,(freq m i:ℝ))+2*Real.pi*(∑ i,∑ j : Anchor,if j < i then (freq m i:ℝ)*g j else 0) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      unfold Energy.Analytic.CosinePolynomial.phase
      apply Finset.sum_congr rfl; intro i _
      rw [← product i]; unfold lifted; ring
    _ = _ := by
      rw [hz,mul_zero,zero_add,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      rw [tail_sum,Int.cast_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      by_cases hj : j < i <;> simp [hj]

private theorem bary_reconstruct (g : V) (j : Anchor) :
    g j = (capQ:ℝ)-(17*(capQ:ℝ)-1)*DiskCovering.N29.Lower.Candidate.FlowBlock.bary g j := by
  have h : (17*(capQ:ℝ)-1) ≠ 0 := by norm_num [capQ]
  have hc : DiskCovering.N29.Lower.Candidate.FlowBlock.cap = (capQ:ℝ) := by norm_num [DiskCovering.N29.Lower.Candidate.FlowBlock.cap,capQ]
  rw [DiskCovering.N29.Lower.Candidate.FlowBlock.bary, hc, ← mul_div_assoc, mul_div_cancel_left₀ _ h]
  ring

theorem physical_phase (m : Active) (base : ℝ) (g : V) (hs : ∑ j,g j=1)
    (hg : ∀ j, g j≤DiskCovering.N29.Lower.Candidate.FlowBlock.cap) :
    Energy.Analytic.CosinePolynomial.phase (fun i => (freq m i:ℝ)) (lifted base g) =
      (center m+Real.pi*(Polar.width (span m):ℝ)*displacement m g)+
      (wholeWinding m:ℝ)*(2*Real.pi) := by
  have ha := (of_decide_eq_true actual_angles : Actual).2 m
  have hx := (DiskCovering.N29.Lower.Candidate.FlowBlock.physical_to_simplex hg hs).2
  have mid : ∀ j, (((span m).val:ℝ)+1)*(Polar.signed (sign m j):ℝ) =
      (twiceMiddle m:ℝ)-2*(tail m j:ℝ) := fun j => by exact_mod_cast ha.2.2 j
  have sums : (((span m).val:ℝ)+1)*displacement m g =
      (twiceMiddle m:ℝ)-2*(∑ j, (tail m j:ℝ)*DiskCovering.N29.Lower.Candidate.FlowBlock.bary g j) := by
    unfold displacement
    rw [Finset.mul_sum,Finset.mul_sum]
    calc
      _ = ∑ j, ((twiceMiddle m:ℝ)*DiskCovering.N29.Lower.Candidate.FlowBlock.bary g j-2*((tail m j:ℝ)*DiskCovering.N29.Lower.Candidate.FlowBlock.bary g j)) := by
        apply Finset.sum_congr rfl; intro j _
        linear_combination DiskCovering.N29.Lower.Candidate.FlowBlock.bary g j * mid j
      _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,hx,mul_one]
  have hg' : (∑ j, (tail m j:ℝ)*g j) =
      (capQ:ℝ)*(∑ j, (tail m j:ℝ))-(17*(capQ:ℝ)-1)*(∑ j,(tail m j:ℝ)*DiskCovering.N29.Lower.Candidate.FlowBlock.bary g j) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    linear_combination (tail m j:ℝ)*bary_reconstruct g j
  have hturn : (Polar.turn (phaseRow m):ℝ) = (meanTurn m:ℝ)-(wholeWinding m:ℝ) := by exact_mod_cast ha.2.1
  rw [phase_tail,hg',center,hturn]
  unfold meanTurn Polar.width
  push_cast
  rw [show (71150021 / 10 ^ 9 : ℝ) = (capQ:ℝ) by norm_num [capQ]]
  linear_combination -Real.pi*(17*(capQ:ℝ)-1)*sums

theorem whole_mode_error (m : Active) (base : ℝ) (g : V) (hs : ∑ j,g j=1)
    (hg : ∀ j, g j≤DiskCovering.N29.Lower.Candidate.FlowBlock.cap) :
    |Real.cos (Energy.Analytic.CosinePolynomial.phase (fun i => (freq m i:ℝ)) (lifted base g))-
      (Real.cos (center m)*Polar.lowEval (span m) false (displacement m g)-
       Real.sin (center m)*Polar.lowEval (span m) true (displacement m g))| ≤
      |Real.cos (center m)| * ((Polar.epsWord (span m) 0:ℝ)+(Polar.eps:ℝ))+
      |Real.sin (center m)| * ((Polar.epsWord (span m) 1:ℝ)+(Polar.eps:ℝ))+
        (Polar.epsWord (span m) 2:ℝ)+2*(Polar.eps:ℝ) := by
  rw [physical_phase m base g hs hg,Real.cos_add_int_mul_two_pi]
  apply Polar.centered_error
  have hx := DiskCovering.N29.Lower.Candidate.FlowBlock.physical_to_simplex hg hs
  apply Energy.Simplex.QuarticSimplex.phase_abs_le _ _ hx.1 hx.2
  intro i
  generalize sign m i = s
  fin_cases s <;> norm_num [Polar.signed]

end
end DiskCovering.N29.Lower.Candidate.FlowRoot
