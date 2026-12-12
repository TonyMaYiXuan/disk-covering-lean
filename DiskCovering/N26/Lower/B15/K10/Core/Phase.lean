module

public import DiskCovering.N26.Lower.B15.RimLast.ChartPath
public import DiskCovering.N26.Lower.B15.Priced.Phase

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open Macro.Residual.B15Macro Macro.Residual.B15Macro.Angles RimLast.Residual.B15RimLast RimLast.Residual.B15RimLast.ChartPath Priced.Residual.B15Priced
open DiskCovering.N26.Lower.Residual.FanTopology DiskCovering.Exact.Root.IntegerDifferenceClosure
open scoped BigOperators

def weight (s : Segment) : Int :=
  (match s.nextNodes.length with | 2 => 7541080462 | 4 => 15552982277 | 6 => 24864945686 | _ => 38806144099) -
    (if s.last<s.first then scale else 0)

def initial (fs : Faces) (i j : Pin) : List Segment → Int
  | [] => Priced.Residual.B15Priced.base i j
  | s::ss => if s.first=i ∧ s.last=j ∧ s.checked 11 fs=true
    then min (weight s) (initial fs i j ss) else initial fs i j ss

def matrix (fs : Faces) (ss : List Segment) :=
  closeFrom 15 scale (matrixOfFn (fun i j : Pin => initial fs i j ss))

def bound (m : Array (Array Int)) (i j : Pin) : ℚ :=
  (matrixGet scale m i j : ℚ)/10^11

def low (m : Array (Array Int)) (i : Pin) : ℚ := (7-∑ j,bound m i j)/15
def high (m : Array (Array Int)) (i : Pin) : ℚ := (7+∑ j,bound m j i)/15

private theorem fee (s : Segment) : s.fee=(weight s : ℚ)/10^11 := by
  unfold RimLast.Residual.B15RimLast.ChartPath.Segment.fee weight Macro.Residual.B15Macro.Paths.limit scale
  by_cases wrap : s.last < s.first <;> simp only [wrap,ite_true,ite_false]
  all_goals split <;> split <;> first | contradiction | omega | norm_num

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : Faces} (T : DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.Chart D fs)
  (cap : R≤workingUpper) (θ : Pin → ℝ) (geom : PhysicalGaps θ)
  (pins : ∀ i,chartPin T i=DiskCovering.N26.Lower.Candidate.unitAt (θ i))

include T cap geom pins in
private theorem initial_upper (ss : List Segment) (i j : Pin) :
    10^11*(θ j/(2*Real.pi)-θ i/(2*Real.pi))≤(initial fs i j ss:ℝ) := by
  induction ss with
  | nil =>
    have cut := (physical_cut geom i j).1.2
    have val : ((arc (relative i j)).hi:ℝ)-(if j < i then 1 else 0) ≤ (Priced.Residual.B15Priced.base i j:ℝ)/10^11 := by
      have b := (Rat.cast_le (K:=ℝ)).2 (Priced.Residual.B15Priced.cap15 i j)
      push_cast at b
      simpa only [apply_ite,Rat.cast_one,Rat.cast_zero] using b
    unfold turnBetween at cut
    change _ ≤ (Priced.Residual.B15Priced.base i j:ℝ)
    linarith only [val,cut]
  | cons s ss ih =>
    rw [initial]
    split_ifs with h
    · obtain ⟨ha,hb,ok⟩ := h
      have v := RimLast.Residual.B15RimLast.ChartPath.Segment.upper T s cap 11 ok θ geom pins
      rw [fee,ha,hb] at v
      rw [Int.cast_min]
      push_cast at v
      exact le_min (by linarith only [v]) ih
    · exact ih

include T cap geom pins in
theorem pair (ss : List Segment) (i j : Pin) :
    θ j/(2*Real.pi)-θ i/(2*Real.pi)≤(bound (matrix fs ss) i j:ℝ) := by
  let X := fun m : ℕ => 10^11*(θ ⟨m%15,by omega⟩/(2*Real.pi))
  let M := matrixOfFn (fun a b : Pin => initial fs a b ss)
  have val (a : Pin) : X a.val=10^11*(θ a/(2*Real.pi)) := by simp [X,Nat.mod_eq_of_lt a.isLt]
  have ok (a b : Pin) : X b.val-X a.val≤(matrixGet scale M a b:ℝ) := by
    rw [val,val,matrixOfFn_get]
    linarith only [initial_upper T cap θ geom pins ss a b]
  have h := closeFrom_sound scale M X ok i j
  rw [val,val] at h
  unfold bound matrix
  push_cast
  dsimp only [M] at h
  linarith only [h]

include T cap geom pins in
theorem center (ss : List Segment) (i : Pin) :
    (low (matrix fs ss) i:ℝ)≤θ i/(2*Real.pi)-reference θ ∧
    θ i/(2*Real.pi)-reference θ≤(high (matrix fs ss) i:ℝ) := by
  have ub := Finset.sum_le_sum (s:=(Finset.univ : Finset Pin)) (fun j _ => pair T cap θ geom pins ss j i)
  have lb := Finset.sum_le_sum (s:=(Finset.univ : Finset Pin)) (fun j _ => pair T cap θ geom pins ss i j)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ub lb
  unfold reference low high
  push_cast
  constructor <;> linarith only [ub,lb]

end
end DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase
