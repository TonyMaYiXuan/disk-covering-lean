module

public import DiskCovering.N26.Lower.B15.Macro.Paths
public import DiskCovering.Exact.Root.IntegerDifferenceClosure
meta import DiskCovering.N26.Lower.B15.Macro.Paths
meta import DiskCovering.Exact.Root.IntegerDifferenceClosure

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open Macro.Residual.B15Macro Macro.Residual.B15Macro.Paths Macro.Residual.B15Macro.Angles DiskCovering.N26.Lower.Candidate DiskCovering.Exact.Root.IntegerDifferenceClosure
open scoped BigOperators

def scale : Int := 10^11

def base (i j : Pin) : Int :=
  min scale (((relative i j).val*7541080462 : ℕ) : ℤ)-(if j < i then scale else 0)

def weight (r : Road) : Int :=
  (match r.links.length with | 2 => 7541080462 | 4 => 15552982277 | 6 => 24864945686 | _ => 38806144099) -
  (if r.stop<r.start then scale else 0)

def tighten (s : Pattern) (i j : Pin) : List Road → Int
  | [] => base i j
  | r::rs => if r.start=i ∧ r.stop=j ∧ validRoad s r=true then min (weight r) (tighten s i j rs)
    else tighten s i j rs

def bounds (s : Pattern) (roads : List Road) (i j : Pin) : ℚ :=
  let initial := matrixOfFn (fun i j : Pin => tighten s i j roads)
  (matrixGet scale (closeFrom 15 scale initial) i j : ℚ) / 10^11

def centerLow (s : Pattern) (roads : List Road) (i : Pin) : ℚ :=
  7/15-(∑ j,bounds s roads i j)/15
def centerHigh (s : Pattern) (roads : List Road) (i : Pin) : ℚ :=
  7/15+(∑ j,bounds s roads j i)/15

theorem cap15 : ∀ i j : Pin,
    (arc (relative i j)).hi-(if j < i then 1 else 0) ≤ (base i j:ℚ)/10^11 := by native_decide

private theorem normalized (r : Road) : r.cost = (weight r:ℚ)/10^11 := by
  unfold Macro.Residual.B15Macro.Paths.Road.cost weight limit scale
  by_cases wrap : r.stop < r.start <;> simp only [wrap,ite_true,ite_false]
  all_goals split <;> split <;> first | contradiction | omega | norm_num

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {s : Pattern} (T : Realization D s)
  (cap : R≤workingUpper) (θ : Pin → ℝ) (hθ : PhysicalGaps θ)
  (pins : ∀ i,pinPoint T i=unitAt (θ i))

include T cap hθ pins in
private theorem tightened (roads : List Road) (i j : Pin) :
    10^11*(θ j/(2*Real.pi)-θ i/(2*Real.pi)) ≤ (tighten s i j roads:ℝ) := by
  induction roads with
  | nil =>
    have cut := (physical_cut hθ i j).1.2
    have b := cap15 i j
    have br : ((arc (relative i j)).hi:ℝ)-(if j < i then 1 else 0) ≤ (base i j:ℝ)/10^11 := by
      have h := (Rat.cast_le (K:=ℝ)).2 b
      push_cast at h
      simpa only [apply_ite,Rat.cast_one,Rat.cast_zero] using h
    unfold turnBetween at cut
    change _ ≤ (base i j:ℝ)
    linarith only [br,cut]
  | cons r rs ih =>
    rw [tighten]
    split_ifs with h
    · obtain ⟨hr,ht,checked⟩ := h
      have val := step_bound T cap θ hθ pins r checked
      rw [normalized,hr,ht] at val
      rw [Int.cast_min]
      push_cast at val
      exact le_min (by linarith only [val]) ih
    · exact ih

include T cap hθ pins in
theorem pair (roads : List Road) (i j : Pin) :
    θ j/(2*Real.pi)-θ i/(2*Real.pi) ≤ (bounds s roads i j:ℝ) := by
  let X := fun m : ℕ => 10^11*(θ ⟨m%15,by omega⟩/(2*Real.pi))
  let M := matrixOfFn (fun a b : Pin => tighten s a b roads)
  have val (a : Pin) : X a.val=10^11*(θ a/(2*Real.pi)) := by simp [X,Nat.mod_eq_of_lt a.isLt]
  have ok (a b : Pin) : X b.val-X a.val≤(matrixGet scale M a b:ℝ) := by
    rw [val,val,matrixOfFn_get]
    linarith only [tightened T cap θ hθ pins roads a b]
  have h := closeFrom_sound scale M X ok i j
  rw [val,val] at h
  unfold bounds
  push_cast
  dsimp only [M] at h
  linarith only [h]

def reference (θ : Pin → ℝ) : ℝ := (∑ j,θ j/(2*Real.pi))/15-7/15

include T cap hθ pins in
theorem centered (roads : List Road) (i : Pin) :
    (centerLow s roads i:ℝ) ≤ θ i/(2*Real.pi)-reference θ ∧
    θ i/(2*Real.pi)-reference θ ≤ (centerHigh s roads i:ℝ) := by
  have upper := Finset.sum_le_sum (s:=(Finset.univ : Finset Pin)) (fun j _ => pair T cap θ hθ pins roads j i)
  have lower := Finset.sum_le_sum (s:=(Finset.univ : Finset Pin)) (fun j _ => pair T cap θ hθ pins roads i j)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at upper lower
  unfold reference centerLow centerHigh
  push_cast
  constructor <;> linarith only [upper,lower]

end
end DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
