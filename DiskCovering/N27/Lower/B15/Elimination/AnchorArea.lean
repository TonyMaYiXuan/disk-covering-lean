module

public import DiskCovering.N27.Lower.B15.Elimination.Bundle00
meta import DiskCovering.N27.Lower.B15.Elimination.Bundle00
public import DiskCovering.N27.Root.Constants
meta import DiskCovering.N27.Root.Constants
public import DiskCovering.Energy.Analytic.CircleAnchorArea
meta import DiskCovering.Energy.Analytic.CircleAnchorArea
public import DiskCovering.Energy.Graph.RoundedSchur
meta import DiskCovering.Energy.Graph.RoundedSchur
public import DiskCovering.Exact.Matrix.RationalLDL
meta import DiskCovering.Exact.Matrix.RationalLDL

@[expose] public section


/-! Exact area obstruction for the original 75 positive rods of the two
noncandidate phases. The rounded response and its matrix are checked
against the very same ordered rods used by the physical realization. -/
namespace DiskCovering.N27.Lower.B15.Elimination.Residual.AnchorArea
open DiskCovering.N27.Root (upperRadiusQ upperRadius)
open Geometry.Basic (sqNorm)
open DiskCovering.Energy.Graph (edgeNetwork weightedEnergy)

open DiskCovering.N27.Lower.B15.Elimination.Residual.AnchorAreaData DiskCovering.Energy.Analytic.CircleAnchorArea DiskCovering.Energy DiskCovering.Energy.Graph
open scoped BigOperators

abbrev Anchor := Fin 15
abbrev Vertex := Fin 57
abbrev Rod := (Anchor × Fin 2) ⊕ (Fin 15 × Fin 3)

def next (i : Anchor) : Anchor := i + 1

def anchorVertex : Anchor ↪ Vertex := Fin.castLEEmb (by decide)
def centerVertex (i : Fin 27) : Vertex := ⟨15 + i.val, by omega⟩
def faceVertex (i : Fin 15) : Vertex := ⟨42 + i.val, by omega⟩

def ends : Rod → Vertex × Vertex
  | .inl (i, j) => (anchorVertex i, centerVertex ((if j = 0 then i else next i).castAdd 12))
  | .inr (f, j) => (faceVertex f, centerVertex (faceCorners f j))

def weight : Rod → ℕ
  | .inl (i, j) => boundaryWeight i j
  | .inr (f, j) => faceWeight f j

def conductances : DiskCovering.Energy.Graph.RoundedSchur.Matrix 57 := fun i j => ∑ e,
  if (ends e).1 ≠ (ends e).2 then
    (if (ends e).1 = i ∧ (ends e).2 = j then weight e else 0) +
    (if (ends e).1 = j ∧ (ends e).2 = i then weight e else 0)
  else 0

def responseFull : DiskCovering.Energy.Graph.RoundedSchur.Matrix 57 := fun i j =>
  if hi : i.val < 15 then
    if hj : j.val < 15 then response ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
  else 0

def prices (i : Anchor) : ℚ :=
  ((scale : ℚ) / 200) * ![-35, 18, 1, 8, 24] (⟨i.val % 5, by omega⟩ : Fin 5)

def matrix : Fin 30 → Fin 30 → ℚ :=
  responseMatrix next scale (fun i j => response i j) prices

private def gram : DiskCovering.Energy.Graph.GramDomination.Certificate 30 30 :=
  let s := DiskCovering.Exact.Matrix.RationalLDL.finalCached matrix
  ⟨fun k i => s.lower i k, s.pivots⟩

private theorem schur_gate :
    DiskCovering.Energy.Graph.RoundedSchur.runIndicesTable (n := 57) pivots (DiskCovering.Energy.Graph.RoundedSchur.tableOfMatrix conductances) =
      some (DiskCovering.Energy.Graph.RoundedSchur.tableOfMatrix responseFull) := by
  native_decide

private theorem gram_gate : DiskCovering.Energy.Graph.GramDomination.check matrix gram = true := by
  native_decide

private theorem weights_total : ∑ e, weight e = 52 * scale := by decide +kernel
private theorem price_total : ∑ i, prices i = (scale : ℚ) * (6 / 25) := by decide +kernel

private theorem conductances_wellFormed : DiskCovering.Energy.Graph.RoundedSchur.WellFormed conductances := by
  constructor
  · intro i j
    unfold conductances
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> omega
  · intro i
    unfold conductances
    apply Finset.sum_eq_zero
    intro e _
    split_ifs <;> simp_all

private theorem response_energy_le (z : Vertex → Point) :
    networkEnergy (fun i j => (response i j : ℝ)) (z ∘ anchorVertex) ≤
      weightedEnergy ends (fun e => (weight e : ℝ)) z := by
  have h := (DiskCovering.Energy.Graph.RoundedSchur.runIndicesTable_sound pivots
    (DiskCovering.Energy.Graph.RoundedSchur.tableOfMatrix conductances) (DiskCovering.Energy.Graph.RoundedSchur.tableOfMatrix responseFull)
    (by simpa only [DiskCovering.Energy.Graph.RoundedSchur.tableView_ofMatrix] using conductances_wellFormed)
    schur_gate).2 z
  simp only [DiskCovering.Energy.Graph.RoundedSchur.tableView_ofMatrix] at h
  have hout := restrict_response anchorVertex (DiskCovering.Energy.Graph.RoundedSchur.realMatrix responseFull) z (by
    intro i j hout
    have hr (v : Vertex) : v ∈ Set.range anchorVertex ↔ v.val < 15 := by
      constructor
      · rintro ⟨k, rfl⟩
        exact k.isLt
      · intro hv
        exact ⟨⟨v.val,hv⟩,Fin.ext rfl⟩
    rcases hout with hi | hj
    · simp [DiskCovering.Energy.Graph.RoundedSchur.realMatrix, responseFull, mt (hr i).2 hi]
    · simp [DiskCovering.Energy.Graph.RoundedSchur.realMatrix, responseFull, mt (hr j).2 hj])
  rw [hout] at h
  have hin : DiskCovering.Energy.Graph.RoundedSchur.realMatrix conductances = edgeNetwork ends (fun e => (weight e : ℝ)) := by
    funext i j
    unfold DiskCovering.Energy.Graph.RoundedSchur.realMatrix conductances edgeNetwork
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> simp
  rw [hin, networkEnergy_edgeNetwork] at h
  exact h

theorem area_upper (z : Vertex → Point) {r : ℝ} (hr : 0 ≤ r)
    (hrU : r ≤ upperRadius)
    (hunit : ∀ i, sqNorm (z (anchorVertex i)) = 1)
    (hrods : ∀ e, sqDist (z (ends e).1) (z (ends e).2) ≤ r^2) :
    area next (z ∘ anchorVertex) < 301 / 100 := by
  have harea := area_le_of_quad next (scale : ℚ)
    (fun i j => (response i j : ℚ)) prices (z ∘ anchorVertex)
    (by decide +kernel) hunit (DiskCovering.Energy.Graph.GramDomination.check_sound matrix gram gram_gate)
  have hrods' : weightedEnergy ends (fun e => (weight e : ℝ)) z ≤ (52 * scale : ℝ) * r^2 := by
    unfold weightedEnergy
    calc
      _ ≤ ∑ e, (weight e : ℝ) * r^2 :=
        Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hrods e) (Nat.cast_nonneg _))
      _ = _ := by
        rw [← Finset.sum_mul]
        have he := congrArg (fun w : ℕ => (w : ℝ)) weights_total
        push_cast at he
        rw [he]
  have hp : ∑ i, (prices i : ℝ) = (scale : ℝ) * (6 / 25) := by
    have he := congrArg (fun w : ℚ => (w : ℝ)) price_total
    push_cast at he
    exact he
  have hweight := response_energy_le z
  push_cast at harea
  have hsq : r^2 ≤ upperRadius^2 := by gcongr
  have hscale : (0 : ℝ) < scale := by norm_num [scale]
  have hbudget : 52 * upperRadius^2 + 6 / 25 < (301 / 100 : ℝ) := by
    norm_num [upperRadius, upperRadiusQ]
  have hbound : (scale : ℝ) * area next (z ∘ anchorVertex) ≤
      (scale : ℝ) * (52 * upperRadius^2 + 6 / 25) := by
    rw [hp] at harea
    calc
      _ ≤ (52 * scale : ℝ) * r^2 + (scale : ℝ) * (6 / 25) :=
        harea.trans (add_le_add (hweight.trans hrods') le_rfl)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ (scale : ℝ) by positivity)]
  exact (le_of_mul_le_mul_left hbound hscale).trans_lt hbudget

end DiskCovering.N27.Lower.B15.Elimination.Residual.AnchorArea
