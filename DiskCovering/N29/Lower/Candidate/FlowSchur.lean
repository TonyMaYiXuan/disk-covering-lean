module

public import DiskCovering.N29.Lower.Candidate.FlowPacked
public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.Candidate.FlowRoot.Colex

open Energy.Simplex.SimplexBernstein
open scoped BigOperators

/-- The same shifted coefficient as `matrixOfRow`, in units of 10⁻²⁸. -/
def shiftedNumerator (row : Vector Int 136) (i j : Fin 16) : Int :=
  row.get (slot i j) - if i = j then 10^24 else 0

@[noinline] def checkSchurRow (row : Vector Int 136) : Bool :=
  Energy.Schur.Exact.HermitianSchur.checkSymmetricInt (shiftedNumerator row)

def checkSchurSlot (j : Slot) : Bool := checkSchurRow (decoded j)

private theorem shiftedNumerator_eq (row : Vector Int 136) (i j : Fin 16) :
    (shiftedNumerator row i j : ℝ) = (10:ℝ)^28 * (matrixOfRow row i j : ℝ) := by
  by_cases h : i = j <;>
    simp only [shiftedNumerator, matrixOfRow, h, ite_true, ite_false, Int.cast_sub,
      Int.cast_pow, Int.cast_ofNat, Int.cast_zero, Rat.cast_sub, Rat.cast_div,
      Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] <;>
    ring

theorem checkSchurSlot_sound (j : Slot) (checked : checkSchurSlot j = true) :
    coefficientNonneg (index j) := by
  intro v
  rw [← rationalMatrix_eq j]
  let row := decoded j
  change Energy.Schur.Exact.HermitianSchur.checkSymmetricInt (shiftedNumerator row) = true at checked
  have nonneg := Energy.Schur.Exact.HermitianSchur.checkSymmetricInt_sound (shiftedNumerator row) checked v
  have scale : (10:ℝ)^28 * quadraticForm ((matrixOfRow row).map ((↑) : ℚ → ℝ)) v =
      ∑ i, ∑ k, (shiftedNumerator row i k : ℝ) * v i * v k := by
    simp only [quadraticForm, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    rw [shiftedNumerator_eq]
    ring
  apply nonneg_of_mul_nonneg_right (_ : 0 ≤ (10:ℝ)^28 *
    quadraticForm ((matrixOfRow row).map ((↑) : ℚ → ℝ)) v) (by positivity)
  rwa [scale]

/-- Original colex ranks, with bounds checked before evaluating any row. -/
def schurChunk (lo width : ℕ) : Bool := (List.range width).all fun d =>
  if h : lo + d < 74613 then checkSchurSlot ⟨lo + d,h⟩ else false

theorem schurChunk_sound {lo width : ℕ} (checked : schurChunk lo width = true)
    (j : Slot) (lower : lo ≤ j.val) (upper : j.val < lo + width) : coefficientNonneg (index j) := by
  apply checkSchurSlot_sound
  unfold schurChunk at checked
  have hd : j.val - lo < width := by omega
  have ok := List.all_eq_true.mp checked (j.val - lo) (List.mem_range.mpr hd)
  have eq : lo + (j.val - lo) = j.val := by omega
  have lt : lo + (j.val - lo) < 74613 := by rw [eq]; exact j.isLt
  simp only [dite_eq_left lt] at ok
  rw [show (⟨lo + (j.val - lo),lt⟩ : Slot) = j from Fin.ext eq] at ok
  exact ok

end DiskCovering.N29.Lower.Candidate.FlowRoot.Colex
