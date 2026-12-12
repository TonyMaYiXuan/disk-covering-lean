module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.AngleTriangle
public import DiskCovering.N16.Lower.Classification.BoundaryAnchors
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-! The actual boundary anchors turn once around the origin. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter length)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

private def finiteAngleGap {n : ℕ} (angle : Fin (n+1) → ℝ) (i : Fin n) : ℝ :=
  angle ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩ - angle ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

private theorem finite_difference_sum {n : ℕ} (angle : Fin (n+1) → ℝ) :
    (∑ i : Fin n, finiteAngleGap angle i) =
      angle ⟨n, Nat.lt_succ_self n⟩ - angle 0 := by
  induction n with
  | zero => simp [finiteAngleGap]
  | succ n ih =>
    let shifted : Fin (n+1) → ℝ := fun i => angle i.succ
    have htail := ih shifted
    rw [Fin.sum_univ_succ]
    have htail' : (∑ i : Fin n,
        finiteAngleGap angle i.succ) = angle ⟨n+1, by omega⟩ - angle 1 := by
      simpa [finiteAngleGap, shifted] using htail
    have hfirst :
        finiteAngleGap angle 0 = angle ⟨1, by omega⟩ - angle 0 := rfl
    have hidx1 : (⟨1, by omega⟩ : Fin (n+2)) = (1 : Fin (n+2)) := by
      apply Fin.ext
      rfl
    rw [hidx1] at hfirst
    rw [hfirst, htail']
    abel

private theorem pointComplex_circlePoint (u : ℝ) :
    pointComplex (circlePoint u) = Complex.exp ((u : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I]
  apply Complex.ext
  · simp [pointComplex, circlePoint, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · simp [pointComplex, circlePoint, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
      Complex.sin_ofReal_re]

private theorem pointComplex_circlePoint_ratio (u gap : ℝ) :
    pointComplex (circlePoint (u+gap)) / pointComplex (circlePoint u) =
      Complex.cos gap + Complex.sin gap * Complex.I := by
  calc
    _ = Complex.exp ((u+gap : ℝ) * Complex.I - (u : ℂ) * Complex.I) := by
      rw [pointComplex_circlePoint, pointComplex_circlePoint, ← Complex.exp_sub]
    _ = Complex.exp ((gap : ℝ) * Complex.I) := by congr 1; push_cast; ring
    _ = _ := by simpa using Complex.exp_mul_I (gap : ℂ)

private theorem signedIncrement_on_circle_gap {u gap : ℝ}
    (hgap : 0 < gap) (hsmall : gap < Real.pi) :
    signedIncrement (circlePoint u) (circlePoint (u+gap)) = gap := by
  unfold signedIncrement
  rw [pointComplex_circlePoint_ratio]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith⟩

/-- The sum of principal angle increments along the physical anchor polygon
is exactly one full turn. -/
theorem CyclicBoundaryOwnerWalk.boundary_anchor_winding
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    (∑ i : Fin model.ownerEntrySequence.length,
      signedIncrement
        (circlePoint (2*Real.pi*model.anchorTurn ⟨i.val, by omega⟩))
        (circlePoint (2*Real.pi*model.anchorTurn ⟨i.val+1, by omega⟩))) =
      2*Real.pi := by
  let B := model.ownerEntrySequence.length
  let angle : Fin (B+1) → ℝ := fun i => 2*Real.pi*model.anchorTurn i
  have hB : 0 < B := by dsimp [B]; have := model.ownerEntrySequence_length_ge_eleven; omega
  have hcap : (Input.gapCapTurns : ℝ) < 1/2 := by
    norm_num [Input.gapCapTurns]
  have hstep (i : Fin B) :
      signedIncrement (circlePoint (angle ⟨i.val, by omega⟩))
        (circlePoint (angle ⟨i.val+1, by omega⟩)) =
        finiteAngleGap angle i := by
    have hpositive := model.anchorTurn_gap_pos hnoBoundary i
    have hbound := model.anchorTurn_gap_le_cap hnoBoundary i
    have hangleDiff : angle ⟨i.val+1, by omega⟩-angle ⟨i.val, by omega⟩ =
        2*Real.pi*(model.anchorTurn ⟨i.val+1, by omega⟩-
          model.anchorTurn ⟨i.val, by omega⟩) := by
      dsimp [angle]
      ring
    have hgap : 0 < angle ⟨i.val+1, by omega⟩-angle ⟨i.val, by omega⟩ := by
      rw [hangleDiff]
      have htwopi : 0 < 2*Real.pi := by nlinarith [Real.pi_pos]
      exact mul_pos htwopi hpositive
    have hsmall : angle ⟨i.val+1, by omega⟩-angle ⟨i.val, by omega⟩ < Real.pi := by
      rw [hangleDiff]
      have htwopi : 0 < 2*Real.pi := by nlinarith [Real.pi_pos]
      have h := mul_lt_mul_of_pos_left (lt_of_le_of_lt hbound hcap)
        htwopi
      calc
        _ < 2*Real.pi*(1/2) := h
        _ = Real.pi := by ring
    have hinc := signedIncrement_on_circle_gap
      (u := angle ⟨i.val, by omega⟩)
      (gap := angle ⟨i.val+1, by omega⟩-angle ⟨i.val, by omega⟩) hgap hsmall
    have hargs : angle ⟨i.val, by omega⟩ +
        (angle ⟨i.val+1, by omega⟩-angle ⟨i.val, by omega⟩) =
          angle ⟨i.val+1, by omega⟩ := by ring
    rw [hargs] at hinc
    exact hinc
  have hsum := finite_difference_sum angle
  calc
    (∑ i : Fin B,
      signedIncrement (circlePoint (angle ⟨i.val, by omega⟩))
        (circlePoint (angle ⟨i.val+1, by omega⟩))) =
      ∑ i : Fin B, finiteAngleGap angle i := by
        apply Finset.sum_congr rfl
        intro i _
        exact hstep i
    _ = angle ⟨B, by omega⟩ - angle 0 := hsum
    _ = 2*Real.pi := by
      dsimp [angle]
      have hlast : model.anchorTurn ⟨B, by omega⟩ = 1 := by
        have hnot : ¬ B < model.ownerEntrySequence.length := by simp [B]
        simp [CyclicBoundaryOwnerWalk.anchorTurn, hnot]
      have hseqne : model.ownerEntrySequence ≠ [] := by
        intro heq
        have hB' : 0 < model.ownerEntrySequence.length := by simpa [B] using hB
        rw [heq] at hB'
        simp at hB'
      have hBpos : 0 < model.ownerEntrySequence.length := by simpa [B] using hB
      have hfirst : model.anchorTurn 0 = 0 := by
        simp [CyclicBoundaryOwnerWalk.anchorTurn,
          model.normalizedEntryTurn_first_zero, hBpos]
      rw [hlast, hfirst]
      ring

end DiskCovering.N16.Lower.Classification
