module

public import DiskCovering.N16.Lower.Candidate.QuinticMatrixEntries
meta import DiskCovering.N16.Lower.Candidate.QuinticMatrixEntries
public import DiskCovering.Energy.Schur.HermitianSchur
meta import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticFiniteFacts

open scoped BigOperators Matrix
open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticState
open DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding
open DiskCovering.N16.Lower.Candidate.QuinticMatrixEntries
open DiskCovering.N16.Lower.NativeKernel
open Energy.Schur.Exact.HermitianSchur

private def blockSchurCheck (words : Array Int) (b : Fin blockCount) : Bool :=
  checkSymmetricInt
    (fun i j : Fin 11 =>
      words[b.val * 121 + (i.val * 11 + j.val)]! - if i = j then 1 else 0)

private def allBlocksSchurCheck : Bool :=
  let words := fastMatrixWordsNative DiskCovering.N16.Lower.Candidate.QuinticData.words
  allFin (fun b : Fin blockCount => blockSchurCheck words b)

private theorem allBlocksSchurCheck_true : allBlocksSchurCheck = true := by
  native_decide

private theorem blockSchur_true (b : Fin blockCount) :
    checkSymmetricInt
      (fun i j : Fin 11 => matrixWord b i j - if i = j then 1 else 0) = true := by
  have h := (allFin_eq_true_iff
    (fun blk : Fin blockCount =>
      blockSchurCheck (fastMatrixWordsNative DiskCovering.N16.Lower.Candidate.QuinticData.words) blk)).mp
    allBlocksSchurCheck_true b
  have hmat :
      (fun i j : Fin 11 =>
        (fastMatrixWordsNative DiskCovering.N16.Lower.Candidate.QuinticData.words)[b.val * 121 + (i.val * 11 + j.val)]! -
          if i = j then 1 else 0) =
      (fun i j : Fin 11 => matrixWord b i j - if i = j then 1 else 0) := by
    funext i j
    rw [fastMatrixWordsNative_entry b i j]
  simpa only [blockSchurCheck, hmat] using h

theorem matrix_positive (b : Fin blockCount) :
    (matrixAt b).map ((↑) : ℚ → ℝ) |>.PosDef := by
  have hcheck := blockSchur_true b
  obtain ⟨hsymBool, _⟩ := Bool.and_eq_true_iff.mp hcheck
  have hsym : ∀ i j : Fin 11,
      matrixWord b i j - (if i = j then (1 : Int) else 0) =
        matrixWord b j i - (if j = i then (1 : Int) else 0) :=
    of_decide_eq_true hsymBool
  have hwordSym : ∀ i j : Fin 11, matrixWord b i j = matrixWord b j i := by
    intro i j
    have hij := hsym i j
    by_cases h : i = j
    · subst h; rfl
    · have hji : j ≠ i := fun e => h e.symm
      simpa [h, hji] using hij
  refine ⟨?_, ?_⟩
  · ext i j
    simp [matrixAt, hwordSym j i]
  · intro v hv
    have hnonneg := checkSymmetricInt_sound
      (fun i j : Fin 11 => matrixWord b i j - if i = j then 1 else 0) hcheck v
    have hsum_pos : 0 < ∑ i : Fin 11, v i ^ 2 := by
      obtain ⟨i0, hi0⟩ : ∃ i0 : Fin 11, v i0 ≠ 0 := DFunLike.ne_iff.mp hv
      have hsq : 0 < v i0 ^ 2 := sq_pos_of_ne_zero hi0
      exact lt_of_lt_of_le hsq
        (Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ i0))
    have hquad :
        (∑ i : Fin 11, ∑ j : Fin 11,
          (((matrixWord b i j - if i = j then (1 : Int) else 0 : Int) : ℝ)) * v i * v j) =
        (v.sum fun i xi => v.sum fun j xj =>
          star xi * (((matrixAt b).map ((↑) : ℚ → ℝ)) i j) * xj) - ∑ i : Fin 11, v i ^ 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      have hrow (i : Fin 11) :
          (∑ j : Fin 11,
            (((matrixWord b i j - if i = j then (1 : Int) else 0 : Int) : ℝ)) * v i * v j) =
          (v.sum fun j xj =>
            star (v i) * (((matrixAt b).map ((↑) : ℚ → ℝ)) i j) * xj) - v i ^ 2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        have hdiag : (∑ j : Fin 11, (if i = j then (1 : ℝ) else 0) * v i * v j) = v i ^ 2 := by
          simp [Finset.sum_ite_eq, Finset.mem_univ, sq]
        rw [← hdiag, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Matrix.map_apply, matrixAt, Rat.cast_intCast, star_trivial,
          Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
        ring
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => hrow i)
    linarith [hnonneg, hquad, hsum_pos]

end DiskCovering.N16.Lower.Candidate.QuinticFiniteFacts
