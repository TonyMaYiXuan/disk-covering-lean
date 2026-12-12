module

public import DiskCovering.N16.Lower.Candidate.QuinticQuarticGrouping
meta import DiskCovering.N16.Lower.Candidate.QuinticQuarticGrouping
public import DiskCovering.N16.Lower.Candidate.QuinticFourierScale
meta import DiskCovering.N16.Lower.Candidate.QuinticFourierScale

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.QuinticIndexedFourier
open Geometry.Basic (length)

open DiskCovering.N16.Root

open scoped BigOperators
open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.IntegerCertificate
open DiskCovering.N16.Lower.Candidate.IntegerInput
open DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast
open DiskCovering.N16.Lower.Candidate.QuinticQuarticGrouping
open DiskCovering.N16.Lower.Candidate.QuinticFourierScale
open DiskCovering.N16.Lower.Candidate.QuinticFourierBinding

abbrev ModeIndex := Fin 2278

def addContribution (acc : Array Int) (x : Nat × Int) : Array Int :=
  acc.set! x.1 (acc[x.1]! + x.2)

def foldArray : List (Nat × Int) → Array Int → Array Int
  | [], acc => acc
  | x :: xs, acc => foldArray xs (addContribution acc x)

def foldSum : List (Nat × Int) → Nat → Int
  | [], _ => 0
  | x :: xs, m => (if x.1 = m then x.2 else 0) + foldSum xs m

theorem foldArray_get (xs : List (Nat × Int)) (acc : Array Int)
    (hxs : ∀ x ∈ xs, x.1 < acc.size) (m : Nat) (hm : m < acc.size) :
    (foldArray xs acc)[m]! = acc[m]! + foldSum xs m := by
  induction xs generalizing acc with
  | nil => simp [foldArray, foldSum]
  | cons x xs ih =>
    have hx : x.1 < acc.size := hxs x (by simp)
    have hrest : ∀ y ∈ xs, y.1 < (addContribution acc x).size := by
      intro y hy
      simpa [addContribution, Array.size_set!] using hxs y (by simp [hy])
    simp only [foldArray, foldSum]
    have hm' : m < (addContribution acc x).size := by
      simpa [addContribution, Array.size_set!] using hm
    rw [ih (acc := addContribution acc x) (hxs := hrest) (hm := hm')]
    by_cases hxm : x.1 = m
    · simp only [addContribution]
      rw [show x.1 = m from hxm]
      rw [Array.getElem!_set!_self acc m (acc[m]! + x.2) hm]
      simp
      ring
    · simp only [addContribution]
      rw [Array.getElem!_set!_ne acc x.1 m (acc[x.1]! + x.2) hxm]
      simp [hxm]

def quarticContributions : List (Nat × Int) :=
  (List.finRange 20736).map (fun n =>
    (quarticModeIndices[n.val]!,
      let p := quarticDecode n
      quarticWork p.1.1 p.1.2 p.2.1 p.2.2))

theorem quarticContributions_bound :
    ∀ x ∈ quarticContributions, x.1 < 2278 := by
  intro x hx
  obtain ⟨n, hn, hnx⟩ := List.mem_map.1 hx
  rw [← hnx]
  exact quartic_mode_index_lt n

def foldReferenceArray : Array Int :=
  foldArray quarticContributions (Array.replicate 2278 0)

private def arrayEqualityCheck (a b : Array Int) : Bool := decide (a = b)

private theorem arrayEqualityCheck_sound (a b : Array Int)
    (h : arrayEqualityCheck a b = true) : a = b := by
  unfold arrayEqualityCheck at h
  exact of_decide_eq_true h

private theorem arrayEqualityCheck_complete (a b : Array Int)
    (h : a = b) : arrayEqualityCheck a b = true := by
  unfold arrayEqualityCheck
  exact decide_eq_true h

@[no_expose] def foldReferenceCheck : Bool :=
  arrayEqualityCheck (quarticReferenceArray quarticModeIndices) foldReferenceArray

private theorem quarticRefLoop_eq_foldArray (n : Nat) (acc : Array Int) (hn : n ≤ 20736) :
    quarticReferenceArray.loop quarticModeIndices n acc =
      foldArray (quarticContributions.drop n) acc := by
  have aux : ∀ r n acc, n + r = 20736 →
      quarticReferenceArray.loop quarticModeIndices n acc =
        foldArray (quarticContributions.drop n) acc := by
    intro r
    induction r with
    | zero =>
        intro n acc hr
        have hn' : n = 20736 := by omega
        subst n
        rw [quarticReferenceArray.loop, dite_eq_right (by omega)]
        have hdrop : quarticContributions.drop 20736 = [] := by
          rw [List.drop_eq_nil_iff]
          simp only [quarticContributions, List.length_map, List.length_finRange, le_refl]
        rw [hdrop, foldArray]
    | succ r ih =>
        intro n acc hr
        have hlt : n < 20736 := by omega
        rw [quarticReferenceArray.loop, dite_eq_left hlt]
        have hlen : n < quarticContributions.length := by
          simp only [quarticContributions, List.length_map, List.length_finRange]
          exact hlt
        have hget : quarticContributions[n]'hlen =
            (quarticModeIndices[n]!,
              let p := quarticDecode ⟨n, hlt⟩
              quarticWork p.1.1 p.1.2 p.2.1 p.2.2) := by
          simp only [quarticContributions, List.getElem_map, List.getElem_finRange]
          rfl
        have hdrop : quarticContributions.drop n =
            (quarticContributions[n]'hlen) :: quarticContributions.drop (n + 1) := by
          rw [← List.cons_getElem_drop_succ (h := hlen)]
        rw [hdrop, hget, foldArray]
        exact ih (n + 1) _ (by omega)
  exact aux (20736 - n) n acc (by omega)

private theorem quarticReferenceArray_eq_foldReferenceArray :
    quarticReferenceArray quarticModeIndices = foldReferenceArray := by
  unfold quarticReferenceArray foldReferenceArray
  rw [quarticRefLoop_eq_foldArray 0 (Array.replicate 2278 0) (by omega), List.drop_zero]

theorem foldReferenceCheck_true : foldReferenceCheck = true := by
  unfold foldReferenceCheck
  exact arrayEqualityCheck_complete (quarticReferenceArray quarticModeIndices)
    foldReferenceArray quarticReferenceArray_eq_foldReferenceArray

theorem quartic_grouped_fold (m : ModeIndex) :
    quarticGroupedFast m = foldSum quarticContributions m.val := by
  have hArr := quarticReferenceArray_eq_foldReferenceArray
  have hm := congrArg (fun a : Array Int => a[m.val]!) hArr
  have hget := foldArray_get quarticContributions
    (Array.replicate 2278 0) quarticContributions_bound m.val (by simp)
  have hrep : (Array.replicate 2278 (0 : Int))[m.val]! = 0 := by simp [m.isLt]
  rw [hrep, Int.zero_add] at hget
  exact hm.trans hget

theorem fast_coefficient_indexed (m : ModeIndex) :
    fastCoefficient m =
      (7/10 : ℚ) * (pairGrouped m : ℚ) / (scaleInt : ℚ)^3 +
      (3/20 : ℚ) /
          ((DiskCovering.N16.Lower.Candidate.IntegerInput.target : ℚ) / (scaleInt : ℚ)) *
        (foldSum quarticContributions m.val : ℚ) / (scaleInt : ℚ)^5 := by
  rw [fast_coefficient_scale m, pair_accumulator_binding m,
    quartic_grouped_fold m]

end DiskCovering.N16.Lower.Candidate.QuinticIndexedFourier
