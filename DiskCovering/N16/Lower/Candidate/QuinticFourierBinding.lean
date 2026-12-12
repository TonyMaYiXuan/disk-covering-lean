module

public import DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast
meta import DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast
public import DiskCovering.Energy.Harmonic.HarmonicFourierCoefficients
meta import DiskCovering.Energy.Harmonic.HarmonicFourierCoefficients
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.QuinticFourierBinding

open DiskCovering.N16.Root

noncomputable section

open scoped BigOperators
open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.IntegerCertificate
open DiskCovering.N16.Lower.Candidate.IntegerInput
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast
open Energy.Harmonic.HarmonicFourier

abbrev ModeIndex := Fin 2278
abbrev AnchorIndex := Fin 12
abbrev EdgeIndex := Fin 54
abbrev QuarticIndex := (AnchorIndex × AnchorIndex) × (AnchorIndex × AnchorIndex)

def rationalWeight (e : EdgeIndex) : ℚ :=
  (weightInt e : ℚ) / (scaleInt : ℚ)

def rationalDifference (e : EdgeIndex) (i : AnchorIndex) : ℚ :=
  (deltaInt e i : ℚ) / (scaleInt : ℚ)

def rationalTarget : ℚ :=
  (DiskCovering.N16.Lower.Candidate.IntegerInput.target : ℚ) / (scaleInt : ℚ)

def rationalPairWork (i j : AnchorIndex) : ℚ :=
  ∑ e : EdgeIndex, rationalWeight e * rationalDifference e i * rationalDifference e j

def rationalQuarticWork (i j k l : AnchorIndex) : ℚ :=
  ∑ e : EdgeIndex,
    rationalWeight e * rationalDifference e i * rationalDifference e j *
      rationalDifference e k * rationalDifference e l

def pairGrouped (m : ModeIndex) : Int :=
  ∑ i : AnchorIndex, ∑ j : AnchorIndex,
    if modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency i j) = m.val
    then pairWork i j else 0

def quarticGrouped (m : ModeIndex) : Int :=
  ∑ i : AnchorIndex, ∑ j : AnchorIndex, ∑ k : AnchorIndex, ∑ l : AnchorIndex,
    if modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency i j k l) = m.val
    then quarticWork i j k l else 0

def groupedCoefficient (m : ModeIndex) : ℚ :=
  (7/10 : ℚ) *
      ∑ i : AnchorIndex, ∑ j : AnchorIndex,
        if DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency i j =
            (modes m).frequency then rationalPairWork i j else 0 +
    (3/20 : ℚ) / rationalTarget *
      ∑ i : AnchorIndex, ∑ j : AnchorIndex, ∑ k : AnchorIndex, ∑ l : AnchorIndex,
        if DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency i j k l =
            (modes m).frequency then rationalQuarticWork i j k l else 0

noncomputable def fourierCoefficients : (Fin 12 → Int) →₀ ℚ :=
  coefficients rationalWeight rationalDifference rationalTarget (3/20 : ℚ)

def slowFourierCoefficient (m : ModeIndex) : ℚ :=
  fourierCoefficients (modes m).frequency

def modeMatchesNat (a : AnchorIndex → Int) (n : Nat) : Bool :=
  if h : n < 2278 then modeMatches a ⟨n, h⟩ else false

def groupingCheck : Bool :=
  allFin (fun p : AnchorIndex × AnchorIndex =>
    decide (modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2) < 2278 ∧
      modeMatchesNat (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2)
        (modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2)) = true))

def accumulatorCheck : Bool :=
  allFin (fun m : ModeIndex => decide (pairNumerators[m.val]! = pairGrouped m))

theorem groupingCheck_true : groupingCheck = true := by
  native_decide

theorem pair_mode_index_lt (i j : AnchorIndex) :
    modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency i j) < 2278 := by
  have h := (allFin_eq_true_iff (P := fun p : AnchorIndex × AnchorIndex =>
      modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2) < 2278 ∧
        modeMatchesNat (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2)
          (modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2)) = true)).mp
    (by simpa [groupingCheck] using groupingCheck_true) (i, j)
  exact h.1

theorem pair_frequency_has_mode (i j : AnchorIndex) :
    modeMatches (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency i j)
      ⟨modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency i j),
        pair_mode_index_lt i j⟩ = true := by
  have h := (allFin_eq_true_iff (P := fun p : AnchorIndex × AnchorIndex =>
      modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2) < 2278 ∧
        modeMatchesNat (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2)
          (modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2)) = true)).mp
    (by simpa [groupingCheck] using groupingCheck_true) (i, j)
  simpa [modeMatchesNat, h.1] using h.2

private theorem sum_range_succ_first (f : Nat → Int) (r : Nat) :
    (∑ t ∈ Finset.range (r + 1), f t) =
      f 0 + ∑ t ∈ Finset.range r, f (t + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [show r + 1 + 1 = (r + 1) + 1 by rfl, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      ac_rfl

private theorem pairLoopJ_size (i : Nat) (hi : i < 12) (j : Nat) (acc : Array Int) (hj : j ≤ 12) :
    (pairNumerators.loopI.loopJ i hi j acc).size = acc.size := by
  have aux : ∀ r, j + r = 12 → (pairNumerators.loopI.loopJ i hi j acc).size = acc.size := by
    intro r
    induction r generalizing j acc with
    | zero =>
        intro hr
        have hj' : j = 12 := by omega
        subst j
        rw [pairNumerators.loopI.loopJ, dite_eq_right (by omega)]
    | succ r ih =>
        intro hr
        have hlt : j < 12 := by omega
        rw [pairNumerators.loopI.loopJ, dite_eq_left hlt,
            ih (j + 1) _ (by omega) (by omega)]
        exact Array.size_set! _ _ _
  exact aux (12 - j) (by omega)

private def pairTerm (i j : Nat) (m : Nat) : Int :=
  if h : i < 12 ∧ j < 12 then
    if modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency ⟨i, h.1⟩ ⟨j, h.2⟩) = m
    then pairWork ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  else 0

private theorem pairLoopJ_get (i : Nat) (hi : i < 12) (j : Nat) (acc : Array Int)
    (hj : j ≤ 12) (m : ModeIndex) (hm : m.val < acc.size) :
    (pairNumerators.loopI.loopJ i hi j acc)[m.val]! =
      acc[m.val]! + ∑ t ∈ Finset.range (12 - j), pairTerm i (j + t) m.val := by
  have aux : ∀ r, j + r = 12 →
      (pairNumerators.loopI.loopJ i hi j acc)[m.val]! =
        acc[m.val]! + ∑ t ∈ Finset.range r, pairTerm i (j + t) m.val := by
    intro r
    induction r generalizing j acc with
    | zero =>
        intro hr
        have hj' : j = 12 := by omega
        subst j
        rw [pairNumerators.loopI.loopJ, dite_eq_right (by omega)]
        simp
    | succ r ih =>
        intro hr
        have hlt : j < 12 := by omega
        rw [pairNumerators.loopI.loopJ, dite_eq_left hlt]
        have hsz : (addPair ⟨i, hi⟩ ⟨j, hlt⟩ acc).size = acc.size := Array.size_set! _ _ _
        rw [ih (j + 1) _ (by omega) (by simpa [hsz] using hm) (by omega)]
        have hsum :
            ∑ t ∈ Finset.range (r + 1), pairTerm i (j + t) m.val =
              pairTerm i j m.val + ∑ t ∈ Finset.range r, pairTerm i (j + 1 + t) m.val := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (sum_range_succ_first (fun t => pairTerm i (j + t) m.val) r)
        rw [hsum]
        unfold addPair
        dsimp only
        by_cases heq : modeIndexOf (DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency ⟨i, hi⟩ ⟨j, hlt⟩) = m.val
        · rw [heq, Array.getElem!_set!_self acc m.val _ hm]
          have ht : pairTerm i j m.val = pairWork ⟨i, hi⟩ ⟨j, hlt⟩ := by
            simp [pairTerm, hi, hlt, heq]
          rw [ht]
          ring
        · rw [Array.getElem!_set!_ne acc _ m.val _ heq]
          have ht : pairTerm i j m.val = 0 := by
            simp [pairTerm, hi, hlt, heq]
          rw [ht]
          ring
  exact aux (12 - j) (by omega)

private theorem pairLoopI_get (i : Nat) (acc : Array Int)
    (hi : i ≤ 12) (m : ModeIndex) (hm : m.val < acc.size) :
    (pairNumerators.loopI i acc)[m.val]! =
      acc[m.val]! + ∑ s ∈ Finset.range (12 - i), ∑ t ∈ Finset.range 12, pairTerm (i + s) t m.val := by
  have aux : ∀ r, i + r = 12 →
      (pairNumerators.loopI i acc)[m.val]! =
        acc[m.val]! + ∑ s ∈ Finset.range r, ∑ t ∈ Finset.range 12, pairTerm (i + s) t m.val := by
    intro r
    induction r generalizing i acc with
    | zero =>
        intro hr
        have hi' : i = 12 := by omega
        subst i
        rw [pairNumerators.loopI, dite_eq_right (by omega)]
        simp
    | succ r ih =>
        intro hr
        have hlt : i < 12 := by omega
        rw [pairNumerators.loopI, dite_eq_left hlt]
        have hsz : (pairNumerators.loopI.loopJ i hlt 0 acc).size = acc.size :=
          pairLoopJ_size i hlt 0 acc (by omega)
        rw [ih (i + 1) _ (by omega) (by simpa [hsz] using hm) (by omega)]
        rw [pairLoopJ_get i hlt 0 acc (by omega) m hm]
        have hsum :
            ∑ s ∈ Finset.range (r + 1), ∑ t ∈ Finset.range 12, pairTerm (i + s) t m.val =
              (∑ t ∈ Finset.range 12, pairTerm i t m.val) +
                ∑ s ∈ Finset.range r, ∑ t ∈ Finset.range 12, pairTerm (i + 1 + s) t m.val := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (sum_range_succ_first (fun s => ∑ t ∈ Finset.range 12, pairTerm (i + s) t m.val) r)
        rw [hsum]
        simp only [Nat.sub_zero, Nat.zero_add]
        ring
  exact aux (12 - i) (by omega)

theorem pair_accumulator_binding (m : ModeIndex) :
    pairNumerators[m.val]! = pairGrouped m := by
  unfold pairNumerators
  rw [pairLoopI_get 0 (Array.replicate 2278 0) (by omega) m (by simp)]
  have hrep : (Array.replicate 2278 (0 : Int))[m.val]! = 0 := by simp [m.isLt]
  rw [Nat.sub_zero, hrep, Int.zero_add]
  simp only [Nat.zero_add]
  unfold pairGrouped
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ t ∈ Finset.range 12, pairTerm i t m.val) 12]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range (fun j => pairTerm i.val j m.val) 12]
  apply Finset.sum_congr rfl
  intro j _
  simp [pairTerm, i.isLt, j.isLt]

theorem accumulatorCheck_true : accumulatorCheck = true := by
  unfold accumulatorCheck
  exact (allFin_eq_true_iff (P := fun m : ModeIndex =>
    decide (pairNumerators[m.val]! = pairGrouped m) = true)).mpr
      (fun m => decide_eq_true (pair_accumulator_binding m))

end
end DiskCovering.N16.Lower.Candidate.QuinticFourierBinding
