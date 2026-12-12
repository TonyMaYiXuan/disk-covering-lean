module

public import DiskCovering.N16.Lower.Candidate.QuinticModeIndexBinding
public import DiskCovering.N16.Lower.Candidate.QuinticFourierSemantics
public import DiskCovering.N16.Lower.Candidate.QuinticDirectModeBinding

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.QuinticFourierCompleteBinding

open DiskCovering.N16.Root

noncomputable section

open scoped BigOperators
open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.IntegerCertificate
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics
open DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast
open DiskCovering.N16.Lower.Candidate.QuinticFourierBinding
open DiskCovering.N16.Lower.Candidate.QuinticQuarticGrouping
open DiskCovering.N16.Lower.Candidate.QuinticIndexedFourier
open DiskCovering.N16.Lower.Candidate.QuinticModeIndexBinding
open DiskCovering.N16.Lower.Candidate.QuinticDirectModeBinding
open DiskCovering.N16.Lower.Candidate.QuinticFourierScale
open DiskCovering.N16.Lower.Candidate.QuinticFourierSemantics
open DiskCovering.N16.Lower.Candidate.QuinticModeApproxIndexed

abbrev ModeIndex := Fin 2278
abbrev AnchorIndex := Fin 12
abbrev QuarticIndex := (AnchorIndex × AnchorIndex) × (AnchorIndex × AnchorIndex)

theorem quarticDecode_flat (p : QuarticIndex) :
    quarticDecode ⟨quarticFlat p, quartic_flat_lt p⟩ = p := by
  apply Prod.ext
  · apply Prod.ext <;> apply Fin.ext
    · dsimp [quarticDecode, quarticFlat]
      omega
    · dsimp [quarticDecode, quarticFlat]
      omega
  · apply Prod.ext <;> apply Fin.ext
    · dsimp [quarticDecode, quarticFlat]
      omega
    · dsimp [quarticDecode, quarticFlat]
      omega

theorem quarticFlat_decode (n : Fin 20736) :
    quarticFlat (quarticDecode n) = n.val := by
  dsimp [quarticDecode, quarticFlat]
  omega

def quarticEquiv : Fin 20736 ≃ QuarticIndex where
  toFun := quarticDecode
  invFun := fun p => ⟨quarticFlat p, quartic_flat_lt p⟩
  left_inv n := Fin.ext (quarticFlat_decode n)
  right_inv p := quarticDecode_flat p

theorem foldSum_finRange (n : Nat) (key : Fin n → Nat) (value : Fin n → Int)
    (m : Nat) :
    foldSum ((List.finRange n).map (fun i => (key i, value i))) m =
      ∑ i : Fin n, if key i = m then value i else 0 := by
  induction n with
  | zero => simp [foldSum]
  | succ n ih =>
    simp [foldSum, List.finRange_succ, List.map_map, Fin.sum_univ_succ, ih]

theorem quartic_fold_as_fin_sum (m : ModeIndex) :
    foldSum quarticContributions m.val =
      ∑ n : Fin 20736,
        if quarticModeIndices[n.val]! = m.val then
          let p := quarticDecode n
          quarticWork p.1.1 p.1.2 p.2.1 p.2.2
        else 0 := by
  simpa [quarticContributions] using
    (foldSum_finRange 20736
      (fun n : Fin 20736 => quarticModeIndices[n.val]!)
      (fun n : Fin 20736 =>
        let p := quarticDecode n
        quarticWork p.1.1 p.1.2 p.2.1 p.2.2) m.val)

theorem array_ofFn_getElem! {α : Type} [Inhabited α] {n : Nat}
    (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f)[i.val]! = f i := by
  have hi : i.val < (Array.ofFn f).size := by
    rw [Array.size_ofFn]
    exact i.isLt
  rw [getElem!_pos (Array.ofFn f) i.val hi]
  exact Array.getElem_ofFn hi

theorem quarticModeIndices_get (n : Fin 20736) :
    quarticModeIndices[n.val]! =
      modeIndexOf (quarticFrequency (quarticDecode n).1.1
        (quarticDecode n).1.2 (quarticDecode n).2.1 (quarticDecode n).2.2) := by
  exact array_ofFn_getElem! (fun n : Fin 20736 =>
    modeIndexOf (quarticFrequency (quarticDecode n).1.1
      (quarticDecode n).1.2 (quarticDecode n).2.1 (quarticDecode n).2.2)) n

theorem quartic_fold_as_quartic_sum (m : ModeIndex) :
    foldSum quarticContributions m.val =
      ∑ p : QuarticIndex,
        if modeIndexOf (quarticFrequency p.1.1 p.1.2 p.2.1 p.2.2) = m.val then
          quarticWork p.1.1 p.1.2 p.2.1 p.2.2
        else 0 := by
  rw [quartic_fold_as_fin_sum m]
  let f : QuarticIndex → Int := fun p =>
    if modeIndexOf (quarticFrequency p.1.1 p.1.2 p.2.1 p.2.2) = m.val then
      quarticWork p.1.1 p.1.2 p.2.1 p.2.2
    else 0
  have hsum :
      (∑ n : Fin 20736, f (quarticEquiv n)) = ∑ p : QuarticIndex, f p :=
    quarticEquiv.sum_comp f
  calc
    (∑ n : Fin 20736,
        if quarticModeIndices[n.val]! = m.val then
          let p := quarticDecode n
          quarticWork p.1.1 p.1.2 p.2.1 p.2.2
        else 0) = ∑ n : Fin 20736, f (quarticEquiv n) := by
          apply Finset.sum_congr rfl
          intro n hn
          have hkey := quarticModeIndices_get n
          dsimp [f, quarticEquiv]
          rw [hkey]
    _ = ∑ p : QuarticIndex, f p := hsum

theorem quartic_fold_as_nested_sum (m : ModeIndex) :
    foldSum quarticContributions m.val =
      ∑ i : AnchorIndex, ∑ j : AnchorIndex, ∑ k : AnchorIndex, ∑ l : AnchorIndex,
        if modeIndexOf (quarticFrequency i j k l) = m.val then
          quarticWork i j k l else 0 := by
  simpa [QuarticIndex, Fintype.sum_prod_type] using quartic_fold_as_quartic_sum m

theorem quartic_key_at_flat (i j k l : AnchorIndex) :
    quarticModeIndices[quarticFlat ((i, j), (k, l))]! =
      modeIndexOf (quarticFrequency i j k l) := by
  let n : Fin 20736 :=
    ⟨quarticFlat ((i, j), (k, l)), quartic_flat_lt ((i, j), (k, l))⟩
  have hflat : quarticDecode n = ((i, j), (k, l)) := quarticDecode_flat _
  simpa [hflat] using quarticModeIndices_get n

theorem quartic_mode_index_iff (i j k l : AnchorIndex) (m : ModeIndex) :
    modeIndexOf (quarticFrequency i j k l) = m.val ↔
      quarticFrequency i j k l = (modes m).frequency := by
  constructor
  · intro h
    have hlt := (direct_quartic_mode i j k l).1
    have hindex :
        (⟨modeIndexOf (quarticFrequency i j k l), hlt⟩ : ModeIndex) = m := by
      apply Fin.ext
      exact h
    have hmatch := direct_quartic_mode_match i j k l
    rw [hindex] at hmatch
    change decide (∀ x : AnchorIndex,
      (modes m).frequency x = quarticFrequency i j k l x) = true at hmatch
    have hforall : ∀ x : AnchorIndex,
        (modes m).frequency x = quarticFrequency i j k l x :=
      of_decide_eq_true hmatch
    funext x
    exact (hforall x).symm
  · intro h
    rw [h]
    exact mode_index_of_mode m

theorem quartic_fold_as_frequency_sum (m : ModeIndex) :
    foldSum quarticContributions m.val =
      ∑ i : AnchorIndex, ∑ j : AnchorIndex, ∑ k : AnchorIndex, ∑ l : AnchorIndex,
        if quarticFrequency i j k l = (modes m).frequency then
          quarticWork i j k l else 0 := by
  rw [quartic_fold_as_nested_sum m]
  simp_rw [quartic_mode_index_iff]

theorem pair_mode_index_iff (i j : AnchorIndex) (m : ModeIndex) :
    modeIndexOf (pairFrequency i j) = m.val ↔
      pairFrequency i j = (modes m).frequency := by
  constructor
  · intro h
    have hlt := pair_mode_index_lt i j
    have hindex :
        (⟨modeIndexOf (pairFrequency i j), hlt⟩ : ModeIndex) = m := by
      apply Fin.ext
      exact h
    have hmatch := pair_frequency_has_mode i j
    rw [hindex] at hmatch
    change decide (∀ x : AnchorIndex,
      (modes m).frequency x = pairFrequency i j x) = true at hmatch
    have hforall : ∀ x : AnchorIndex,
        (modes m).frequency x = pairFrequency i j x :=
      of_decide_eq_true hmatch
    funext x
    exact (hforall x).symm
  · intro h
    rw [h]
    exact mode_index_of_mode m

theorem pair_grouped_as_frequency_sum (m : ModeIndex) :
    pairGrouped m =
      ∑ i : AnchorIndex, ∑ j : AnchorIndex,
        if pairFrequency i j = (modes m).frequency then pairWork i j else 0 := by
  rw [show pairGrouped m =
      ∑ i : AnchorIndex, ∑ j : AnchorIndex,
        if modeIndexOf (pairFrequency i j) = m.val then pairWork i j else 0 by rfl]
  simp_rw [pair_mode_index_iff]

theorem pair_grouped_scale (m : ModeIndex) :
    (pairGrouped m : ℚ) / (scaleInt : ℚ)^3 =
      ∑ i : AnchorIndex, ∑ j : AnchorIndex,
        if pairFrequency i j = (modes m).frequency then rationalPairWork i j else 0 := by
  rw [pair_grouped_as_frequency_sum]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : pairFrequency i j = (modes m).frequency
  · simp only [ite_eq_left h]
    rw [rationalPairWork_scale]
  · simp [h]

theorem quartic_fold_scale (m : ModeIndex) :
    (foldSum quarticContributions m.val : ℚ) / (scaleInt : ℚ)^5 =
      ∑ i : AnchorIndex, ∑ j : AnchorIndex, ∑ k : AnchorIndex, ∑ l : AnchorIndex,
        if quarticFrequency i j k l = (modes m).frequency then
          rationalQuarticWork i j k l else 0 := by
  rw [quartic_fold_as_frequency_sum]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases h : quarticFrequency i j k l = (modes m).frequency
  · simp only [ite_eq_left h]
    rw [rationalQuarticWork_scale]
  · simp [h]

theorem indexed_coefficient_eq_slow (m : ModeIndex) :
    indexedCoefficient m = slowFourierCoefficient m := by
  rw [slow_eq_grouped]
  unfold indexedCoefficient groupedCoefficientCorrect
  have hpterm :
      (7/10 : ℚ) * (pairGrouped m : ℚ) / (scaleInt : ℚ)^3 =
        (7/10 : ℚ) *
          (∑ i : AnchorIndex, ∑ j : AnchorIndex,
            if pairFrequency i j = (modes m).frequency then
              rationalPairWork i j else 0) := by
    calc
      _ = (7/10 : ℚ) * ((pairGrouped m : ℚ) / (scaleInt : ℚ)^3) := by ring
      _ = _ := by rw [pair_grouped_scale]
  have hqterm :
      (3/20 : ℚ) / ((DiskCovering.N16.Lower.Candidate.IntegerInput.target : ℚ) / (scaleInt : ℚ)) *
          (foldSum quarticContributions m.val : ℚ) / (scaleInt : ℚ)^5 =
        (3/20 : ℚ) / ((DiskCovering.N16.Lower.Candidate.IntegerInput.target : ℚ) / (scaleInt : ℚ)) *
          (∑ i : AnchorIndex, ∑ j : AnchorIndex, ∑ k : AnchorIndex, ∑ l : AnchorIndex,
            if quarticFrequency i j k l = (modes m).frequency then
              rationalQuarticWork i j k l else 0) := by
    calc
      _ = (3/20 : ℚ) / ((DiskCovering.N16.Lower.Candidate.IntegerInput.target : ℚ) / (scaleInt : ℚ)) *
          ((foldSum quarticContributions m.val : ℚ) / (scaleInt : ℚ)^5) := by ring
      _ = _ := by rw [quartic_fold_scale]
  rw [hpterm, hqterm]
  rfl

theorem slow_mode_coefficient_approx (m : ModeIndex) :
    |((modes m).u : ℝ) / (modeCoefficientScale : ℝ) +
        slowFourierCoefficient m * (modeParitySign m : ℝ) *
          Real.cos (modePhase m)| ≤
      (modeCoefficientError : ℝ) +
        |slowFourierCoefficient m| *
          (Exact.Interval.RationalTrig.radianError : ℝ) ∧
    |((modes m).v : ℝ) / (modeCoefficientScale : ℝ) -
        slowFourierCoefficient m * (modeParitySign m : ℝ) *
          Real.sin (modePhase m)| ≤
      (modeCoefficientError : ℝ) +
        |slowFourierCoefficient m| *
          (Exact.Interval.RationalTrig.radianError : ℝ) := by
  rw [← indexed_coefficient_eq_slow m]
  exact mode_coefficient_approx_indexed m

end
end DiskCovering.N16.Lower.Candidate.QuinticFourierCompleteBinding
