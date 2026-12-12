module

public import DiskCovering.N29.Lower.B15.K12.SharpBoxes
public import DiskCovering.N29.Lower.B15.TwoStepAllFans
meta import DiskCovering.N29.Lower.B15.K12.SharpBoxes
meta import DiskCovering.N29.Lower.B15.TwoStepAllFans

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Sharp
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab (chordDomain search)
open Exact.Interval Geometry.Circle.HarmonicCapTree Geometry.Basic.VectorAngle B16.Ear.Classification.SixteenSingleEar.Ten.Quiet

def strip (i : Fin 16) : Bounds := ⟨9*(i.val:ℚ)/320,9*((i.val:ℚ)+1)/320⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart00 : search (strip 0) chordDomain 46 = true := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart01 : search (strip 1) chordDomain 46 = true := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart02 : search (strip 2) chordDomain 46 = true := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart03 : search (strip 3) chordDomain 46 = true := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart04 : search (strip 4) chordDomain 46 = true := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart05 : search (strip 5) chordDomain 46 = true := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart06 : search (strip 6) chordDomain 46 = true := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart07 : search (strip 7) chordDomain 46 = true := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart08 : search (strip 8) chordDomain 46 = true := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart09 : search (strip 9) chordDomain 46 = true := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart10 : search (strip 10) chordDomain 46 = true := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart11 : search (strip 11) chordDomain 46 = true := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart12 : search (strip 12) chordDomain 46 = true := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart13 : search (strip 13) chordDomain 46 = true := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart14 : search (strip 14) chordDomain 46 = true := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart15 : search (strip 15) chordDomain 46 = true := by native_decide

theorem charts (i : Fin 16) : search (strip i) chordDomain 46 = true := by
  fin_cases i
  · exact chart00
  · exact chart01
  · exact chart02
  · exact chart03
  · exact chart04
  · exact chart05
  · exact chart06
  · exact chart07
  · exact chart08
  · exact chart09
  · exact chart10
  · exact chart11
  · exact chart12
  · exact chart13
  · exact chart14
  · exact chart15

noncomputable section
theorem place {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 9/20) : ∃ i : Fin 16, Contains (strip i) t := by
  have contains (i : Fin 16) :
      Contains (strip i) t ↔ 9*(i.val:ℝ)/320≤t ∧ t≤9*((i.val:ℝ)+1)/320 := by
    simp only [Contains,strip,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one]
  by_contra missing
  have above (k : ℕ) (hk : k<16) : 9*((k:ℝ)+1)/320<t := by
    induction k with
    | zero =>
      by_contra! upper
      apply missing
      refine ⟨0,(contains 0).2 ?_⟩
      norm_num [Fin.val_zero] at upper ⊢
      exact ⟨lo,upper⟩
    | succ k ih =>
      by_contra! upper
      apply missing
      refine ⟨⟨k+1,hk⟩,(contains ⟨k+1,hk⟩).2 ?_⟩
      change 9*((k+1:ℕ):ℝ)/320≤t ∧ t≤9*(((k+1:ℕ):ℝ)+1)/320
      push_cast at upper ⊢
      exact ⟨(ih (by omega)).le,upper⟩
  have impossible:=above 15 (by decide)
  norm_num at impossible
  exact (not_lt_of_ge hi) impossible

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Sharp
