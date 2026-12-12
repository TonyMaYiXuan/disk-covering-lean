module

public import DiskCovering.N12.Lower.Classification.Completeness
public import DiskCovering.N12.Lower.Classification.LowerWitnessData

@[expose] public section

/-! Explicit small-family lower witnesses for the subtraction in the
root-face recurrence.  These tables need only contain enough distinct
legal disks; no search-completeness assertion is used. -/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.N12.Lower.Energy.Inputs.Metric DiskCovering.N12.Lower.Energy.Metric

def smallWitnessTable : ℕ → ℕ → List CatalogEntry
  | 3,0 => smallWitness3_0
  | 4,0 => smallWitness4_0
  | 5,0 => smallWitness5_0
  | 6,0 => smallWitness6_0
  | 7,0 => smallWitness7_0
  | 8,0 => smallWitness8_0
  | 9,0 => smallWitness9_0
  | 10,0 => smallWitness10_0
  | 11,0 => smallWitness11_0
  | 3,1 => smallWitness3_1
  | 4,1 => smallWitness4_1
  | 5,1 => smallWitness5_1
  | 6,1 => smallWitness6_1
  | 7,1 => smallWitness7_1
  | 8,1 => smallWitness8_1
  | 9,1 => smallWitness9_1
  | 10,1 => smallWitness10_1
  | 3,2 => smallWitness3_2
  | 4,2 => smallWitness4_2
  | 5,2 => smallWitness5_2
  | 6,2 => smallWitness6_2
  | 7,2 => smallWitness7_2
  | 8,2 => smallWitness8_2
  | 9,2 => smallWitness9_2
  | _,_ => []

theorem smallWitnessTable_checked {B I : ℕ}
    (hB : 3 ≤ B) (hI : I ≤ 2) (hN : B+I ≤ 11) :
    (smallWitnessTable B I).all (fun e => orbitLegalCheck B I e.faces) = true ∧
      disjointOrbitCheck B I (smallWitnessTable B I) = true ∧
      orbitTotal B I (smallWitnessTable B I) = rootedCount B I := by
  -- Select the family before matching proof types. Trying unrelated actual
  -- tables can force whnf to unfold their complete orbit computations.
  interval_cases I
  · have hBhi : B ≤ 11 := by omega
    interval_cases B <;> dsimp only [smallWitnessTable]
    · exact ⟨smallWitness3_0_legal,smallWitness3_0_disjoint,smallWitness3_0_count⟩
    · exact ⟨smallWitness4_0_legal,smallWitness4_0_disjoint,smallWitness4_0_count⟩
    · exact ⟨smallWitness5_0_legal,smallWitness5_0_disjoint,smallWitness5_0_count⟩
    · exact ⟨smallWitness6_0_legal,smallWitness6_0_disjoint,smallWitness6_0_count⟩
    · exact ⟨smallWitness7_0_legal,smallWitness7_0_disjoint,smallWitness7_0_count⟩
    · exact ⟨smallWitness8_0_legal,smallWitness8_0_disjoint,smallWitness8_0_count⟩
    · exact ⟨smallWitness9_0_legal,smallWitness9_0_disjoint,smallWitness9_0_count⟩
    · exact ⟨smallWitness10_0_legal,smallWitness10_0_disjoint,smallWitness10_0_count⟩
    · exact ⟨smallWitness11_0_legal,smallWitness11_0_disjoint,smallWitness11_0_count⟩
  · have hBhi : B ≤ 10 := by omega
    interval_cases B <;> dsimp only [smallWitnessTable]
    · exact ⟨smallWitness3_1_legal,smallWitness3_1_disjoint,smallWitness3_1_count⟩
    · exact ⟨smallWitness4_1_legal,smallWitness4_1_disjoint,smallWitness4_1_count⟩
    · exact ⟨smallWitness5_1_legal,smallWitness5_1_disjoint,smallWitness5_1_count⟩
    · exact ⟨smallWitness6_1_legal,smallWitness6_1_disjoint,smallWitness6_1_count⟩
    · exact ⟨smallWitness7_1_legal,smallWitness7_1_disjoint,smallWitness7_1_count⟩
    · exact ⟨smallWitness8_1_legal,smallWitness8_1_disjoint,smallWitness8_1_count⟩
    · exact ⟨smallWitness9_1_legal,smallWitness9_1_disjoint,smallWitness9_1_count⟩
    · exact ⟨smallWitness10_1_legal,smallWitness10_1_disjoint,smallWitness10_1_count⟩
  · have hBhi : B ≤ 9 := by omega
    interval_cases B <;> dsimp only [smallWitnessTable]
    · exact ⟨smallWitness3_2_legal,smallWitness3_2_disjoint,smallWitness3_2_count⟩
    · exact ⟨smallWitness4_2_legal,smallWitness4_2_disjoint,smallWitness4_2_count⟩
    · exact ⟨smallWitness5_2_legal,smallWitness5_2_disjoint,smallWitness5_2_count⟩
    · exact ⟨smallWitness6_2_legal,smallWitness6_2_disjoint,smallWitness6_2_count⟩
    · exact ⟨smallWitness7_2_legal,smallWitness7_2_disjoint,smallWitness7_2_count⟩
    · exact ⟨smallWitness8_2_legal,smallWitness8_2_disjoint,smallWitness8_2_count⟩
    · exact ⟨smallWitness9_2_legal,smallWitness9_2_disjoint,smallWitness9_2_count⟩

/-- These are exactly the small factors needed in the forbidden-edge term
when the parent has at most three interior sites and twelve total sites. -/
theorem small_lower {B I : ℕ} (hI : I ≤ 2) (hN : B+I ≤ 11) :
    rootedCount B I ≤ Fintype.card (CountedState B I) :=
  small_lower_of_checks smallWitnessTable smallWitnessTable_checked hI hN

/-- The actual small-family witnesses instantiate the structural counting
theorem. The unrestricted census retains its original finite providers. -/
theorem bounded_card_upper {B I : ℕ} (hI : I ≤ 3) (hN : B+I ≤ 12) :
    Fintype.card (CountedState B I) ≤ rootedCount B I :=
  bounded_card_upper_of_small_lower small_lower hI hN


end DiskCovering.N12.Lower.Classification

