module

public import DiskCovering.N12.Lower.Classification.CardinalityUpper
public import DiskCovering.N12.Lower.Classification.OrbitLegal
public import DiskCovering.N12.Lower.Classification.CensusInterface

@[expose] public section

/-! The complete finite-count argument, independent of evaluating its
actual witness tables.  Every supplied premise is discharged by the original
finite providers in `LowerWitnesses` and `Complete`. -/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.N12.Lower.Energy.Metric DiskCovering.N12.Lower.Energy.Inputs.Metric

theorem small_lower_of_checks
    (table : ℕ → ℕ → List CatalogEntry)
    (checked : ∀ {B I : ℕ}, 3 ≤ B → I ≤ 2 → B+I ≤ 11 →
      (table B I).all (fun e => orbitLegalCheck B I e.faces) = true ∧
      disjointOrbitCheck B I (table B I) = true ∧
      orbitTotal B I (table B I) = rootedCount B I)
    {B I : ℕ} (hI : I ≤ 2) (hN : B+I ≤ 11) :
    rootedCount B I ≤ Fintype.card (CountedState B I) := by
  by_cases hB : B ≤ 2
  · exact (CountedState.card_base hB).ge
  · have hB' : 3 ≤ B := by omega
    obtain ⟨hl,hd,hc⟩ := checked hB' hI hN
    have h := orbit_table_lower (table B I) hd
      (fun z hz => allOrbitCodes_legal hl hz)
    simpa only [hc] using h


/-- All six original families are exhaustive once their actual finite gates
and the independent small-family lower witnesses are accepted. -/
theorem six_family_complete_of_checks
    (smallLower : ∀ {B I : ℕ}, I ≤ 2 → B+I ≤ 11 →
      rootedCount B I ≤ Fintype.card (CountedState B I))
    (legal : ∀ f : Family, (familyTable f).all
      (fun e => orbitLegalCheck f.boundary f.interior e.faces) = true)
    (disjoint : ∀ f : Family,
      disjointOrbitCheck f.boundary f.interior (familyTable f) = true)
    (count : ∀ f : Family, orbitTotal f.boundary f.interior (familyTable f) =
      rootedCount f.boundary f.interior) : Classification.CensusGoal := by
  intro f fs hf
  apply table_complete_of_card_upper
    (by have h := f.boundary_ge_nine; omega)
    (familyTable f) (disjoint f)
    (fun c hc => allOrbitCodes_legal (legal f) hc)
    (count f) _ hf
  exact bounded_card_upper_of_small_lower smallLower (by cases f <;> decide) f.within_twelve

end DiskCovering.N12.Lower.Classification
