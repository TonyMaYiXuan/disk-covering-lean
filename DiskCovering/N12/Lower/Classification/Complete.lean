module

public import DiskCovering.N12.Lower.Classification.LowerWitnesses
public import DiskCovering.N12.Lower.Classification.OrbitLegalityChecks
public import DiskCovering.N12.Lower.Classification.OrbitCertificates
public import DiskCovering.N12.Lower.Classification.CensusInterface

@[expose] public section

/-!
# Exhaustiveness of the six actual topology tables

The upper bound counts actual legal face systems by deleting their root
face.  The two boundary children and the forbidden-edge gluing map have
proved reconstruction inverses; no enumeration-completeness hypothesis
enters that bound.  The literal orbit lists supply distinct legal states
attaining it.  Equality of these finite cardinalities therefore puts every
legal disk into an actual table orbit.

The 24 small-family tables used in the subtraction term are only witnesses
for lower bounds.  Their discovery procedure is not assumed exhaustive.
-/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.N12.Lower.Classification.OrbitCertificates (catalog10_1_count_matches catalog10_1_disjoint catalog10_2_count_matches catalog10_2_disjoint catalog11_1_count_matches catalog11_1_disjoint catalog9_1_count_matches catalog9_1_disjoint catalog9_2_count_matches catalog9_2_disjoint catalog9_3_count_matches catalog9_3_disjoint)
open DiskCovering.N12.Lower.Energy.Metric DiskCovering.N12.Lower.Energy.Inputs.Metric

theorem familyTable_orbits_legal (f : Family) :
    (familyTable f).all
      (fun e => orbitLegalCheck f.boundary f.interior e.faces) = true := by
  cases f <;> dsimp only [familyTable, Family.boundary, Family.interior]
  · exact catalog9_1_orbit_legal
  · exact catalog9_2_orbit_legal
  · exact catalog9_3_orbit_legal
  · exact catalog10_1_orbit_legal
  · exact catalog10_2_orbit_legal
  · exact catalog11_1_orbit_legal

theorem familyTable_orbits_disjoint (f : Family) :
    disjointOrbitCheck f.boundary f.interior (familyTable f) = true := by
  cases f <;> dsimp only [familyTable, Family.boundary, Family.interior]
  · exact catalog9_1_disjoint
  · exact catalog9_2_disjoint
  · exact catalog9_3_disjoint
  · exact catalog10_1_disjoint
  · exact catalog10_2_disjoint
  · exact catalog11_1_disjoint

theorem familyTable_count_matches (f : Family) :
    orbitTotal f.boundary f.interior (familyTable f) =
      rootedCount f.boundary f.interior := by
  cases f <;> dsimp only [familyTable, Family.boundary, Family.interior]
  · exact catalog9_1_count_matches
  · exact catalog9_2_count_matches
  · exact catalog9_3_count_matches
  · exact catalog10_1_count_matches
  · exact catalog10_2_count_matches
  · exact catalog11_1_count_matches

/-- Unconditional completeness of the original six tables, including all
boundary dihedral actions and actual interior-label permutations. -/
theorem six_family_complete : Classification.CensusGoal :=
  six_family_complete_of_checks small_lower familyTable_orbits_legal
    familyTable_orbits_disjoint familyTable_count_matches

end DiskCovering.N12.Lower.Classification
