module

public import DiskCovering.N20.Lower.Classification.CoreEnumeration
meta import DiskCovering.N20.Lower.Classification.CoreEnumeration

@[expose] public section

/-!
The 36 complete core face tables.  The checker regenerates every labelled
polygon and every deep-star neighbor/gap presentation before testing orbit
coverage.  Counts are secondary consequences; acceptance compares all faces.

The five-branch restriction remains a continuous geometric obligation.
This file proves completeness within each stated full presentation family.
-/

namespace DiskCovering.N20.Lower.Classification.CoreData

open DiskCovering.N20.Lower.Classification.CoreEnumeration

def ofRows (rows : List (ℕ × ℕ × ℕ)) : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex :=
  (rows.map fun row => triangle row.1 row.2.1 row.2.2).toFinset

def branch0 : Catalogue where
  boundary := 12
  circle := 8
  deep := false
  minimumGuards := 6
  representatives := [
    ofRows [(0,1,2), (0,2,3), (0,3,4), (0,4,5), (0,5,6), (0,6,7)],
    ofRows [(0,1,2), (0,2,3), (0,3,4), (0,4,5), (0,5,7), (5,6,7)],
    ofRows [(0,1,2), (0,2,3), (0,3,4), (0,4,6), (0,6,7), (4,5,6)],
    ofRows [(0,1,2), (0,2,3), (0,3,4), (0,4,7), (4,5,6), (4,6,7)],
    ofRows [(0,1,2), (0,2,3), (0,3,4), (0,4,7), (4,5,7), (5,6,7)],
    ofRows [(0,1,2), (0,2,3), (0,3,5), (0,5,6), (0,6,7), (3,4,5)],
    ofRows [(0,1,2), (0,2,3), (0,3,5), (0,5,7), (3,4,5), (5,6,7)],
    ofRows [(0,1,2), (0,2,3), (0,3,6), (0,6,7), (3,4,6), (4,5,6)],
    ofRows [(0,1,2), (0,2,3), (0,3,7), (3,4,5), (3,5,7), (5,6,7)],
    ofRows [(0,1,2), (0,2,3), (0,3,7), (3,4,6), (3,6,7), (4,5,6)],
    ofRows [(0,1,2), (0,2,3), (0,3,7), (3,4,7), (4,5,6), (4,6,7)],
    ofRows [(0,1,2), (0,2,4), (0,4,6), (0,6,7), (2,3,4), (4,5,6)]
  ]

def branch1 : Catalogue where
  boundary := 12
  circle := 7
  deep := true
  minimumGuards := 7
  representatives := [
    ofRows [(0,1,2), (0,2,3), (0,3,4), (0,4,7), (0,6,7), (4,5,7), (5,6,7)],
    ofRows [(0,1,2), (0,2,3), (0,3,6), (3,4,7), (3,6,7), (4,5,7), (5,6,7)],
    ofRows [(0,1,2), (0,2,3), (0,3,7), (0,5,6), (0,5,7), (3,4,7), (4,5,7)],
    ofRows [(0,1,2), (0,2,3), (0,3,7), (0,6,7), (3,4,5), (3,5,7), (5,6,7)],
    ofRows [(0,1,2), (0,2,3), (0,3,7), (0,6,7), (3,4,7), (4,5,6), (4,6,7)],
    ofRows [(0,1,2), (0,2,3), (0,3,7), (0,6,7), (3,4,7), (4,5,7), (5,6,7)],
    ofRows [(0,1,2), (0,2,4), (0,4,7), (0,6,7), (2,3,4), (4,5,7), (5,6,7)],
    ofRows [(0,1,2), (0,2,7), (0,5,6), (0,5,7), (2,3,4), (2,4,7), (4,5,7)],
    ofRows [(0,1,2), (0,2,7), (0,5,6), (0,5,7), (2,3,7), (3,4,7), (4,5,7)],
    ofRows [(0,1,2), (0,2,7), (0,6,7), (2,3,7), (3,4,5), (3,5,7), (5,6,7)],
    ofRows [(0,1,2), (0,2,7), (0,6,7), (2,3,7), (3,4,7), (4,5,7), (5,6,7)],
    ofRows [(0,1,7), (0,6,7), (1,2,7), (2,3,7), (3,4,7), (4,5,7), (5,6,7)]
  ]

def branch2 : Catalogue where
  boundary := 13
  circle := 7
  deep := false
  minimumGuards := 5
  representatives := [
    ofRows [(0,1,2), (0,2,3), (0,3,4), (0,4,5), (0,5,6)],
    ofRows [(0,1,2), (0,2,3), (0,3,4), (0,4,6), (4,5,6)],
    ofRows [(0,1,2), (0,2,3), (0,3,5), (0,5,6), (3,4,5)],
    ofRows [(0,1,2), (0,2,3), (0,3,6), (3,4,6), (4,5,6)]
  ]

def branch3 : Catalogue where
  boundary := 13
  circle := 6
  deep := true
  minimumGuards := 6
  representatives := [
    ofRows [(0,1,2), (0,2,3), (0,3,6), (0,5,6), (3,4,6), (4,5,6)],
    ofRows [(0,1,2), (0,2,6), (0,4,5), (0,4,6), (2,3,6), (3,4,6)],
    ofRows [(0,1,2), (0,2,6), (0,5,6), (2,3,6), (3,4,5), (3,5,6)],
    ofRows [(0,1,2), (0,2,6), (0,5,6), (2,3,6), (3,4,6), (4,5,6)],
    ofRows [(0,1,6), (0,5,6), (1,2,6), (2,3,6), (3,4,6), (4,5,6)]
  ]

def branch4 : Catalogue where
  boundary := 14
  circle := 6
  deep := false
  minimumGuards := 5
  representatives := [
    ofRows [(0,1,2), (0,2,3), (0,3,4), (0,4,5)],
    ofRows [(0,1,2), (0,2,3), (0,3,5), (3,4,5)],
    ofRows [(0,1,2), (0,2,4), (0,4,5), (2,3,4)]
  ]

def actual (i : Fin 5) : Catalogue :=
  ![branch0,branch1,branch2,branch3,branch4] i

/-- Directed witnesses for the complete labelled core family. -/
def bindingCodes : Fin 5 → List Nat := ![
  [0,16,32,48,64,80,96,106,112,26,128,144,160,79,33,134,176,40,143,113,107,102,86,44,180,139,138,45,5,85,37,117,111,21,101,69,53,74,133,165,149,31,17,150,135,72,167,97,118,87,103,7,39,23,71,55,65,49,166,73,142,41,24,158,8,25,78,129,161,145,27,54,38,70,22,6,30,110,132,100,84,148,116,164,75,52,36,68,20,4,3,46,83,104,126,35,179,115,109,42,178,141,136,47,19,137,99,88,105,67,51,140,43,76,131,163,147,29,28,108,130,98,82,146,114,162,77,50,34,66,18,2],
  [0,14,28,42,56,70,84,88,33,19,5,61,47,75,29,48,98,99,112,38,107,117,53,64,126,69,131,140,21,7,49,35,63,77,15,6,26,9,46,4,18,60,32,74,40,86,31,105,100,115,51,17,44,2,16,58,30,72,3,87,59,45,73,66,104,128,67,50,129,41,114,142,1,20,85,8,27,57,43,71,62,34,76,68,106,130,65,52,127,39,116,141,12,54,82,95,36,119,55,138,147,23,37,79,24,11,10,80,94,118,149,25,81,22,13,78,148,83,146,154],
  [0,14,28,22,42,29,34,38,39,5,33,19,47,27,15,48,35,7,21,43,23,20,6,26,32,46,18,4,3,40,31,36,41,17,37,45,25,24,30,44,16,2],
  [0,5,12,17,24,36,7,4,15,2,3,26,14,38,1,6,25,16,37,10,18,43,9,8,44,11,42,48],
  [0,12,24,5,17,13,6,16,4,3,26,15,14,2]]

attribute [irreducible] bindingCodes

theorem actual_check (i : Fin 5) : check (actual i) (bindingCodes i) = true := by
  revert i; native_decide

theorem circle_cases (i : Fin 5) :
    (actual i).circle = 6 ∨ (actual i).circle = 7 ∨ (actual i).circle = 8 := by
  fin_cases i <;> decide

theorem actual_representative_count :
    (List.ofFn fun i : Fin 5 => (actual i).representatives.length) = [12,12,4,5,3] := by
  native_decide

theorem actual_labelled_count :
    (List.ofFn fun i : Fin 5 => (cores (actual i).circle (actual i).deep).card) =
      [132,120,42,28,14] := by
  native_decide

/-- Every face of every honest presentation is carried to one of the
actual representatives by a single dihedral relabeling. -/
theorem complete (i : Fin 5) {F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex}
    (hF : CorePresentation (actual i).circle (actual i).deep F) :
    (∀ f ∈ F, f.card = 3 ∧ ∀ v ∈ f,
      v < (actual i).circle + if (actual i).deep then 1 else 0) ∧
    ∃ G ∈ (actual i).representatives,
      ∃ shift : Fin (actual i).circle, ∃ reflected : Bool,
        mapComplex (actual i).circle shift.val reflected F = G :=
  DiskCovering.N20.Lower.Classification.CoreEnumeration.sound (actual_check i) hF

/-- The representatives themselves are realized by full combinatorial
presentations; no unattested representative is admitted as a table row. -/
theorem representative_presentation (i : Fin 5) {G : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex}
    (hG : G ∈ (actual i).representatives) :
    CorePresentation (actual i).circle (actual i).deep G := by
  have hc := actual_check i
  unfold check at hc
  have hright := (Bool.and_eq_true_iff.mp hc).2
  have hrows := (Bool.and_eq_true_iff.mp hright).1
  exact cores_sound (of_decide_eq_true (List.all_eq_true.mp hrows G hG))

end DiskCovering.N20.Lower.Classification.CoreData
