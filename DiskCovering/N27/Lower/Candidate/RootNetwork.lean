module

public import DiskCovering.N27.Lower.Candidate.Network
public import DiskCovering.N27.Upper.ContactOrbits
public import DiskCovering.N27.Root.Radius

@[expose] public section

/-! The abstract 93-rod network is realized by the same actual eight-variable
root used for the covering.  The face map below is checked against the actual
37-face upper mesh, including the corner permutations.  No independently
rounded point or independently chosen face witness is used. -/
namespace DiskCovering.N27.Candidate
open scoped BigOperators

def upperFace : Face → Fin 37 := ![1, 2, 3, 4, 7, 8, 10, 11, 12, 15, 16, 18, 19, 20, 23, 25, 26, 28, 30, 32, 35]

def upperCorner : Face → Fin 3 → Fin 3 := ![
  ![0, 2, 1],
  ![0, 2, 1],
  ![0, 1, 2],
  ![0, 2, 1],
  ![0, 2, 1],
  ![0, 1, 2],
  ![0, 2, 1],
  ![0, 1, 2],
  ![0, 2, 1],
  ![0, 2, 1],
  ![0, 1, 2],
  ![0, 2, 1],
  ![0, 1, 2],
  ![0, 2, 1],
  ![0, 1, 2],
  ![0, 2, 1],
  ![0, 1, 2],
  ![0, 2, 1],
  ![0, 2, 1],
  ![0, 1, 2],
  ![0, 1, 2]]

theorem upper_face_binding (f : Face) (j : Fin 3) :
    Upper.centerIndices (upperFace f) (upperCorner f j) = faceCorner f j := by
  revert f j
  decide

noncomputable section

def rootRealization (z : Root.Vector) : Realization where
  anchors := Upper.anchorsAt z
  centers := centersAt z
  witnesses := fun f => Upper.witnessesAt z (upperFace f)

theorem root_face_tight {z : Root.Vector} (hz : Root.IsRoot z)
    (f : Face) (j : Fin 3) :
    sqDist ((rootRealization z).witnesses f)
      ((rootRealization z).centers (faceCorner f j)) = (radiusAt z)^2 := by
  change sqDist (Upper.witnessesAt z (upperFace f))
    (centersAt z (faceCorner f j)) = (radiusAt z)^2
  rw [← upper_face_binding f j, Upper.witnessesAt, centersAt, Configuration.sqDist_toPlane]
  change Upper.weightedDist (Upper.weightedWitnesses z (upperFace f))
    (Configuration.weightedCenters z (Upper.centerIndices (upperFace f) (upperCorner f j))) =
    (z 4)^2
  fin_cases f <;> dsimp only
  · exact Upper.active_contacts_1 hz (upperCorner 0 j)
  · exact Upper.active_contacts_2 hz (upperCorner 1 j)
  · exact Upper.active_contacts_3 hz (upperCorner 2 j)
  · exact Upper.active_contacts_4 hz (upperCorner 3 j)
  · exact Upper.active_contacts_7 hz (upperCorner 4 j)
  · exact Upper.active_contacts_8 hz (upperCorner 5 j)
  · exact Upper.active_contacts_10 hz (upperCorner 6 j)
  · exact Upper.active_contacts_11 hz (upperCorner 7 j)
  · exact Upper.active_contacts_12 hz (upperCorner 8 j)
  · exact Upper.active_contacts_15 hz (upperCorner 9 j)
  · exact Upper.active_contacts_16 hz (upperCorner 10 j)
  · exact Upper.active_contacts_18 hz (upperCorner 11 j)
  · exact Upper.active_contacts_19 hz (upperCorner 12 j)
  · exact Upper.active_contacts_20 hz (upperCorner 13 j)
  · exact Upper.active_contacts_23 hz (upperCorner 14 j)
  · exact Upper.active_contacts_25 hz (upperCorner 15 j)
  · exact Upper.active_contacts_26 hz (upperCorner 16 j)
  · exact Upper.active_contacts_28 hz (upperCorner 17 j)
  · exact Upper.active_contacts_30 hz (upperCorner 18 j)
  · exact Upper.active_contacts_32 hz (upperCorner 19 j)
  · exact Upper.active_contacts_35 hz (upperCorner 20 j)

theorem root_boundary_tight {z : Root.Vector} (hz : Root.IsRoot z) (i : Anchor) :
    sqDist ((rootRealization z).anchors i)
      ((rootRealization z).centers (owner i)) = (radiusAt z)^2 ∧
    sqDist ((rootRealization z).anchors i)
      ((rootRealization z).centers (owner (nextOwner i))) = (radiusAt z)^2 := by
  exact ⟨Upper.boundary_contacts_left hz i, Upper.boundary_contacts_right hz i⟩

theorem root_rods_tight {z : Root.Vector} (hz : Root.IsRoot z) (e : Rod) :
    sqDist ((rootRealization z).position (endpoints e).1)
      ((rootRealization z).position (endpoints e).2) = (radiusAt z)^2 := by
  rcases e with ⟨i,j⟩ | ⟨f,j⟩
  · fin_cases j
    · exact (root_boundary_tight hz i).1
    · exact (root_boundary_tight hz i).2
  · exact root_face_tight hz f j

theorem root_admissible {z : Root.Vector} (hz : Root.IsRoot z) :
    (rootRealization z).Admissible (radiusAt z) := by
  constructor
  · intro i
    exact ⟨(root_boundary_tight hz i).1.le, (root_boundary_tight hz i).2.le⟩
  · intro f j
    exact (root_face_tight hz f j).le

theorem root_energy {z : Root.Vector} (hz : Root.IsRoot z)
    (w : Rod → ℝ) (hnorm : ∑ e, w e = 1) :
    (rootRealization z).energy w = (radiusAt z)^2 := by
  unfold Realization.energy weightedEnergy
  simp_rw [root_rods_tight hz]
  rw [← Finset.sum_mul, hnorm, one_mul]

theorem exact_root_rods_tight (e : Rod) :
    sqDist ((rootRealization Root.exactRoot).position (endpoints e).1)
      ((rootRealization Root.exactRoot).position (endpoints e).2) = radius^2 := by
  rw [radius_eq_exactRoot]
  exact root_rods_tight Root.exactRoot_isRoot e

theorem exact_root_energy (w : Rod → ℝ) (hnorm : ∑ e, w e = 1) :
    (rootRealization Root.exactRoot).energy w = radius^2 := by
  rw [radius_eq_exactRoot]
  exact root_energy Root.exactRoot_isRoot w hnorm



end
end DiskCovering.N27.Candidate
