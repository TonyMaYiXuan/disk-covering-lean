module

public import DiskCovering.N27.Upper.Contacts

@[expose] public section

namespace DiskCovering.N27.Upper
noncomputable section
open Configuration Chart

theorem G_as_unit (z : Root.Vector) : G z = (1-F z)/2+(unit (z 1)).1 := rfl

theorem H_as_unit (z : Root.Vector) : H z = (F z-1)/2+(unit (z 1)).2 := rfl

def pWitness (z : Root.Vector) : Point := (z 4*(P z).1,z 4*(P z).2)

theorem pWitness_contact19 (z : Root.Vector) :
    weightedDist (pWitness z) (weightedCenters z 19) = (z 4)^2 := by
  calc
    _ = (z 4)^2*weightedNorm (unit (z 2)) := by
      simp only [pWitness,weightedCenters,P,j,weightedDist,weightedNorm,weightedDot,
        Matrix.cons_val]
      ring
    _ = _ := by rw [unit_norm]; ring

theorem pWitness_contact18 {z : Root.Vector} (hz : Root.IsRoot z) :
    weightedDist (pWitness z) (weightedCenters z 18) = (z 4)^2 := by
  have hf : f1 z = 0 := hz.levels_zero 0
  calc
    _ = (z 4)^2*(weightedNorm (unit (z 2))+f1 z) := by
      simp only [pWitness,weightedCenters,P,g,h,f1,weightedDist,weightedNorm,weightedDot,
        Matrix.cons_val]
      ring
    _ = _ := by rw [unit_norm,hf]; ring

theorem pWitness_contact0 {z : Root.Vector} (hz : Root.IsRoot z) :
    weightedDist (pWitness z) (weightedCenters z 0) = (z 4)^2 := by
  have hf : f2 z = 0 := hz.levels_zero 1
  calc
    _ = f2 z+(z 4)^2*weightedNorm (unit (z 3)) := by
      simp only [pWitness,weightedCenters,a,b,f2,weightedDist,weightedNorm,weightedDot,
        Matrix.cons_val]
      ring
    _ = _ := by rw [unit_norm,hf]; ring

theorem representative0_contact0 {z : Root.Vector} (hz : Root.IsRoot z) :
    weightedDist (representativeWitness z 0) (weightedCenters z 0) = (z 4)^2 := by
  calc
    _ = weightedDist (pWitness z) (weightedCenters z 18) := by
      simp only [representativeWitness,weightedCenters,pWitness,weightedDist,
        Matrix.cons_val]
      ring
    _ = _ := pWitness_contact18 hz

theorem representative0_contact18 {z : Root.Vector} (hz : Root.IsRoot z) :
    weightedDist (representativeWitness z 0) (weightedCenters z 18) = (z 4)^2 := by
  calc
    _ = weightedDist (pWitness z) (weightedCenters z 0) := by
      simp only [representativeWitness,weightedCenters,pWitness,weightedDist,
        Matrix.cons_val]
      ring
    _ = _ := pWitness_contact0 hz

theorem representative0_contact14 {z : Root.Vector} (hz : Root.IsRoot z) :
    weightedDist (representativeWitness z 0) (weightedCenters z 14) = (z 4)^2 := by
  calc
    _ = weightedDist (q14 z) (c0 z) := by
      rw [q14_coordinates]
      simp only [representativeWitness,weightedCenters,c0,c,d,g,h,P,weightedDist,
        Matrix.cons_val]
      ring
    _ = _ := q14_contact0 hz

theorem q14_contact14 {z : Root.Vector} (hz : Root.IsRoot z) :
    weightedDist (q14 z) (weightedCenters z 14) = (z 4)^2 := by
  calc
    _ = weightedDist (pWitness z) (weightedCenters z 18) := by
      rw [q14_coordinates]
      simp only [weightedCenters,pWitness,c,d,g,h,P,weightedDist,
        Matrix.cons_val]
      ring
    _ = _ := pWitness_contact18 hz

/-- The remaining inner isosceles contact is a rational identity in u. -/
theorem FJ_circle (z : Root.Vector) :
    (J z-1+F z/2)^2+3*(F z/2)^2 = 1 := by
  have hn := ne_of_gt (D_pos z)
  unfold J F
  field_simp [hn]
  dsimp [D]
  ring

theorem representative2_contact3 (z : Root.Vector) :
    weightedDist (representativeWitness z 2) (weightedCenters z 3) = (z 4)^2 := by
  simp only [representativeWitness,weightedCenters,weightedDist,
    Matrix.cons_val]
  ring

theorem representative2_contact20 (z : Root.Vector) :
    weightedDist (representativeWitness z 2) (weightedCenters z 20) = (z 4)^2 := by
  calc
    _ = (z 4)^2*weightedNorm (unit (z 1)) := by
      simp only [representativeWitness,weightedCenters,e,f,g,h,outer,G_as_unit,H_as_unit,
        weightedDist,weightedNorm,weightedDot,
        Matrix.cons_val]
      ring
    _ = _ := by rw [unit_norm]; ring

theorem representative2_contact21 (z : Root.Vector) :
    weightedDist (representativeWitness z 2) (weightedCenters z 21) = (z 4)^2 := by
  calc
    _ = (z 4)^2*weightedNorm (unit (z 1)) := by
      simp only [representativeWitness,weightedCenters,e,f,g,h,outer,G_as_unit,H_as_unit,
        weightedDist,weightedNorm,weightedDot,
        Matrix.cons_val]
      ring
    _ = _ := by rw [unit_norm]; ring

theorem representative3_contact15 (z : Root.Vector) :
    weightedDist (representativeWitness z 3) (weightedCenters z 15) = (z 4)^2 := by
  calc
    _ = (z 4)^2*((J z-1+F z/2)^2+3*(F z/2)^2) := by
      simp only [representativeWitness,weightedCenters,j,f,weightedDist,
        Matrix.cons_val]
      ring
    _ = _ := by rw [FJ_circle]; ring

theorem representative3_contact16 (z : Root.Vector) :
    weightedDist (representativeWitness z 3) (weightedCenters z 16) = (z 4)^2 := by
  calc
    _ = (z 4)^2*((J z-1+F z/2)^2+3*(F z/2)^2) := by
      simp only [representativeWitness,weightedCenters,j,f,weightedDist,
        Matrix.cons_val]
      ring
    _ = _ := by rw [FJ_circle]; ring

theorem representative3_contact19 (z : Root.Vector) :
    weightedDist (representativeWitness z 3) (weightedCenters z 19) = (z 4)^2 := by
  simp only [representativeWitness,weightedCenters,weightedDist,
    Matrix.cons_val]
  ring

theorem representative4_contact15 (z : Root.Vector) :
    weightedDist (representativeWitness z 4) (weightedCenters z 15) = (z 4)^2 := by
  simp only [representativeWitness,weightedCenters,weightedDist,
    Matrix.cons_val]
  ring

theorem representative4_contact18 (z : Root.Vector) :
    weightedDist (representativeWitness z 4) (weightedCenters z 18) = (z 4)^2 := by
  calc
    _ = (z 4)^2*weightedNorm (unit (z 1)) := by
      simp only [representativeWitness,weightedCenters,e,f,g,h,outer,G_as_unit,H_as_unit,
        weightedDist,weightedNorm,weightedDot,
        Matrix.cons_val]
      ring
    _ = _ := by rw [unit_norm]; ring

theorem representative4_contact26 (z : Root.Vector) :
    weightedDist (representativeWitness z 4) (weightedCenters z 26) = (z 4)^2 := by
  calc
    _ = (z 4)^2*weightedNorm (unit (z 1)) := by
      simp only [representativeWitness,weightedCenters,e,f,g,h,outer,G_as_unit,H_as_unit,
        weightedDist,weightedNorm,weightedDot,
        Matrix.cons_val]
      ring
    _ = _ := by rw [unit_norm]; ring

theorem representative_contacts {z : Root.Vector} (hz : Root.IsRoot z)
(k : Fin 5) (j : Fin 3) :
    weightedDist (representativeWitness z k) (weightedCenters z (representativeIndices k j)) = (z 4)^2 := by
  fin_cases k <;> fin_cases j
  · exact representative0_contact0 hz
  · exact representative0_contact14 hz
  · exact representative0_contact18 hz
  · exact pWitness_contact0 hz
  · exact pWitness_contact18 hz
  · exact pWitness_contact19 z
  · exact representative2_contact3 z
  · exact representative2_contact20 z
  · exact representative2_contact21 z
  · exact representative3_contact15 z
  · exact representative3_contact16 z
  · exact representative3_contact19 z
  · exact representative4_contact15 z
  · exact representative4_contact18 z
  · exact representative4_contact26 z

def seedBoundaryIndices : Fin 3 → Fin 2 → Fin 27 := ![![0,1],![0,14],![2,3]]

theorem anchorSeed_unit {z : Root.Vector} (hz : Root.IsRoot z) (k : Fin 3) :
    weightedNorm (anchorSeed z k) = 1 := by
  fin_cases k
  · norm_num [anchorSeed,weightedNorm,weightedDot]
  · exact q14_unit hz
  · exact q2_unit hz

theorem anchorSeed_contacts {z : Root.Vector} (hz : Root.IsRoot z)
    (k : Fin 3) (j : Fin 2) :
    weightedDist (anchorSeed z k) (weightedCenters z (seedBoundaryIndices k j)) = (z 4)^2 := by
  fin_cases k <;> fin_cases j
  · simpa only [anchorSeed, seedBoundaryIndices, weightedCenters, c0,
      Fin.reduceFinMk, Matrix.cons_val, one_mul] using q0_contact z
  · calc
      _ = weightedDist (1,0) (c0 z) := by
        simp only [anchorSeed,seedBoundaryIndices,weightedCenters,c0,weightedDist,
          Fin.reduceFinMk, Matrix.cons_val]
        ring
      _ = _ := q0_contact z
  · simpa only [anchorSeed, seedBoundaryIndices, weightedCenters, c0,
      Fin.reduceFinMk, Matrix.cons_val, one_mul] using q14_contact0 hz
  · simpa only [anchorSeed, seedBoundaryIndices, Fin.reduceFinMk, Matrix.cons_val]
      using q14_contact14 hz
  · simpa only [anchorSeed, seedBoundaryIndices, weightedCenters, c2,
      Fin.reduceFinMk, Matrix.cons_val, one_mul] using q2_contact2 hz
  · simpa only [anchorSeed, seedBoundaryIndices, Fin.reduceFinMk, Matrix.cons_val]
      using q2_contact3 hz

theorem anchors_unit {z : Root.Vector} (hz : Root.IsRoot z) (i : Fin 15) :
    sqNorm (anchorsAt z i) = 1 := by
  rw [anchorsAt,sqNorm_toPlane]
  fin_cases i
  · change weightedNorm (act 0 (anchorSeed z 0)) = 1
    rw [act_norm]
    exact anchorSeed_unit hz 0
  · change weightedNorm (act 3 (anchorSeed z 1)) = 1
    rw [act_norm]
    exact anchorSeed_unit hz 1
  · change weightedNorm (act 0 (anchorSeed z 2)) = 1
    rw [act_norm]
    exact anchorSeed_unit hz 2
  · change weightedNorm (act 4 (anchorSeed z 2)) = 1
    rw [act_norm]
    exact anchorSeed_unit hz 2
  · change weightedNorm (act 1 (anchorSeed z 1)) = 1
    rw [act_norm]
    exact anchorSeed_unit hz 1
  · change weightedNorm (act 1 (anchorSeed z 0)) = 1
    rw [act_norm]
    exact anchorSeed_unit hz 0
  · change weightedNorm (act 4 (anchorSeed z 1)) = 1
    rw [act_norm]
    exact anchorSeed_unit hz 1
  · change weightedNorm (act 1 (anchorSeed z 2)) = 1
    rw [act_norm]
    exact anchorSeed_unit hz 2
  · change weightedNorm (act 5 (anchorSeed z 2)) = 1
    rw [act_norm]
    exact anchorSeed_unit hz 2
  · change weightedNorm (act 2 (anchorSeed z 1)) = 1
    rw [act_norm]
    exact anchorSeed_unit hz 1
  · change weightedNorm (act 2 (anchorSeed z 0)) = 1
    rw [act_norm]
    exact anchorSeed_unit hz 0
  · change weightedNorm (act 5 (anchorSeed z 1)) = 1
    rw [act_norm]
    exact anchorSeed_unit hz 1
  · change weightedNorm (act 2 (anchorSeed z 2)) = 1
    rw [act_norm]
    exact anchorSeed_unit hz 2
  · change weightedNorm (act 3 (anchorSeed z 2)) = 1
    rw [act_norm]
    exact anchorSeed_unit hz 2
  · change weightedNorm (act 0 (anchorSeed z 1)) = 1
    rw [act_norm]
    exact anchorSeed_unit hz 1

theorem boundary_contacts_left {z : Root.Vector} (hz : Root.IsRoot z) (i : Fin 15) :
    sqDist (anchorsAt z i) (centersAt z (boundaryIndex i)) = (z 4)^2 := by
  rw [anchorsAt,centersAt,sqDist_toPlane]
  change weightedDist (weightedAnchors z i) _ = _
  fin_cases i
  · change weightedDist (act 0 (anchorSeed z 0)) (weightedCenters z 0) = _
    have hc : act 0 (weightedCenters z 0) = weightedCenters z 0 := center_action z 0 0
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 0 0
  · change weightedDist (act 3 (anchorSeed z 1)) (weightedCenters z 1) = _
    have hc : act 3 (weightedCenters z 0) = weightedCenters z 1 := center_action z 3 0
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 1 0
  · change weightedDist (act 0 (anchorSeed z 2)) (weightedCenters z 2) = _
    have hc : act 0 (weightedCenters z 2) = weightedCenters z 2 := center_action z 0 2
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 2 0
  · change weightedDist (act 4 (anchorSeed z 2)) (weightedCenters z 3) = _
    have hc : act 4 (weightedCenters z 3) = weightedCenters z 3 := center_action z 4 3
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 2 1
  · change weightedDist (act 1 (anchorSeed z 1)) (weightedCenters z 4) = _
    have hc : act 1 (weightedCenters z 14) = weightedCenters z 4 := center_action z 1 14
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 1 1
  · change weightedDist (act 1 (anchorSeed z 0)) (weightedCenters z 5) = _
    have hc : act 1 (weightedCenters z 0) = weightedCenters z 5 := center_action z 1 0
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 0 0
  · change weightedDist (act 4 (anchorSeed z 1)) (weightedCenters z 6) = _
    have hc : act 4 (weightedCenters z 0) = weightedCenters z 6 := center_action z 4 0
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 1 0
  · change weightedDist (act 1 (anchorSeed z 2)) (weightedCenters z 7) = _
    have hc : act 1 (weightedCenters z 2) = weightedCenters z 7 := center_action z 1 2
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 2 0
  · change weightedDist (act 5 (anchorSeed z 2)) (weightedCenters z 8) = _
    have hc : act 5 (weightedCenters z 3) = weightedCenters z 8 := center_action z 5 3
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 2 1
  · change weightedDist (act 2 (anchorSeed z 1)) (weightedCenters z 9) = _
    have hc : act 2 (weightedCenters z 14) = weightedCenters z 9 := center_action z 2 14
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 1 1
  · change weightedDist (act 2 (anchorSeed z 0)) (weightedCenters z 10) = _
    have hc : act 2 (weightedCenters z 0) = weightedCenters z 10 := center_action z 2 0
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 0 0
  · change weightedDist (act 5 (anchorSeed z 1)) (weightedCenters z 11) = _
    have hc : act 5 (weightedCenters z 0) = weightedCenters z 11 := center_action z 5 0
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 1 0
  · change weightedDist (act 2 (anchorSeed z 2)) (weightedCenters z 12) = _
    have hc : act 2 (weightedCenters z 2) = weightedCenters z 12 := center_action z 2 2
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 2 0
  · change weightedDist (act 3 (anchorSeed z 2)) (weightedCenters z 13) = _
    have hc : act 3 (weightedCenters z 3) = weightedCenters z 13 := center_action z 3 3
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 2 1
  · change weightedDist (act 0 (anchorSeed z 1)) (weightedCenters z 14) = _
    have hc : act 0 (weightedCenters z 14) = weightedCenters z 14 := center_action z 0 14
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 1 1

theorem boundary_contacts_right {z : Root.Vector} (hz : Root.IsRoot z) (i : Fin 15) :
    sqDist (anchorsAt z i) (centersAt z (boundaryIndex (next i))) = (z 4)^2 := by
  rw [anchorsAt,centersAt,sqDist_toPlane]
  change weightedDist (weightedAnchors z i) _ = _
  fin_cases i
  · change weightedDist (act 0 (anchorSeed z 0)) (weightedCenters z 1) = _
    have hc : act 0 (weightedCenters z 1) = weightedCenters z 1 := center_action z 0 1
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 0 1
  · change weightedDist (act 3 (anchorSeed z 1)) (weightedCenters z 2) = _
    have hc : act 3 (weightedCenters z 14) = weightedCenters z 2 := center_action z 3 14
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 1 1
  · change weightedDist (act 0 (anchorSeed z 2)) (weightedCenters z 3) = _
    have hc : act 0 (weightedCenters z 3) = weightedCenters z 3 := center_action z 0 3
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 2 1
  · change weightedDist (act 4 (anchorSeed z 2)) (weightedCenters z 4) = _
    have hc : act 4 (weightedCenters z 2) = weightedCenters z 4 := center_action z 4 2
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 2 0
  · change weightedDist (act 1 (anchorSeed z 1)) (weightedCenters z 5) = _
    have hc : act 1 (weightedCenters z 0) = weightedCenters z 5 := center_action z 1 0
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 1 0
  · change weightedDist (act 1 (anchorSeed z 0)) (weightedCenters z 6) = _
    have hc : act 1 (weightedCenters z 1) = weightedCenters z 6 := center_action z 1 1
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 0 1
  · change weightedDist (act 4 (anchorSeed z 1)) (weightedCenters z 7) = _
    have hc : act 4 (weightedCenters z 14) = weightedCenters z 7 := center_action z 4 14
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 1 1
  · change weightedDist (act 1 (anchorSeed z 2)) (weightedCenters z 8) = _
    have hc : act 1 (weightedCenters z 3) = weightedCenters z 8 := center_action z 1 3
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 2 1
  · change weightedDist (act 5 (anchorSeed z 2)) (weightedCenters z 9) = _
    have hc : act 5 (weightedCenters z 2) = weightedCenters z 9 := center_action z 5 2
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 2 0
  · change weightedDist (act 2 (anchorSeed z 1)) (weightedCenters z 10) = _
    have hc : act 2 (weightedCenters z 0) = weightedCenters z 10 := center_action z 2 0
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 1 0
  · change weightedDist (act 2 (anchorSeed z 0)) (weightedCenters z 11) = _
    have hc : act 2 (weightedCenters z 1) = weightedCenters z 11 := center_action z 2 1
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 0 1
  · change weightedDist (act 5 (anchorSeed z 1)) (weightedCenters z 12) = _
    have hc : act 5 (weightedCenters z 14) = weightedCenters z 12 := center_action z 5 14
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 1 1
  · change weightedDist (act 2 (anchorSeed z 2)) (weightedCenters z 13) = _
    have hc : act 2 (weightedCenters z 3) = weightedCenters z 13 := center_action z 2 3
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 2 1
  · change weightedDist (act 3 (anchorSeed z 2)) (weightedCenters z 14) = _
    have hc : act 3 (weightedCenters z 2) = weightedCenters z 14 := center_action z 3 2
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 2 0
  · change weightedDist (act 0 (anchorSeed z 1)) (weightedCenters z 0) = _
    have hc : act 0 (weightedCenters z 0) = weightedCenters z 0 := center_action z 0 0
    rw [← hc,act_distance]
    exact anchorSeed_contacts hz 1 0

theorem active_contacts_1 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 1) (weightedCenters z (centerIndices 1 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 0 (representativeWitness z 0)) (weightedCenters z 0) = _
    have hc : act 0 (weightedCenters z 0) = weightedCenters z 0 := center_action z 0 0
    rw [← hc,act_distance]
    exact representative_contacts hz 0 0
  · change weightedDist (act 0 (representativeWitness z 0)) (weightedCenters z 18) = _
    have hc : act 0 (weightedCenters z 18) = weightedCenters z 18 := center_action z 0 18
    rw [← hc,act_distance]
    exact representative_contacts hz 0 2
  · change weightedDist (act 0 (representativeWitness z 0)) (weightedCenters z 14) = _
    have hc : act 0 (weightedCenters z 14) = weightedCenters z 14 := center_action z 0 14
    rw [← hc,act_distance]
    exact representative_contacts hz 0 1

theorem active_contacts_2 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 2) (weightedCenters z (centerIndices 2 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 0 (representativeWitness z 1)) (weightedCenters z 0) = _
    have hc : act 0 (weightedCenters z 0) = weightedCenters z 0 := center_action z 0 0
    rw [← hc,act_distance]
    exact representative_contacts hz 1 0
  · change weightedDist (act 0 (representativeWitness z 1)) (weightedCenters z 19) = _
    have hc : act 0 (weightedCenters z 19) = weightedCenters z 19 := center_action z 0 19
    rw [← hc,act_distance]
    exact representative_contacts hz 1 2
  · change weightedDist (act 0 (representativeWitness z 1)) (weightedCenters z 18) = _
    have hc : act 0 (weightedCenters z 18) = weightedCenters z 18 := center_action z 0 18
    rw [← hc,act_distance]
    exact representative_contacts hz 1 1

theorem active_contacts_3 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 3) (weightedCenters z (centerIndices 3 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 3 (representativeWitness z 0)) (weightedCenters z 1) = _
    have hc : act 3 (weightedCenters z 0) = weightedCenters z 1 := center_action z 3 0
    rw [← hc,act_distance]
    exact representative_contacts hz 0 0
  · change weightedDist (act 3 (representativeWitness z 0)) (weightedCenters z 2) = _
    have hc : act 3 (weightedCenters z 14) = weightedCenters z 2 := center_action z 3 14
    rw [← hc,act_distance]
    exact representative_contacts hz 0 1
  · change weightedDist (act 3 (representativeWitness z 0)) (weightedCenters z 20) = _
    have hc : act 3 (weightedCenters z 18) = weightedCenters z 20 := center_action z 3 18
    rw [← hc,act_distance]
    exact representative_contacts hz 0 2

theorem active_contacts_4 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 4) (weightedCenters z (centerIndices 4 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 3 (representativeWitness z 1)) (weightedCenters z 1) = _
    have hc : act 3 (weightedCenters z 0) = weightedCenters z 1 := center_action z 3 0
    rw [← hc,act_distance]
    exact representative_contacts hz 1 0
  · change weightedDist (act 3 (representativeWitness z 1)) (weightedCenters z 20) = _
    have hc : act 3 (weightedCenters z 18) = weightedCenters z 20 := center_action z 3 18
    rw [← hc,act_distance]
    exact representative_contacts hz 1 1
  · change weightedDist (act 3 (representativeWitness z 1)) (weightedCenters z 19) = _
    have hc : act 3 (weightedCenters z 19) = weightedCenters z 19 := center_action z 3 19
    rw [← hc,act_distance]
    exact representative_contacts hz 1 2

theorem active_contacts_7 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 7) (weightedCenters z (centerIndices 7 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 0 (representativeWitness z 2)) (weightedCenters z 3) = _
    have hc : act 0 (weightedCenters z 3) = weightedCenters z 3 := center_action z 0 3
    rw [← hc,act_distance]
    exact representative_contacts hz 2 0
  · change weightedDist (act 0 (representativeWitness z 2)) (weightedCenters z 21) = _
    have hc : act 0 (weightedCenters z 21) = weightedCenters z 21 := center_action z 0 21
    rw [← hc,act_distance]
    exact representative_contacts hz 2 2
  · change weightedDist (act 0 (representativeWitness z 2)) (weightedCenters z 20) = _
    have hc : act 0 (weightedCenters z 20) = weightedCenters z 20 := center_action z 0 20
    rw [← hc,act_distance]
    exact representative_contacts hz 2 1

theorem active_contacts_8 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 8) (weightedCenters z (centerIndices 8 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 1 (representativeWitness z 0)) (weightedCenters z 4) = _
    have hc : act 1 (weightedCenters z 14) = weightedCenters z 4 := center_action z 1 14
    rw [← hc,act_distance]
    exact representative_contacts hz 0 1
  · change weightedDist (act 1 (representativeWitness z 0)) (weightedCenters z 5) = _
    have hc : act 1 (weightedCenters z 0) = weightedCenters z 5 := center_action z 1 0
    rw [← hc,act_distance]
    exact representative_contacts hz 0 0
  · change weightedDist (act 1 (representativeWitness z 0)) (weightedCenters z 21) = _
    have hc : act 1 (weightedCenters z 18) = weightedCenters z 21 := center_action z 1 18
    rw [← hc,act_distance]
    exact representative_contacts hz 0 2

theorem active_contacts_10 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 10) (weightedCenters z (centerIndices 10 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 1 (representativeWitness z 1)) (weightedCenters z 5) = _
    have hc : act 1 (weightedCenters z 0) = weightedCenters z 5 := center_action z 1 0
    rw [← hc,act_distance]
    exact representative_contacts hz 1 0
  · change weightedDist (act 1 (representativeWitness z 1)) (weightedCenters z 22) = _
    have hc : act 1 (weightedCenters z 19) = weightedCenters z 22 := center_action z 1 19
    rw [← hc,act_distance]
    exact representative_contacts hz 1 2
  · change weightedDist (act 1 (representativeWitness z 1)) (weightedCenters z 21) = _
    have hc : act 1 (weightedCenters z 18) = weightedCenters z 21 := center_action z 1 18
    rw [← hc,act_distance]
    exact representative_contacts hz 1 1

theorem active_contacts_11 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 11) (weightedCenters z (centerIndices 11 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 4 (representativeWitness z 0)) (weightedCenters z 6) = _
    have hc : act 4 (weightedCenters z 0) = weightedCenters z 6 := center_action z 4 0
    rw [← hc,act_distance]
    exact representative_contacts hz 0 0
  · change weightedDist (act 4 (representativeWitness z 0)) (weightedCenters z 7) = _
    have hc : act 4 (weightedCenters z 14) = weightedCenters z 7 := center_action z 4 14
    rw [← hc,act_distance]
    exact representative_contacts hz 0 1
  · change weightedDist (act 4 (representativeWitness z 0)) (weightedCenters z 23) = _
    have hc : act 4 (weightedCenters z 18) = weightedCenters z 23 := center_action z 4 18
    rw [← hc,act_distance]
    exact representative_contacts hz 0 2

theorem active_contacts_12 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 12) (weightedCenters z (centerIndices 12 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 4 (representativeWitness z 1)) (weightedCenters z 6) = _
    have hc : act 4 (weightedCenters z 0) = weightedCenters z 6 := center_action z 4 0
    rw [← hc,act_distance]
    exact representative_contacts hz 1 0
  · change weightedDist (act 4 (representativeWitness z 1)) (weightedCenters z 23) = _
    have hc : act 4 (weightedCenters z 18) = weightedCenters z 23 := center_action z 4 18
    rw [← hc,act_distance]
    exact representative_contacts hz 1 1
  · change weightedDist (act 4 (representativeWitness z 1)) (weightedCenters z 22) = _
    have hc : act 4 (weightedCenters z 19) = weightedCenters z 22 := center_action z 4 19
    rw [← hc,act_distance]
    exact representative_contacts hz 1 2

theorem active_contacts_15 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 15) (weightedCenters z (centerIndices 15 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 1 (representativeWitness z 2)) (weightedCenters z 8) = _
    have hc : act 1 (weightedCenters z 3) = weightedCenters z 8 := center_action z 1 3
    rw [← hc,act_distance]
    exact representative_contacts hz 2 0
  · change weightedDist (act 1 (representativeWitness z 2)) (weightedCenters z 24) = _
    have hc : act 1 (weightedCenters z 21) = weightedCenters z 24 := center_action z 1 21
    rw [← hc,act_distance]
    exact representative_contacts hz 2 2
  · change weightedDist (act 1 (representativeWitness z 2)) (weightedCenters z 23) = _
    have hc : act 1 (weightedCenters z 20) = weightedCenters z 23 := center_action z 1 20
    rw [← hc,act_distance]
    exact representative_contacts hz 2 1

theorem active_contacts_16 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 16) (weightedCenters z (centerIndices 16 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 2 (representativeWitness z 0)) (weightedCenters z 9) = _
    have hc : act 2 (weightedCenters z 14) = weightedCenters z 9 := center_action z 2 14
    rw [← hc,act_distance]
    exact representative_contacts hz 0 1
  · change weightedDist (act 2 (representativeWitness z 0)) (weightedCenters z 10) = _
    have hc : act 2 (weightedCenters z 0) = weightedCenters z 10 := center_action z 2 0
    rw [← hc,act_distance]
    exact representative_contacts hz 0 0
  · change weightedDist (act 2 (representativeWitness z 0)) (weightedCenters z 24) = _
    have hc : act 2 (weightedCenters z 18) = weightedCenters z 24 := center_action z 2 18
    rw [← hc,act_distance]
    exact representative_contacts hz 0 2

theorem active_contacts_18 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 18) (weightedCenters z (centerIndices 18 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 2 (representativeWitness z 1)) (weightedCenters z 10) = _
    have hc : act 2 (weightedCenters z 0) = weightedCenters z 10 := center_action z 2 0
    rw [← hc,act_distance]
    exact representative_contacts hz 1 0
  · change weightedDist (act 2 (representativeWitness z 1)) (weightedCenters z 25) = _
    have hc : act 2 (weightedCenters z 19) = weightedCenters z 25 := center_action z 2 19
    rw [← hc,act_distance]
    exact representative_contacts hz 1 2
  · change weightedDist (act 2 (representativeWitness z 1)) (weightedCenters z 24) = _
    have hc : act 2 (weightedCenters z 18) = weightedCenters z 24 := center_action z 2 18
    rw [← hc,act_distance]
    exact representative_contacts hz 1 1

theorem active_contacts_19 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 19) (weightedCenters z (centerIndices 19 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 5 (representativeWitness z 0)) (weightedCenters z 11) = _
    have hc : act 5 (weightedCenters z 0) = weightedCenters z 11 := center_action z 5 0
    rw [← hc,act_distance]
    exact representative_contacts hz 0 0
  · change weightedDist (act 5 (representativeWitness z 0)) (weightedCenters z 12) = _
    have hc : act 5 (weightedCenters z 14) = weightedCenters z 12 := center_action z 5 14
    rw [← hc,act_distance]
    exact representative_contacts hz 0 1
  · change weightedDist (act 5 (representativeWitness z 0)) (weightedCenters z 26) = _
    have hc : act 5 (weightedCenters z 18) = weightedCenters z 26 := center_action z 5 18
    rw [← hc,act_distance]
    exact representative_contacts hz 0 2

theorem active_contacts_20 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 20) (weightedCenters z (centerIndices 20 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 5 (representativeWitness z 1)) (weightedCenters z 11) = _
    have hc : act 5 (weightedCenters z 0) = weightedCenters z 11 := center_action z 5 0
    rw [← hc,act_distance]
    exact representative_contacts hz 1 0
  · change weightedDist (act 5 (representativeWitness z 1)) (weightedCenters z 26) = _
    have hc : act 5 (weightedCenters z 18) = weightedCenters z 26 := center_action z 5 18
    rw [← hc,act_distance]
    exact representative_contacts hz 1 1
  · change weightedDist (act 5 (representativeWitness z 1)) (weightedCenters z 25) = _
    have hc : act 5 (weightedCenters z 19) = weightedCenters z 25 := center_action z 5 19
    rw [← hc,act_distance]
    exact representative_contacts hz 1 2

theorem active_contacts_23 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 23) (weightedCenters z (centerIndices 23 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 2 (representativeWitness z 2)) (weightedCenters z 13) = _
    have hc : act 2 (weightedCenters z 3) = weightedCenters z 13 := center_action z 2 3
    rw [← hc,act_distance]
    exact representative_contacts hz 2 0
  · change weightedDist (act 2 (representativeWitness z 2)) (weightedCenters z 18) = _
    have hc : act 2 (weightedCenters z 21) = weightedCenters z 18 := center_action z 2 21
    rw [← hc,act_distance]
    exact representative_contacts hz 2 2
  · change weightedDist (act 2 (representativeWitness z 2)) (weightedCenters z 26) = _
    have hc : act 2 (weightedCenters z 20) = weightedCenters z 26 := center_action z 2 20
    rw [← hc,act_distance]
    exact representative_contacts hz 2 1

theorem active_contacts_25 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 25) (weightedCenters z (centerIndices 25 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 0 (representativeWitness z 3)) (weightedCenters z 15) = _
    have hc : act 0 (weightedCenters z 15) = weightedCenters z 15 := center_action z 0 15
    rw [← hc,act_distance]
    exact representative_contacts hz 3 0
  · change weightedDist (act 0 (representativeWitness z 3)) (weightedCenters z 19) = _
    have hc : act 0 (weightedCenters z 19) = weightedCenters z 19 := center_action z 0 19
    rw [← hc,act_distance]
    exact representative_contacts hz 3 2
  · change weightedDist (act 0 (representativeWitness z 3)) (weightedCenters z 16) = _
    have hc : act 0 (weightedCenters z 16) = weightedCenters z 16 := center_action z 0 16
    rw [← hc,act_distance]
    exact representative_contacts hz 3 1

theorem active_contacts_26 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 26) (weightedCenters z (centerIndices 26 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 2 (representativeWitness z 3)) (weightedCenters z 15) = _
    have hc : act 2 (weightedCenters z 16) = weightedCenters z 15 := center_action z 2 16
    rw [← hc,act_distance]
    exact representative_contacts hz 3 1
  · change weightedDist (act 2 (representativeWitness z 3)) (weightedCenters z 17) = _
    have hc : act 2 (weightedCenters z 15) = weightedCenters z 17 := center_action z 2 15
    rw [← hc,act_distance]
    exact representative_contacts hz 3 0
  · change weightedDist (act 2 (representativeWitness z 3)) (weightedCenters z 25) = _
    have hc : act 2 (weightedCenters z 19) = weightedCenters z 25 := center_action z 2 19
    rw [← hc,act_distance]
    exact representative_contacts hz 3 2

theorem active_contacts_28 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 28) (weightedCenters z (centerIndices 28 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 0 (representativeWitness z 4)) (weightedCenters z 15) = _
    have hc : act 0 (weightedCenters z 15) = weightedCenters z 15 := center_action z 0 15
    rw [← hc,act_distance]
    exact representative_contacts hz 4 0
  · change weightedDist (act 0 (representativeWitness z 4)) (weightedCenters z 26) = _
    have hc : act 0 (weightedCenters z 26) = weightedCenters z 26 := center_action z 0 26
    rw [← hc,act_distance]
    exact representative_contacts hz 4 2
  · change weightedDist (act 0 (representativeWitness z 4)) (weightedCenters z 18) = _
    have hc : act 0 (weightedCenters z 18) = weightedCenters z 18 := center_action z 0 18
    rw [← hc,act_distance]
    exact representative_contacts hz 4 1

theorem active_contacts_30 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 30) (weightedCenters z (centerIndices 30 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 1 (representativeWitness z 3)) (weightedCenters z 16) = _
    have hc : act 1 (weightedCenters z 15) = weightedCenters z 16 := center_action z 1 15
    rw [← hc,act_distance]
    exact representative_contacts hz 3 0
  · change weightedDist (act 1 (representativeWitness z 3)) (weightedCenters z 22) = _
    have hc : act 1 (weightedCenters z 19) = weightedCenters z 22 := center_action z 1 19
    rw [← hc,act_distance]
    exact representative_contacts hz 3 2
  · change weightedDist (act 1 (representativeWitness z 3)) (weightedCenters z 17) = _
    have hc : act 1 (weightedCenters z 16) = weightedCenters z 17 := center_action z 1 16
    rw [← hc,act_distance]
    exact representative_contacts hz 3 1

theorem active_contacts_32 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 32) (weightedCenters z (centerIndices 32 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 1 (representativeWitness z 4)) (weightedCenters z 16) = _
    have hc : act 1 (weightedCenters z 15) = weightedCenters z 16 := center_action z 1 15
    rw [← hc,act_distance]
    exact representative_contacts hz 4 0
  · change weightedDist (act 1 (representativeWitness z 4)) (weightedCenters z 20) = _
    have hc : act 1 (weightedCenters z 26) = weightedCenters z 20 := center_action z 1 26
    rw [← hc,act_distance]
    exact representative_contacts hz 4 2
  · change weightedDist (act 1 (representativeWitness z 4)) (weightedCenters z 21) = _
    have hc : act 1 (weightedCenters z 18) = weightedCenters z 21 := center_action z 1 18
    rw [← hc,act_distance]
    exact representative_contacts hz 4 1

theorem active_contacts_35 {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 3) :
    weightedDist (weightedWitnesses z 35) (weightedCenters z (centerIndices 35 j)) = (z 4)^2 := by
  fin_cases j
  · change weightedDist (act 2 (representativeWitness z 4)) (weightedCenters z 17) = _
    have hc : act 2 (weightedCenters z 15) = weightedCenters z 17 := center_action z 2 15
    rw [← hc,act_distance]
    exact representative_contacts hz 4 0
  · change weightedDist (act 2 (representativeWitness z 4)) (weightedCenters z 23) = _
    have hc : act 2 (weightedCenters z 26) = weightedCenters z 23 := center_action z 2 26
    rw [← hc,act_distance]
    exact representative_contacts hz 4 2
  · change weightedDist (act 2 (representativeWitness z 4)) (weightedCenters z 24) = _
    have hc : act 2 (weightedCenters z 18) = weightedCenters z 24 := center_action z 2 18
    rw [← hc,act_distance]
    exact representative_contacts hz 4 1

end
end DiskCovering.N27.Upper
