module

public import DiskCovering.N26.Lower.Candidate.StationaryLiftWork

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.StationaryLift
open DiskCovering.N26.Root (reflectX reflectY antipode centersAt anchorsAt)
open Root (coordinates_spec)
open Geometry.Basic (cross dot vsmul vsub)
open scoped BigOperators Matrix
noncomputable section

abbrev Section := Fin 13 → ℝ

def extract (v : Center → Point) : Section :=
  ![(v 0).1,(v 1).1,(v 1).2,(v 2).1,(v 2).2,(v 3).1,(v 3).2,
    (v 4).2,(v 16).1,(v 17).1,(v 17).2,(v 18).2,(v 24).1]

def sectionVelocityImpl (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : Center → Point := (fun k => match k.val with
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | 3 => c3
  | 4 => c4
  | 5 => reflectY c3
  | 6 => reflectY c2
  | 7 => reflectY c1
  | 8 => reflectY c0
  | 9 => antipode c1
  | 10 => antipode c2
  | 11 => antipode c3
  | 12 => reflectX c4
  | 13 => reflectX c3
  | 14 => reflectX c2
  | 15 => reflectX c1
  | 16 => c16
  | 17 => c17
  | 18 => c18
  | 19 => reflectY c17
  | 20 => reflectY c16
  | 21 => antipode c17
  | 22 => reflectX c18
  | 23 => reflectX c17
  | 24 => c24
  | _ => reflectY c24)
@[simp] theorem sectionVelocityImpl_0 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 0 = c0 := rfl
@[simp] theorem sectionVelocityImpl_1 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 1 = c1 := rfl
@[simp] theorem sectionVelocityImpl_2 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 2 = c2 := rfl
@[simp] theorem sectionVelocityImpl_3 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 3 = c3 := rfl
@[simp] theorem sectionVelocityImpl_4 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 4 = c4 := rfl
@[simp] theorem sectionVelocityImpl_5 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 5 = reflectY c3 := rfl
@[simp] theorem sectionVelocityImpl_6 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 6 = reflectY c2 := rfl
@[simp] theorem sectionVelocityImpl_7 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 7 = reflectY c1 := rfl
@[simp] theorem sectionVelocityImpl_8 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 8 = reflectY c0 := rfl
@[simp] theorem sectionVelocityImpl_9 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 9 = antipode c1 := rfl
@[simp] theorem sectionVelocityImpl_10 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 10 = antipode c2 := rfl
@[simp] theorem sectionVelocityImpl_11 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 11 = antipode c3 := rfl
@[simp] theorem sectionVelocityImpl_12 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 12 = reflectX c4 := rfl
@[simp] theorem sectionVelocityImpl_13 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 13 = reflectX c3 := rfl
@[simp] theorem sectionVelocityImpl_14 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 14 = reflectX c2 := rfl
@[simp] theorem sectionVelocityImpl_15 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 15 = reflectX c1 := rfl
@[simp] theorem sectionVelocityImpl_16 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 16 = c16 := rfl
@[simp] theorem sectionVelocityImpl_17 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 17 = c17 := rfl
@[simp] theorem sectionVelocityImpl_18 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 18 = c18 := rfl
@[simp] theorem sectionVelocityImpl_19 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 19 = reflectY c17 := rfl
@[simp] theorem sectionVelocityImpl_20 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 20 = reflectY c16 := rfl
@[simp] theorem sectionVelocityImpl_21 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 21 = antipode c17 := rfl
@[simp] theorem sectionVelocityImpl_22 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 22 = reflectX c18 := rfl
@[simp] theorem sectionVelocityImpl_23 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 23 = reflectX c17 := rfl
@[simp] theorem sectionVelocityImpl_24 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 24 = c24 := rfl
@[simp] theorem sectionVelocityImpl_25 (c0 c1 c2 c3 c4 c16 c17 c18 c24 : Point) : sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24 25 = reflectY c24 := rfl
def sectionVelocity (u : Section) : Center → Point :=
  let c0 : Point := (u 0,0)
  let c1 : Point := (u 1,u 2)
  let c2 : Point := (u 3,u 4)
  let c3 : Point := (u 5,u 6)
  let c4 : Point := (0,u 7)
  let c16 : Point := (u 8,0)
  let c17 : Point := (u 9,u 10)
  let c18 : Point := (0,u 11)
  let c24 : Point := (u 12,0)
  sectionVelocityImpl c0 c1 c2 c3 c4 c16 c17 c18 c24

def coefficient (z : Root.Variables) (q : Fin 13) (s : Orbit) : ℝ :=
  extract (fun i => representativeReaction z i s) q

def force (q : Fin 13) : ℝ :=
  ∑ s, coefficient Root.coordinates q s * orbitWeights Root.coordinates s

set_option maxHeartbeats 2500000 in
theorem expand_rep (z : Root.Variables) (u : Section) (s : Orbit) :
    repWork z (sectionVelocity u) s = ∑ q, coefficient z q s * u q := by
  fin_cases s <;>
    simp [repWork,pairWork,tripleWork,sectionVelocity,coefficient,extract,representativeReaction,
      pairReaction,tripleReaction,ownersOfPair,ownersOfTriple,anchorOfPair,tripleCenters,
      dot,vsmul,Fin.sum_univ_succ] <;> ring

theorem sum_rep (u : Section) :
    ∑ s, orbitWeights Root.coordinates s * repWork Root.coordinates (sectionVelocity u) s =
      ∑ q, force q * u q := by
  simp_rw [expand_rep,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  unfold force
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  ring

set_option maxHeartbeats 1000000 in
theorem velocity_section (z : Root.Variables) (j : Fin 2) :
    sectionVelocity (extract (centerD z j)) = centerD z j := by
  funext i
  fin_cases j <;> fin_cases i <;> apply Prod.ext <;>
    simp [sectionVelocity,extract,centerD,Root.Tape.w25,reflectX,reflectY,antipode]

theorem tangent_force (j : Fin 2) :
    ∑ q, force q * extract (centerD Root.coordinates j) q = 0 := by
  rw [←sum_rep,velocity_section]
  simp [tangent_rep]

def pivot : Fin 8 → Fin 13 := ![6,1,2,5,11,9,10,7]

theorem at_pivot (i : Fin 8) : force (pivot i) = 0 := by
  have h := congrFun frame_solves (Fin.castAdd 1 i)
  fin_cases i <;> simpa [frame,force,coefficient,extract,pivot,rhs,Matrix.mulVec,dotProduct] using h

theorem axis_rows : force 0 = 0 ∧ force 8 = 0 ∧ force 12 = 0 := by
  let z := Root.coordinates
  have h0 : (centersAt z 0).1 = (anchorsAt z 0).1 := rfl
  have h16 : (innerAt z 1).1 = (centersAt z 16).1 := by
    simpa [baseTriple,movingWitness,Upper.top1,centersAt,Root.quarter] using
      congrArg Prod.fst (moving_witness z coordinates_spec.1 1).1
  have h24 : (innerAt z 16).1 = (centersAt z 24).1 := by
    simpa [baseTriple,movingWitness,Upper.top2,centersAt,Root.quarter] using
      congrArg Prod.fst (moving_witness z coordinates_spec.1 4).1
  have each (s : Orbit) : coefficient z 0 s = 0 ∧ coefficient z 8 s = 0 ∧ coefficient z 12 s = 0 := by
    fin_cases s <;> simp [coefficient,extract,representativeReaction,pairReaction,tripleReaction,
      ownersOfPair,ownersOfTriple,anchorOfPair,vsub,vsmul,h0,h16,h24]
  exact ⟨Finset.sum_eq_zero (fun s _ => by rw [(each s).1,zero_mul]),
    Finset.sum_eq_zero (fun s _ => by rw [(each s).2.1,zero_mul]),
    Finset.sum_eq_zero (fun s _ => by rw [(each s).2.2,zero_mul])⟩

set_option maxHeartbeats 1000000 in
theorem all_section_forces (q : Fin 13) : force q = 0 := by
  obtain ⟨h0,h8,h12⟩ := axis_rows
  have h1 : force 1 = 0 := at_pivot 1
  have h2 : force 2 = 0 := at_pivot 2
  have h5 : force 5 = 0 := at_pivot 3
  have h6 : force 6 = 0 := at_pivot 0
  have h7 : force 7 = 0 := at_pivot 7
  have h9 : force 9 = 0 := at_pivot 5
  have h10 : force 10 = 0 := at_pivot 6
  have h11 : force 11 = 0 := at_pivot 4
  let v := centerD Root.coordinates
  have rel (j : Fin 2) : force 3*(v j 2).1 + force 4*(v j 2).2 = 0 := by
    simpa [extract,Fin.sum_univ_succ,h0,h1,h2,h5,h6,h7,h8,h9,h10,h11,h12,v]
      using tangent_force j
  have hn : cross (v 0 2) (v 1 2) ≠ 0 :=
    ne_of_lt ((c2_det _ coordinates_spec.1).trans (by norm_num))
  have e3 : force 3 * cross (v 0 2) (v 1 2) = 0 := by
    unfold cross
    linear_combination (v 1 2).2 * rel 0 - (v 0 2).2 * rel 1
  have e4 : force 4 * cross (v 0 2) (v 1 2) = 0 := by
    unfold cross
    linear_combination (v 0 2).1 * rel 1 - (v 1 2).1 * rel 0
  have h3 := (mul_eq_zero.mp e3).resolve_right hn
  have h4 := (mul_eq_zero.mp e4).resolve_right hn
  fin_cases q
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12

theorem section_balanced (u : Section) :
    ∑ s, orbitWeights Root.coordinates s * repWork Root.coordinates (sectionVelocity u) s = 0 := by
  rw [sum_rep]
  simp [all_section_forces]

end
end DiskCovering.N26.Lower.Candidate.StationaryLift
