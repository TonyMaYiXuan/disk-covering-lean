module

public import DiskCovering.N24.Lower.Candidate.ContactMoments

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate
open Geometry.Basic (cross vsmul vsub)
open DiskCovering.Energy.Graph (divergence weightedForce)
open scoped BigOperators
noncomputable section

def incomingSum (F : Rod → Point) : Fin 35 → Point := (
  _root_.Matrix.vecCons (F 60 + F 61) <|
  _root_.Matrix.vecCons (F 62 + F 63) <|
  _root_.Matrix.vecCons (F 64 + F 65) <|
  _root_.Matrix.vecCons (F 66 + F 67) <|
  _root_.Matrix.vecCons (F 68 + F 69) <|
  _root_.Matrix.vecCons (F 70 + F 71) <|
  _root_.Matrix.vecCons (F 72 + F 73) <|
  _root_.Matrix.vecCons (F 74 + F 75) <|
  _root_.Matrix.vecCons (F 76 + F 77) <|
  _root_.Matrix.vecCons (F 78 + F 79) <|
  _root_.Matrix.vecCons (F 80 + F 81) <|
  _root_.Matrix.vecCons (F 82 + F 83) <|
  _root_.Matrix.vecCons (F 84 + F 85) <|
  _root_.Matrix.vecCons (F 86 + F 87) <|
  _root_.Matrix.vecCons (F 88 + F 89) <|
  _root_.Matrix.vecCons (F 0 + F 1 + F 2) <|
  _root_.Matrix.vecCons (F 3 + F 4 + F 5) <|
  _root_.Matrix.vecCons (F 6 + F 7 + F 8) <|
  _root_.Matrix.vecCons (F 9 + F 10 + F 11) <|
  _root_.Matrix.vecCons (F 12 + F 13 + F 14) <|
  _root_.Matrix.vecCons (F 15 + F 16 + F 17) <|
  _root_.Matrix.vecCons (F 18 + F 19 + F 20) <|
  _root_.Matrix.vecCons (F 21 + F 22 + F 23) <|
  _root_.Matrix.vecCons (F 24 + F 25 + F 26) <|
  _root_.Matrix.vecCons (F 27 + F 28 + F 29) <|
  _root_.Matrix.vecCons (F 30 + F 31 + F 32) <|
  _root_.Matrix.vecCons (F 33 + F 34 + F 35) <|
  _root_.Matrix.vecCons (F 36 + F 37 + F 38) <|
  _root_.Matrix.vecCons (F 39 + F 40 + F 41) <|
  _root_.Matrix.vecCons (F 42 + F 43 + F 44) <|
  _root_.Matrix.vecCons (F 45 + F 46 + F 47) <|
  _root_.Matrix.vecCons (F 48 + F 49 + F 50) <|
  _root_.Matrix.vecCons (F 51 + F 52 + F 53) <|
  _root_.Matrix.vecCons (F 54 + F 55 + F 56) <|
  _root_.Matrix.vecCons (F 57 + F 58 + F 59) <|
  _root_.Matrix.vecEmpty)

theorem incomingSum_eq (F : Rod → Point) (j : Fin 35) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2) F (contactVertex j) = incomingSum F j := by
  rw [contact_divergence]
  fin_cases j
  · change (∑ e ∈ ({60,61} : Finset Rod), (F e).1, ∑ e ∈ ({60,61} : Finset Rod), (F e).2) = F 60 + F 61
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({62,63} : Finset Rod), (F e).1, ∑ e ∈ ({62,63} : Finset Rod), (F e).2) = F 62 + F 63
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({64,65} : Finset Rod), (F e).1, ∑ e ∈ ({64,65} : Finset Rod), (F e).2) = F 64 + F 65
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({66,67} : Finset Rod), (F e).1, ∑ e ∈ ({66,67} : Finset Rod), (F e).2) = F 66 + F 67
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({68,69} : Finset Rod), (F e).1, ∑ e ∈ ({68,69} : Finset Rod), (F e).2) = F 68 + F 69
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({70,71} : Finset Rod), (F e).1, ∑ e ∈ ({70,71} : Finset Rod), (F e).2) = F 70 + F 71
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({72,73} : Finset Rod), (F e).1, ∑ e ∈ ({72,73} : Finset Rod), (F e).2) = F 72 + F 73
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({74,75} : Finset Rod), (F e).1, ∑ e ∈ ({74,75} : Finset Rod), (F e).2) = F 74 + F 75
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({76,77} : Finset Rod), (F e).1, ∑ e ∈ ({76,77} : Finset Rod), (F e).2) = F 76 + F 77
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({78,79} : Finset Rod), (F e).1, ∑ e ∈ ({78,79} : Finset Rod), (F e).2) = F 78 + F 79
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({80,81} : Finset Rod), (F e).1, ∑ e ∈ ({80,81} : Finset Rod), (F e).2) = F 80 + F 81
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({82,83} : Finset Rod), (F e).1, ∑ e ∈ ({82,83} : Finset Rod), (F e).2) = F 82 + F 83
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({84,85} : Finset Rod), (F e).1, ∑ e ∈ ({84,85} : Finset Rod), (F e).2) = F 84 + F 85
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({86,87} : Finset Rod), (F e).1, ∑ e ∈ ({86,87} : Finset Rod), (F e).2) = F 86 + F 87
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({88,89} : Finset Rod), (F e).1, ∑ e ∈ ({88,89} : Finset Rod), (F e).2) = F 88 + F 89
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({0,1,2} : Finset Rod), (F e).1, ∑ e ∈ ({0,1,2} : Finset Rod), (F e).2) = F 0 + F 1 + F 2
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({3,4,5} : Finset Rod), (F e).1, ∑ e ∈ ({3,4,5} : Finset Rod), (F e).2) = F 3 + F 4 + F 5
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({6,7,8} : Finset Rod), (F e).1, ∑ e ∈ ({6,7,8} : Finset Rod), (F e).2) = F 6 + F 7 + F 8
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({9,10,11} : Finset Rod), (F e).1, ∑ e ∈ ({9,10,11} : Finset Rod), (F e).2) = F 9 + F 10 + F 11
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({12,13,14} : Finset Rod), (F e).1, ∑ e ∈ ({12,13,14} : Finset Rod), (F e).2) = F 12 + F 13 + F 14
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({15,16,17} : Finset Rod), (F e).1, ∑ e ∈ ({15,16,17} : Finset Rod), (F e).2) = F 15 + F 16 + F 17
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({18,19,20} : Finset Rod), (F e).1, ∑ e ∈ ({18,19,20} : Finset Rod), (F e).2) = F 18 + F 19 + F 20
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({21,22,23} : Finset Rod), (F e).1, ∑ e ∈ ({21,22,23} : Finset Rod), (F e).2) = F 21 + F 22 + F 23
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({24,25,26} : Finset Rod), (F e).1, ∑ e ∈ ({24,25,26} : Finset Rod), (F e).2) = F 24 + F 25 + F 26
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({27,28,29} : Finset Rod), (F e).1, ∑ e ∈ ({27,28,29} : Finset Rod), (F e).2) = F 27 + F 28 + F 29
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({30,31,32} : Finset Rod), (F e).1, ∑ e ∈ ({30,31,32} : Finset Rod), (F e).2) = F 30 + F 31 + F 32
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({33,34,35} : Finset Rod), (F e).1, ∑ e ∈ ({33,34,35} : Finset Rod), (F e).2) = F 33 + F 34 + F 35
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({36,37,38} : Finset Rod), (F e).1, ∑ e ∈ ({36,37,38} : Finset Rod), (F e).2) = F 36 + F 37 + F 38
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({39,40,41} : Finset Rod), (F e).1, ∑ e ∈ ({39,40,41} : Finset Rod), (F e).2) = F 39 + F 40 + F 41
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({42,43,44} : Finset Rod), (F e).1, ∑ e ∈ ({42,43,44} : Finset Rod), (F e).2) = F 42 + F 43 + F 44
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({45,46,47} : Finset Rod), (F e).1, ∑ e ∈ ({45,46,47} : Finset Rod), (F e).2) = F 45 + F 46 + F 47
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({48,49,50} : Finset Rod), (F e).1, ∑ e ∈ ({48,49,50} : Finset Rod), (F e).2) = F 48 + F 49 + F 50
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({51,52,53} : Finset Rod), (F e).1, ∑ e ∈ ({51,52,53} : Finset Rod), (F e).2) = F 51 + F 52 + F 53
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({54,55,56} : Finset Rod), (F e).1, ∑ e ∈ ({54,55,56} : Finset Rod), (F e).2) = F 54 + F 55 + F 56
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]
  · change (∑ e ∈ ({57,58,59} : Finset Rod), (F e).1, ∑ e ∈ ({57,58,59} : Finset Rod), (F e).2) = F 57 + F 58 + F 59
    apply Prod.ext <;> norm_num [Finset.sum_insert,add_assoc,add_comm,add_left_comm]

theorem rod_force (e : Rod) :
    weightedForce edges criticalWeight criticalNodes e =
      vsmul (criticalWeight e) (vsub (contacts (rodAddress e).source).witness (centers (activeCenter (rodAddress e).center))) := by
  change vsmul _ (vsub (criticalNodes (contactVertex _)) (criticalNodes (centerVertex _))) = _
  rw [witness_lookup,center_lookup]

theorem boundary_equilibrium : BoundaryEquilibrium := by
  intro i
  fin_cases i
  · change cross (Contact.boundary 10 19).witness (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 3)) = 0
    rw [incomingSum_eq]
    change cross (Contact.boundary 10 19).witness (weightedForce edges criticalWeight criticalNodes 66 + weightedForce edges criticalWeight criticalNodes 67) = 0
    simp only [rod_force]
    change cross (Contact.boundary 10 19).witness (vsmul ((orbitMass 1 / (2:ℝ))*((WeightExpr.firstShare (Contact.boundary 10 19)).eval Root.exactRoot)) (vsub (Contact.boundary 10 19).witness (centers 10)) + vsmul ((orbitMass 1 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.boundary 10 19)).eval Root.exactRoot))) (vsub (Contact.boundary 10 19).witness (centers 19))) = 0
    rw [boundary_share]
    exact pair_moment _ _ _ _ (clamp_ne 3 rfl)
  · change cross (Contact.boundary 10 17).witness (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 2)) = 0
    rw [incomingSum_eq]
    change cross (Contact.boundary 10 17).witness (weightedForce edges criticalWeight criticalNodes 64 + weightedForce edges criticalWeight criticalNodes 65) = 0
    simp only [rod_force]
    change cross (Contact.boundary 10 17).witness (vsmul ((orbitMass 0 / (2:ℝ))*((WeightExpr.firstShare (Contact.boundary 10 17)).eval Root.exactRoot)) (vsub (Contact.boundary 10 17).witness (centers 10)) + vsmul ((orbitMass 0 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.boundary 10 17)).eval Root.exactRoot))) (vsub (Contact.boundary 10 17).witness (centers 17))) = 0
    rw [boundary_share]
    exact pair_moment _ _ _ _ (clamp_ne 2 rfl)
  · change cross (Contact.boundary 17 18).witness (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 13)) = 0
    rw [incomingSum_eq]
    change cross (Contact.boundary 17 18).witness (weightedForce edges criticalWeight criticalNodes 86 + weightedForce edges criticalWeight criticalNodes 87) = 0
    simp only [rod_force]
    change cross (Contact.boundary 17 18).witness (vsmul ((orbitMass 6 / (2:ℝ))*((WeightExpr.firstShare (Contact.boundary 17 18)).eval Root.exactRoot)) (vsub (Contact.boundary 17 18).witness (centers 17)) + vsmul ((orbitMass 6 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.boundary 17 18)).eval Root.exactRoot))) (vsub (Contact.boundary 17 18).witness (centers 18))) = 0
    rw [boundary_share]
    exact pair_moment _ _ _ _ (clamp_ne 13 rfl)
  · change cross (Contact.boundary 18 22).witness (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 14)) = 0
    rw [incomingSum_eq]
    change cross (Contact.boundary 18 22).witness (weightedForce edges criticalWeight criticalNodes 88 + weightedForce edges criticalWeight criticalNodes 89) = 0
    simp only [rod_force]
    change cross (Contact.boundary 18 22).witness (vsmul ((orbitMass 7 / (2:ℝ))*((WeightExpr.firstShare (Contact.boundary 18 22)).eval Root.exactRoot)) (vsub (Contact.boundary 18 22).witness (centers 18)) + vsmul ((orbitMass 7 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.boundary 18 22)).eval Root.exactRoot))) (vsub (Contact.boundary 18 22).witness (centers 22))) = 0
    rw [boundary_share]
    exact pair_moment _ _ _ _ (clamp_ne 14 rfl)
  · change cross (Contact.boundary 13 22).witness (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 8)) = 0
    rw [incomingSum_eq]
    change cross (Contact.boundary 13 22).witness (weightedForce edges criticalWeight criticalNodes 76 + weightedForce edges criticalWeight criticalNodes 77) = 0
    simp only [rod_force]
    change cross (Contact.boundary 13 22).witness (vsmul ((orbitMass 5 / (2:ℝ))*((WeightExpr.firstShare (Contact.boundary 13 22)).eval Root.exactRoot)) (vsub (Contact.boundary 13 22).witness (centers 13)) + vsmul ((orbitMass 5 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.boundary 13 22)).eval Root.exactRoot))) (vsub (Contact.boundary 13 22).witness (centers 22))) = 0
    rw [boundary_share]
    exact pair_moment _ _ _ _ (clamp_ne 8 rfl)
  · change cross (Contact.boundary 13 20).witness (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 7)) = 0
    rw [incomingSum_eq]
    change cross (Contact.boundary 13 20).witness (weightedForce edges criticalWeight criticalNodes 74 + weightedForce edges criticalWeight criticalNodes 75) = 0
    simp only [rod_force]
    change cross (Contact.boundary 13 20).witness (vsmul ((orbitMass 4 / (2:ℝ))*((WeightExpr.firstShare (Contact.boundary 13 20)).eval Root.exactRoot)) (vsub (Contact.boundary 13 20).witness (centers 13)) + vsmul ((orbitMass 4 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.boundary 13 20)).eval Root.exactRoot))) (vsub (Contact.boundary 13 20).witness (centers 20))) = 0
    rw [boundary_share]
    exact pair_moment _ _ _ _ (clamp_ne 7 rfl)
  · change cross (Contact.boundary 12 20).witness (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 6)) = 0
    rw [incomingSum_eq]
    change cross (Contact.boundary 12 20).witness (weightedForce edges criticalWeight criticalNodes 72 + weightedForce edges criticalWeight criticalNodes 73) = 0
    simp only [rod_force]
    change cross (Contact.boundary 12 20).witness (vsmul ((orbitMass 3 / (2:ℝ))*((WeightExpr.firstShare (Contact.boundary 12 20)).eval Root.exactRoot)) (vsub (Contact.boundary 12 20).witness (centers 12)) + vsmul ((orbitMass 3 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.boundary 12 20)).eval Root.exactRoot))) (vsub (Contact.boundary 12 20).witness (centers 20))) = 0
    rw [boundary_share]
    exact pair_moment _ _ _ _ (clamp_ne 6 rfl)
  · change cross (Contact.boundary 11 12).witness (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 4)) = 0
    rw [incomingSum_eq]
    change cross (Contact.boundary 11 12).witness (weightedForce edges criticalWeight criticalNodes 68 + weightedForce edges criticalWeight criticalNodes 69) = 0
    simp only [rod_force]
    change cross (Contact.boundary 11 12).witness (vsmul ((orbitMass 2 / ((1:ℕ):ℝ))*((WeightExpr.firstShare (Contact.boundary 11 12)).eval Root.exactRoot)) (vsub (Contact.boundary 11 12).witness (centers 11)) + vsmul ((orbitMass 2 / ((1:ℕ):ℝ))*(1-((WeightExpr.firstShare (Contact.boundary 11 12)).eval Root.exactRoot))) (vsub (Contact.boundary 11 12).witness (centers 12))) = 0
    rw [boundary_share]
    exact pair_moment _ _ _ _ (clamp_ne 4 rfl)
  · change cross (Contact.boundary 11 23).witness (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 5)) = 0
    rw [incomingSum_eq]
    change cross (Contact.boundary 11 23).witness (weightedForce edges criticalWeight criticalNodes 70 + weightedForce edges criticalWeight criticalNodes 71) = 0
    simp only [rod_force]
    change cross (Contact.boundary 11 23).witness (vsmul ((orbitMass 3 / (2:ℝ))*((WeightExpr.firstShare (Contact.boundary 11 23)).eval Root.exactRoot)) (vsub (Contact.boundary 11 23).witness (centers 11)) + vsmul ((orbitMass 3 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.boundary 11 23)).eval Root.exactRoot))) (vsub (Contact.boundary 11 23).witness (centers 23))) = 0
    rw [boundary_share]
    exact pair_moment _ _ _ _ (clamp_ne 5 rfl)
  · change cross (Contact.boundary 14 23).witness (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 10)) = 0
    rw [incomingSum_eq]
    change cross (Contact.boundary 14 23).witness (weightedForce edges criticalWeight criticalNodes 80 + weightedForce edges criticalWeight criticalNodes 81) = 0
    simp only [rod_force]
    change cross (Contact.boundary 14 23).witness (vsmul ((orbitMass 4 / (2:ℝ))*((WeightExpr.firstShare (Contact.boundary 14 23)).eval Root.exactRoot)) (vsub (Contact.boundary 14 23).witness (centers 14)) + vsmul ((orbitMass 4 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.boundary 14 23)).eval Root.exactRoot))) (vsub (Contact.boundary 14 23).witness (centers 23))) = 0
    rw [boundary_share]
    exact pair_moment _ _ _ _ (clamp_ne 10 rfl)
  · change cross (Contact.boundary 14 21).witness (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 9)) = 0
    rw [incomingSum_eq]
    change cross (Contact.boundary 14 21).witness (weightedForce edges criticalWeight criticalNodes 78 + weightedForce edges criticalWeight criticalNodes 79) = 0
    simp only [rod_force]
    change cross (Contact.boundary 14 21).witness (vsmul ((orbitMass 5 / (2:ℝ))*((WeightExpr.firstShare (Contact.boundary 14 21)).eval Root.exactRoot)) (vsub (Contact.boundary 14 21).witness (centers 14)) + vsmul ((orbitMass 5 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.boundary 14 21)).eval Root.exactRoot))) (vsub (Contact.boundary 14 21).witness (centers 21))) = 0
    rw [boundary_share]
    exact pair_moment _ _ _ _ (clamp_ne 9 rfl)
  · change cross (Contact.boundary 15 21).witness (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 12)) = 0
    rw [incomingSum_eq]
    change cross (Contact.boundary 15 21).witness (weightedForce edges criticalWeight criticalNodes 84 + weightedForce edges criticalWeight criticalNodes 85) = 0
    simp only [rod_force]
    change cross (Contact.boundary 15 21).witness (vsmul ((orbitMass 7 / (2:ℝ))*((WeightExpr.firstShare (Contact.boundary 15 21)).eval Root.exactRoot)) (vsub (Contact.boundary 15 21).witness (centers 15)) + vsmul ((orbitMass 7 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.boundary 15 21)).eval Root.exactRoot))) (vsub (Contact.boundary 15 21).witness (centers 21))) = 0
    rw [boundary_share]
    exact pair_moment _ _ _ _ (clamp_ne 12 rfl)
  · change cross (Contact.boundary 15 16).witness (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 11)) = 0
    rw [incomingSum_eq]
    change cross (Contact.boundary 15 16).witness (weightedForce edges criticalWeight criticalNodes 82 + weightedForce edges criticalWeight criticalNodes 83) = 0
    simp only [rod_force]
    change cross (Contact.boundary 15 16).witness (vsmul ((orbitMass 6 / (2:ℝ))*((WeightExpr.firstShare (Contact.boundary 15 16)).eval Root.exactRoot)) (vsub (Contact.boundary 15 16).witness (centers 15)) + vsmul ((orbitMass 6 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.boundary 15 16)).eval Root.exactRoot))) (vsub (Contact.boundary 15 16).witness (centers 16))) = 0
    rw [boundary_share]
    exact pair_moment _ _ _ _ (clamp_ne 11 rfl)
  · change cross (Contact.boundary 9 16).witness (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 0)) = 0
    rw [incomingSum_eq]
    change cross (Contact.boundary 9 16).witness (weightedForce edges criticalWeight criticalNodes 60 + weightedForce edges criticalWeight criticalNodes 61) = 0
    simp only [rod_force]
    change cross (Contact.boundary 9 16).witness (vsmul ((orbitMass 0 / (2:ℝ))*((WeightExpr.firstShare (Contact.boundary 9 16)).eval Root.exactRoot)) (vsub (Contact.boundary 9 16).witness (centers 9)) + vsmul ((orbitMass 0 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.boundary 9 16)).eval Root.exactRoot))) (vsub (Contact.boundary 9 16).witness (centers 16))) = 0
    rw [boundary_share]
    exact pair_moment _ _ _ _ (clamp_ne 0 rfl)
  · change cross (Contact.boundary 9 19).witness (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 1)) = 0
    rw [incomingSum_eq]
    change cross (Contact.boundary 9 19).witness (weightedForce edges criticalWeight criticalNodes 62 + weightedForce edges criticalWeight criticalNodes 63) = 0
    simp only [rod_force]
    change cross (Contact.boundary 9 19).witness (vsmul ((orbitMass 1 / (2:ℝ))*((WeightExpr.firstShare (Contact.boundary 9 19)).eval Root.exactRoot)) (vsub (Contact.boundary 9 19).witness (centers 9)) + vsmul ((orbitMass 1 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.boundary 9 19)).eval Root.exactRoot))) (vsub (Contact.boundary 9 19).witness (centers 19))) = 0
    rw [boundary_share]
    exact pair_moment _ _ _ _ (clamp_ne 1 rfl)

theorem face_equilibrium (f : Fin 20) :
    nodeForce criticalNodes (contactVertex (triangleSource f)) = (0,0) := by
  fin_cases f
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 15)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 0 + weightedForce edges criticalWeight criticalNodes 1 + weightedForce edges criticalWeight criticalNodes 2) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 8 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 0 1 8)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 0 1 8)).eval Root.exactRoot))) (vsub (Contact.triangle 0 1 8).witness (centers 0)) + vsmul ((orbitMass 8 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 0 1 8)).eval Root.exactRoot)) (vsub (Contact.triangle 0 1 8).witness (centers 1)) + vsmul ((orbitMass 8 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 0 1 8)).eval Root.exactRoot)) (vsub (Contact.triangle 0 1 8).witness (centers 8))) = (0,0)
    rw [(triangle_share 0 1 8).1,(triangle_share 0 1 8).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 15)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 16)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 3 + weightedForce edges criticalWeight criticalNodes 4 + weightedForce edges criticalWeight criticalNodes 5) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 8 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 0 3 6)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 0 3 6)).eval Root.exactRoot))) (vsub (Contact.triangle 0 3 6).witness (centers 0)) + vsmul ((orbitMass 8 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 0 3 6)).eval Root.exactRoot)) (vsub (Contact.triangle 0 3 6).witness (centers 3)) + vsmul ((orbitMass 8 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 0 3 6)).eval Root.exactRoot)) (vsub (Contact.triangle 0 3 6).witness (centers 6))) = (0,0)
    rw [(triangle_share 0 3 6).1,(triangle_share 0 3 6).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 16)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 17)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 6 + weightedForce edges criticalWeight criticalNodes 7 + weightedForce edges criticalWeight criticalNodes 8) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 9 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 0 4 7)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 0 4 7)).eval Root.exactRoot))) (vsub (Contact.triangle 0 4 7).witness (centers 0)) + vsmul ((orbitMass 9 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 0 4 7)).eval Root.exactRoot)) (vsub (Contact.triangle 0 4 7).witness (centers 4)) + vsmul ((orbitMass 9 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 0 4 7)).eval Root.exactRoot)) (vsub (Contact.triangle 0 4 7).witness (centers 7))) = (0,0)
    rw [(triangle_share 0 4 7).1,(triangle_share 0 4 7).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 17)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 18)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 9 + weightedForce edges criticalWeight criticalNodes 10 + weightedForce edges criticalWeight criticalNodes 11) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 10 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 0 4 8)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 0 4 8)).eval Root.exactRoot))) (vsub (Contact.triangle 0 4 8).witness (centers 0)) + vsmul ((orbitMass 10 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 0 4 8)).eval Root.exactRoot)) (vsub (Contact.triangle 0 4 8).witness (centers 4)) + vsmul ((orbitMass 10 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 0 4 8)).eval Root.exactRoot)) (vsub (Contact.triangle 0 4 8).witness (centers 8))) = (0,0)
    rw [(triangle_share 0 4 8).1,(triangle_share 0 4 8).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 18)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 19)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 12 + weightedForce edges criticalWeight criticalNodes 13 + weightedForce edges criticalWeight criticalNodes 14) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 10 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 0 5 6)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 0 5 6)).eval Root.exactRoot))) (vsub (Contact.triangle 0 5 6).witness (centers 0)) + vsmul ((orbitMass 10 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 0 5 6)).eval Root.exactRoot)) (vsub (Contact.triangle 0 5 6).witness (centers 5)) + vsmul ((orbitMass 10 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 0 5 6)).eval Root.exactRoot)) (vsub (Contact.triangle 0 5 6).witness (centers 6))) = (0,0)
    rw [(triangle_share 0 5 6).1,(triangle_share 0 5 6).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 19)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 20)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 15 + weightedForce edges criticalWeight criticalNodes 16 + weightedForce edges criticalWeight criticalNodes 17) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 9 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 0 5 7)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 0 5 7)).eval Root.exactRoot))) (vsub (Contact.triangle 0 5 7).witness (centers 0)) + vsmul ((orbitMass 9 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 0 5 7)).eval Root.exactRoot)) (vsub (Contact.triangle 0 5 7).witness (centers 5)) + vsmul ((orbitMass 9 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 0 5 7)).eval Root.exactRoot)) (vsub (Contact.triangle 0 5 7).witness (centers 7))) = (0,0)
    rw [(triangle_share 0 5 7).1,(triangle_share 0 5 7).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 20)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 21)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 18 + weightedForce edges criticalWeight criticalNodes 19 + weightedForce edges criticalWeight criticalNodes 20) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 11 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 1 8 13)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 1 8 13)).eval Root.exactRoot))) (vsub (Contact.triangle 1 8 13).witness (centers 1)) + vsmul ((orbitMass 11 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 1 8 13)).eval Root.exactRoot)) (vsub (Contact.triangle 1 8 13).witness (centers 8)) + vsmul ((orbitMass 11 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 1 8 13)).eval Root.exactRoot)) (vsub (Contact.triangle 1 8 13).witness (centers 13))) = (0,0)
    rw [(triangle_share 1 8 13).1,(triangle_share 1 8 13).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 21)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 22)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 21 + weightedForce edges criticalWeight criticalNodes 22 + weightedForce edges criticalWeight criticalNodes 23) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 12 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 1 12 20)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 1 12 20)).eval Root.exactRoot))) (vsub (Contact.triangle 1 12 20).witness (centers 1)) + vsmul ((orbitMass 12 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 1 12 20)).eval Root.exactRoot)) (vsub (Contact.triangle 1 12 20).witness (centers 12)) + vsmul ((orbitMass 12 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 1 12 20)).eval Root.exactRoot)) (vsub (Contact.triangle 1 12 20).witness (centers 20))) = (0,0)
    rw [(triangle_share 1 12 20).1,(triangle_share 1 12 20).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 22)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 23)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 24 + weightedForce edges criticalWeight criticalNodes 25 + weightedForce edges criticalWeight criticalNodes 26) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 11 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 3 6 14)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 3 6 14)).eval Root.exactRoot))) (vsub (Contact.triangle 3 6 14).witness (centers 3)) + vsmul ((orbitMass 11 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 3 6 14)).eval Root.exactRoot)) (vsub (Contact.triangle 3 6 14).witness (centers 6)) + vsmul ((orbitMass 11 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 3 6 14)).eval Root.exactRoot)) (vsub (Contact.triangle 3 6 14).witness (centers 14))) = (0,0)
    rw [(triangle_share 3 6 14).1,(triangle_share 3 6 14).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 23)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 24)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 27 + weightedForce edges criticalWeight criticalNodes 28 + weightedForce edges criticalWeight criticalNodes 29) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 12 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 3 11 23)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 3 11 23)).eval Root.exactRoot))) (vsub (Contact.triangle 3 11 23).witness (centers 3)) + vsmul ((orbitMass 12 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 3 11 23)).eval Root.exactRoot)) (vsub (Contact.triangle 3 11 23).witness (centers 11)) + vsmul ((orbitMass 12 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 3 11 23)).eval Root.exactRoot)) (vsub (Contact.triangle 3 11 23).witness (centers 23))) = (0,0)
    rw [(triangle_share 3 11 23).1,(triangle_share 3 11 23).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 24)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 25)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 30 + weightedForce edges criticalWeight criticalNodes 31 + weightedForce edges criticalWeight criticalNodes 32) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 13 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 4 7 10)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 4 7 10)).eval Root.exactRoot))) (vsub (Contact.triangle 4 7 10).witness (centers 4)) + vsmul ((orbitMass 13 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 4 7 10)).eval Root.exactRoot)) (vsub (Contact.triangle 4 7 10).witness (centers 7)) + vsmul ((orbitMass 13 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 4 7 10)).eval Root.exactRoot)) (vsub (Contact.triangle 4 7 10).witness (centers 10))) = (0,0)
    rw [(triangle_share 4 7 10).1,(triangle_share 4 7 10).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 25)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 26)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 33 + weightedForce edges criticalWeight criticalNodes 34 + weightedForce edges criticalWeight criticalNodes 35) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 14 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 4 8 18)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 4 8 18)).eval Root.exactRoot))) (vsub (Contact.triangle 4 8 18).witness (centers 4)) + vsmul ((orbitMass 14 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 4 8 18)).eval Root.exactRoot)) (vsub (Contact.triangle 4 8 18).witness (centers 8)) + vsmul ((orbitMass 14 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 4 8 18)).eval Root.exactRoot)) (vsub (Contact.triangle 4 8 18).witness (centers 18))) = (0,0)
    rw [(triangle_share 4 8 18).1,(triangle_share 4 8 18).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 26)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 27)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 36 + weightedForce edges criticalWeight criticalNodes 37 + weightedForce edges criticalWeight criticalNodes 38) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 15 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 4 10 17)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 4 10 17)).eval Root.exactRoot))) (vsub (Contact.triangle 4 10 17).witness (centers 4)) + vsmul ((orbitMass 15 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 4 10 17)).eval Root.exactRoot)) (vsub (Contact.triangle 4 10 17).witness (centers 10)) + vsmul ((orbitMass 15 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 4 10 17)).eval Root.exactRoot)) (vsub (Contact.triangle 4 10 17).witness (centers 17))) = (0,0)
    rw [(triangle_share 4 10 17).1,(triangle_share 4 10 17).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 27)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 28)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 39 + weightedForce edges criticalWeight criticalNodes 40 + weightedForce edges criticalWeight criticalNodes 41) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 14 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 5 6 15)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 5 6 15)).eval Root.exactRoot))) (vsub (Contact.triangle 5 6 15).witness (centers 5)) + vsmul ((orbitMass 14 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 5 6 15)).eval Root.exactRoot)) (vsub (Contact.triangle 5 6 15).witness (centers 6)) + vsmul ((orbitMass 14 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 5 6 15)).eval Root.exactRoot)) (vsub (Contact.triangle 5 6 15).witness (centers 15))) = (0,0)
    rw [(triangle_share 5 6 15).1,(triangle_share 5 6 15).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 28)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 29)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 42 + weightedForce edges criticalWeight criticalNodes 43 + weightedForce edges criticalWeight criticalNodes 44) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 13 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 5 7 9)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 5 7 9)).eval Root.exactRoot))) (vsub (Contact.triangle 5 7 9).witness (centers 5)) + vsmul ((orbitMass 13 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 5 7 9)).eval Root.exactRoot)) (vsub (Contact.triangle 5 7 9).witness (centers 7)) + vsmul ((orbitMass 13 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 5 7 9)).eval Root.exactRoot)) (vsub (Contact.triangle 5 7 9).witness (centers 9))) = (0,0)
    rw [(triangle_share 5 7 9).1,(triangle_share 5 7 9).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 29)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 30)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 45 + weightedForce edges criticalWeight criticalNodes 46 + weightedForce edges criticalWeight criticalNodes 47) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 15 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 5 9 16)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 5 9 16)).eval Root.exactRoot))) (vsub (Contact.triangle 5 9 16).witness (centers 5)) + vsmul ((orbitMass 15 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 5 9 16)).eval Root.exactRoot)) (vsub (Contact.triangle 5 9 16).witness (centers 9)) + vsmul ((orbitMass 15 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 5 9 16)).eval Root.exactRoot)) (vsub (Contact.triangle 5 9 16).witness (centers 16))) = (0,0)
    rw [(triangle_share 5 9 16).1,(triangle_share 5 9 16).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 30)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 31)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 48 + weightedForce edges criticalWeight criticalNodes 49 + weightedForce edges criticalWeight criticalNodes 50) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 16 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 6 14 21)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 6 14 21)).eval Root.exactRoot))) (vsub (Contact.triangle 6 14 21).witness (centers 6)) + vsmul ((orbitMass 16 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 6 14 21)).eval Root.exactRoot)) (vsub (Contact.triangle 6 14 21).witness (centers 14)) + vsmul ((orbitMass 16 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 6 14 21)).eval Root.exactRoot)) (vsub (Contact.triangle 6 14 21).witness (centers 21))) = (0,0)
    rw [(triangle_share 6 14 21).1,(triangle_share 6 14 21).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 31)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 32)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 51 + weightedForce edges criticalWeight criticalNodes 52 + weightedForce edges criticalWeight criticalNodes 53) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 17 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 7 9 19)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 7 9 19)).eval Root.exactRoot))) (vsub (Contact.triangle 7 9 19).witness (centers 7)) + vsmul ((orbitMass 17 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 7 9 19)).eval Root.exactRoot)) (vsub (Contact.triangle 7 9 19).witness (centers 9)) + vsmul ((orbitMass 17 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 7 9 19)).eval Root.exactRoot)) (vsub (Contact.triangle 7 9 19).witness (centers 19))) = (0,0)
    rw [(triangle_share 7 9 19).1,(triangle_share 7 9 19).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 32)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 33)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 54 + weightedForce edges criticalWeight criticalNodes 55 + weightedForce edges criticalWeight criticalNodes 56) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 17 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 7 10 19)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 7 10 19)).eval Root.exactRoot))) (vsub (Contact.triangle 7 10 19).witness (centers 7)) + vsmul ((orbitMass 17 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 7 10 19)).eval Root.exactRoot)) (vsub (Contact.triangle 7 10 19).witness (centers 10)) + vsmul ((orbitMass 17 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 7 10 19)).eval Root.exactRoot)) (vsub (Contact.triangle 7 10 19).witness (centers 19))) = (0,0)
    rw [(triangle_share 7 10 19).1,(triangle_share 7 10 19).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 33)
  · change (divergence (fun e => (edges e).1) (fun e => (edges e).2) (weightedForce edges criticalWeight criticalNodes) (contactVertex 34)) = (0,0)
    rw [incomingSum_eq]
    change (weightedForce edges criticalWeight criticalNodes 57 + weightedForce edges criticalWeight criticalNodes 58 + weightedForce edges criticalWeight criticalNodes 59) = (0,0)
    simp only [rod_force]
    change (vsmul ((orbitMass 16 / (2:ℝ))*(1-((WeightExpr.firstShare (Contact.triangle 8 13 22)).eval Root.exactRoot)-((WeightExpr.secondShare (Contact.triangle 8 13 22)).eval Root.exactRoot))) (vsub (Contact.triangle 8 13 22).witness (centers 8)) + vsmul ((orbitMass 16 / (2:ℝ))*((WeightExpr.firstShare (Contact.triangle 8 13 22)).eval Root.exactRoot)) (vsub (Contact.triangle 8 13 22).witness (centers 13)) + vsmul ((orbitMass 16 / (2:ℝ))*((WeightExpr.secondShare (Contact.triangle 8 13 22)).eval Root.exactRoot)) (vsub (Contact.triangle 8 13 22).witness (centers 22))) = (0,0)
    rw [(triangle_share 8 13 22).1,(triangle_share 8 13 22).2]
    exact triangle_moment _ _ _ _ _ (determinant_nonzero 34)

def CenterEquilibrium : Prop := ∀ i : Fin 23, nodeForce criticalNodes (centerVertex i) = (0,0)

theorem actual_free (h : CenterEquilibrium) : FreeEquilibrium := by
  intro i
  refine Fin.addCases (m := 23) (n := 20) (fun k => ?_) (fun j => ?_) i
  · exact h k
  · have f := face_equilibrium j
    have hlabel : ∀ k : Fin 20, Fin.natAdd 15 (Fin.natAdd 23 k) = contactVertex (triangleSource k) := by decide +kernel
    rw [hlabel]
    exact f

theorem lower_of_centers (center : CenterEquilibrium) (analytic : WholeSimplex exactResponse)
    {ρ : ℝ} (z : Physical ρ) : radius ≤ ρ :=
  physical_radius_lower (actual_free center) boundary_equilibrium analytic z

end
end DiskCovering.N24.Lower.Candidate
