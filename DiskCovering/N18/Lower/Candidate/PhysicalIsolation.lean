module

public import DiskCovering.N18.Root.Expansion
public import DiskCovering.N18.Lower.Candidate.Embedding
public import DiskCovering.Energy.Graph.AnchorIsolation
public import DiskCovering.N18.Lower.Candidate.MatrixAlgebra
public import DiskCovering.N18.Lower.Candidate.MatrixCertificate

@[expose] public section

/-! The local lower bound for the actual 72 rods.  All displacement
coordinates below come from the arbitrary physical points supplied by the
competitor.  The matrix is the same-root matrix in `MatrixDefinition`, and
its positivity is the checked theorem in `MatrixCertificate`.

Only the eleven moving boundary anchors are restricted to the small ball;
the eighteen centers and sixteen active face witnesses remain arbitrary.
-/

namespace DiskCovering.N18.Lower.Candidate.PhysicalIsolation
open Root (radius radius_pos)
open Geometry.Basic (dot length_nonneg length_sq sqNorm vsub)

open scoped BigOperators Matrix
open DiskCovering.N18.Lower.Candidate.IsolationMatrix

noncomputable section

/-- Insert arbitrary physical nodes into the first ninety coordinates.
The radius, rod weights, and anchor multipliers retain their root values. -/
def geometryOf (z : Fin 46 → Point) : Root.Vector := fun j =>
  if h : j.val < 90 then
    if j.val % 2 = 0 then (z ⟨j.val / 2 + 1,by omega⟩).1
    else (z ⟨j.val / 2 + 1,by omega⟩).2
  else Root.vector j

def fullMove (z : Fin 46 → Point) : Root.Vector := geometryOf z - Root.vector

def move (z : Fin 46 → Point) : Coordinate → ℝ := fun i =>
  fullMove z (geometricIndex i)

def lift (d : Coordinate → ℝ) : Root.Vector := fun j =>
  if h : j.val < 90 then d ⟨j.val,h⟩ else 0

@[simp] theorem lift_geometricIndex (d : Coordinate → ℝ) (i : Coordinate) :
    lift d (geometricIndex i) = d i := by
  simp [lift,geometricIndex,i.isLt]

@[simp] theorem geometricIndex_injective (i j : Coordinate) :
    geometricIndex i = geometricIndex j ↔ i = j := by
  simp [geometricIndex,Fin.ext_iff]

theorem fullMove_zero_late (z : Fin 46 → Point) (j : Root.Dim)
    (hj : 90 ≤ j.val) : fullMove z j = 0 := by
  simp [fullMove,geometryOf,not_lt.mpr hj]

theorem fullMove_eq_lift (z : Fin 46 → Point) : fullMove z = lift (move z) := by
  funext j
  by_cases hj : j.val < 90
  · simp only [lift,dite_eq_left hj,move]
    rfl
  · rw [fullMove_zero_late z j (by omega)]
    simp [lift,hj]

theorem root_add_fullMove (z : Fin 46 → Point) :
    Root.vector + fullMove z = geometryOf z := by
  unfold fullMove
  abel

theorem geometryOf_node (z : Fin 46 → Point) (hbase : z 0 = (1,0))
    (n : Fin 46) : Root.node (geometryOf z) n = z n := by
  fin_cases n <;> simp [Root.node,geometryOf,hbase]

theorem physical_displacement (z : Fin 46 → Point) (hbase : z 0 = (1,0))
    (n : Fin 46) :
    Root.displacementNode (fullMove z) n = vsub (z n) (Root.node Root.vector n) := by
  rw [Root.displacementNode_eq Root.vector (fullMove z) n,
    root_add_fullMove,geometryOf_node z hbase]

def rodIndex (e : Fin 72) : Constraint := ⟨e.val,by omega⟩
def anchorIndex (i : Fin 11) : Constraint := ⟨72+i.val,by omega⟩

@[simp] theorem constraint_rod (e : Fin 72) :
    Root.constraint (rodIndex e) =
      Root.rodPolynomial (Root.rod e).1 (Root.rod e).2 := by
  simp [Root.constraint,rodIndex,e.isLt]

@[simp] theorem constraint_anchor (i : Fin 11) :
    Root.constraint (anchorIndex i) = Root.anchorPolynomial i := by
  have h : ¬72+i.val<72 := by omega
  simp [Root.constraint,anchorIndex,h]

@[simp] theorem weight_rod (e : Fin 72) :
    DiskCovering.N18.Lower.Candidate.IsolationMatrix.weight (rodIndex e) = Root.weight e := rfl

@[simp] theorem weight_anchor (i : Fin 11) :
    DiskCovering.N18.Lower.Candidate.IsolationMatrix.weight (anchorIndex i) = Root.multiplier i := by
  unfold DiskCovering.N18.Lower.Candidate.IsolationMatrix.weight multiplierIndex anchorIndex Root.multiplier
  apply congrArg Root.vector
  apply Fin.ext
  change 91+(72+i.val)=163+i.val
  omega

private def movingAnchor (i : Fin 11) : Fin 46 := ⟨i.val + 1, by omega⟩

private theorem quadraticPart_rod (z : Fin 46 → Point) (hbase : z 0 = (1,0))
    (e : Fin 72) :
    (Root.constraint (rodIndex e)).quadraticPart (fullMove z) =
      Energy.Graph.AnchorIsolation.rodVariation Root.rod (Root.node Root.vector) z e := by
  rw [constraint_rod, Root.rod_quadraticPart, physical_displacement z hbase,
    physical_displacement z hbase]
  rfl

private theorem quadraticPart_anchor (z : Fin 46 → Point) (hbase : z 0 = (1,0))
    (i : Fin 11) :
    (Root.constraint (anchorIndex i)).quadraticPart (fullMove z) =
      Energy.Graph.AnchorIsolation.anchorVariation movingAnchor (Root.node Root.vector) z i := by
  rw [constraint_anchor, Root.anchor_quadraticPart, physical_displacement z hbase]
  rfl

private theorem directional_rod (z : Fin 46 → Point) (hbase : z 0 = (1,0))
    (e : Fin 72) :
    (Root.constraint (rodIndex e)).directional Root.vector (fullMove z) =
      Energy.Graph.AnchorIsolation.rodLinear Root.rod (Root.node Root.vector) z e := by
  rw [constraint_rod, Root.rod_directional, physical_displacement z hbase,
    physical_displacement z hbase, fullMove_zero_late z Root.radiusIndex (by decide),
    sub_zero]
  rfl

private theorem directional_anchor (z : Fin 46 → Point) (hbase : z 0 = (1,0))
    (i : Fin 11) :
    (Root.constraint (anchorIndex i)).directional Root.vector (fullMove z) =
      2 * dot (Root.node Root.vector (movingAnchor i))
        (vsub (z (movingAnchor i)) (Root.node Root.vector (movingAnchor i))) := by
  rw [constraint_anchor, Root.anchor_directional, physical_displacement z hbase]
  rfl

private theorem physical_work (z : Fin 46 → Point) (hbase : z 0 = (1,0)) :
    (∑ e : Fin 72, Root.weight e *
      Energy.Graph.AnchorIsolation.rodLinear Root.rod (Root.node Root.vector) z e) +
    (∑ i : Fin 11, Root.multiplier i * (2 * dot (Root.node Root.vector (movingAnchor i))
      (vsub (z (movingAnchor i)) (Root.node Root.vector (movingAnchor i))))) = 0 := by
  have h := Root.weighted_directional_zero (fullMove z) (fullMove_zero_late z)
  change (∑ k : Constraint, DiskCovering.N18.Lower.Candidate.IsolationMatrix.weight k *
    (Root.constraint k).directional Root.vector (fullMove z)) = 0 at h
  rw [Fin.sum_univ_add (a := 72) (b := 11)] at h
  change (∑ e : Fin 72, DiskCovering.N18.Lower.Candidate.IsolationMatrix.weight (rodIndex e) *
      (Root.constraint (rodIndex e)).directional Root.vector (fullMove z)) +
    (∑ i : Fin 11, DiskCovering.N18.Lower.Candidate.IsolationMatrix.weight (anchorIndex i) *
      (Root.constraint (anchorIndex i)).directional Root.vector (fullMove z)) = 0 at h
  simpa only [weight_rod, weight_anchor, directional_rod z hbase,
    directional_anchor z hbase] using h

/-- Evaluating a finite Kronecker coordinate sum exactly recovers the
geometric lift, including its zero values in coordinates 90--173. -/
theorem coordinate_sum (d : Coordinate → ℝ) (j : Root.Dim) :
    (∑ i : Coordinate, if j=geometricIndex i then d i else 0) = lift d j := by
  by_cases hj : j.val < 90
  · let t : Coordinate := ⟨j.val,hj⟩
    have he : j=geometricIndex t := by apply Fin.ext; rfl
    rw [he]
    simp only [geometricIndex_injective,lift_geometricIndex]
    simp
  · have he (i : Coordinate) : j ≠ geometricIndex i := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [geometricIndex] at hv
      omega
    simp [he,lift,hj]

private theorem single_quadratic_term (d : Coordinate → ℝ)
    (t : Root.Dim × Root.Dim × ℚ) :
    (∑ i : Coordinate, ∑ j : Coordinate,
      d i * (if t.1=geometricIndex i ∧ t.2.1=geometricIndex j
        then (t.2.2 : ℝ) else 0) * d j) =
      (t.2.2 : ℝ) * lift d t.1 * lift d t.2.1 := by
  calc
    _ = (∑ i : Coordinate, if t.1=geometricIndex i then d i else 0) *
        (t.2.2 : ℝ) *
        (∑ j : Coordinate, if t.2.1=geometricIndex j then d j else 0) := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hi : t.1 = geometricIndex i
      · by_cases hj : t.2.1 = geometricIndex j
        · rw [ite_eq_left ⟨hi,hj⟩, ite_eq_left hi, ite_eq_left hj]
        · rw [ite_eq_right (show ¬(t.1 = geometricIndex i ∧ t.2.1 = geometricIndex j) from
            fun h => hj h.2), ite_eq_left hi, ite_eq_right hj]
          simp
      · by_cases hj : t.2.1 = geometricIndex j
        · rw [ite_eq_right (show ¬(t.1 = geometricIndex i ∧ t.2.1 = geometricIndex j) from
            fun h => hi h.1), ite_eq_right hi, ite_eq_left hj]
          simp
        · rw [ite_eq_right (show ¬(t.1 = geometricIndex i ∧ t.2.1 = geometricIndex j) from
            fun h => hi h.1), ite_eq_right hi, ite_eq_right hj]
          simp
    _ = _ := by rw [coordinate_sum,coordinate_sum]; ring

private theorem quadratic_list_action
    (l : List (Root.Dim × Root.Dim × ℚ)) (d : Coordinate → ℝ) :
    (∑ i : Coordinate, ∑ j : Coordinate,
      d i * (l.map (fun t =>
        if t.1=geometricIndex i ∧ t.2.1=geometricIndex j
        then (t.2.2 : ℝ) else 0)).sum * d j) =
    (l.map (fun t => (t.2.2 : ℝ) * lift d t.1 * lift d t.2.1)).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
      simp only [List.map_cons,List.sum_cons,mul_add,add_mul,
        Finset.sum_add_distrib]
      rw [single_quadratic_term,ih]

theorem coefficient_quadraticPart (k : Constraint) (d : Coordinate → ℝ) :
    DiskCovering.N18.Lower.Candidate.DiagonalPositive.qform (fun i j => (quadraticCoefficient k i j : ℝ)) d =
      (Root.constraint k).quadraticPart (lift d) := by
  unfold DiskCovering.N18.Lower.Candidate.DiagonalPositive.qform quadraticCoefficient Root.Polynomial.quadraticPart
  simp only [Rat.cast_list_sum,List.map_map,Function.comp_def,apply_ite,Rat.cast_zero]
  exact quadratic_list_action _ d

theorem matrix_action_directional (z : Fin 46 → Point) (k : Constraint) :
    (∑ i : Coordinate, A k i * move z i) =
      (Root.constraint k).directional Root.vector (fullMove z) := by
  unfold Root.Polynomial.directional
  rw [Fin.sum_univ_add (a := 90) (b := 84)]
  have hz (j : Fin 84) : fullMove z (Fin.natAdd 90 j) = 0 := by
    apply fullMove_zero_late
    simp [Fin.natAdd]
  simp only [hz,mul_zero,Finset.sum_const_zero,add_zero]
  rfl

private theorem matrix_quadratic_physical (z : Fin 46 → Point) (hbase : z 0 = (1,0)) :
    (∑ k : Constraint, DiskCovering.N18.Lower.Candidate.IsolationMatrix.weight k *
      DiskCovering.N18.Lower.Candidate.DiagonalPositive.qform (fun i j => (quadraticCoefficient k i j : ℝ)) (move z)) =
      (∑ e : Fin 72, Root.weight e *
        Energy.Graph.AnchorIsolation.rodVariation Root.rod (Root.node Root.vector) z e) +
        ∑ i : Fin 11, Root.multiplier i *
          Energy.Graph.AnchorIsolation.anchorVariation movingAnchor (Root.node Root.vector) z i := by
  simp_rw [coefficient_quadraticPart,← fullMove_eq_lift]
  rw [Fin.sum_univ_add (a := 72) (b := 11)]
  change (∑ e : Fin 72, DiskCovering.N18.Lower.Candidate.IsolationMatrix.weight (rodIndex e) *
      (Root.constraint (rodIndex e)).quadraticPart (fullMove z)) +
    (∑ i : Fin 11, DiskCovering.N18.Lower.Candidate.IsolationMatrix.weight (anchorIndex i) *
      (Root.constraint (anchorIndex i)).quadraticPart (fullMove z)) = _
  simp only [weight_rod, weight_anchor, quadraticPart_rod z hbase, quadraticPart_anchor z hbase]

private theorem matrix_jacobian_physical (z : Fin 46 → Point) (hbase : z 0 = (1,0)) :
    (∑ k : Constraint, gramWeight k * (∑ i : Coordinate, A k i * move z i)^2) =
      (∑ e : Fin 72, (Root.weight e *
        Energy.Graph.AnchorIsolation.rodLinear Root.rod (Root.node Root.vector) z e)^2) +
        (7/625 : ℝ)^2 * ∑ i : Fin 11, (2 * dot (Root.node Root.vector (movingAnchor i))
          (vsub (z (movingAnchor i)) (Root.node Root.vector (movingAnchor i))))^2 := by
  simp_rw [matrix_action_directional]
  rw [Fin.sum_univ_add (a := 72) (b := 11)]
  change (∑ e : Fin 72, gramWeight (rodIndex e) *
      ((Root.constraint (rodIndex e)).directional Root.vector (fullMove z))^2) +
    (∑ i : Fin 11, gramWeight (anchorIndex i) *
      ((Root.constraint (anchorIndex i)).directional Root.vector (fullMove z))^2) = _
  have hr (e : Fin 72) : gramWeight (rodIndex e) = (Root.weight e)^2 := by
    simp [gramWeight,rodIndex,e.isLt,DiskCovering.N18.Lower.Candidate.IsolationMatrix.weight,multiplierIndex,Root.weight]
  have ha (i : Fin 11) : gramWeight (anchorIndex i) = (7/625 : ℝ)^2 := by
    simp [gramWeight,anchorIndex,show ¬72+i.val<72 by omega]
  simp_rw [hr, ha, directional_rod z hbase, directional_anchor z hbase]
  rw [Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro e _
    ring
  · rfl

private theorem anchorVariation_coordinates (z : Fin 46 → Point) (hbase : z 0 = (1,0))
    (i : Fin 11) :
    Energy.Graph.AnchorIsolation.anchorVariation movingAnchor (Root.node Root.vector) z i =
      (move z ⟨2*i.val,by omega⟩)^2 + (move z ⟨2*i.val+1,by omega⟩)^2 := by
  unfold Energy.Graph.AnchorIsolation.anchorVariation
  rw [← physical_displacement z hbase]
  simp [movingAnchor, Root.displacementNode, sqNorm, move, geometricIndex]

private theorem matrix_anchor_physical (z : Fin 46 → Point) (hbase : z 0 = (1,0)) :
    (∑ i : Fin 22, (move z ⟨i.val,by omega⟩)^2) =
      ∑ i : Fin 11, Energy.Graph.AnchorIsolation.anchorVariation movingAnchor (Root.node Root.vector) z i := by
  simp_rw [anchorVariation_coordinates z hbase]
  simp only [Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero]
  norm_num
  ring

/-- The checked matrix represents the common augmented form on physical nodes. -/
private theorem H_eq_augmented (z : Fin 46 → Point) (hbase : z 0 = (1,0)) :
    DiskCovering.N18.Lower.Candidate.DiagonalPositive.qform H (move z) =
      Energy.Graph.AnchorIsolation.augmented Root.rod movingAnchor (Root.node Root.vector) z
        Root.weight Root.multiplier 400 (7/625) (69/50000) := by
  rw [qform_H, matrix_quadratic_physical z hbase,
    matrix_jacobian_physical z hbase, matrix_anchor_physical z hbase]
  rfl

theorem nodes_eq_root_of_move_zero (z : Fin 46 → Point)
    (hbase : z 0 = (1,0)) (hmove : move z = 0) (n : Fin 46) :
    z n = Root.node Root.vector n := by
  have hz : fullMove z = 0 := by
    rw [fullMove_eq_lift,hmove]
    funext j
    simp [lift]
  have hg : geometryOf z = Root.vector := by
    have h := root_add_fullMove z
    simpa only [hz,add_zero] using h.symm
  rw [← geometryOf_node z hbase n,hg]

/-- A competitor with all rods at most the root radius and anchors in the
certified ball is precisely the same root configuration. Free-node motions
are forced to vanish by the checked ninety-dimensional positive form. -/
theorem physical_uniqueness (z : Fin 46 → Point) (hbase : z 0 = (1,0))
    (hunit : ∀ i : Fin 12, sqNorm (z ⟨i.val,by omega⟩) = 1)
    (hrods : ∀ e : Fin 72, sqDist (z (Root.rod e).1) (z (Root.rod e).2) ≤ radius^2)
    (hnear : (∑ i : Fin 11, sqDist (z ⟨i.val+1,by omega⟩) (referenceAnchor i)) ≤
      (7/60 : ℝ)^2) : ∀ n, z n = Root.node Root.vector n := by
  have hz := Energy.Graph.AnchorIsolation.realization_eq_of_augmented_positive
    Root.rod movingAnchor (Root.node Root.vector) z Root.weight Root.multiplier
    (radius^2) 400 (7/625) (69/50000) ((7/60)^2)
    (fun e => (Root.weight_pos e).le) (fun i => (Root.multiplier_bounds i).1.le)
    (by norm_num) (by norm_num) Root.rod_sqDist hrods
    (fun i => Root.anchor_sqNorm i.succ) (fun i => hunit i.succ)
    (physical_work z hbase) (by
      simpa only [Energy.Graph.AnchorIsolation.anchorVariation, sqDist, sqNorm, vsub, movingAnchor,
        referenceAnchor_eq, Root.anchor, Fin.val_succ] using hnear)
    (by norm_num) (by
      intro hne
      rw [← H_eq_augmented z hbase]
      apply DiskCovering.N18.Lower.Candidate.IsolationMatrix.positive
      intro hmove
      exact hne (funext (nodes_eq_root_of_move_zero z hbase hmove)))
  exact congrFun hz

/-- The candidate LOCAL leaves require exactly this theorem. It is proved
from the actual root, its KKT equations, and the actual matrix certificate. -/
theorem localLowerBound : LocalLowerBound := by
  intro r hr0 hr z hbase hunit hrods hnear
  have hsq (e : Fin 72) :
      sqDist (z (Root.rod e).1) (z (Root.rod e).2) ≤ r^2 := by
    have h := hrods e
    have hn := length_nonneg (vsub (z (Root.rod e).1) (z (Root.rod e).2))
    have he := length_sq (vsub (z (Root.rod e).1) (z (Root.rod e).2))
    change _ = sqDist (z (Root.rod e).1) (z (Root.rod e).2) at he
    nlinarith
  have hroot : ∀ e : Fin 72,
      sqDist (z (Root.rod e).1) (z (Root.rod e).2) ≤ radius^2 := by
    intro e
    have hs := hsq e
    nlinarith [radius_pos]
  have hn := physical_uniqueness z hbase hunit hroot
    (by simpa only [isolationRadius,Rat.cast_div,Rat.cast_ofNat] using hnear)
  have hs := hsq 0
  rw [hn,hn,Root.rod_sqDist] at hs
  nlinarith [radius_pos]

end
end DiskCovering.N18.Lower.Candidate.PhysicalIsolation

namespace DiskCovering.N18.Lower.Candidate

/-- Public, premise-free local lower bound for the actual 46-node candidate. -/
theorem localLowerBound : LocalLowerBound := PhysicalIsolation.localLowerBound

end DiskCovering.N18.Lower.Candidate
