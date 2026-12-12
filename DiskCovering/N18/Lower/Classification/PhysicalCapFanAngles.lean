module

public import DiskCovering.N18.Lower.Classification.CapFanLabeling
public import DiskCovering.N18.Lower.Classification.PhysicalOwnerTurns
public import DiskCovering.N18.Lower.Classification.PhysicalAngleLift

@[expose] public section

/-!
The actual cap/fan owner permutation determines the physical anchor angles.
For the reverse orientation the whole position family is reflected once;
the anchor is the left endpoint of the actual current owner. Thus it is
still shared by the current and next MODEL owners. Integer lifts keep the
complete responsibility arcs across the seam.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Root (arcCapA)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.Census Census.PhysicalAngleBase
open Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section

variable {R : ℝ} {P : StrictInput R} {L : RawInnerLabeling P}

namespace RawCapFanLabeling

variable (A : RawCapFanLabeling P L)

theorem boundary_pos (_A : RawCapFanLabeling P L) : 0<L.branch.B := by
  rw [← L.boundary_count]
  exact P.boundary.count_pos

def ownerStart : Int := (A.ownerOrder ⟨0,A.boundary_pos⟩).val

def rawAnchorTurn (z : Int) : ℝ :=
  if A.reversed then P.ownerTurn (A.ownerStart-z)
  else P.ownerTurn (A.ownerStart+z+1)

def anchorLift (z : Int) : ℝ :=
  if A.reversed then -P.ownerTurn (A.ownerStart-z)
  else P.ownerTurn (A.ownerStart+z+1)

def anchorTheta (i : Fin L.branch.B) : ℝ := A.anchorLift i.val

def framePoint (p : Point) : Point := if A.reversed then (p.1,-p.2) else p

@[simp] theorem framePoint_origin : A.framePoint (0,0)=(0,0) := by
  cases h : A.reversed <;> simp [framePoint,h]

theorem framePoint_sqDist (p q : Point) :
    sqDist (A.framePoint p) (A.framePoint q)=sqDist p q := by
  cases h : A.reversed <;> simp only [framePoint,h,ite_true]
  · rfl
  · unfold sqDist
    ring

theorem framePoint_boundary (z : Int) :
    A.framePoint (boundaryPoint (A.rawAnchorTurn z))=boundaryPoint (A.anchorLift z) := by
  cases h : A.reversed
  · simp [framePoint,rawAnchorTurn,anchorLift,h]
  · ext <;> simp [framePoint,rawAnchorTurn,anchorLift,h,boundaryPoint,
      mul_neg,Real.cos_neg,Real.sin_neg]

private theorem ownerIndex_pred (z : Int) :
    P.ownerIndex (z-1)=(finRotate P.boundary.count).symm (P.ownerIndex z) := by
  apply (finRotate P.boundary.count).injective
  rw [Equiv.apply_symm_apply,← P.ownerIndex_succ]
  congr 1
  ring

private theorem owner_order_nat (n : Nat) (hn : n<L.branch.B) :
    A.ownerOrder ⟨n,hn⟩=P.ownerIndex
      (if A.reversed then A.ownerStart-(n : Int) else A.ownerStart+(n : Int)) := by
  induction n with
  | zero =>
      cases A.reversed <;> simp only [ite_true,Nat.cast_zero,
        sub_zero,add_zero,ownerStart]
      all_goals exact (P.ownerIndex_nat _).symm
  | succ n ih =>
      have hn' : n<L.branch.B := by omega
      have hnext : finRotate L.branch.B ⟨n,hn'⟩=⟨n+1,hn⟩ := by
        apply Fin.ext
        rw [finRotate_val,Nat.mod_eq_of_lt hn]
      have hperm := A.owner_next ⟨n,hn'⟩
      rw [hnext,ih hn'] at hperm
      cases h : A.reversed
      · simp only [h] at hperm ⊢
        rw [hperm,← P.ownerIndex_succ]
        congr 1
      · simp only [h,ite_true] at hperm ⊢
        rw [hperm,← ownerIndex_pred (P:=P)]
        congr 1
        push_cast
        ring

theorem owner_order (i : Fin L.branch.B) :
    A.ownerOrder i=P.ownerIndex
      (if A.reversed then A.ownerStart-(i.val : Int) else A.ownerStart+(i.val : Int)) :=
  A.owner_order_nat i.val i.isLt

/-- These are the TWO actual cells meeting at each model anchor. -/
theorem anchor_cells (i : Fin L.branch.B) :
    VoronoiCell P.diagram.center (P.boundary.owner (A.ownerOrder i))
      (boundaryPoint (A.rawAnchorTurn i.val)) ∧
    VoronoiCell P.diagram.center (P.boundary.owner
      (A.ownerOrder (finRotate L.branch.B i)))
      (boundaryPoint (A.rawAnchorTurn i.val)) := by
  have ho := A.owner_order i
  have hn := A.owner_next i
  cases h : A.reversed
  · simp only [h] at ho hn
    simp only [rawAnchorTurn,h,ho,hn]
    refine ⟨P.ownerTurn_end_cell (A.ownerStart+(i.val : Int)),?_⟩
    rw [← P.ownerIndex_succ]
    exact P.ownerTurn_start_cell (A.ownerStart+(i.val : Int)+1)
  · simp only [h,ite_true] at ho hn
    simp only [rawAnchorTurn,h,ite_true,ho,hn]
    refine ⟨P.ownerTurn_start_cell (A.ownerStart-(i.val : Int)),?_⟩
    rw [← ownerIndex_pred (P:=P)]
    have he := P.ownerTurn_end_cell (A.ownerStart-(i.val : Int)-1)
    simpa only [sub_add_cancel] using he

theorem anchorLift_add_periods (z q : Int) :
    A.anchorLift (z+q*(L.branch.B : Int))=A.anchorLift z+(q : ℝ) := by
  have hB : (L.branch.B : Int)=(P.boundary.count : Int) := by
    exact_mod_cast L.boundary_count.symm
  cases h : A.reversed
  · simp only [anchorLift,h]
    rw [hB]
    rw [show A.ownerStart+(z+q*(P.boundary.count : Int))+1=
      (A.ownerStart+z+1)+q*(P.boundary.count : Int) by ring]
    exact P.ownerTurn_add_periods _ q
  · simp only [anchorLift,h,ite_true]
    rw [hB]
    rw [show A.ownerStart-(z+q*(P.boundary.count : Int))=
      (A.ownerStart-z)+(-q)*(P.boundary.count : Int) by ring,
      P.ownerTurn_add_periods]
    push_cast
    ring

theorem liftTurn_anchorTheta (z : Int) :
    liftTurn A.boundary_pos A.anchorTheta z=A.anchorLift z := by
  have hz := cyclicIndex_decompose A.boundary_pos z
  change A.anchorLift ((cyclicIndex L.branch.B A.boundary_pos z).val : Int)+
    ((z/(L.branch.B : Int) : Int) : ℝ)=A.anchorLift z
  rw [← A.anchorLift_add_periods]
  congr 1
  exact hz.symm

theorem anchorLift_gap (z : Int) :
    0≤A.anchorLift (z+1)-A.anchorLift z ∧
      A.anchorLift (z+1)-A.anchorLift z≤9372/100000 := by
  cases h : A.reversed
  · have he := P.ownerTurn_succ_sub (A.ownerStart+z+1)
    have hl := (P.arc_pos (P.ownerIndex (A.ownerStart+z+1))).le
    have hu := (P.arc_lt_cap (P.ownerIndex (A.ownerStart+z+1))).le
    norm_num [arcCapA] at hu
    simp only [anchorLift,h,Bool.false_eq_true,ite_false]
    rw [show A.ownerStart+(z+1)+1=(A.ownerStart+z+1)+1 by ring]
    constructor <;> linarith
  · have he := P.ownerTurn_succ_sub (A.ownerStart-z-1)
    have hl := (P.arc_pos (P.ownerIndex (A.ownerStart-z-1))).le
    have hu := (P.arc_lt_cap (P.ownerIndex (A.ownerStart-z-1))).le
    norm_num [arcCapA] at hu
    simp only [anchorLift,h,ite_true]
    rw [show A.ownerStart-(z+1)=A.ownerStart-z-1 by ring]
    rw [sub_add_cancel] at he
    constructor <;> linarith

theorem anchor_gaps (i : Fin L.branch.B) :
    0≤successorGap A.boundary_pos A.anchorTheta i ∧
      successorGap A.boundary_pos A.anchorTheta i≤9372/100000 := by
  have hs := liftTurn_step A.boundary_pos A.anchorTheta (i.val : Int)
  rw [cyclicIndex_nat,A.liftTurn_anchorTheta,A.liftTurn_anchorTheta] at hs
  rw [← hs]
  exact A.anchorLift_gap i.val

end RawCapFanLabeling
end
end DiskCovering.N18.Lower.Classification.ActualDisk
