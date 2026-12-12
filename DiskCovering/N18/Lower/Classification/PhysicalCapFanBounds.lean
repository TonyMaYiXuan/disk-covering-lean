module

public import DiskCovering.N18.Lower.Classification.ActualFanOwners
public import DiskCovering.N18.Lower.Classification.CapFanOwnerOrder
public import DiskCovering.N18.Lower.Classification.CapFanRowAlgebra
public import DiskCovering.N18.Lower.Classification.PhysicalCapsFootprint
public import DiskCovering.N18.Lower.Classification.ActualCapPlacement

@[expose] public section

/-!
The finite fan-size bound is produced from the entire actual owner path.

Each retained owner shares an actual face with the same inner vertex.
Both endpoints of that owner's responsibility arc therefore lie in the
same radius-3*rho disk.  The decorated cap weights give the intervening
original-owner steps, including the responsibilities of removed owners.
Reversing a backwards path makes its integer lift increasing, after which
the proved whole-interval six-rod theorem applies.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators Classical
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section

variable {R : ℝ} (P : StrictInput R)

namespace ActualMixedFan

variable {L : RawInnerLabeling P} {i : Fin L.branch.k}
    (A : ActualMixedFan P L i)

/-- Every retained owner's first boundary anchor uses its actual path
face and this fan's actual inner site. -/
theorem ownerPath_start_three_rods
    (j : Fin ((A.bbi P).length+1)) (z : ℤ)
    (hz : P.ownerIndex z=A.ownerPath P j) :
    sqDist (boundaryPoint (P.ownerTurn z))
      (P.diagram.center (L.circle.vertex i))≤(3*P.rho)^2 := by
  apply P.owner_face_anchor_three_rods (A.pathFace P j.castSucc).val.val
    (L.circle.vertex i) (P.ownerIndex z) (A.pathFace P j.castSucc).property
  · rw [hz]
    exact A.ownerPath_first_mem P j
  · exact P.ownerTurn_start_cell z

/-- The last responsibility anchor is equally essential: omitting it
would count only the gaps between retained owners. -/
theorem ownerPath_end_three_rods
    (j : Fin ((A.bbi P).length+1)) (z : ℤ)
    (hz : P.ownerIndex z=A.ownerPath P j) :
    sqDist (boundaryPoint (P.ownerTurn (z+1)))
      (P.diagram.center (L.circle.vertex i))≤(3*P.rho)^2 := by
  apply P.owner_face_anchor_three_rods (A.pathFace P j.castSucc).val.val
    (L.circle.vertex i) (P.ownerIndex z) (A.pathFace P j.castSucc).property
  · rw [hz]
    exact A.ownerPath_first_mem P j
  · exact P.ownerTurn_end_cell z

private def forwardIndex {n : Nat} (reverse : Bool) (j : Fin (n+1)) : Fin (n+1) :=
  if reverse then ⟨n-j.val,by omega⟩ else j

/-- A direct physical bound for a literally placed cap word.  The
placement is the output of the actual root-cycle theorem; it asserts
positions of actual owners, not an angle or a fan-size bound. -/
theorem fan_weight_bound_of_positions
    (start : Fin P.boundary.count) (reverse : Bool) (base : Nat)
    (fan : DiskCovering.N18.Lower.Classification.Census.Fan) (hlen : fan.length=(A.bbi P).length)
    (hcaps : ∀ c∈fan, DiskCovering.N18.Lower.Classification.Census.CapDissection (P.boundary.count-11) c)
    (htotal : DiskCovering.N18.Lower.Classification.Census.fanWeight fan≤P.boundary.count)
    (howner : ∀ j : Fin ((A.bbi P).length+1),
      A.ownerPath P j=P.ownerIndex (ownerPosition P start reverse
        (base+DiskCovering.N18.Lower.Classification.Census.capPrefix fan j.val))) :
    DiskCovering.N18.Lower.Classification.Census.fanWeight fan≤P.boundary.count-9 := by
  let n := (A.bbi P).length
  let position : Fin (n+1) → ℤ := fun j =>
    ownerPosition P start reverse
      (base+DiskCovering.N18.Lower.Classification.Census.capPrefix fan (forwardIndex reverse j).val)
  have hB : P.boundary.count≤13 := by
    have hb := L.boundary_branches P
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    omega
  have hweight (j : Fin fan.length) : DiskCovering.N18.Lower.Classification.Census.capWeight (fan.get j)≤3 := by
    have hc := (hcaps (fan.get j) (List.get_mem fan j)).1
    unfold DiskCovering.N18.Lower.Classification.Census.capWeight
    omega
  have hlast : DiskCovering.N18.Lower.Classification.Census.capPrefix fan n=DiskCovering.N18.Lower.Classification.Census.fanWeight fan := by
    have hn : fan.length=n := hlen
    rw [← hn]
    exact DiskCovering.N18.Lower.Classification.Census.capPrefix_last fan
  have hspan : position (Fin.last n)=position 0+(DiskCovering.N18.Lower.Classification.Census.fanWeight fan : ℤ) := by
    cases hr : reverse <;>
      simp [position,forwardIndex,ownerPosition,hr,hlast] <;> ring
  have hstep : ∀ j : Fin n,
      0≤position j.succ-position j.castSucc ∧
      position j.succ-position j.castSucc≤3 := by
    intro j
    cases hr : reverse with
    | false =>
        let jj : Fin fan.length := ⟨j.val,by have hj := j.isLt; dsimp [n] at hj; omega⟩
        have hp := DiskCovering.N18.Lower.Classification.Census.capPrefix_step fan jj
        have hpz : (DiskCovering.N18.Lower.Classification.Census.capPrefix fan (j.val+1) : ℤ)=
            (DiskCovering.N18.Lower.Classification.Census.capPrefix fan j.val : ℤ)+(DiskCovering.N18.Lower.Classification.Census.capWeight (fan.get jj) : ℤ) := by
          exact_mod_cast hp
        have heq : position j.succ-position j.castSucc=
            (DiskCovering.N18.Lower.Classification.Census.capWeight (fan.get jj) : ℤ) := by
          simp only [position,forwardIndex,ownerPosition,hr,Bool.false_eq_true,
            ite_false,Fin.val_succ,Fin.val_castSucc,Nat.cast_add]
          rw [hpz]
          ring
        rw [heq]
        exact ⟨by exact_mod_cast Nat.zero_le (DiskCovering.N18.Lower.Classification.Census.capWeight (fan.get jj)),
          by exact_mod_cast hweight jj⟩
    | true =>
        let jj : Fin fan.length :=
          ⟨n-(j.val+1),by have hj := j.isLt; have hn : fan.length=n := hlen; omega⟩
        have hidx : n-j.val=jj.val+1 := by
          have hj := j.isLt
          dsimp [jj]
          omega
        have hp := DiskCovering.N18.Lower.Classification.Census.capPrefix_step fan jj
        have hpz : (DiskCovering.N18.Lower.Classification.Census.capPrefix fan (jj.val+1) : ℤ)=
            (DiskCovering.N18.Lower.Classification.Census.capPrefix fan jj.val : ℤ)+(DiskCovering.N18.Lower.Classification.Census.capWeight (fan.get jj) : ℤ) := by
          exact_mod_cast hp
        have heq : position j.succ-position j.castSucc=
            (DiskCovering.N18.Lower.Classification.Census.capWeight (fan.get jj) : ℤ) := by
          simp only [position,forwardIndex,ownerPosition,hr,
            ite_true,Fin.val_succ,Fin.val_castSucc,Nat.cast_add]
          rw [hidx]
          change (start.val : ℤ)-((base : ℤ)+(DiskCovering.N18.Lower.Classification.Census.capPrefix fan jj.val : ℤ))-
            ((start.val : ℤ)-((base : ℤ)+(DiskCovering.N18.Lower.Classification.Census.capPrefix fan (jj.val+1) : ℤ)))=_
          rw [hpz]
          ring
        rw [heq]
        exact ⟨by exact_mod_cast Nat.zero_le (DiskCovering.N18.Lower.Classification.Census.capWeight (fan.get jj)),
          by exact_mod_cast hweight jj⟩
  have hstart : ∀ j, sqDist (boundaryPoint (P.ownerTurn (position j)))
      (P.diagram.center (L.circle.vertex i))≤(3*P.rho)^2 := by
    intro j
    exact A.ownerPath_start_three_rods P (forwardIndex reverse j) (position j)
      (howner (forwardIndex reverse j)).symm
  have hend : ∀ j, sqDist (boundaryPoint (P.ownerTurn (position j+1)))
      (P.diagram.center (L.circle.vertex i))≤(3*P.rho)^2 := by
    intro j
    exact A.ownerPath_end_three_rods P (forwardIndex reverse j) (position j)
      (howner (forwardIndex reverse j)).symm
  exact P.owner_run_weight_bound position (DiskCovering.N18.Lower.Classification.Census.fanWeight fan) hspan htotal
    hstep hstart hend

end ActualMixedFan

namespace ActualCapPlacement

variable {L : RawInnerLabeling P} (A : ActualCapPlacement P L)

/-- Every produced actual fan obeys the finite generator's weight bound.
All placement and total-weight inputs below are theorems about A's actual
BBI owner cycle, rather than extra fields on the geometric cover. -/
theorem fan_bound (i : Fin L.branch.k) :
    DiskCovering.N18.Lower.Classification.Census.fanWeight (A.fan P i)≤P.boundary.count-9 := by
  apply (actualMixedFan P L i).fan_weight_bound_of_positions P
    (A.start P) (A.reversed P)
    (Census.CapFanGuardCount.fanPrefix (A.fans P) i.val)
    (A.fan P i) (A.fan_length P i) (A.fan_caps P i)
  · have h := DiskCovering.N18.Lower.Classification.Census.fan_weight_le_total (A.fan_mem P i)
    rwa [A.total P] at h
  · exact A.owner_position P i

theorem fans_bound :
    ∀ fan∈A.fans P, DiskCovering.N18.Lower.Classification.Census.fanWeight fan≤L.branch.B-9 := by
  intro fan hf
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
  rw [← L.boundary_count]
  exact A.fan_bound P i

end ActualCapPlacement
end
end DiskCovering.N18.Lower.Classification.ActualDisk
