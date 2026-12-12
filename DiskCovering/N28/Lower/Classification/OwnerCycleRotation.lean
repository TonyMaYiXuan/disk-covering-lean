module

public import DiskCovering.Geometry.Radial.RadialCycleNeighbors

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OwnerCycleRotation

open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

variable {n b : ℕ} {d : Fin n → Point} {C : BoundaryCycle d} [NeZero b]

/-- Starting at one owner reindexes the actual cycle without moving any point. -/
def shifted (hB : C.count = b) (a : Fin b) : Fin b ≃ Fin C.count :=
  (show Fin b ≃ Fin b from ⟨fun j => a+j, fun j => j-a, fun _ => by dsimp; abel,
    fun _ => by dsimp; abel⟩).trans (finCongr hB.symm)

theorem next_shift (hB : C.count = b) (a j : Fin b) :
    C.next (shifted hB a j) = shifted hB a (j+1) := by
  apply Fin.ext
  change ((a+j).val+1)%C.count = (a+(j+1)).val
  rw [hB, ←add_assoc]
  change ((a+j).val+1)%b = ((a+j).val+1%b)%b
  simp only [Nat.add_mod_mod]

end DiskCovering.N28.Lower.Classification.OwnerCycleRotation
