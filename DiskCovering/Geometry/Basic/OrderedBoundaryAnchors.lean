module

public import DiskCovering.Geometry.Radial.RadialCycleNeighbors

@[expose] public section

/-!
Transport the actual boundary switches to a single angular lift based at
the first switch.  The anchor at index i is incident to owner i and owner
i+1, matching the rod convention used by the finite certificates.
-/

namespace DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi (boundaryPoint rotatePoint rotatePoint_boundaryPoint rotatePoint_vsub sqNorm_rotatePoint)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open Radial.UnitDiskVoronoi.RadialBoundaryCycle
noncomputable section

theorem sqDist_rotatePoint (t : ℝ) (p q : Point) :
    sqDist (rotatePoint t p) (rotatePoint t q) = sqDist p q := by
  change sqNorm (vsub (rotatePoint t p) (rotatePoint t q)) = sqNorm (vsub p q)
  rw [rotatePoint_vsub, sqNorm_rotatePoint]

namespace RadialBoundaryCycle.BoundaryCycle
open Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle (arc_span_pos next next_val_of_last next_val_of_lt switch switch_cells)
open Radial.UnitDiskVoronoi.RadialBoundaryCycle (BoundaryCycle)
open DiskCovering.Geometry.UnitDiskVoronoi (boundaryPoint rotatePoint rotatePoint_boundaryPoint)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

variable {n : ℕ} {c : Fin n → Point} (C : Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle c)

def switchBase : ℝ := C.turns ⟨1, by have := C.count_pos; omega⟩

/-- Values at and past the last index are set to the single periodic
endpoint 1.  Only indices below `count` label actual anchors. -/
def normalizedTurn (i : Nat) : ℝ :=
  if h : i < C.count then
    C.turns ⟨i+1, by omega⟩ - (switchBase C)
  else 1

def normalizedGap (i : Fin C.count) : ℝ :=
  (if i.val+1 < C.count then (normalizedTurn C) (i.val+1) else 1)-(normalizedTurn C) i.val

def normalizedPoint (p : Point) : Point := rotatePoint (-(switchBase C)) p

theorem normalizedTurn_zero : (normalizedTurn C) 0 = 0 := by
  simp [normalizedTurn, C.count_pos, switchBase]

theorem normalizedTurn_outside {i : Nat} (hi : C.count ≤ i) :
    (normalizedTurn C) i = 1 := by simp [normalizedTurn, not_lt.mpr hi]

/-- At the seam, the gap is the original first owner interval.  Everywhere
else it is the next owner's interval.  No endpoint is discarded. -/
theorem normalizedGap_eq (i : Fin C.count) :
    (normalizedGap C) i = C.turns (C.next i).succ-C.turns (C.next i).castSucc := by
  by_cases hi : i.val+1 < C.count
  · have hn := C.next_val_of_lt i hi
    have hleft : (C.next i).succ = ⟨i.val+2, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    have hright : (C.next i).castSucc = ⟨i.val+1, by omega⟩ := by
      apply Fin.ext
      exact hn
    simp only [normalizedGap, hi, ite_eq_left, normalizedTurn, i.isLt,
      dite_eq_left, hleft, hright]
    ring
  · have hilast : i.val+1 = C.count := by omega
    have hn := C.next_val_of_last i hilast
    have hlast : (⟨i.val+1, by omega⟩ : Fin (C.count+1)) = Fin.last C.count := by
      apply Fin.ext
      exact hilast
    have hzero : (C.next i).castSucc = ⟨0, by have := C.count_pos; omega⟩ := by
      apply Fin.ext
      exact hn
    have hone : (C.next i).succ = ⟨1, by have := C.count_pos; omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    simp only [normalizedGap, hi, ite_false, normalizedTurn, i.isLt, dite_eq_left,
      hlast, C.period, hzero, hone, switchBase]
    ring

theorem normalizedGap_pos (i : Fin C.count) : 0 < (normalizedGap C) i := by
  rw [(normalizedGap_eq C)]
  exact C.arc_span_pos (C.next i)

theorem normalizedPoint_switch (i : Fin C.count) :
    (normalizedPoint C) (C.switch i) = boundaryPoint ((normalizedTurn C) i.val) := by
  unfold normalizedPoint Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch
  rw [rotatePoint_boundaryPoint]
  simp only [normalizedTurn, i.isLt, dite_eq_left, Fin.succ]
  congr 1

theorem normalizedPoint_sqDist (p q : Point) :
    sqDist ((normalizedPoint C) p) ((normalizedPoint C) q) = sqDist p q :=
  sqDist_rotatePoint _ _ _

theorem normalized_switch_rods {ρ : ℝ} (hc : covers n c ρ) (i : Fin C.count) :
    sqDist (boundaryPoint ((normalizedTurn C) i.val)) ((normalizedPoint C) (c (C.owner i))) ≤ ρ^2 ∧
    sqDist (boundaryPoint ((normalizedTurn C) i.val))
      ((normalizedPoint C) (c (C.owner (C.next i)))) ≤ ρ^2 := by
  rw [← (normalizedPoint_switch C), (normalizedPoint_sqDist C), (normalizedPoint_sqDist C)]
  exact ⟨cell_distance_le hc (C.switch_cells i).1,
    cell_distance_le hc (C.switch_cells i).2⟩

end RadialBoundaryCycle.BoundaryCycle


end
end DiskCovering.Geometry.Basic.UnitDiskVoronoi
