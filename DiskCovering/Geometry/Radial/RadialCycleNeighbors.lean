module

public import DiskCovering.Geometry.Radial.RadialArcCapacity

@[expose] public section

/-!
actual adjacent labels and boundary switches.

The cyclic index is a coordinate convention on an already extracted
BoundaryCycle. Its right endpoint is proved to be the next arc's left
endpoint as a real point on the unit circle, including the parameter seam.
This supplies the same actual switches to the central-vertex extraction and
to the physical two-circle intersection construction.
-/

namespace DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCycleNeighbors
open DiskCovering.Geometry.UnitDiskVoronoi (boundaryPoint boundaryPoint_period_one boundaryPoint_sqNorm)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open scoped BigOperators

noncomputable section

def _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : Fin C.count) : Fin C.count :=
  ⟨(i.val+1) % C.count, Nat.mod_lt _ C.count_pos⟩

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_val_of_lt {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : Fin C.count) (hi : i.val+1 < C.count) :
    (C.next i).val = i.val+1 := Nat.mod_eq_of_lt hi

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_val_of_last {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : Fin C.count) (hi : i.val+1 = C.count) :
    (C.next i).val = 0 := by
  change (i.val+1) % C.count = 0
  rw [hi, Nat.mod_self]

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_injective {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) : Function.Injective C.next := by
  intro i j heq
  have hv := congrArg Fin.val heq
  have hiLt := i.isLt
  have hjLt := j.isLt
  apply Fin.ext
  by_cases hi : i.val+1 < C.count
  · rw [C.next_val_of_lt i hi] at hv
    by_cases hj : j.val+1 < C.count
    · rw [C.next_val_of_lt j hj] at hv
      omega
    · have hj' : j.val+1 = C.count := by omega
      rw [C.next_val_of_last j hj'] at hv
      omega
  · have hi' : i.val+1 = C.count := by omega
    rw [C.next_val_of_last i hi'] at hv
    by_cases hj : j.val+1 < C.count
    · rw [C.next_val_of_lt j hj] at hv
      omega
    · have hj' : j.val+1 = C.count := by omega
      rw [C.next_val_of_last j hj'] at hv
      omega

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_ne_self {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (hcount : 2 ≤ C.count) (i : Fin C.count) :
    C.next i ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  have hiLt := i.isLt
  by_cases hi : i.val+1 < C.count
  · rw [C.next_val_of_lt i hi] at hv
    omega
  · have hi' : i.val+1 = C.count := by omega
    rw [C.next_val_of_last i hi'] at hv
    omega

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_next_ne_self {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (hcount : 3 ≤ C.count) (i : Fin C.count) :
    C.next (C.next i) ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  have hiLt := i.isLt
  have hnLt := (C.next i).isLt
  by_cases hi : i.val+1 < C.count
  · have hnext := C.next_val_of_lt i hi
    by_cases hn : (C.next i).val+1 < C.count
    · rw [C.next_val_of_lt (C.next i) hn, hnext] at hv
      omega
    · have hn' : (C.next i).val+1 = C.count := by omega
      rw [C.next_val_of_last (C.next i) hn'] at hv
      omega
  · have hi' : i.val+1 = C.count := by omega
    have hnext := C.next_val_of_last i hi'
    have hn : (C.next i).val+1 < C.count := by omega
    rw [C.next_val_of_lt (C.next i) hn, hnext] at hv
    omega

/-- Short positive actual arcs force at least seven boundary labels at any
normalized radius below one half. -/
theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.seven_le_count {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2) :
    7 ≤ C.count := by
  have hs : (∑ i, C.halfArc i) < ∑ _i : Fin C.count, Real.pi/6 := by
    apply Finset.sum_lt_sum
      (fun i _ => (C.halfArc_lt_pi_div_six h hR i).le)
    exact ⟨⟨0, C.count_pos⟩, Finset.mem_univ _,
      C.halfArc_lt_pi_div_six h hR _⟩
  rw [C.halfArc_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  have hreal : (6 : ℝ) < (C.count : ℝ) := by
    by_contra hnot
    have hbound := mul_le_mul_of_nonneg_right (le_of_not_gt hnot)
      (show 0≤Real.pi/6 by positivity)
    nlinarith
  have hnat : 6 < C.count := by exact_mod_cast hreal
  omega

def _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : Fin C.count) : Point :=
  boundaryPoint (C.turns i.succ)

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_unit {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : Fin C.count) : sqNorm (C.switch i) = 1 :=
  boundaryPoint_sqNorm _

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_eq_next_start {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : Fin C.count) :
    C.switch i = boundaryPoint (C.turns (C.next i).castSucc) := by
  by_cases hi : i.val+1 < C.count
  · have heq : i.succ = (C.next i).castSucc := by
      apply Fin.ext
      simpa only [Fin.val_succ, Fin.val_castSucc] using
        (C.next_val_of_lt i hi).symm
    simp only [RadialBoundaryCycle.BoundaryCycle.switch, heq]
  · have hi' : i.val+1 = C.count := by omega
    have hlast : i.succ = Fin.last C.count := by
      apply Fin.ext
      exact hi'
    have hzero : (C.next i).castSucc = ⟨0, by omega⟩ := by
      apply Fin.ext
      exact C.next_val_of_last i hi'
    simp only [RadialBoundaryCycle.BoundaryCycle.switch, hlast, hzero, C.period,
      boundaryPoint_period_one]

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_cells {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : Fin C.count) :
    VoronoiCell centers (C.owner i) (C.switch i) ∧
      VoronoiCell centers (C.owner (C.next i)) (C.switch i) := by
  constructor
  · exact (C.arc_endpoints i).2
  · rw [C.switch_eq_next_start]
    exact (C.arc_endpoints (C.next i)).1

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_equidistant {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : Fin C.count) :
    sqDist (C.switch i) (centers (C.owner i)) =
      sqDist (C.switch i) (centers (C.owner (C.next i))) :=
  le_antisymm ((C.switch_cells i).1.2 _) ((C.switch_cells i).2.2 _)

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_boundary {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : Fin C.count) :
    C.owner i ∈ unitBoundaryCells centers := (C.owner_range _).2 ⟨i,rfl⟩

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.neighbor_labels_ne {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (hcount : 2 ≤ C.count) (i : Fin C.count) :
    C.owner i ≠ C.owner (C.next i) := by
  intro heq
  exact C.next_ne_self hcount i (C.owner_injective heq).symm

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_distance_lt {n : ℕ} {centers : Fin n → Point} {σ R : ℝ}
    (C : BoundaryCycle centers) (hcover : covers n centers σ) (hσR : σ < R)
    (i : Fin C.count) :
    sqDist (C.switch i) (centers (C.owner i)) < R^2 :=
  cell_distance_lt_of_smaller_cover hcover hσR (C.switch_cells i).1

end
end DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCycleNeighbors
