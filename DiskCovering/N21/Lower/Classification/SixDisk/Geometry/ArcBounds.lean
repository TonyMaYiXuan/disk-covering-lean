module

public import DiskCovering.N21.Lower.Classification.SixDisk.Geometry.BoundaryCycle

@[expose] public section

/-! Strict turn bounds for the real six-owner boundary cycle. -/

namespace DiskCovering.N21.Lower.Classification.SixDisk.Geometry

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryRegularity
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open scoped BigOperators

noncomputable section

theorem actual_boundary_cycle_count_six {centers : Fin 6 → Point}
    (h : NormalizedCover centers threshold) (C : BoundaryCycle centers) :
    C.count = 6 := by
  rw [C.count_eq_boundary_card, all_cells_meet_boundary h]
  simp

/-- A real owned cycle arc is shorter than four of the twenty-one sampled
turn intervals, including the arc crossing the chosen seam. -/
theorem actual_boundary_cycle_arc_lt_four_twentyfirsts
    {centers : Fin 6 → Point} (h : NormalizedCover centers threshold)
    (C : BoundaryCycle centers) (i : Fin C.count) :
    C.turns i.succ - C.turns i.castSucc < 4 / 21 := by
  by_contra hnot
  have hlong : C.turns i.castSucc + 4/21 ≤ C.turns i.succ := by linarith
  have ha := C.owns_arc i (C.turns i.castSucc)
    ⟨le_rfl, (C.arc_span_pos i).le |> sub_nonneg.mp⟩
  have hb := C.owns_arc i (C.turns i.castSucc + 4/21) ⟨by linarith, hlong⟩
  have hsin := boundary_arc_sine_le h.covering (C.owner i)
    (u := C.turns i.castSucc) (v := C.turns i.castSucc + 4/21)
    (by linarith) (by linarith) ha hb
  have heq : Real.pi * (C.turns i.castSucc + 4/21 - C.turns i.castSucc) =
      Real.pi * (4/21 : ℝ) := by ring
  rw [heq] at hsin
  linarith [radius_lt_sin_four_pi_div_twentyone]

/-- Since the six actual arcs make one turn, the other five strict upper
bounds force every arc to be longer than one twenty-first of a turn. -/
theorem actual_boundary_cycle_arc_gt_one_twentyfirst
    {centers : Fin 6 → Point} (h : NormalizedCover centers threshold)
    (C : BoundaryCycle centers) (i : Fin C.count) :
    1 / 21 < C.turns i.succ - C.turns i.castSucc := by
  classical
  have hcount := actual_boundary_cycle_count_six h C
  let d : Fin C.count → ℝ := fun j =>
    4/21 - (C.turns j.succ - C.turns j.castSucc)
  have htotal : (∑ j : Fin C.count, d j) = (1/7 : ℝ) := by
    dsimp [d]
    rw [Finset.sum_sub_distrib, C.turn_gap_sum]
    simp [hcount]
    norm_num
  have herasecard : ((Finset.univ : Finset (Fin C.count)).erase i).card = 5 := by
    simp [hcount]
  have hnonempty : ((Finset.univ : Finset (Fin C.count)).erase i).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hrest : 0 < ∑ j ∈ (Finset.univ : Finset (Fin C.count)).erase i, d j := by
    apply Finset.sum_pos _ hnonempty
    intro j _
    dsimp [d]
    linarith [actual_boundary_cycle_arc_lt_four_twentyfirsts h C j]
  have hsplit := Finset.sum_erase_add Finset.univ d (Finset.mem_univ i)
  have hdeficit : d i < (1/7 : ℝ) := by linarith
  dsimp [d] at hdeficit
  linarith

end
end DiskCovering.N21.Lower.Classification.SixDisk.Geometry
