module

public import DiskCovering.N26.Lower.Geometry.RadialBoundarySwitches
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency

@[expose] public section

/-! Incidence at the actual boundary switches.  The proof uses the
transverse pair bisector and the original no-boundary-circumcenter
condition.  It does not assume that the finite model is a triangulation. -/

namespace DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle (BoundaryCycle)

open DiskCovering.Geometry.Radial.RadialNormalization

noncomputable section
variable {n : ℕ} {centers : Fin n → Point} {R : ℝ} (C : BoundaryCycle centers)

/-- The finite increasing turn partition covers its entire period. -/
theorem exists_owning_closed_arc {u : ℝ}
    (hlo : C.turns ⟨0, by omega⟩ ≤ u)
    (hhi : u ≤ C.turns (Fin.last C.count)) :
    ∃ i : Fin C.count, u ∈ Set.Icc (C.turns i.castSucc) (C.turns i.succ) := by
  classical
  let S : Finset (Fin C.count) := Finset.univ.filter (fun i => u ≤ C.turns i.succ)
  let last : Fin C.count := ⟨C.count - 1, by have := C.count_pos; omega⟩
  have hlast : last.succ = Fin.last C.count := by
    apply Fin.ext
    dsimp [last]
    have := C.count_pos
    omega
  have hs : S.Nonempty := ⟨last, by simpa [S, hlast] using hhi⟩
  let i := S.min' hs
  have hiright : u ≤ C.turns i.succ := (Finset.mem_filter.mp (S.min'_mem hs)).2
  refine ⟨i, ?_, hiright⟩
  by_cases hi : i.val = 0
  · have he : i.castSucc = (⟨0, by omega⟩ : Fin (C.count + 1)) := Fin.ext hi
    rwa [he]
  · let j : Fin C.count := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hji : j < i := by change i.val - 1 < i.val; omega
    have hjnot : j ∉ S := by
      intro hj
      have hmin := S.min'_le j hj
      exact (not_le_of_gt hji) hmin
    have hj : ¬ u ≤ C.turns j.succ := by simpa only [S, Finset.mem_filter,
      Finset.mem_univ, true_and] using hjnot
    have he : j.succ = i.castSucc := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [he] at hj
    exact (lt_of_not_ge hj).le

end
end DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle
