module

public import DiskCovering.N28.Lower.Energy.Network
public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.Energy.Graph.BoundaryResponse

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingBoundary
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N28.Lower.Energy.Area.Network Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open scoped BigOperators

def anchorSite (i : Fin 16) : Site := ⟨i.val, by omega⟩

def ownerSite (i : Fin 16) : Site := ⟨16 + i.val, by omega⟩

def shellSite (i : Fin 12) : Site := ⟨32 + i.val, by omega⟩

def anchorArcs : List Arc := List.ofFn fun i : Fin 16 =>
  ⟨anchorSite i, anchorSite (i+1), 1⟩

def ownerArcs : List Arc := List.ofFn fun i : Fin 16 =>
  ⟨ownerSite i, ownerSite (i+1), 1⟩

theorem equal_pair {n : Nat} {c : Fin n → Point} {r : ℝ} (h : NormalizedCover c r)
    (hr : r ≤ upperRadius) (C : BoundaryCycle c) (order : Fin 16 ≃ Fin C.count)
    (hnext : ∀ i, order (i+1) = C.next (order i)) (z : Site → Point)
    (ha : ∀ i, z (anchorSite i) = C.switch (order i))
    (ho : ∀ i, z (ownerSite i) = c (C.owner (order i)))
    (i : Fin 16) (x y : Int) (w : Nat) :
    (Charge.equalPair (anchorSite i) (ownerSite i) (ownerSite (i+1)) x y w).Physical z := by
  change sqDist (z (anchorSite i)) (z (ownerSite i)) =
    sqDist (z (anchorSite i)) (z (ownerSite (i+1))) ∧
    sqDist (z (anchorSite i)) (z (ownerSite i)) ≤ (U : ℝ)^2
  rw [ha, ho, ho, hnext]
  exact ⟨C.switch_equidistant _, (cell_distance_le h.covering (C.switch_cells _).1).trans
    (pow_le_pow_left₀ h.covering.1 hr 2)⟩

theorem unit_anchor {n : Nat} {c : Fin n → Point} (C : BoundaryCycle c)
    (order : Fin 16 ≃ Fin C.count) (z : Site → Point)
    (ha : ∀ i, z (anchorSite i) = C.switch (order i)) (i : Fin 16) (w : Int) :
    (Charge.diagonal (anchorSite i) w).Physical z := by
  change sqNorm (z (anchorSite i)) = 1
  rw [ha]
  exact C.switch_unit _

/-- The actual nearest-owner switches carry both the chord and sine of the
same successive angular gap, including at the cyclic seam. -/
theorem winding {n : Nat} {c : Fin n → Point} {r : ℝ} (h : NormalizedCover c r)
    (hr : r ≤ upperRadius) (C : BoundaryCycle c) (order : Fin 16 ≃ Fin C.count)
    (hnext : ∀ i, order (i+1) = C.next (order i)) (z : Site → Point)
    (ha : ∀ i, z (anchorSite i) = C.switch (order i)) :
    OrderedWinding anchorArcs z := by
  let index : Fin anchorArcs.length ≃ Fin C.count := (finCongr List.length_ofFn).trans order
  let next : Fin C.count ≃ Fin C.count := Equiv.ofBijective _
    ⟨C.next_injective, Finite.surjective_of_injective C.next_injective⟩
  let gap := fun i : Fin C.count => 2 * C.halfArc (C.next i)
  have hhalf : r < 1/2 := hr.trans_lt (by norm_num [upperRadius, upperRadiusQ])
  refine ⟨gap ∘ index, ?_, ?_, ?_⟩
  · intro i
    have hpos := C.halfArc_pos (C.next (index i))
    have hU : r ≤ (U : ℝ) := hr
    have hcap := (C.halfArc_le_arcsin h hhalf (C.next (index i))).trans (Real.arcsin_le_arcsin hU)
    exact ⟨by dsimp [gap]; linarith, by dsimp [gap]; linarith⟩
  · calc
      _ = ∑ i : Fin C.count, gap i := Equiv.sum_comp index gap
      _ = 2 * Real.pi := by
        simp only [gap, ← Finset.mul_sum]
        rw [show (∑ i : Fin C.count, C.halfArc (C.next i)) = ∑ i, C.halfArc i from
          Equiv.sum_comp next C.halfArc, C.halfArc_sum]
  · intro i
    let j : Fin 16 := ⟨i.val, by simpa [anchorArcs] using i.isLt⟩
    have hrow : anchorArcs[i.val] = ⟨anchorSite j, anchorSite (j+1), 1⟩ := by
      simp only [anchorArcs, List.getElem_ofFn, j]
    have hij : index i = order j := rfl
    rw [hrow, ha, ha, hnext, ← hij]
    let k := C.next (index i)
    rw [C.switch_eq_next_start (index i)]
    change (↑(1 : ℤ) : ℝ) * cross (boundaryPoint (C.turns k.castSucc)) (boundaryPoint (C.turns k.succ)) =
      Real.sin (gap (index i)) ∧
      sqDist (boundaryPoint (C.turns k.castSucc)) (boundaryPoint (C.turns k.succ)) =
        2 * (1 - Real.cos (gap (index i)))
    have hgap : gap (index i) = 2 * Real.pi * (C.turns k.succ - C.turns k.castSucc) := by
      unfold gap Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc k
      ring
    rw [hgap]
    constructor
    · simp only [Int.cast_one, one_mul, boundaryPoint, cross, mul_sub, Real.sin_sub]
      ring
    · exact DiskCovering.Energy.Graph.BoundaryResponse.circle_chord _ _

end DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingBoundary
