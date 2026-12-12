module

public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.Geometry.Basic.SignedAngle

@[expose] public section

/-!
The original boundary-owner centers wind once about the origin.

The proof inserts the actual common unit-circle switch between each pair
of consecutive centers.  Every inserted triangle lies in a strict
half-plane, so the principal signed angles add exactly.  The two terms
at each center combine to its actual owned circle arc; these arcs sum to
one turn.  No convexity of the center polygon, polar monotonicity of the
centers, or winding assumption is supplied.
-/

namespace DiskCovering.Geometry.Radial.BoundaryCenterWinding
open DiskCovering.Geometry.Basic (dot length sqNorm sqNorm_nonneg)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization Basic.VectorAngle Basic.SignedAngle
open UnitDiskVoronoi.RadialBoundaryCycle
open UnitDiskVoronoi.RadialCycleNeighbors
open Wheel.PolarChordDistance
open scoped BigOperators
noncomputable section

theorem unit_near_dot_pos {q p : Point} {r : ℝ}
    (hr : 0≤r) (hr1 : r<1) (hq : sqNorm q=1)
    (hqp : sqDist q p≤r^2) : 0<dot q p := by
  have hid : sqDist q p=sqNorm q+sqNorm p-2*dot q p := by
    dsimp [sqDist,sqNorm,dot]
    ring
  rw [hid,hq] at hqp
  have hprod := mul_pos (sub_pos.mpr hr1) (show 0<1+r by linarith)
  nlinarith [sqNorm_nonneg p]

theorem unit_near_dot_pos_swap {q p : Point} {r : ℝ}
    (hr : 0≤r) (hr1 : r<1) (hq : sqNorm q=1)
    (hqp : sqDist q p≤r^2) : 0<dot p q := by
  have hh := unit_near_dot_pos hr hr1 hq hqp
  have he : dot p q=dot q p := by dsimp [dot]; ring
  rw [he]
  exact hh

theorem boundaryPoint_length (u : ℝ) : length (boundaryPoint u)=1 := by
  simp only [length,boundaryPoint_sqNorm,Real.sqrt_one]

theorem turn_boundaryPoint {u v : ℝ}
    (h : v-u∈Set.Ioo (-(1/2 : ℝ)) (1/2)) :
    Basic.SignedAngle.turn (boundaryPoint u) (boundaryPoint v)=v-u := by
  have hu : 0<length (boundaryPoint u) := by rw [boundaryPoint_length]; norm_num
  have hv : 0<length (boundaryPoint v) := by rw [boundaryPoint_length]; norm_num
  have hurep : boundaryPoint u=
      polarPoint (length (boundaryPoint u)) (2*Real.pi*u) := by
    rw [boundaryPoint_length]
    simp [boundaryPoint,polarPoint]
  have hvrep : boundaryPoint v=
      polarPoint (length (boundaryPoint v)) (2*Real.pi*v) := by
    rw [boundaryPoint_length]
    simp [boundaryPoint,polarPoint]
  have hδ : 2*Real.pi*v-2*Real.pi*u∈Set.Ioo (-Real.pi) Real.pi := by
    constructor
    · nlinarith [mul_pos (by positivity : 0<2*Real.pi)
        (show 0<v-u+1/2 by linarith [h.1])]
    · nlinarith [mul_pos (by positivity : 0<2*Real.pi)
        (show 0<1/2-(v-u) by linarith [h.2])]
  unfold Basic.SignedAngle.turn
  rw [value_of_polar_lifts hu hv hurep hvrep hδ]
  field_simp [Real.pi_ne_zero]

def arcStart {n : ℕ} {c : Fin n→Point} (C : BoundaryCycle c)
    (i : Fin C.count) : Point := boundaryPoint (C.turns i.castSucc)

theorem arcStart_unit {n : ℕ} {c : Fin n→Point} (C : BoundaryCycle c)
    (i : Fin C.count) : sqNorm (arcStart C i)=1 := boundaryPoint_sqNorm _

theorem switch_eq_arcStart_next {n : ℕ} {c : Fin n→Point}
    (C : BoundaryCycle c) (i : Fin C.count) :
    C.switch i=arcStart C (C.next i) := C.switch_eq_next_start i

theorem owner_positive {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r<1/2)
    (i : Fin C.count) : 0<sqNorm (c (C.owner i)) := by
  have hp : 0<dot (c (C.owner i)) (arcStart C i) :=
    unit_near_dot_pos_swap h.covering.1 (by linarith) (arcStart_unit C i)
      (cell_distance_le h.covering (C.arc_endpoints i).1)
  exact Basic.SignedAngle.norm_pos_of_dot_pos hp

/-- Splitting an owned arc through its actual center does not change its
signed turn.  Its endpoints and center use one common half-plane. -/
theorem owner_arc_turn {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r<1/2)
    (i : Fin C.count) :
    Basic.SignedAngle.turn (arcStart C i) (c (C.owner i))+
      Basic.SignedAngle.turn (c (C.owner i)) (C.switch i)=
        C.turns i.succ-C.turns i.castSucc := by
  have hs : 0<dot (c (C.owner i)) (arcStart C i) :=
    unit_near_dot_pos_swap h.covering.1 (by linarith) (arcStart_unit C i)
      (cell_distance_le h.covering (C.arc_endpoints i).1)
  have he : 0<dot (c (C.owner i)) (C.switch i) :=
    unit_near_dot_pos_swap h.covering.1 (by linarith) (C.switch_unit i)
      (cell_distance_le h.covering (C.arc_endpoints i).2)
  have hc : 0<dot (c (C.owner i)) (c (C.owner i)) := by
    simpa only [dot,sqNorm,pow_two] using owner_positive C h hr i
  rw [Basic.SignedAngle.turn_add_of_halfPlane hs hc he]
  apply turn_boundaryPoint
  have hp := C.arc_span_pos i
  have hb := C.arc_span_lt_one_sixth h hr i
  constructor <;> linarith

/-- The original common unit switch also splits the center-center edge
on the correct principal branch, including the last-first edge. -/
theorem center_edge_turn {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r<1/2)
    (i : Fin C.count) :
    Basic.SignedAngle.turn (c (C.owner i)) (c (C.owner (C.next i)))=
      Basic.SignedAngle.turn (c (C.owner i)) (C.switch i)+
      Basic.SignedAngle.turn (C.switch i) (c (C.owner (C.next i))) := by
  have hl : 0<dot (C.switch i) (c (C.owner i)) :=
    unit_near_dot_pos h.covering.1 (by linarith) (C.switch_unit i)
      (cell_distance_le h.covering (C.switch_cells i).1)
  have hr' : 0<dot (C.switch i) (c (C.owner (C.next i))) :=
    unit_near_dot_pos h.covering.1 (by linarith) (C.switch_unit i)
      (cell_distance_le h.covering (C.switch_cells i).2)
  have hq : 0<dot (C.switch i) (C.switch i) := by
    have he : dot (C.switch i) (C.switch i)=sqNorm (C.switch i) := by
      dsimp [dot,sqNorm]
      ring
    rw [he,C.switch_unit]
    norm_num
  exact (Basic.SignedAngle.turn_add_of_halfPlane hl hq hr').symm

/-- The boundary centers have exactly one positive signed turn.  Every
summand refers to the original labels of the actual boundary-owner cycle. -/
theorem boundary_centers_turn_one {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r<1/2) :
    (∑ i : Fin C.count,
      Basic.SignedAngle.turn (c (C.owner i)) (c (C.owner (C.next i))))=1 := by
  classical
  let startTerm : Fin C.count→ℝ :=
    fun i=>Basic.SignedAngle.turn (arcStart C i) (c (C.owner i))
  let endTerm : Fin C.count→ℝ :=
    fun i=>Basic.SignedAngle.turn (c (C.owner i)) (C.switch i)
  have hperm : (∑ i : Fin C.count,startTerm (C.next i))=∑ i,startTerm i := by
    let e : Fin C.count ≃ Fin C.count := Equiv.ofBijective C.next
      ⟨C.next_injective,Finite.surjective_of_injective C.next_injective⟩
    exact Equiv.sum_comp e startTerm
  calc
    _ = ∑ i : Fin C.count,(endTerm i+startTerm (C.next i)) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [startTerm,endTerm,←switch_eq_arcStart_next C i] using
        center_edge_turn C h hr i
    _ = (∑ i,endTerm i)+(∑ i,startTerm (C.next i)) := Finset.sum_add_distrib
    _ = (∑ i,startTerm i)+(∑ i,endTerm i) := by rw [hperm,add_comm]
    _ = ∑ i : Fin C.count,(startTerm i+endTerm i) :=
      Finset.sum_add_distrib.symm
    _ = ∑ i : Fin C.count,(C.turns i.succ-C.turns i.castSucc) := by
      apply Finset.sum_congr rfl
      intro i _
      exact owner_arc_turn C h hr i
    _ = 1 := C.turn_gap_sum


end
end DiskCovering.Geometry.Radial.BoundaryCenterWinding
