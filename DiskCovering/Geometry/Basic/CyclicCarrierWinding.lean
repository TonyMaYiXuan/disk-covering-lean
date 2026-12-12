module

public import DiskCovering.Geometry.Basic.SignedAngle

@[expose] public section

/-! Transport of the actual signed turn of a cyclic point list to
one carrier point on each original edge. Each original edge and its
carrier lie in a common strict half-plane. The shared original vertex
provides the half-plane for the two neighboring carriers. Insertion
and recombination therefore preserve the principal signed turns,
including the last-to-first edge, without convexity or a new winding
assumption for the carrier list.
-/
namespace DiskCovering.Geometry.Basic.CyclicCarrierWinding
open DiskCovering.Geometry.Radial (sqDist_swap)

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section
variable {ι : Type*}

/-- Two endpoint dot products give the two exact insertion formulas.
The carrier and the common endpoint are each positive against their
own half-plane axis, as follows from the same dot products.
-/
theorem edge_insert {σ : ι≃ι} {p c : ι→Point}
    (hleft : ∀ i,0<dot (c i) (p i))
    (hright : ∀ i,0<dot (c i) (p (σ i))) (i : ι) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (c i)+DiskCovering.Geometry.Basic.SignedAngle.turn (c i) (p (σ i))=
      DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (σ i)) := by
  have hc : 0<dot (c i) (c i) := by
    rw [dot_self]
    exact DiskCovering.Geometry.Basic.SignedAngle.norm_pos_of_dot_pos (hleft i)
  exact DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane (hleft i) hc (hright i)

theorem carrier_edge_insert {σ : ι≃ι} {p c : ι→Point}
    (hleft : ∀ i,0<dot (c i) (p i))
    (hright : ∀ i,0<dot (c i) (p (σ i))) (i : ι) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (c i) (p (σ i))+DiskCovering.Geometry.Basic.SignedAngle.turn (p (σ i)) (c (σ i))=
      DiskCovering.Geometry.Basic.SignedAngle.turn (c i) (c (σ i)) := by
  have hp : 0<dot (p (σ i)) (c i) := by
    rw [dot_comm]
    exact hright i
  have hq : 0<dot (p (σ i)) (c (σ i)) := by
    rw [dot_comm]
    exact hleft (σ i)
  have hself : 0<dot (p (σ i)) (p (σ i)) := by
    rw [dot_self]
    exact DiskCovering.Geometry.Basic.SignedAngle.norm_pos_of_dot_pos hp
  exact DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane hp hself hq

section
variable [Fintype ι]

/-- All terms retain the original cyclic indexing. A carrier may
repeat on neighboring edges; no injectivity is required.
-/
theorem turn_sum_eq (σ : ι≃ι) (p c : ι→Point)
    (hleft : ∀ i,0<dot (c i) (p i))
    (hright : ∀ i,0<dot (c i) (p (σ i))) :
    (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (c i) (c (σ i)))=
      ∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (σ i)) := by
  let incoming : ι→ℝ := fun i=>DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (c i)
  let outgoing : ι→ℝ := fun i=>DiskCovering.Geometry.Basic.SignedAngle.turn (c i) (p (σ i))
  have hperm : (∑ i,incoming (σ i))=∑ i,incoming i :=
    Equiv.sum_comp σ incoming
  calc
    _=∑ i,(outgoing i+incoming (σ i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (carrier_edge_insert hleft hright i).symm
    _=(∑ i,outgoing i)+(∑ i,incoming (σ i)) := Finset.sum_add_distrib
    _=(∑ i,incoming i)+(∑ i,outgoing i) := by rw [hperm,add_comm]
    _=∑ i,(incoming i+outgoing i) := Finset.sum_add_distrib.symm
    _=∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (σ i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact edge_insert hleft hright i

/-- A disk avoiding the origin supplies the required half-plane
using its actual center. No lower radial bound on the contained
endpoint is assumed.
-/
theorem endpoint_dot_positive {c p : Point} {r : ℝ}
    (hr : 0≤r) (hfar : r<length c) (hrod : sqDist c p≤r^2) :
    0<dot c p := by
  rw [dot_comm]
  apply DiskCovering.Geometry.Basic.SignedAngle.dot_pos_of_common_disk hr hfar
  simpa only [sqDist_swap] using hrod

theorem turn_sum_eq_of_disks (σ : ι≃ι) (p c : ι→Point) (r : ι→ℝ)
    (hr : ∀ i,0≤r i) (hfar : ∀ i,r i<length (c i))
    (hleft : ∀ i,sqDist (c i) (p i)≤(r i)^2)
    (hright : ∀ i,sqDist (c i) (p (σ i))≤(r i)^2) :
    (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (c i) (c (σ i)))=
      ∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (σ i)) :=
  turn_sum_eq σ p c
    (fun i=>endpoint_dot_positive (hr i) (hfar i) (hleft i))
    (fun i=>endpoint_dot_positive (hr i) (hfar i) (hright i))

end

/-- Consecutive carriers have the same original intervening point.
Their radii are added only along these two actual rods.
-/
theorem step_length_le (σ : ι≃ι) (p c : ι→Point) (r : ι→ℝ)
    (hr : ∀ i,0≤r i)
    (hleft : ∀ i,sqDist (c i) (p i)≤(r i)^2)
    (hright : ∀ i,sqDist (c i) (p (σ i))≤(r i)^2) (i : ι) :
    length (vsub (c i) (c (σ i)))≤r i+r (σ i) := by
  have h₁ : length (vsub (c i) (p (σ i))) ≤ r i :=
    length_le_of_sq_le (hr i) (by simpa only [sqNorm, vsub, sqDist] using hright i)
  have h₂ : length (vsub (c (σ i)) (p (σ i))) ≤ r (σ i) :=
    length_le_of_sq_le (hr (σ i)) (by simpa only [sqNorm, vsub, sqDist] using hleft (σ i))
  have h₂' : length (vsub (p (σ i)) (c (σ i)))≤r (σ i) := by
    rw [length_vsub_swap]
    exact h₂
  have hh := length_vsub_triangle (c i) (p (σ i)) (c (σ i))
  linarith only [h₁,h₂',hh]

theorem repeated_step_turn_zero {c : Point} (hc : 0<sqNorm c) :
    DiskCovering.Geometry.Basic.SignedAngle.turn c c=0 := by
  have hp : 0<dot c c := by rwa [dot_self]
  have hh := DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane hp hp hp
  linarith only [hh]

end
end DiskCovering.Geometry.Basic.CyclicCarrierWinding
