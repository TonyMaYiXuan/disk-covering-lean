module

public import DiskCovering.N23.Lower.Classification.RadialCoverage
public import DiskCovering.N23.Lower.Classification.SupportMultiplicity
public import DiskCovering.N23.Lower.Classification.CapacityBounds
public import DiskCovering.Geometry.CentralPatch.DiskRayCone
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle

@[expose] public section

/-!
The ordinary F/G capacity inequality for the actual supported cycle.

A singly used owner is charged the cone of the actual outside face witness
disk. All edges carried by a repeated owner lie in the one disk of radius
2 U centered at that actual owner. The latter construction does not assume
that those edges are consecutive. The finite angular cover comes from the
actual ray intersections, and the physical owner arc supplies the lower
bound on the distance of the disk center from the origin.

The transport lemma also accepts any selected set of actual edges which
still meets every positive ray. This is used to discard nonpositive edges
before the scalar census; it does not replace the actual owner arcs.

-/

namespace DiskCovering.N23.Lower.Classification
open Root (U U_pos)
open Geometry.Basic (blend length length_le_of_sq_le length_vsub_triangle sqNorm vsmul vsub)

open scoped BigOperators
open Geometry.UnitDiskVoronoi
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def edgeStart (i : Fin C.cycle.length) : Point := D.center (C.cycle.vertex i)
def edgeEnd (i : Fin C.cycle.length) : Point :=
  D.center (C.cycle.vertex (finRotate C.cycle.length i))
def outsideWitness (i : Fin C.cycle.length) : Point := D.witness (C.support i).outside
def supportOwnerPoint (i : Fin C.cycle.length) : Point :=
  D.center (D.boundary.owner (C.support i).owner)

private theorem sqDist_swap (p q : Point) : sqDist p q=sqDist q p := by
  dsimp [sqDist]
  ring

theorem outside_witness_rods (i : Fin C.cycle.length) :
    sqDist (C.edgeStart i) (C.outsideWitness i) ≤ U^2 ∧
    sqDist (C.edgeEnd i) (C.outsideWitness i) ≤ U^2 ∧
    sqDist (C.supportOwnerPoint i) (C.outsideWitness i) ≤ U^2 := by
  have hleft : C.cycle.vertex i ∈ (C.support i).outside.val := by
    rw [(C.support i).outside_eq]
    simp
  have hright : C.cycle.vertex (finRotate C.cycle.length i) ∈
      (C.support i).outside.val := by
    rw [(C.support i).outside_eq]
    simp
  have howner : D.boundary.owner (C.support i).owner ∈ (C.support i).outside.val := by
    rw [(C.support i).outside_eq]
    simp
  exact ⟨by simpa only [edgeStart, outsideWitness, sqDist_swap] using
      D.witness_rod_upper (C.support i).outside hleft,
    by simpa only [edgeEnd, outsideWitness, sqDist_swap] using
      D.witness_rod_upper (C.support i).outside hright,
    by simpa only [supportOwnerPoint, outsideWitness, sqDist_swap] using
      D.witness_rod_upper (C.support i).outside howner⟩

theorem outside_witness_length_lower (i : Fin C.cycle.length) :
    U * (Energy.SupportCapacity.radialT U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1) ≤
      length (C.outsideWitness i) := by
  have hu : 0 < U := U_pos
  have hdist : length (vsub (C.supportOwnerPoint i) (C.outsideWitness i)) ≤
      U := length_le_of_sq_le hu.le (C.outside_witness_rods i).2.2
  have ht := length_vsub_triangle (C.supportOwnerPoint i) (C.outsideWitness i) (0,0)
  simp only [vsub, sub_zero] at ht
  change length (C.supportOwnerPoint i) ≤
    length (vsub (C.supportOwnerPoint i) (C.outsideWitness i)) +
      length (C.outsideWitness i) at ht
  have ho := D.owner_radius_lower (C.support i).owner
  change U * Energy.SupportCapacity.radialT U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) ≤
    length (C.supportOwnerPoint i) at ho
  linarith

theorem outside_witness_avoids_origin (i : Fin C.cycle.length) :
    U < length (C.outsideWitness i) := by
  have ht := D.owner_radius_gt_three (C.support i).owner
  have hl := C.outside_witness_length_lower i
  have hu : 0 < U := U_pos
  have hm := mul_le_mul_of_nonneg_left ht.le hu.le
  nlinarith

theorem single_width_le_capacity (i : Fin C.cycle.length) :
    Geometry.CentralPatch.DiskRayCone.width (C.outsideWitness i) U ≤
      Energy.SupportCapacity.basicCapacity .F U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) := by
  have hu : 0 < U := U_pos
  have ht := D.owner_radius_gt_three (C.support i).owner
  have hT : 0<Energy.SupportCapacity.radialT U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1 := by linarith
  have hl := C.outside_witness_length_lower i
  have h := Geometry.CentralPatch.DiskRayCone.aperture_antitone_distance hu.le (mul_pos hu hT) hl
  have hratio : U /
      (U*(Energy.SupportCapacity.radialT U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1)) =
      1/(Energy.SupportCapacity.radialT U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1) := by
    field_simp [hu.ne', hT.ne']
  simpa only [Geometry.CentralPatch.DiskRayCone.width, Geometry.CentralPatch.DiskRayCone.aperture, Energy.SupportCapacity.basicCapacity, Energy.SupportCapacity.profile,
    Energy.SupportCapacity.BasicKind.shift, Energy.SupportCapacity.BasicKind.span, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, sub_zero, hratio] using h

theorem repeated_width_le_capacity (o : Fin D.B) :
    Geometry.CentralPatch.DiskRayCone.width (D.center (D.boundary.owner o)) (2*U) ≤
      Energy.SupportCapacity.basicCapacity .G U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
  have hu : 0 < U := U_pos
  have ht := D.owner_radius_gt_three o
  have hT : 0<Energy.SupportCapacity.radialT U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by linarith
  have h := Geometry.CentralPatch.DiskRayCone.aperture_antitone_distance (by positivity : 0≤2*U)
    (mul_pos hu hT) (D.owner_radius_lower o)
  have hratio : (2*U)/(U*Energy.SupportCapacity.radialT U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)) =
      2/Energy.SupportCapacity.radialT U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
    field_simp [hu.ne', hT.ne']
  simpa only [Geometry.CentralPatch.DiskRayCone.width, Geometry.CentralPatch.DiskRayCone.aperture, Energy.SupportCapacity.basicCapacity, Energy.SupportCapacity.profile,
    Energy.SupportCapacity.BasicKind.shift, Energy.SupportCapacity.BasicKind.span, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, sub_zero, hratio] using h

theorem edge_in_owner_disk (i : Fin C.cycle.length) :
    sqDist (C.edgeStart i) (C.supportOwnerPoint i) ≤ (2*U)^2 ∧
    sqDist (C.edgeEnd i) (C.supportOwnerPoint i) ≤ (2*U)^2 := by
  have h := C.outside_witness_rods i
  constructor
  · nlinarith [Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le h.1 h.2.2]
  · nlinarith [Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le h.2.1 h.2.2]

/-- The analytic transport is independent of the eventual finite census.
Every premise names actual selected edges and their actual support owners.
No assumed angle or capacity inequality occurs among the premises. -/
theorem grouped_capacity_of_ray_cover
    (S : Finset (Fin C.cycle.length)) {K : ℕ}
    (owner : Fin K → Fin D.B) (multiplicity : Fin K → ℕ)
    (representative : Fin K → Fin C.cycle.length)
    (hrepresentative : ∀ j, (C.support (representative j)).owner=owner j)
    (hsingle : ∀ j, multiplicity j=1 → ∀ i∈S,
      (C.support i).owner=owner j → i=representative j)
    (hbelongs : ∀ i∈S, ∃ j, owner j=(C.support i).owner)
    (hcover : ∀ u : Point, sqNorm u=1 → ∃ i∈S, ∃ t scale : ℝ,
      0≤t ∧ t≤1 ∧ 0<scale ∧ blend t (C.edgeStart i) (C.edgeEnd i)=vsmul scale u) :
    1 ≤ ∑ j : Fin K,
      DiskCovering.N23.Lower.Classification.CapacityBounds.groupCapacity (multiplicity j)
        ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner j)) := by
  classical
  let diskCenter : Fin K → Point := fun j =>
    if multiplicity j=1 then C.outsideWitness (representative j)
    else D.center (D.boundary.owner (owner j))
  let diskRadius : Fin K → ℝ := fun j =>
    if multiplicity j=1 then U else 2*U
  have hu : 0 < U := U_pos
  have hR (j : Fin K) : 0≤diskRadius j := by
    dsimp [diskRadius]
    split_ifs <;> positivity
  have havoid (j : Fin K) : diskRadius j<length (diskCenter j) := by
    by_cases hj : multiplicity j=1
    · simpa only [diskRadius, diskCenter, ite_eq_left hj] using
        C.outside_witness_avoids_origin (representative j)
    · simpa only [diskRadius, diskCenter, ite_eq_right hj] using
        D.owner_length_gt_two_U (owner j)
  have hwidth (j : Fin K) : Geometry.CentralPatch.DiskRayCone.width (diskCenter j) (diskRadius j) ≤
      DiskCovering.N23.Lower.Classification.CapacityBounds.groupCapacity (multiplicity j)
        ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner j)) := by
    by_cases hj : multiplicity j=1
    · simpa only [diskRadius, diskCenter, DiskCovering.N23.Lower.Classification.CapacityBounds.groupCapacity,
        ite_eq_left hj, hrepresentative j] using C.single_width_le_capacity (representative j)
    · simpa only [diskRadius, diskCenter, DiskCovering.N23.Lower.Classification.CapacityBounds.groupCapacity,
        ite_eq_right hj] using repeated_width_le_capacity (D:=D) (owner j)
  have hsum : 1 ≤ ∑ j : Fin K, Geometry.CentralPatch.DiskRayCone.width (diskCenter j) (diskRadius j) := by
    apply Geometry.CentralPatch.DiskRayCone.one_le_sum_widths diskCenter diskRadius hR havoid
    intro a _ha
    obtain ⟨i,hi,t,scale,ht0,ht1,hscale,hpoint⟩ :=
      hcover (boundaryPoint a) (boundaryPoint_sqNorm a)
    obtain ⟨j,hj⟩ := hbelongs i hi
    refine ⟨j,scale,hscale,?_⟩
    rw [← hpoint]
    by_cases hm : multiplicity j=1
    · have hij := hsingle j hm i hi hj.symm
      have hrods := C.outside_witness_rods (representative j)
      simpa only [diskCenter, diskRadius, ite_eq_left hm, hij] using
        Geometry.CentralPatch.DiskRayCone.blend_in_disk ht0 ht1 hrods.1 hrods.2.1
    · have hrods := C.edge_in_owner_disk i
      have hp : C.supportOwnerPoint i=D.center (D.boundary.owner (owner j)) := by
        unfold supportOwnerPoint
        rw [hj]
      simpa only [diskCenter, diskRadius, ite_eq_right hm, hp] using
        Geometry.CentralPatch.DiskRayCone.blend_in_disk ht0 ht1 hrods.1 hrods.2
  exact hsum.trans (Finset.sum_le_sum (fun j _ => hwidth j))

def representativeEdge (j : Fin C.K) : Fin C.cycle.length :=
  Classical.choose (C.usedOwner_has_support j)

theorem representativeEdge_owner (j : Fin C.K) :
    (C.support (C.representativeEdge j)).owner=C.usedOwner j :=
  Classical.choose_spec (C.usedOwner_has_support j)

theorem edge_eq_representative_of_single {j : Fin C.K}
    (hj : C.multiplicity j=1) {i : Fin C.cycle.length}
    (hi : (C.support i).owner=C.usedOwner j) : i=C.representativeEdge j := by
  obtain ⟨e,he⟩ := C.fiber_eq_singleton_of_multiplicity_one hj
  have hi' := (C.mem_supportFiber i j).mpr hi
  have hr := (C.mem_supportFiber (C.representativeEdge j) j).mpr
    (C.representativeEdge_owner j)
  rw [he] at hi' hr
  exact (Finset.mem_singleton.mp hi').trans (Finset.mem_singleton.mp hr).symm

/-- Unconditional ordinary capacity of the same actual owner arcs and the
same actual support multiplicities used by the scalar classification. -/
theorem actual_capacity :
    1 ≤ ∑ j : Fin C.K,
      DiskCovering.N23.Lower.Classification.CapacityBounds.groupCapacity (C.multiplicity j)
        ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)) := by
  apply C.grouped_capacity_of_ray_cover Finset.univ C.usedOwner C.multiplicity
    C.representativeEdge C.representativeEdge_owner
  · intro j hj i _hi hoi
    exact C.edge_eq_representative_of_single hj hoi
  · intro i _hi
    exact C.support_owner_used i
  · intro u hu
    obtain ⟨i,t,scale,ht0,ht1,hscale,hpoint⟩ := C.covers_every_direction u hu
    exact ⟨i,Finset.mem_univ i,t,scale,ht0,ht1,hscale,hpoint⟩

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N23.Lower.Classification
