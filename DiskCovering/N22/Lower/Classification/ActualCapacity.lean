module

public import DiskCovering.N22.Lower.Classification.RadialCoverage
public import DiskCovering.N22.Lower.Classification.SupportMultiplicity
public import DiskCovering.N22.Lower.Classification.OwnerRadius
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

namespace DiskCovering.N22.Lower.Classification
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
    sqDist (C.edgeStart i) (C.outsideWitness i) ≤ DiskCovering.N22.Lower.Residual.U^2 ∧
    sqDist (C.edgeEnd i) (C.outsideWitness i) ≤ DiskCovering.N22.Lower.Residual.U^2 ∧
    sqDist (C.supportOwnerPoint i) (C.outsideWitness i) ≤ DiskCovering.N22.Lower.Residual.U^2 := by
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
      D.witness_rod_U (C.support i).outside hleft,
    by simpa only [edgeEnd, outsideWitness, sqDist_swap] using
      D.witness_rod_U (C.support i).outside hright,
    by simpa only [supportOwnerPoint, outsideWitness, sqDist_swap] using
      D.witness_rod_U (C.support i).outside howner⟩

theorem outside_witness_length_lower (i : Fin C.cycle.length) :
    DiskCovering.N22.Lower.Residual.U * (DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1) ≤
      length (C.outsideWitness i) := by
  have hu : 0<DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hdist : length (vsub (C.supportOwnerPoint i) (C.outsideWitness i)) ≤
      DiskCovering.N22.Lower.Residual.U := length_le_of_sq_le hu.le (C.outside_witness_rods i).2.2
  have ht := length_vsub_triangle (C.supportOwnerPoint i) (C.outsideWitness i) (0,0)
  simp only [vsub, sub_zero] at ht
  change length (C.supportOwnerPoint i) ≤
    length (vsub (C.supportOwnerPoint i) (C.outsideWitness i)) +
      length (C.outsideWitness i) at ht
  have ho := D.ownerDistance_mul_le_length (C.support i).owner
  change DiskCovering.N22.Lower.Residual.U * DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) ≤
    length (C.supportOwnerPoint i) at ho
  linarith

theorem outside_witness_avoids_origin (i : Fin C.cycle.length) :
    DiskCovering.N22.Lower.Residual.U < length (C.outsideWitness i) := by
  have ht := D.ownerDistance_ge_five_halves (C.support i).owner
  have hl := C.outside_witness_length_lower i
  have hu : 0<DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hm := mul_le_mul_of_nonneg_left ht hu.le
  nlinarith

theorem single_width_le_capacity (i : Fin C.cycle.length) :
    Geometry.CentralPatch.DiskRayCone.width (C.outsideWitness i) DiskCovering.N22.Lower.Residual.U ≤
      DiskCovering.N22.Lower.Residual.capacity .single ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) := by
  have hu : 0<DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have ht := D.ownerDistance_ge_five_halves (C.support i).owner
  have hT : 0<DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1 := by linarith
  have hl := C.outside_witness_length_lower i
  have h := Geometry.CentralPatch.DiskRayCone.aperture_antitone_distance hu.le (mul_pos hu hT) hl
  have hratio : DiskCovering.N22.Lower.Residual.U /
      (DiskCovering.N22.Lower.Residual.U*(DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1)) =
      1/(DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1) := by
    field_simp [hu.ne', hT.ne']
  simpa only [Geometry.CentralPatch.DiskRayCone.width, Geometry.CentralPatch.DiskRayCone.aperture, DiskCovering.N22.Lower.Residual.capacity, hratio] using h

theorem repeated_width_le_capacity (_C : D.ActualAngularCycle) (o : Fin D.B) :
    Geometry.CentralPatch.DiskRayCone.width (D.center (D.boundary.owner o)) (2*DiskCovering.N22.Lower.Residual.U) ≤
      DiskCovering.N22.Lower.Residual.capacity .repeated ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
  have hu : 0<DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have ht := D.ownerDistance_ge_five_halves o
  have hT : 0<DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by linarith
  have h := Geometry.CentralPatch.DiskRayCone.aperture_antitone_distance (by positivity : 0≤2*DiskCovering.N22.Lower.Residual.U)
    (mul_pos hu hT) (D.ownerDistance_mul_le_length o)
  have hratio : (2*DiskCovering.N22.Lower.Residual.U)/(DiskCovering.N22.Lower.Residual.U*DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)) =
      2/DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
    field_simp [hu.ne', hT.ne']
  simpa only [Geometry.CentralPatch.DiskRayCone.width, Geometry.CentralPatch.DiskRayCone.aperture, DiskCovering.N22.Lower.Residual.capacity, hratio] using h

theorem edge_in_owner_disk (i : Fin C.cycle.length) :
    sqDist (C.edgeStart i) (C.supportOwnerPoint i) ≤ (2*DiskCovering.N22.Lower.Residual.U)^2 ∧
    sqDist (C.edgeEnd i) (C.supportOwnerPoint i) ≤ (2*DiskCovering.N22.Lower.Residual.U)^2 := by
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
      DiskCovering.N22.Lower.Residual.capacity (Residual.ScalarReduction.groupKind (multiplicity j))
        ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner j)) := by
  classical
  let diskCenter : Fin K → Point := fun j =>
    if multiplicity j=1 then C.outsideWitness (representative j)
    else D.center (D.boundary.owner (owner j))
  let diskRadius : Fin K → ℝ := fun j =>
    if multiplicity j=1 then DiskCovering.N22.Lower.Residual.U else 2*DiskCovering.N22.Lower.Residual.U
  have hu : 0<DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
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
      DiskCovering.N22.Lower.Residual.capacity (Residual.ScalarReduction.groupKind (multiplicity j))
        ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner j)) := by
    by_cases hj : multiplicity j=1
    · simpa only [diskRadius, diskCenter, Residual.ScalarReduction.groupKind,
        ite_eq_left hj, hrepresentative j] using C.single_width_le_capacity (representative j)
    · simpa only [diskRadius, diskCenter, Residual.ScalarReduction.groupKind,
        ite_eq_right hj] using C.repeated_width_le_capacity (owner j)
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
      DiskCovering.N22.Lower.Residual.capacity (Residual.ScalarReduction.groupKind (C.multiplicity j))
        (C.arcPartition.usedArc j) := by
  apply C.grouped_capacity_of_ray_cover Finset.univ C.usedOwner C.multiplicity
    C.representativeEdge C.representativeEdge_owner
  · intro j hj i _hi hoi
    exact C.edge_eq_representative_of_single hj hoi
  · intro i _hi
    exact C.support_owner_used i
  · intro u hu
    obtain ⟨i,t,scale,ht0,ht1,hscale,hpoint⟩ := C.covers_every_direction u hu
    exact ⟨i,Finset.mem_univ i,t,scale,ht0,ht1,hscale,hpoint⟩

/-- The twelve surviving B/k/K branches now apply to every actual cycle;
the capacity premise of scalar_census has been discharged geometrically. -/
theorem actual_scalar_census :
    Residual.CountClassification.Survives D.B C.cycle.length C.K :=
  C.scalar_census C.actual_capacity


end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
