module

public import DiskCovering.N23.Lower.Classification.MixedRimCarrierTransitions
public import DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity

@[expose] public section

/-! The full radial-chord capacity is consumed by the original mixed
carrier cycle. Every term keeps the two actual carrier centers, their
two physical owner arcs, and the actual shared-rim-point chord bound.

The two equal-owner transitions of genuine zero fans are removed from
the winding before any positive capacity is assigned. The remaining
HH, HE/EH and EE transitions stay indexed by the original rim.
This module supplies the actual coupled demand, not a strict price.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def mixedCarrierStepCapacity (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) : ℝ :=
  DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.stepCapacity
    (D.mixedCarrierFactor Z i)
    (D.mixedCarrierFactor Z (finRotate D.centralBoundary.size i))
    ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))
    ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (finRotate D.centralBoundary.size i)))

theorem mixedCarrier_view_le_capacity
    (Z : Finset (Fin D.centralBoundary.size)) (i : Fin D.centralBoundary.size) :
    viewShare (D.mixedCarrier Z i)
      (D.mixedCarrier Z (finRotate D.centralBoundary.size i))≤
        D.mixedCarrierStepCapacity Z i :=
  DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.viewShare_le_stepCapacity
    (D.mixedCarrier_factor_bounds Z i).1
    (D.mixedCarrier_factor_bounds Z (finRotate D.centralBoundary.size i)).1
    (D.physical_arc (D.supportOwner i))
    (D.physical_arc (D.supportOwner (finRotate D.centralBoundary.size i)))
    (D.mixedCarrier_radial_lower Z i)
    (D.mixedCarrier_radial_lower Z (finRotate D.centralBoundary.size i))
    (D.mixedCarrier_step_length Z i)

theorem mixedCarrier_turn_le_capacity
    (Z : Finset (Fin D.centralBoundary.size)) (i : Fin D.centralBoundary.size) :
    D.mixedCarrierTurn Z i≤D.mixedCarrierStepCapacity Z i := by
  have ht := (le_abs_self (D.mixedCarrierTurn Z i)).trans_eq
    (DiskCovering.Geometry.Basic.SignedAngle.abs_turn _ _)
  exact ht.trans (D.mixedCarrier_view_le_capacity Z i)

/-- The genuine same-owner zero terms are already absent. No
normal or repeated-owner envelope is charged for either of them.
-/
theorem mixedCarrier_active_capacity_demand (hq : D.outsideCentral.card=0)
    (Z : Finset (Fin D.centralBoundary.size))
    (hZ : ∀ i∈Z,D.fanLength i=0) :
    1≤∑ i∈D.mixedCarrierActiveTransitions Z,D.mixedCarrierStepCapacity Z i := by
  rw [←D.mixedCarrier_active_winding hq Z hZ]
  exact Finset.sum_le_sum (fun i _=>D.mixedCarrier_turn_le_capacity Z i)

theorem mixedCarrier_capacity_HE
    (Z : Finset (Fin D.centralBoundary.size)) (i : Fin D.centralBoundary.size)
    (hi : i∈D.mixedCarrierMarked Z)
    (hn : finRotate D.centralBoundary.size i∉D.mixedCarrierMarked Z) :
    D.mixedCarrierStepCapacity Z i=
      DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))
        ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (finRotate D.centralBoundary.size i))) := by
  unfold mixedCarrierStepCapacity
  rw [D.mixedCarrier_factor_of_marked Z i hi,
    D.mixedCarrier_factor_of_unmarked Z _ hn,
    DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.stepCapacity_two_one]

theorem mixedCarrier_capacity_EH
    (Z : Finset (Fin D.centralBoundary.size)) (i : Fin D.centralBoundary.size)
    (hi : i∉D.mixedCarrierMarked Z)
    (hn : finRotate D.centralBoundary.size i∈D.mixedCarrierMarked Z) :
    D.mixedCarrierStepCapacity Z i=
      DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE
        ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (finRotate D.centralBoundary.size i)))
        ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i)) := by
  unfold mixedCarrierStepCapacity
  rw [D.mixedCarrier_factor_of_unmarked Z i hi,
    D.mixedCarrier_factor_of_marked Z _ hn,
    DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.stepCapacity_one_two]

/-- The three parts are an exact original-index partition. In the
two-zero eight-rim branch their sizes are h, 4-2*h and 2+h, with h=0
or h=1, by mixedCarrier_two_zero_census. Both possibilities remain.
-/
theorem mixedCarrier_partitioned_capacity_demand (hq : D.outsideCentral.card=0)
    (Z : Finset (Fin D.centralBoundary.size))
    (hZ : ∀ i∈Z,D.fanLength i=0) :
    1≤(∑ i∈D.mixedCarrierActiveHH Z,D.mixedCarrierStepCapacity Z i)+
      (∑ i∈D.mixedCarrierCross Z,D.mixedCarrierStepCapacity Z i)+
      (∑ i∈D.mixedCarrierEE Z,D.mixedCarrierStepCapacity Z i) := by
  have h := D.mixedCarrier_active_capacity_demand hq Z hZ
  obtain ⟨hhc,hhe,hce⟩ := D.mixedCarrier_active_disjoint Z
  rw [D.mixedCarrier_active_partition Z,
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hhe,hce⟩),
    Finset.sum_union hhc] at h
  exact h

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
