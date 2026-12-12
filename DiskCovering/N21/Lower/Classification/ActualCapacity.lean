module

public import DiskCovering.N21.Lower.Classification.RayCoverage
public import DiskCovering.N21.Lower.Classification.CapacityCalculus
public import DiskCovering.Geometry.Circle.ArcOwnerRadius
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle

@[expose] public section

/-!
Capacity of the actual physical support owners.

A singleton owner receives the disk about its one actual face witness.
All edges with a repeated owner receive one disk about that same actual
owner center.  The proved ray coverage is transported to those disks before
their widths are summed.  Thus separate edges with a repeated label never
silently spend separate copies of the owner's angular resource.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsmul)

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

private theorem dist_swap (p q : Point) : sqDist p q = sqDist q p := by
  dsimp [sqDist]
  ring

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R) (hR : R ≤ (upperRadius : ℝ))

theorem owner_center_far (o : Fin D.B) :
    1-D.rho ≤ length (D.center (D.boundary.owner o)) := by
  apply boundary_center_far D.covering
  change D.boundary.owner o ∈ D.boundaryOwners
  exact (D.owner_iff _).mpr ⟨o, rfl⟩

include hR in
theorem actual_arc_capacity_domain (o : Fin D.B) :
    (Energy.Analytic.RadialStrictVoronoiCover.arc D) o ∈ Set.Icc (0 : ℝ) (Real.arcsin DiskCovering.N21.Lower.Classification.Capacity.U/Real.pi) := by
  rw [DiskCovering.N21.Lower.Classification.Capacity.U_eq_upperRadius]
  exact ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) o).le, D.arc_le_arcsin_U hR o⟩

include hR in
theorem actual_ownerDistance_lower (o : Fin D.B) :
    5/2 ≤ DiskCovering.N21.Lower.Classification.Capacity.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) :=
  Capacity.CapacityCalculus.closed_radial_lower
    (r := DiskCovering.N21.Lower.Classification.Capacity.U) (by norm_num [DiskCovering.N21.Lower.Classification.Capacity.U]) (by norm_num [DiskCovering.N21.Lower.Classification.Capacity.U])
    (D.actual_arc_capacity_domain hR o)

include hR in
theorem actual_owner_radial_lower (o : Fin D.B) :
    DiskCovering.N21.Lower.Classification.Capacity.U*DiskCovering.N21.Lower.Classification.Capacity.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) ≤
      length (D.center (D.boundary.owner o)) := by
  have hU : 0 < DiskCovering.N21.Lower.Classification.Capacity.U := by norm_num [DiskCovering.N21.Lower.Classification.Capacity.U]
  have hρ : D.rho ≤ DiskCovering.N21.Lower.Classification.Capacity.U := by
    rw [DiskCovering.N21.Lower.Classification.Capacity.U_eq_upperRadius]
    exact (D.rho_lt.trans_le hR).le
  have hsq : D.rho^2 ≤ DiskCovering.N21.Lower.Classification.Capacity.U^2 := by nlinarith [D.radius_nonneg]
  have hlo := (D.anchor_rods o).1.trans hsq
  have hhi := (D.anchor_rods o).2.trans hsq
  have hb := Geometry.Circle.ArcOwnerRadius.owner_length_of_endpoints hlo hhi
  have heq : DiskCovering.N21.Lower.Classification.Capacity.U*DiskCovering.N21.Lower.Classification.Capacity.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) =
      Real.cos (Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)-
        Real.sqrt (DiskCovering.N21.Lower.Classification.Capacity.U^2-Real.sin (Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)^2) := by
    dsimp [DiskCovering.N21.Lower.Classification.Capacity.ownerDistance]
    field_simp [hU.ne']
  rw [heq]
  exact hb

namespace ActualAngularCycle

variable {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

def selectedEdge (j : Fin C.K) : Fin C.cycle.length :=
  Classical.choose (C.usedOwner_has_support j)

theorem selectedEdge_owner (j : Fin C.K) :
    (C.support (C.selectedEdge j)).owner = C.usedOwner j :=
  Classical.choose_spec (C.usedOwner_has_support j)

def uniqueSupport (j : Fin C.K) : Prop :=
  ∀ i : Fin C.cycle.length,
    (C.support i).owner = C.usedOwner j → i = C.selectedEdge j

local instance (j : Fin C.K) : Decidable (C.uniqueSupport j) := Classical.propDecidable _

def repeatedOwners : Finset (Fin C.K) := by
  classical
  exact Finset.univ.filter (fun j => ¬ C.uniqueSupport j)

def G : ℕ := C.repeatedOwners.card

theorem repeated_iff (j : Fin C.K) :
    j ∈ C.repeatedOwners ↔ ¬ C.uniqueSupport j := by
  classical
  simp [repeatedOwners]

theorem second_support_exists (j : ↥C.repeatedOwners) :
    ∃ i : Fin C.cycle.length,
      (C.support i).owner = C.usedOwner j.val ∧ i ≠ C.selectedEdge j.val := by
  have hj := (C.repeated_iff j.val).mp j.property
  unfold uniqueSupport at hj
  push Not at hj
  exact hj

def secondEdge (j : ↥C.repeatedOwners) : Fin C.cycle.length :=
  Classical.choose (C.second_support_exists j)

theorem secondEdge_spec (j : ↥C.repeatedOwners) :
    (C.support (C.secondEdge j)).owner = C.usedOwner j.val ∧
      C.secondEdge j ≠ C.selectedEdge j.val :=
  Classical.choose_spec (C.second_support_exists j)

/-- Every repeated physical owner consumes at least one extra actual edge.
The injection retains actual edge identities; no multiplicity inequality is
assumed from the intended classification. -/
theorem distinct_plus_repeated_le_edges : C.K+C.G ≤ C.cycle.length := by
  classical
  let pick : Fin C.K ⊕ ↥C.repeatedOwners → Fin C.cycle.length :=
    Sum.elim C.selectedEdge C.secondEdge
  have hinj : Function.Injective pick := by
    intro a b hab
    rcases a with i | i <;> rcases b with j | j
    · have hij : i=j := by
        apply C.usedOwner_injective
        rw [← C.selectedEdge_owner i, ← C.selectedEdge_owner j]
        exact congrArg (fun e => (C.support e).owner) hab
      exact congrArg Sum.inl hij
    · have hij : i=j.val := by
        apply C.usedOwner_injective
        rw [← C.selectedEdge_owner i, ← (C.secondEdge_spec j).1]
        exact congrArg (fun e => (C.support e).owner) hab
      have he : C.selectedEdge j.val = C.secondEdge j := by simpa [pick, hij] using hab
      exact False.elim ((C.secondEdge_spec j).2 he.symm)
    · have hij : i.val=j := by
        apply C.usedOwner_injective
        rw [← (C.secondEdge_spec i).1, ← C.selectedEdge_owner j]
        exact congrArg (fun e => (C.support e).owner) hab
      have he : C.secondEdge i = C.selectedEdge i.val := by simpa [pick, ← hij] using hab
      exact False.elim ((C.secondEdge_spec i).2 he)
    · have hij : i=j := by
        apply Subtype.ext
        apply C.usedOwner_injective
        rw [← (C.secondEdge_spec i).1, ← (C.secondEdge_spec j).1]
        exact congrArg (fun e => (C.support e).owner) hab
      exact congrArg Sum.inr hij
  have hc := Fintype.card_le_of_injective pick hinj
  simpa [G] using hc

theorem repeated_le_excess_edges : C.G ≤ C.cycle.length-C.K := by
  have hh := C.distinct_plus_repeated_le_edges
  omega

def groupCenter (j : Fin C.K) : Point := by
  classical
  exact if C.uniqueSupport j then D.witness (C.support (C.selectedEdge j)).outside
    else D.center (D.boundary.owner (C.usedOwner j))

def groupRadius (j : Fin C.K) : ℝ := by
  classical
  exact if C.uniqueSupport j then D.rho else 2*D.rho

def groupKind (j : Fin C.K) : DiskCovering.N21.Lower.Classification.Capacity.CapacityKind := by
  classical
  exact if C.uniqueSupport j then .single else .repeated

theorem group_radius_nonneg (j : Fin C.K) : 0 ≤ C.groupRadius j := by
  classical
  dsimp [groupRadius]
  split_ifs <;> linarith [D.radius_nonneg]

theorem witness_from_owner_lower (i : Fin C.cycle.length) :
    length (D.center (D.boundary.owner (C.support i).owner))-D.rho ≤
      length (D.witness (C.support i).outside) := by
  have hr := length_le_radius_of_sqDist_le D.radius_nonneg (C.actual_support_three_rods i).2.2
  have ht := length_vsub_triangle (D.center (D.boundary.owner (C.support i).owner))
    (D.witness (C.support i).outside) (0,0)
  rw [length_vsub_zero, length_vsub_zero,
    length_vsub_swap (D.center (D.boundary.owner (C.support i).owner))] at ht
  linarith

include hR in
theorem group_avoids_origin (j : Fin C.K) :
    C.groupRadius j < length (C.groupCenter j) := by
  classical
  have hf := D.owner_center_far (C.usedOwner j)
  have hthird := D.rho_third hR
  dsimp [groupRadius, groupCenter]
  split_ifs with hj
  · have hw := C.witness_from_owner_lower (C.selectedEdge j)
    rw [C.selectedEdge_owner j] at hw
    linarith
  · linarith

theorem group_contains_endpoints (i : Fin C.cycle.length) (j : Fin C.K)
    (hij : (C.support i).owner = C.usedOwner j) :
    sqDist (D.center (C.cycle.vertex i)) (C.groupCenter j) ≤ (C.groupRadius j)^2 ∧
    sqDist (D.center (C.cycle.vertex (finRotate C.cycle.length i)))
      (C.groupCenter j) ≤ (C.groupRadius j)^2 := by
  classical
  obtain ⟨hl, hr, ho⟩ := C.actual_support_three_rods i
  rw [dist_swap] at hl hr ho
  dsimp [groupCenter, groupRadius]
  split_ifs with hj
  · have hi := hj i hij
    rw [← hi]
    exact ⟨hl, hr⟩
  · rw [hij] at ho
    have hl' := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hl ho
    have hr' := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hr ho
    constructor <;> nlinarith

include hR in
/-- One actual disk per used physical owner meets all directions between
them.  This statement is derived from the real edge intersections above. -/
theorem actual_group_ray_cover (t : ℝ) :
    ∃ j : Fin C.K, ∃ s : ℝ, 0 < s ∧
      sqDist (vsmul s (boundaryPoint t)) (C.groupCenter j) ≤ (C.groupRadius j)^2 := by
  obtain ⟨i, s, q, hs, hq, he⟩ := C.actual_ray_coverage hR t
  obtain ⟨j, hj⟩ := C.support_owner_used i
  obtain ⟨hl, hr⟩ := C.group_contains_endpoints i j hj.symm
  have hd := Geometry.CentralPatch.DiskRayCone.blend_in_disk hq.1 hq.2 hl hr
  rw [he] at hd
  exact ⟨j, s, hs, hd⟩

include hR in
theorem actual_group_width_budget :
    1 ≤ ∑ j : Fin C.K, Geometry.CentralPatch.DiskRayCone.width (C.groupCenter j) (C.groupRadius j) :=
  Geometry.CentralPatch.DiskRayCone.one_le_sum_widths C.groupCenter C.groupRadius C.group_radius_nonneg
    (C.group_avoids_origin hR) (fun t _ => C.actual_group_ray_cover hR t)

include hR in
theorem group_width_le_capacity (j : Fin C.K) :
    Geometry.CentralPatch.DiskRayCone.width (C.groupCenter j) (C.groupRadius j) ≤
      DiskCovering.N21.Lower.Classification.Capacity.capacity (C.groupKind j) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)) := by
  classical
  let T := DiskCovering.N21.Lower.Classification.Capacity.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j))
  have hT : 5/2 ≤ T := D.actual_ownerDistance_lower hR (C.usedOwner j)
  have hU : 0 < DiskCovering.N21.Lower.Classification.Capacity.U := by norm_num [DiskCovering.N21.Lower.Classification.Capacity.U]
  have hρ : D.rho ≤ DiskCovering.N21.Lower.Classification.Capacity.U := by
    rw [DiskCovering.N21.Lower.Classification.Capacity.U_eq_upperRadius]
    exact (D.rho_lt.trans_le hR).le
  have hlower := D.actual_owner_radial_lower hR (C.usedOwner j)
  have hU0 := hU.le
  have hT0 : 0 < T := by linarith
  have hT1 : 0 < T-1 := by linarith
  dsimp [groupCenter, groupRadius, groupKind]
  split_ifs with hj
  · have hw := C.witness_from_owner_lower (C.selectedEdge j)
    rw [C.selectedEdge_owner j] at hw
    have hl : DiskCovering.N21.Lower.Classification.Capacity.U*(T-1) ≤ length (D.witness (C.support (C.selectedEdge j)).outside) := by
      change DiskCovering.N21.Lower.Classification.Capacity.U*T ≤ _ at hlower
      nlinarith
    have hl0 : 0 < DiskCovering.N21.Lower.Classification.Capacity.U*(T-1) := mul_pos hU hT1
    have hray := Geometry.CentralPatch.DiskRayCone.aperture_mono_radius (hl0.trans_le hl) hρ
    have hdist := Geometry.CentralPatch.DiskRayCone.aperture_antitone_distance hU0 hl0 hl
    have hratio : DiskCovering.N21.Lower.Classification.Capacity.U/(DiskCovering.N21.Lower.Classification.Capacity.U*(T-1))=1/(T-1) := by
      field_simp [hU.ne', hT1.ne']
    calc
      _ ≤ Geometry.CentralPatch.DiskRayCone.aperture DiskCovering.N21.Lower.Classification.Capacity.U
          (length (D.witness (C.support (C.selectedEdge j)).outside)) := hray
      _ ≤ Geometry.CentralPatch.DiskRayCone.aperture DiskCovering.N21.Lower.Classification.Capacity.U (DiskCovering.N21.Lower.Classification.Capacity.U*(T-1)) := hdist
      _ = _ := by simp only [Geometry.CentralPatch.DiskRayCone.aperture, hratio, DiskCovering.N21.Lower.Classification.Capacity.capacity, T]
  · have hl : DiskCovering.N21.Lower.Classification.Capacity.U*T ≤ length (D.center (D.boundary.owner (C.usedOwner j))) := hlower
    have hl0 : 0 < DiskCovering.N21.Lower.Classification.Capacity.U*T := mul_pos hU hT0
    have hray := Geometry.CentralPatch.DiskRayCone.aperture_mono_radius (hl0.trans_le hl)
      (show 2*D.rho ≤ 2*DiskCovering.N21.Lower.Classification.Capacity.U by linarith)
    have hdist := Geometry.CentralPatch.DiskRayCone.aperture_antitone_distance
      (show 0 ≤ 2*DiskCovering.N21.Lower.Classification.Capacity.U by positivity) hl0 hl
    have hratio : (2*DiskCovering.N21.Lower.Classification.Capacity.U)/(DiskCovering.N21.Lower.Classification.Capacity.U*T)=2/T := by
      field_simp [hU.ne', hT0.ne']
    calc
      _ ≤ Geometry.CentralPatch.DiskRayCone.aperture (2*DiskCovering.N21.Lower.Classification.Capacity.U)
          (length (D.center (D.boundary.owner (C.usedOwner j)))) := hray
      _ ≤ Geometry.CentralPatch.DiskRayCone.aperture (2*DiskCovering.N21.Lower.Classification.Capacity.U) (DiskCovering.N21.Lower.Classification.Capacity.U*T) := hdist
      _ = _ := by simp only [Geometry.CentralPatch.DiskRayCone.aperture, hratio, DiskCovering.N21.Lower.Classification.Capacity.capacity, T]

include hR in
/-- The ordinary F/G resource inequality now has no geometric assumption
beyond the actual supported cycle constructed from the original cover. -/
theorem actual_ordinary_capacity :
    1 ≤ ∑ j : Fin C.K, DiskCovering.N21.Lower.Classification.Capacity.capacity (C.groupKind j) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)) :=
  (C.actual_group_width_budget hR).trans
    (Finset.sum_le_sum (fun j _ => C.group_width_le_capacity hR j))

include hR in
theorem group_capacity_domain (j : Fin C.K) :
    DiskCovering.N21.Lower.Classification.Capacity.capacityDomain (C.groupKind j) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)) := by
  classical
  have ha := D.actual_arc_capacity_domain hR (C.usedOwner j)
  dsimp only [groupKind]
  split_ifs <;> simpa [DiskCovering.N21.Lower.Classification.Capacity.capacityDomain] using ha

/-- The scalar partition stores the actual owner arc function with two
proved bijective restrictions.  Its sum-one proof is the actual turn sum. -/
def actualArcPartition : DiskCovering.N21.Lower.Classification.Capacity.ArcPartition D.B C.K where
  used_le := C.used_count_le_boundary
  usedArc := fun j => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)
  omittedArc := fun j => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.omittedOwner j)
  used_nonneg := fun j => ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le
  used_le_cap := fun j => by
    rw [DiskCovering.N21.Lower.Classification.Capacity.arcCap_eq_boundaryArcCap]
    exact (D.arc_lt_cap hR _).le
  omitted_nonneg := fun j => ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le
  omitted_le_cap := fun j => by
    rw [DiskCovering.N21.Lower.Classification.Capacity.arcCap_eq_boundaryArcCap]
    exact (D.arc_lt_cap hR _).le
  sum_one := C.actual_arc_partition_sum

theorem grouped_intercept_sum (f g : ℝ) :
    (∑ j : Fin C.K, if C.uniqueSupport j then f else g) =
      (C.K : ℝ)*f+(C.G : ℝ)*(g-f) := by
  classical
  have hterm (j : Fin C.K) :
      (if C.uniqueSupport j then f else g) =
        f+(if ¬ C.uniqueSupport j then g-f else 0) := by
    by_cases hj : C.uniqueSupport j <;> simp [hj]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hrep : (∑ j : Fin C.K, if ¬ C.uniqueSupport j then g-f else 0) =
      (C.G : ℝ)*(g-f) := by
    rw [← Finset.sum_filter]
    have hfilter : (Finset.univ.filter (fun j : Fin C.K => ¬ C.uniqueSupport j)) =
        C.repeatedOwners := by
      ext j
      simp [repeatedOwners]
    rw [hfilter]
    simp [G]
    ring
  rw [hrep]
  simp

include hR in
/-- The priced numerical bound is proved for the actual group multiplicity,
then enlarged using the proved injection `K+G≤k`. -/
theorem ordinary_budget {price f g : ℝ} (hp : 0 ≤ price) (hfg : f ≤ g)
    (hF : DiskCovering.N21.Lower.Classification.Capacity.CapacityLine .single price f)
    (hG : DiskCovering.N21.Lower.Classification.Capacity.CapacityLine .repeated price g) :
    1 ≤ DiskCovering.N21.Lower.Classification.Capacity.ordinaryBudget D.B C.cycle.length C.K price f g := by
  classical
  let a := C.actualArcPartition hR
  have hline (j : Fin C.K) :
      DiskCovering.N21.Lower.Classification.Capacity.capacity (C.groupKind j) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j))+
        price*(Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j) ≤ (if C.uniqueSupport j then f else g) := by
    have hdom := C.group_capacity_domain hR j
    dsimp [groupKind] at hdom ⊢
    split_ifs with hj
    · simp only [ite_eq_left hj] at hdom
      exact hF _ hdom
    · simp only [ite_eq_right hj] at hdom
      exact hG _ hdom
  have hsum := DiskCovering.N21.Lower.Classification.Capacity.priced_sum_le
    (fun j => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j))
    (fun j => DiskCovering.N21.Lower.Classification.Capacity.capacity (C.groupKind j) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)))
    (fun j => if C.uniqueSupport j then f else g) price
    (1-((D.B-C.K : ℕ) : ℝ)*DiskCovering.N21.Lower.Classification.Capacity.arcCap) hp a.used_sum_lower hline
  rw [C.grouped_intercept_sum f g] at hsum
  have hGcount : (C.G : ℝ) ≤ ((C.cycle.length-C.K : ℕ) : ℝ) := by
    exact_mod_cast C.repeated_le_excess_edges
  have hmul := mul_le_mul_of_nonneg_right hGcount (sub_nonneg.mpr hfg)
  have hcycle := C.actual_ordinary_capacity hR
  dsimp [DiskCovering.N21.Lower.Classification.Capacity.ordinaryBudget]
  linarith

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
