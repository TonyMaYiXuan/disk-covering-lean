module

public import DiskCovering.N21.Lower.Classification.ActualCapacity
public import DiskCovering.N21.Lower.Classification.MarkedSingleGeometry
public import DiskCovering.Geometry.CentralPatch.MarkedLensTransport

@[expose] public section

/-! J/M capacities grouped by the actual support-owner map.  The marked
vertex is one actual core label whose original disk covers the origin.
The common face witness and the same physical owner remain fixed in every
local estimate.  The ordinary ray-coverage theorem supplies completeness.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (blend length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsmul)

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

private theorem dist_swap (p q : Point) : sqDist p q=sqDist q p := by
  dsimp [sqDist]
  ring

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R) (hR : R ≤ (upperRadius : ℝ))

include hR in
theorem actual_ownerDistance_marked_lower (o : Fin D.B) :
    11/4 ≤ DiskCovering.N21.Lower.Classification.Capacity.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
  have hU : 0 < DiskCovering.N21.Lower.Classification.Capacity.U := by norm_num [DiskCovering.N21.Lower.Classification.Capacity.U]
  have hA : 0 ≤ Real.arcsin DiskCovering.N21.Lower.Classification.Capacity.U := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hU.le
  have hzero : (0 : ℝ) ∈ Capacity.MarkedCalculus.physical DiskCovering.N21.Lower.Classification.Capacity.U :=
    ⟨le_rfl, div_nonneg hA Real.pi_pos.le⟩
  have hm := Capacity.MarkedCalculus.radial_monotoneOn hU
    (by norm_num [DiskCovering.N21.Lower.Classification.Capacity.U]) hzero (D.actual_arc_capacity_domain hR o) ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) o).le
  have h0 : Capacity.RadialCalculus.radial DiskCovering.N21.Lower.Classification.Capacity.U 0 =
      (1-DiskCovering.N21.Lower.Classification.Capacity.U)/DiskCovering.N21.Lower.Classification.Capacity.U := by
    rw [Capacity.RadialCalculus.radial_at_U]
    simp [DiskCovering.N21.Lower.Classification.Capacity.ownerDistance, Real.sqrt_sq_eq_abs, abs_of_pos hU]
  rw [h0, Capacity.RadialCalculus.radial_at_U] at hm
  exact (show (11/4 : ℝ) ≤ (1-DiskCovering.N21.Lower.Classification.Capacity.U)/DiskCovering.N21.Lower.Classification.Capacity.U by norm_num [DiskCovering.N21.Lower.Classification.Capacity.U]).trans hm

namespace ActualAngularCycle

variable {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

def edgeMarked (q i : Fin C.cycle.length) : Prop :=
  i=q ∨ finRotate C.cycle.length i=q

def allMarked (q : Fin C.cycle.length) (j : Fin C.K) : Prop :=
  ∀ i, (C.support i).owner=C.usedOwner j → C.edgeMarked q i

def markedKind (q : Fin C.cycle.length) (j : Fin C.K) : DiskCovering.N21.Lower.Classification.Capacity.CapacityKind := by
  classical
  exact if C.uniqueSupport j then
    if C.edgeMarked q (C.selectedEdge j) then .markedSingle else .single
    else if C.allMarked q j then .markedDouble else .repeated

def markedCenter (q : Fin C.cycle.length) (j : Fin C.K) : ℝ := by
  classical
  exact if C.uniqueSupport j ∧ C.edgeMarked q (C.selectedEdge j) then
    Geometry.Rod.AngularSegment.segmentCapCenter (D.center (C.cycle.vertex (C.selectedEdge j)))
      (D.center (C.cycle.vertex (finRotate C.cycle.length (C.selectedEdge j))))
      (Geometry.CentralPatch.DiskRayCone.phase (D.witness (C.support (C.selectedEdge j)).outside))
    else Geometry.CentralPatch.DiskRayCone.center (C.groupCenter j)

theorem markedCenter_mem (q : Fin C.cycle.length) (j : Fin C.K) :
    C.markedCenter q j ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  dsimp [markedCenter]
  split_ifs
  · exact Geometry.Rod.AngularSegment.segmentCapCenter_mem _ _ _
  · exact Geometry.CentralPatch.DiskRayCone.center_mem _

include hR in
theorem support_U_rods (i : Fin C.cycle.length) :
    sqDist (D.witness (C.support i).outside) (D.center (C.cycle.vertex i)) ≤ DiskCovering.N21.Lower.Classification.Capacity.U^2 ∧
    sqDist (D.witness (C.support i).outside)
      (D.center (C.cycle.vertex (finRotate C.cycle.length i))) ≤ DiskCovering.N21.Lower.Classification.Capacity.U^2 ∧
    sqDist (D.witness (C.support i).outside)
      (D.center (D.boundary.owner (C.support i).owner)) ≤ DiskCovering.N21.Lower.Classification.Capacity.U^2 := by
  have hρ : D.rho ≤ DiskCovering.N21.Lower.Classification.Capacity.U := by
    rw [DiskCovering.N21.Lower.Classification.Capacity.U_eq_upperRadius]
    exact (D.rho_lt.trans_le hR).le
  have hsq : D.rho^2 ≤ DiskCovering.N21.Lower.Classification.Capacity.U^2 := by nlinarith [D.radius_nonneg]
  obtain ⟨h₀,h₁,h₂⟩ := C.actual_support_three_rods i
  exact ⟨h₀.trans hsq, h₁.trans hsq, h₂.trans hsq⟩

include hR in
theorem marked_endpoint {q i : Fin C.cycle.length}
    (hq : length (D.center (C.cycle.vertex q)) ≤ D.rho) (hi : C.edgeMarked q i) :
    length (D.center (C.cycle.vertex i)) ≤ DiskCovering.N21.Lower.Classification.Capacity.U ∨
    length (D.center (C.cycle.vertex (finRotate C.cycle.length i))) ≤ DiskCovering.N21.Lower.Classification.Capacity.U := by
  have hρ : D.rho ≤ DiskCovering.N21.Lower.Classification.Capacity.U := by
    rw [DiskCovering.N21.Lower.Classification.Capacity.U_eq_upperRadius]
    exact (D.rho_lt.trans_le hR).le
  rcases hi with rfl | hi
  · exact Or.inl (hq.trans hρ)
  · right
    rw [hi]
    exact hq.trans hρ

include hR in
theorem marked_witness_length {q i : Fin C.cycle.length}
    (hq : length (D.center (C.cycle.vertex q)) ≤ D.rho) (hi : C.edgeMarked q i) :
    length (D.witness (C.support i).outside) ≤ 2*DiskCovering.N21.Lower.Classification.Capacity.U := by
  obtain ⟨hp,hr,_⟩ := C.support_U_rods hR i
  rcases C.marked_endpoint hR hq hi with h | h
  · exact DiskCovering.N21.Lower.Classification.MarkedSingleGeometry.witness_length_upper
      (by norm_num [DiskCovering.N21.Lower.Classification.Capacity.U]) h hp
  · exact DiskCovering.N21.Lower.Classification.MarkedSingleGeometry.witness_length_upper
      (by norm_num [DiskCovering.N21.Lower.Classification.Capacity.U]) h hr

include hR in
theorem marked_owner_length {q i : Fin C.cycle.length}
    (hq : length (D.center (C.cycle.vertex q)) ≤ D.rho) (hi : C.edgeMarked q i) :
    length (D.center (D.boundary.owner (C.support i).owner)) ≤ 3*DiskCovering.N21.Lower.Classification.Capacity.U := by
  have hw := C.marked_witness_length hR hq hi
  have hd := length_le_radius_of_sqDist_le (show (0 : ℝ)≤DiskCovering.N21.Lower.Classification.Capacity.U by norm_num [DiskCovering.N21.Lower.Classification.Capacity.U])
    (C.support_U_rods hR i).2.2
  have ht := length_vsub_triangle (D.center (D.boundary.owner (C.support i).owner))
    (D.witness (C.support i).outside) (0,0)
  rw [length_vsub_zero, length_vsub_zero,
    length_vsub_swap (D.center (D.boundary.owner (C.support i).owner))] at ht
  linarith

include hR in
theorem marked_owner_domain {q i : Fin C.cycle.length} (j : Fin C.K)
    (hq : length (D.center (C.cycle.vertex q)) ≤ D.rho) (hi : C.edgeMarked q i)
    (hij : (C.support i).owner=C.usedOwner j) :
    DiskCovering.N21.Lower.Classification.Capacity.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)) ≤ 3 := by
  have hl := D.actual_owner_radial_lower hR (C.usedOwner j)
  have hu := C.marked_owner_length hR hq hi
  rw [hij] at hu
  have hU : 0 < DiskCovering.N21.Lower.Classification.Capacity.U := by norm_num [DiskCovering.N21.Lower.Classification.Capacity.U]
  apply (mul_le_mul_iff_of_pos_left hU).mp
  nlinarith

include hR in
theorem marked_kind_domain (q : Fin C.cycle.length)
    (hq : length (D.center (C.cycle.vertex q)) ≤ D.rho) (j : Fin C.K) :
    DiskCovering.N21.Lower.Classification.Capacity.capacityDomain (C.markedKind q j) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)) := by
  classical
  have ha := D.actual_arc_capacity_domain hR (C.usedOwner j)
  dsimp [markedKind]
  split_ifs with hu hs hd
  · exact ⟨ha.1, ha.2, fun _ => C.marked_owner_domain hR j hq hs (C.selectedEdge_owner j)⟩
  · simpa [DiskCovering.N21.Lower.Classification.Capacity.capacityDomain] using ha
  · have hi := hd (C.selectedEdge j) (C.selectedEdge_owner j)
    exact ⟨ha.1, ha.2, fun _ => C.marked_owner_domain hR j hq hi (C.selectedEdge_owner j)⟩
  · simpa [DiskCovering.N21.Lower.Classification.Capacity.capacityDomain] using ha

include hR in
theorem marked_capacity_mem (q : Fin C.cycle.length) (j : Fin C.K) :
    DiskCovering.N21.Lower.Classification.Capacity.capacity (C.markedKind q j) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)) ∈ Set.Icc (0 : ℝ) 1 := by
  let T := DiskCovering.N21.Lower.Classification.Capacity.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j))
  have hT := D.actual_ownerDistance_marked_lower hR (C.usedOwner j)
  change 11/4 ≤ T at hT
  have h0 : 0 < T := by linarith
  have h1 : 0 < T-1 := by linarith
  have has0 : 0 ≤ Real.arcsin (1/(T-1)) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin
      (show (0 : ℝ)≤1/(T-1) by positivity)
  have hag0 : 0 ≤ Real.arcsin (2/T) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin
      (show (0 : ℝ)≤2/T by positivity)
  have has1 := Real.arcsin_le_pi_div_two (1/(T-1))
  have hag1 := Real.arcsin_le_pi_div_two (2/T)
  have hj0 := Real.arccos_nonneg ((T-1)/2)
  have hj1 : Real.arccos ((T-1)/2) ≤ Real.pi/2 :=
    Real.arccos_le_pi_div_two.mpr (by linarith)
  have hm0 := Real.arccos_nonneg ((T^2+3)/(4*T))
  have hm1 : Real.arccos ((T^2+3)/(4*T)) ≤ Real.pi/2 :=
    Real.arccos_le_pi_div_two.mpr (by positivity)
  cases hkind : C.markedKind q j <;>
    dsimp [DiskCovering.N21.Lower.Classification.Capacity.capacity] <;> change _ ∈ Set.Icc (0 : ℝ) 1
  · exact ⟨div_nonneg has0 Real.pi_pos.le,
      (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_pos])⟩
  · exact ⟨div_nonneg hag0 Real.pi_pos.le,
      (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_pos])⟩
  · exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr (by linarith [Real.pi_pos])⟩
  · constructor
    · positivity
    · have hd : Real.arccos ((T^2+3)/(4*T))/Real.pi ≤ 1/2 := by
        apply (div_le_iff₀ Real.pi_pos).mpr
        linarith
      linarith
  · exact ⟨div_nonneg hag0 Real.pi_pos.le,
      (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_pos])⟩

include hR in
theorem marked_group_cap (q : Fin C.cycle.length)
    (hq : length (D.center (C.cycle.vertex q)) ≤ D.rho)
    (i : Fin C.cycle.length) (j : Fin C.K)
    (hij : (C.support i).owner=C.usedOwner j)
    {t s u : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : 0 < s)
    (hray : blend t (D.center (C.cycle.vertex i))
      (D.center (C.cycle.vertex (finRotate C.cycle.length i))) = vsmul s (boundaryPoint u)) :
    Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (C.markedCenter q j)
      (DiskCovering.N21.Lower.Classification.Capacity.capacity (C.markedKind q j) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j))) u := by
  classical
  have hU : 0 < DiskCovering.N21.Lower.Classification.Capacity.U := by norm_num [DiskCovering.N21.Lower.Classification.Capacity.U]
  have hT := D.actual_ownerDistance_marked_lower hR (C.usedOwner j)
  have hTO := D.actual_owner_radial_lower hR (C.usedOwner j)
  obtain ⟨hpl,hpr,hpo⟩ := C.support_U_rods hR i
  rw [hij] at hpo
  have hregular : Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (Geometry.CentralPatch.DiskRayCone.center (C.groupCenter j))
      (DiskCovering.N21.Lower.Classification.Capacity.capacity (C.groupKind j) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j))) u := by
    obtain ⟨hl,hr⟩ := C.group_contains_endpoints i j hij
    exact Geometry.CentralPatch.DiskRayCone.periodicCap_mono (C.group_width_le_capacity hR j)
      (Geometry.CentralPatch.DiskRayCone.blend_ray_mem (C.group_radius_nonneg j) (C.group_avoids_origin hR j)
        ht.1 ht.2 hs hray hl hr)
  by_cases hu : C.uniqueSupport j
  · have hi := hu i hij
    by_cases hm : C.edgeMarked q (C.selectedEdge j)
    · have hm' : C.edgeMarked q i := by simpa only [hi] using hm
      have hb := DiskCovering.N21.Lower.Classification.MarkedSingleGeometry.physical_single_cap hU hT hTO
        (C.marked_endpoint hR hq hm') hpl hpr hpo ht hs hray
      rw [hi] at hb
      simpa [markedCenter, markedKind, hu, hm, DiskCovering.N21.Lower.Classification.Capacity.capacity] using hb
    · simpa [markedCenter, markedKind, groupKind, hu, hm] using hregular
  · by_cases hm : C.allMarked q j
    · have hmark := hm i hij
      have hw := C.marked_witness_length hR hq hmark
      have hw0 : sqNorm (D.witness (C.support i).outside) ≤ 4*DiskCovering.N21.Lower.Classification.Capacity.U^2 := by
        rw [← length_sq]
        nlinarith [length_nonneg (D.witness (C.support i).outside)]
      have hO3 := C.marked_owner_length hR hq hmark
      rw [hij] at hO3
      have hpw : sqDist (blend t (D.center (C.cycle.vertex i))
          (D.center (C.cycle.vertex (finRotate C.cycle.length i))))
          (D.witness (C.support i).outside) ≤ DiskCovering.N21.Lower.Classification.Capacity.U^2 := by
        rw [dist_swap] at hpl hpr
        exact Geometry.CentralPatch.DiskRayCone.blend_in_disk ht.1 ht.2 hpl hpr
      have hTO' : DiskCovering.N21.Lower.Classification.Capacity.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)) ≤
          length (D.center (D.boundary.owner (C.usedOwner j)))/DiskCovering.N21.Lower.Classification.Capacity.U := by
        apply (le_div_iff₀ hU).mpr
        nlinarith
      have hb := Geometry.CentralPatch.MarkedLensCone.physical_lens_cap hU hT hTO' hO3 hw0 hpo hpw hs hray
      have he : Geometry.CentralPatch.MarkedLensCone.aperture (DiskCovering.N21.Lower.Classification.Capacity.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j))) =
          DiskCovering.N21.Lower.Classification.Capacity.capacity .markedDouble ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)) := by
        dsimp [Geometry.CentralPatch.MarkedLensCone.aperture, Geometry.CentralPatch.MarkedLensCone.halfAngle, DiskCovering.N21.Lower.Classification.Capacity.capacity]
        field_simp [Real.pi_ne_zero]
      rw [he] at hb
      simpa [markedCenter, markedKind, groupCenter, hu, hm] using hb
    · simpa [markedCenter, markedKind, groupKind, hu, hm] using hregular

include hR in
/-- The marked F/G/J/M budget is a theorem of the actual covering diagram,
including full direction coverage and each marked owner's T≤3 domain. -/
theorem actual_marked_capacity (q : Fin C.cycle.length)
    (hq : length (D.center (C.cycle.vertex q)) ≤ D.rho) :
    1 ≤ ∑ j : Fin C.K, DiskCovering.N21.Lower.Classification.Capacity.capacity (C.markedKind q j) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)) := by
  apply Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths (C.markedCenter q)
    (fun j => DiskCovering.N21.Lower.Classification.Capacity.capacity (C.markedKind q j) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)))
    (C.markedCenter_mem q) (C.marked_capacity_mem hR q)
  intro u _
  obtain ⟨i,s,t,hs,ht,hray⟩ := C.actual_ray_coverage hR u
  obtain ⟨j,hj⟩ := C.support_owner_used i
  exact ⟨j, C.marked_group_cap hR q hq i j hj.symm ht hs hray⟩

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
