module

public import DiskCovering.N21.Lower.Classification.ResourcePairs
meta import DiskCovering.N21.Lower.Classification.ResourcePairs

@[expose] public section

/-! B12's actual minimum owner arc excludes an origin-covering vertex from
the supported core.  The original cover supplies an actual extra interior
label, so the ordinary resource classification forces k=K=8 and m=21.
Locating this extra vertex in the bounded side of the core is a subsequent
face-filling theorem, not part of this counting argument. -/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length length_vsub_triangle sqNorm unitDisk_iff)

open scoped BigOperators
open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R) (hR : R ≤ (upperRadius : ℝ))

include hR in
theorem actual_arc_lower (o : Fin D.B) :
    1-((D.B-1 : ℕ) : ℝ)*(boundaryArcCap : ℝ) ≤ (Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
  classical
  have hother : (∑ j ∈ Finset.univ.erase o, (Energy.Analytic.RadialStrictVoronoiCover.arc D) j) ≤
      ((D.B-1 : ℕ) : ℝ)*(boundaryArcCap : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase o, (boundaryArcCap : ℝ) :=
        Finset.sum_le_sum (fun j _ => (D.arc_lt_cap hR j).le)
      _ = _ := by simp
  have hsum := Finset.sum_erase_add Finset.univ (Energy.Analytic.RadialStrictVoronoiCover.arc D) (Finset.mem_univ o)
  rw [(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)] at hsum
  linarith

private theorem sine_min_check : Exact.Interval.RationalTrig.checkSinTurn
    ((6863/100000 : ℚ)/2) (21/100) (22/100) = true := by native_decide

private theorem cosine_max_check : Exact.Interval.RationalTrig.checkCosTurn
    ((8467/100000 : ℚ)/2) (24/25) (97/100) = true := by native_decide

include hR in
/-- Deliberately coarse exact point gates suffice: sin≥.21, cos≥.96 and
the square root≤.16 give the strict radial margin .8>3U. -/
theorem b12_owner_length_lower (hB : D.B=12) (o : Fin D.B) :
    (4/5 : ℝ) ≤ length (D.center (D.boundary.owner o)) := by
  have ha := D.actual_arc_lower hR o
  rw [hB] at ha
  have ha0 : (6863/100000 : ℝ) ≤ (Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
    norm_num [boundaryArcCap] at ha
    linarith
  have ha1 : (Energy.Analytic.RadialStrictVoronoiCover.arc D) o ≤ (8467/100000 : ℝ) := by
    have hh := (D.arc_lt_cap hR o).le
    norm_num [boundaryArcCap] at hh
    linarith
  have hsin0 := (Capacity.ScalarPointCertificate.sin_pi_contains
    (6863/100000) ⟨21/100, 22/100⟩ sine_min_check).1
  have hcos0 := (Capacity.ScalarPointCertificate.cos_pi_contains
    (8467/100000) ⟨24/25, 97/100⟩ cosine_max_check).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hsin0 hcos0
  have hsin : (21/100 : ℝ) ≤ Real.sin (Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
    apply hsin0.trans
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith [Real.pi_pos]
    · have hh := D.halfArc_lt_pi_div_six o
      rw [(Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)] at hh
      linarith [Real.pi_pos]
    · exact mul_le_mul_of_nonneg_left ha0 Real.pi_pos.le
  have hcos : (24/25 : ℝ) ≤ Real.cos (Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
    apply hcos0.trans
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg Real.pi_pos.le ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) o).le
    · nlinarith [Real.pi_pos]
    · exact mul_le_mul_of_nonneg_left ha1 Real.pi_pos.le
  have hroot : Real.sqrt (DiskCovering.N21.Lower.Classification.Capacity.U^2-Real.sin (Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)^2) ≤ (4/25 : ℝ) := by
    have harg : DiskCovering.N21.Lower.Classification.Capacity.U^2-Real.sin (Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)^2 ≤ (4/25 : ℝ)^2 := by
      norm_num [DiskCovering.N21.Lower.Classification.Capacity.U]
      nlinarith
    have hh := Real.sqrt_le_sqrt harg
    norm_num only [Real.sqrt_sq_eq_abs, abs_of_pos (by norm_num : (0 : ℝ)<4/25)] at hh
    exact hh
  have hlower := D.actual_owner_radial_lower hR o
  have heq : DiskCovering.N21.Lower.Classification.Capacity.U*DiskCovering.N21.Lower.Classification.Capacity.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) =
      Real.cos (Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)-
        Real.sqrt (DiskCovering.N21.Lower.Classification.Capacity.U^2-Real.sin (Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)^2) := by
    dsimp [DiskCovering.N21.Lower.Classification.Capacity.ownerDistance]
    field_simp [show DiskCovering.N21.Lower.Classification.Capacity.U ≠ 0 by norm_num [DiskCovering.N21.Lower.Classification.Capacity.U]]
  rw [heq] at hlower
  linarith

include hR in
/-- An actual center covering the origin is an interior-owned site. -/
theorem actual_origin_center :
    ∃ a : Fin D.m, a ∈ D.interiorSites ∧ length (D.center a) ≤ D.rho := by
  have hz : inUnitDisk (0,0) := by
    apply (unitDisk_iff _).mpr
    norm_num [sqNorm]
  obtain ⟨a, ha⟩ := D.covering.2 (0,0) hz
  have hlen := length_le_radius_of_sqDist_le D.radius_nonneg ha
  rw [length_zero_vsub] at hlen
  refine ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hlen⟩
  intro haB
  obtain ⟨o, ho⟩ := (D.owner_iff a).mp haB
  have hf := D.owner_center_far o
  rw [ho] at hf
  linarith [D.rho_third hR]

namespace ActualAngularCycle

variable {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

include hR in
theorem b12_vertex_does_not_cover_origin (hB : D.B=12) (i : Fin C.cycle.length) :
    D.rho < length (D.center (C.cycle.vertex i)) := by
  have howner := D.b12_owner_length_lower hR hB (C.support i).owner
  have hw := C.witness_from_owner_lower i
  have hrod := length_le_radius_of_sqDist_le D.radius_nonneg (C.actual_support_three_rods i).1
  have htriangle := length_vsub_triangle (D.witness (C.support i).outside)
    (D.center (C.cycle.vertex i)) (0,0)
  rw [length_vsub_zero, length_vsub_zero] at htriangle
  have hρ := D.rho_lt.trans_le hR
  norm_num [upperRadius] at hρ
  linarith

include hR in
theorem b12_extra_interior_site (hB : D.B=12) :
    ∃ a : Fin D.m, a ∈ D.interiorSites ∧ length (D.center a) ≤ D.rho ∧
      ∀ i : Fin C.cycle.length, C.cycle.vertex i ≠ a := by
  obtain ⟨a, ha, hlen⟩ := D.actual_origin_center hR
  refine ⟨a, ha, hlen, ?_⟩
  intro i hi
  have hv := C.b12_vertex_does_not_cover_origin hR hB i
  rw [hi] at hv
  exact not_lt_of_ge hlen hv

include hR in
theorem b12_length_lt_interior (hB : D.B=12) : C.cycle.length < D.I := by
  classical
  obtain ⟨a, ha, _, hoff⟩ := C.b12_extra_interior_site hR hB
  let vertices := Finset.univ.image C.cycle.vertex
  have hnot : a ∉ vertices := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact hoff i hi
  have hsubset : insert a vertices ⊆ D.interiorSites := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, C.vertex_is_interior i⟩
  have hc := Finset.card_le_card hsubset
  rw [Finset.card_insert_of_notMem hnot] at hc
  have hv : vertices.card = C.cycle.length := by
    dsimp [vertices]
    rw [Finset.card_image_of_injective _ C.cycle.vertex_injective]
    simp
  rw [hv] at hc
  exact hc

include hR in
/-- The actual B12 layer has exactly nine inner sites, one outside the
cycle's label list, and eight distinct actual support owners. -/
theorem b12_exact_resources (hB : D.B=12) :
    C.cycle.length=8 ∧ C.K=8 ∧ D.I=9 ∧ D.m=21 := by
  have hlen := C.b12_length_lt_interior hR hB
  have hcount := D.boundary_add_interior
  have hbudget := D.within_budget
  have hk : C.cycle.length≤8 := by omega
  obtain ⟨hk8, hK8⟩ := C.b12_resource_pair_of_eight hR hB hk
  omega

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
