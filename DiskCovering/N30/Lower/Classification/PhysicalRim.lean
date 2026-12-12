module

public import DiskCovering.N30.Lower.Classification.TenDisk.Obstruction
public import DiskCovering.Geometry.CentralPatch.CentralBlockContainment
public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
public import DiskCovering.Geometry.CentralPatch.CentralPatchEuler
public import DiskCovering.N30.Lower.Geometry.CentralBoundarySupport
public import DiskCovering.Geometry.CentralPatch.CentralPatchSupport
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding
public import DiskCovering.Geometry.Basic.CyclicCarrierWinding

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.PhysicalRim
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ}

theorem deep_in_block (D : RadialStrictVoronoiCover n R) (root : InteriorVertex D.center)
    (hbudget : D.m < D.B + (originalBlock root).card + 4) :
    deepSites D.center ⊆ originalBlock root := by
  apply all_deep_in_originalBlock D.normalizedCover D.prepared.private_points
  have he := boundary_card_add_interior_card D.center
  have hf : D.B = (unitBoundaryCells D.center).card := D.boundary.count_eq_boundary_card
  omega

theorem thin_budget (D : RadialStrictVoronoiCover n R) (root : InteriorVertex D.center)
    (hU : D.rho < upperRadius) (hN : D.m ≤ 30)
    (h11 : 11 ≤ (originalBlock root).card) :
    D.m < D.B + (originalBlock root).card + 4 ∨
      (D.m = 30 ∧ D.B = 15 ∧ (originalBlock root).card = 11) := by
  have hB := fifteen_le_owners D hU
  omega

def boundary (D : RadialStrictVoronoiCover n R) (root : InteriorVertex D.center)
    (hroot : root.val ∉ shellSites D.center)
    (hbudget : D.m < D.B + (originalBlock root).card + 4)
    (hs : 3 ≤ (originalBlock root).card) : Data D.center (originalBlock root) :=
  of_normalizedCover D.normalizedCover root hroot (deep_in_block D root hbudget) hs

def carrier {c : Fin n → Point} {Q : Finset (Fin n)} (P : Data c Q) (i : Fin P.size) : Point :=
  (P.outsideFace i).witness

theorem carrier_rods (D : RadialStrictVoronoiCover n R) {Q : Finset (Fin D.m)}
    (P : Data D.center Q) (i : Fin P.size) :
    sqDist (carrier P i) (D.center (P.vertex i)) ≤ D.rho^2 ∧
    sqDist (carrier P i) (D.center (P.vertex (finRotate P.size i))) ≤ D.rho^2 ∧
    sqDist (carrier P i) (D.center (P.support i)) ≤ D.rho^2 := by
  have h (j : Fin D.m) (hj : j ∈ (P.outsideFace i).val) :
      sqDist (carrier P i) (D.center j) ≤ D.rho^2 :=
    cell_distance_le D.covering ((P.outsideFace i).witness_mem D.normalizedCover.no_three_collinear _ hj)
  constructor
  · exact h _ (by rw [P.outside_vertices]; simp)
  constructor
  · exact h _ (by rw [P.outside_vertices]; simp)
  · exact h _ (by rw [P.outside_vertices]; simp)

theorem carrier_radius (D : RadialStrictVoronoiCover n R) {Q : Finset (Fin D.m)}
    (P : Data D.center Q) (i : Fin P.size) : 1-2*D.rho ≤ length (carrier P i) := by
  have hfar := boundary_center_far D.covering (P.support_outer i)
  have hrod := length_le_radius_of_sqDist_le D.radius_nonneg (carrier_rods D P i).2.2
  have htri := length_vsub_triangle (D.center (P.support i)) (carrier P i) (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (D.center (P.support i)) (carrier P i)] at htri
  linarith

theorem exterior_far (D : RadialStrictVoronoiCover n R) (root : InteriorVertex D.center)
    (hU : D.rho < upperRadius) (hdeep : deepSites D.center ⊆ originalBlock root)
    {f : VoronoiFace D.center} (hf : f ∈ exteriorFaces D.center (originalBlock root))
    {i : Fin D.m} (hi : i ∈ f.val) : D.rho < length (D.center i) := by
  have hr : D.rho < 1/4 := hU.trans (by norm_num [upperRadius,upperRadiusQ])
  by_cases ho : i ∈ unitBoundaryCells D.center
  · linarith [boundary_center_far D.covering ho]
  by_cases hs : i ∈ shellSites D.center
  · linarith [shell_far D.covering hs]
  have hQ : i ∈ originalBlock root := hdeep (Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr ho,hs⟩)
  exfalso
  apply (Finset.mem_filter.mp hf).2
  intro j hj
  by_cases hij : i=j
  · simpa only [←hij] using hQ
  exact block_deep_neighbors root (deep_bypass D.normalizedCover) hQ hs
    ⟨hij,f.witness,f.witness_mem D.normalizedCover.no_three_collinear i hi,
      f.witness_mem D.normalizedCover.no_three_collinear j hj⟩

theorem signed_carrier_winding (D : RadialStrictVoronoiCover n R) (root : InteriorVertex D.center)
    (hU : D.rho < upperRadius) (hdeep : deepSites D.center ⊆ originalBlock root)
    (P : Data D.center (originalBlock root)) :
    (∑ i : Fin P.size, DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i))) = 1 := by
  let p := fun i => D.center (P.vertex i)
  have hr : D.rho < 1/4 := hU.trans (by norm_num [upperRadius,upperRadiusQ])
  have hfar (i : Fin P.size) : D.rho < length (carrier P i) := by linarith [carrier_radius D P i]
  exact (DiskCovering.Geometry.Basic.CyclicCarrierWinding.turn_sum_eq_of_disks (finRotate P.size) p (carrier P)
    (fun _ => D.rho) (fun _ => D.radius_nonneg) hfar (fun i => (carrier_rods D P i).1)
    (fun i => (carrier_rods D P i).2.1)).trans
      (central_boundary_turn_one D.normalizedCover D.rho_half D.boundary (originalBlock_subset root) P
        (fun _ hf _ hi => exterior_far D root hU hdeep hf hi))

theorem carrier_step (D : RadialStrictVoronoiCover n R) {Q : Finset (Fin D.m)}
    (P : Data D.center Q) (i : Fin P.size) :
    length (vsub (carrier P i) (carrier P (finRotate P.size i))) ≤ 2*D.rho := by
  have hs := DiskCovering.Geometry.Basic.CyclicCarrierWinding.step_length_le (finRotate P.size)
    (fun k => D.center (P.vertex k)) (carrier P) (fun _ => D.rho) (fun _ => D.radius_nonneg)
    (fun k => (carrier_rods D P k).1) (fun k => (carrier_rods D P k).2.1) i
  linarith only [hs]

theorem original_counts (D : RadialStrictVoronoiCover n R) (root : InteriorVertex D.center)
    (hroot : root.val ∉ shellSites D.center) (hdeep : deepSites D.center ⊆ originalBlock root)
    (hcard : 3 ≤ (originalBlock root).card) (P : Data D.center (originalBlock root)) :
    (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock root)).card + P.size + 2 =
        2 * (originalBlock root).card ∧
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges D.center (originalBlock root)).card + P.size + 3 =
        3 * (originalBlock root).card :=
  ⟨DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count D.normalizedCover root hroot hdeep hcard P,
   DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edge_count D.normalizedCover root hroot hdeep hcard P⟩

end
end DiskCovering.N30.Lower.Classification.PhysicalRim
