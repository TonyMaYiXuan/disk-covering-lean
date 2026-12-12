module

public import DiskCovering.N28.Lower.B16.CentralRuns
public import DiskCovering.N28.Lower.Classification.AttachmentBudget

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.CentralFlat15
open Geometry.Basic (unitDisk_iff)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchEuler
open Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical

noncomputable section

/-- In a 27-site comparison cover with fifteen owners, interior degree at
least six forces the original block to use all twelve interior sites.
The degree count is then exact and the block has nine shell and three deep
sites. The edge budget permits extra owner chords. -/
theorem routes {d : Fin 27 → Point} {r : ℝ} {C : BoundaryCycle d}
    (A : Frame d r C) (h15 : C.count = 15)
    (hd : ∀ z ∉ unitBoundaryCells d, 6 ≤ (neighbors d z).card) :
    originalBlock A.root = interiorSites d ∧ A.rim.size = 9 ∧
      (deepSites d).card = 3 ∧ ∀ z ∈ interiorSites d, (neighbors d z).card = 6 := by
  have hi := boundary_card_add_interior_card d
  rw [← C.count_eq_boundary_card, h15] at hi
  have hI : (interiorSites d).card = 12 := by omega
  have hfaces := Geometry.Radial.BoundaryFaceOrientation.face_count C A.diagram.normalized A.diagram.radius_lt_half
  have heuler := voronoi_dual_euler d (fun i => (unitDisk_iff _).mpr (by
    nlinarith only [A.diagram.normalized.radial_wall i, sq_nonneg r])) A.diagram.normalized.no_four_cocircular
  have he : (voronoiEdges d).card = 63 := by omega
  have hsum := degree_budget C (by omega)
  rw [he, h15] at hsum
  have h6 := Finset.sum_le_sum (s := interiorSites d) (fun z hz => hd z (mem_interiorSites.mp hz))
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hI] at h6
  have hcut := A.interior_edge_bound
  have hpatch := Geometry.CentralPatch.CentralPatchEuler.edge_count A.diagram.normalized A.root A.rootDeep A.deep
    (by have := A.ten; omega) A.rim
  have hsplit := Finset.card_sdiff_add_card_eq_card (originalBlock_subset A.root)
  change A.outside.card + (originalBlock A.root).card = (interiorSites d).card at hsplit
  rw [hI] at hsplit
  have hten := A.ten
  have height := A.eight
  have hfull : originalBlock A.root = interiorSites d := by
    have hz : A.outside.card = 0 := by
      by_contra hne
      have hcases : A.outside.card = 1 ∨ A.outside.card = 2 := by omega
      rcases hcases with hh | hh <;>
        rw [hh] at hcut <;> norm_num [Nat.choose] at hcut <;> omega
    exact Finset.eq_of_subset_of_card_le (originalBlock_subset A.root) (by omega)
  have hq12 := congrArg Finset.card hfull
  rw [hI] at hq12
  have hinside := congrArg (fun S => (edges d S).card) hfull
  have hdeep := B16.DeepCount.count_patch A
  have hcap := B16.DeepCount.capacity A (fun z hz => hd z (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1))
  have h9 : A.rim.size = 9 := by
    by_contra hne
    have h8 : A.rim.size = 8 := by omega
    have h4 : (deepSites d).card = 4 := by omega
    rw [h4, h8, hq12] at hcap
    norm_num [Nat.choose] at hcap
  refine ⟨hfull, h9, by omega, ?_⟩
  intro z hz
  have hrest := Finset.sum_le_sum (s := (interiorSites d).erase z)
    (fun w hw => hd w (mem_interiorSites.mp (Finset.mem_erase.mp hw).2))
  simp only [Finset.sum_const, Finset.card_erase_of_mem hz, hI, nsmul_eq_mul, Nat.cast_id] at hrest
  have hpart := Finset.sum_erase_add (interiorSites d) (fun w => (neighbors d w).card) hz
  have hz6 := hd z (mem_interiorSites.mp hz)
  omega

open B16.CentralRuns in
/-- The tight exterior budget fixes every advance in the same ordered three
runs and leaves no all-owner face. -/
theorem annulus {d : Fin 27 → Point} {r : ℝ} {C : BoundaryCycle d}
    (A : Frame d r C) (h15 : C.count = 15) (hp : PrivateWitnesses d r)
    (hd : ∀ z ∉ unitBoundaryCells d, 6 ≤ (neighbors d z).card)
    (hfull : originalBlock A.root = interiorSites d) (h9 : A.rim.size = 9)
    (h3 : (deepSites d).card = 3) (R : Run A) :
    IsEmpty (OwnerFace d) ∧ ∀ i, A.advance (R.read i) = Run.minimal i := by
  let H := B16.K9.DeepCount.shape_of_degree A hp hd
  have hs := (H.advance hfull h9 h3).2
  have hz : Fintype.card (OwnerFace d) = 0 := by omega
  refine ⟨Fintype.card_eq_zero_iff.mp hz, fun i => ?_⟩
  let δ (j : Fin A.rim.size) := A.advance j - B16.K9.NineShell.baseAdvance A j
  have hsum : ∑ j, δ j = 0 := by simpa [δ, hz, h15] using hs
  have hδ := Finset.single_le_sum (s := Finset.univ) (f := δ)
    (fun j _ => Nat.zero_le (δ j)) (Finset.mem_univ (R.read i))
  rw [hsum] at hδ
  have hl := B16.K9.NineShell.advance_lower A hd h9 h3 (R.read i)
  have hbase := R.base H h9 h3 i
  dsimp [δ] at hδ
  unfold Run.minimal
  omega

end
end DiskCovering.N28.Lower.Minimality.CentralFlat15
