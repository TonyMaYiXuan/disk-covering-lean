module

public import DiskCovering.N30.Lower.Classification.ShellSamples

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.PhysicalRim
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

/-- For 30 sites with 19 owners or 29 sites with 18 owners, all eleven nonowners
are in the same physical root block. In particular no unlabelled attachment is available. -/
theorem tight_rim {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (hN : D.m = D.B + 11)
    (root : InteriorVertex D.center) (horigin : VoronoiCell D.center root.val (0,0))
    (hroot : root.val ∉ shellSites D.center) :
    originalBlock root = interiorSites D.center ∧
    ∃ P : Data D.center (originalBlock root),
      8 ≤ P.size ∧ P.size ≤ 10 ∧
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock root)).card + P.size = 20 ∧
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges D.center (originalBlock root)).card + P.size = 30 ∧
      (∑ i : Fin P.size, DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i))) = 1 := by
  let : NeZero D.m := ⟨D.positive.ne'⟩
  let A := cutData root horigin (deep_bypass D.normalizedCover)
  have h11 : 11 ≤ (originalBlock root).card := DiskCovering.N30.Lower.Classification.TenDisk.eleven_le_block D.covering hU A
  have ho : D.B = (unitBoundaryCells D.center).card := D.boundary.count_eq_boundary_card
  have hn := boundary_card_add_interior_card D.center
  have hi : (interiorSites D.center).card = 11 := by omega
  have hQ := Finset.eq_of_subset_of_card_le (originalBlock_subset root) (by omega)
  have hc : (originalBlock root).card=11 := by rw [hQ,hi]
  have hb : D.m < D.B + (originalBlock root).card + 4 := by omega
  let P := boundary D root hroot hb (by omega)
  have h8' := DiskCovering.N30.Lower.Classification.ShellSamples.eight_le A D.covering hU
  have h8 : 8 ≤ P.size := by rw [P.size_eq_shell_card]; exact h8'
  have hss : (originalBlock root ∩ shellSites D.center) ⊂ originalBlock root :=
    Finset.ssubset_iff_of_subset Finset.inter_subset_left |>.mpr
      ⟨root.val,origin_mem root,fun hm => hroot (Finset.mem_inter.mp hm).2⟩
  have hlow := Finset.card_lt_card hss
  rw [←P.size_eq_shell_card,hc] at hlow
  obtain ⟨hf,he⟩ := original_counts D root hroot (deep_in_block D root hb) (by omega) P
  exact ⟨hQ,P,h8,by omega,by omega,by omega,signed_carrier_winding D root hU (deep_in_block D root hb) P⟩

end
end DiskCovering.N30.Lower.Classification.PhysicalRim
