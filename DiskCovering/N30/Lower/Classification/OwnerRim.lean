module

public import DiskCovering.N30.Lower.Classification.PhysicalRim
public import DiskCovering.N30.Lower.Classification.StrictCases
public import DiskCovering.N30.Lower.Classification.ShellSamples

@[expose] public section

namespace DiskCovering.N30.Lower.Classification
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.N30.Lower.Classification.PhysicalRim
open scoped Classical BigOperators
noncomputable section

/-- Every deep site belongs to this block. The remaining labels, if present, are
actual shell sites, and the original boundary faces carry a winding of one. -/
structure OriginalRimData {ρ : ℝ} (M : StrictModel ρ) : Prop where
  contained : deepSites M.diagram.center ⊆ originalBlock M.root
  outside : (interiorSites M.diagram.center \ originalBlock M.root).card + 11 + M.diagram.B ≤ M.diagram.m
  shell_outside : interiorSites M.diagram.center \ originalBlock M.root ⊆ shellSites M.diagram.center
  cycle : ∃ P : Data M.diagram.center (originalBlock M.root),
    8≤P.size ∧
    (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card+P.size+2=2*(originalBlock M.root).card ∧
    (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges M.diagram.center (originalBlock M.root)).card+P.size+3=3*(originalBlock M.root).card ∧
    (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1

theorem owner_partition {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    D.B+(interiorSites D.center).card=D.m := by
  calc
    D.B+(interiorSites D.center).card =
        (unitBoundaryCells D.center).card+(interiorSites D.center).card :=
      congrArg (fun k : ℕ => k+(interiorSites D.center).card) D.boundary.count_eq_boundary_card
    _ = D.m := boundary_card_add_interior_card D.center

theorem original_rim_of_budget {ρ : ℝ} (M : StrictModel ρ)
    (hb : M.diagram.m < M.diagram.B + (originalBlock M.root).card+4) : OriginalRimData M := by
  let : NeZero M.diagram.m := ⟨M.diagram.positive.ne'⟩
  have hdeep := PhysicalRim.deep_in_block M.diagram M.root hb
  have hsmall : 3≤(originalBlock M.root).card := (by decide : 3≤11).trans M.block_size
  have hU := M.diagram.rho_lt.trans radius_lt_upperRadius
  let P := PhysicalRim.boundary M.diagram M.root M.deep hb hsmall
  let A := cutData M.root M.at_origin (deep_bypass M.diagram.normalizedCover)
  have hshell : 8≤(originalBlock M.root ∩ shellSites M.diagram.center).card :=
    ShellSamples.eight_le A M.diagram.covering hU
  obtain ⟨hf,hed⟩ := PhysicalRim.original_counts M.diagram M.root M.deep hdeep hsmall P
  refine ⟨hdeep,?_,?_,P,?_,hf,hed,PhysicalRim.signed_carrier_winding M.diagram M.root hU hdeep P⟩
  · have partition := owner_partition M.diagram
    have outside := Finset.card_sdiff_add_card_eq_card (originalBlock_subset M.root)
    have lower := M.block_size
    omega
  · intro i hi
    obtain ⟨hI,hout⟩ := Finset.mem_sdiff.mp hi
    by_contra hs
    exact hout (hdeep (Finset.mem_sdiff.mpr ⟨hI,hs⟩))
  · simpa only [P.size_eq_shell_card] using hshell

theorem owner_original_rim {ρ : ℝ} (k : PreparedCase) (M : StrictModel ρ) (hh : preparedRealizes ρ k M) :
    OriginalRimData M ∨ (M.count=30 ∧ M.diagram.B=15 ∧ (originalBlock M.root).card=11) := by
  have hm : M.count ≤ 30 := by
    rw [hh.1]
    cases k <;> norm_num [PreparedCase.count]
  have ht := thin_budget M.diagram M.root (M.diagram.rho_lt.trans radius_lt_upperRadius)
    (M.same_count.trans_le hm) M.block_size
  exact ht.imp (original_rim_of_budget M) (fun h => ⟨M.same_count.symm.trans h.1,h.2⟩)

end
end DiskCovering.N30.Lower.Classification
