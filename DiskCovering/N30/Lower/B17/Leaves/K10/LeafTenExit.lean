module

public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenBranches
public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenReceipts

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenExit
open DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram

/-- A genuine ten-shell block with one attached site is impossible below the
candidate radius, for both six-valent and all other original deep stars. -/
theorem excluded (hm : M.diagram.m=30) (hb : M.diagram.B=17) (S : Classification.OriginalShape.Shape M P)
    (hk : P.size=10) (two : (deepSites M.diagram.center).card=2) {p x : Fin M.diagram.m}
    (one : Classification.ShortCaps.annex M={x}) (parent : p∈originalBlock M.root)
    (L : Classification.ShortCaps.PhysicalLeaf D p x) : False :=
  DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenBranches.original M P hm hb S hk two one parent L
    (fun k v member=>DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenReceipts.ring k (List.mem_map.mpr ⟨v,member,rfl⟩))
    (fun k _ h=>DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenReceipts.short k h)

end
end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenExit
