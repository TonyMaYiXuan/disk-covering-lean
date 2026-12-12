module

public import DiskCovering.N13.Lower.Residual.Search.GlobalSearch
public import DiskCovering.N13.Lower.Residual.Search.SearchShards

@[expose] public section

namespace DiskCovering.N13.Lower.Residual.Search.GlobalSearch

open DiskCovering.N13.Lower.Residual.Search.FacetSearch Classification.FacetGeometry DiskCovering.N13.Lower.Residual.Search.PresenceMasks DiskCovering.N13.Lower.Residual.Search.SearchPacking DiskCovering.N13.Lower.Residual.Search.SearchShards

def familyFrontier (b depth : Nat) (pass : Nat → Bool) (tables : PivotTables) :
    List (Nat × Prefix) :=
  let rim := rimMask b
  frontier
    (fun p => DiskCovering.N13.Lower.Residual.Search.PresenceMasks.keep rim (24-b) p.selected.card p.presence)
    (fun p => (next b rim pass tables p).map p.push)
    depth (24-b) {}

def checkFamilyBatch (b depth offset : Nat) (width : Option Nat) : Bool :=
  let bits := allowedTable b
  let pass := fun f => bits.getD f false
  let tables := pivotTables b pass
  let index := DiskCovering.N13.Lower.Combinatorics.ImageIndex.build b
  let work := familyFrontier b depth pass tables
  checkBatch work
    (fun node => walk b (rimMask b) (24-b) pass tables (DiskCovering.N13.Lower.Residual.Terminal.fastLeaf b index) node.1 node.2)
    offset width

theorem checkFamily_eq_batch (b depth : Nat) :
    checkFamily b = checkFamilyBatch b depth 0 none := by
  rw [checkFamily_eq_packed]
  unfold checkFamilyPacked checkFamilyBatch checkBatch familyFrontier
  simp only [List.drop_zero]
  symm
  refine frontier_all _ _ _ ?_ _ _ _
  intro fuel p
  simp only [walk, List.all_map, Function.comp_def]

theorem checkFamilyBatch_split (b depth offset width : Nat) :
    checkFamilyBatch b depth offset none =
      (checkFamilyBatch b depth offset (some width) &&
        checkFamilyBatch b depth (offset + width) none) := by
  unfold checkFamilyBatch
  exact checkBatch_split _ _ _ _

end DiskCovering.N13.Lower.Residual.Search.GlobalSearch
