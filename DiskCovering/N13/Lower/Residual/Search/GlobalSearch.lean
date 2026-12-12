module

public import DiskCovering.N13.Lower.Residual.Search.SearchPacking
public import DiskCovering.N13.Lower.Residual.Terminal

@[expose] public section

namespace DiskCovering.N13.Lower.Residual.Search.GlobalSearch

open DiskCovering.N13.Lower.Residual.Search.FacetSearch Classification.FacetGeometry

def checkFamily (b : Nat) : Bool :=
  let bits := allowedTable b
  let pass := fun f => bits.getD f false
  let table := pivotTables b pass
  let index := DiskCovering.N13.Lower.Combinatorics.ImageIndex.build b
  check b pass (Classification.DualConnected.keep b (24-b)) (fastPivot table)
    (DiskCovering.N13.Lower.Residual.Terminal.leaf b index) (24-b) ∅

def checkFamilyPacked (b : Nat) : Bool :=
  let bits := allowedTable b
  let pass := fun f => bits.getD f false
  let tables := pivotTables b pass
  let index := DiskCovering.N13.Lower.Combinatorics.ImageIndex.build b
  let rim := DiskCovering.N13.Lower.Residual.Search.PresenceMasks.rimMask b
  DiskCovering.N13.Lower.Residual.Search.SearchPacking.walk b rim (24-b) pass tables (DiskCovering.N13.Lower.Residual.Terminal.fastLeaf b index) (24-b) {}

@[csimp] theorem checkFamily_eq_packed : checkFamily = checkFamilyPacked := by
  funext b
  symm
  refine DiskCovering.N13.Lower.Residual.Search.SearchPacking.walk_eq b (24-b) _ _ _ _ ?_ _ DiskCovering.N13.Lower.Residual.Search.SearchPacking.valid_empty ?_
  · intro s hs hkeep
    rw [← hs] at hkeep
    exact (DiskCovering.N13.Lower.Residual.Terminal.leaf_eq_fastLeaf_of_keep hkeep).symm
  · change (∅ : Facets).card + (24-b) = 24-b
    simp

theorem family_sound {b : Nat} (hb : b=9 ∨ b=10 ∨ b=11 ∨ b=12)
    (h : checkFamily b = true) {s : Facets} (ht : s.card = 24-b)
    (top : Classification.ActualTarget.Topology s) (base : Target b (fun _ => true) s)
    (P : DiskCovering.N13.Lower.Energy.Metric.Physical b (DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (ids s))) (hs : P.rho < radius) : False := by
  have target : Target b (allow b) s :=
    ⟨base.inRange,fun i hi => allowed_of_real P (base.inRange i hi) hi,base.fullEdge⟩
  have hk := Classification.DualConnected.keep_target target top ht
  unfold checkFamily at h
  have hleaf := checked_from_empty target ht hk h
  exact DiskCovering.N13.Lower.Residual.Terminal.excludes target top hb hleaf P hs

end DiskCovering.N13.Lower.Residual.Search.GlobalSearch
