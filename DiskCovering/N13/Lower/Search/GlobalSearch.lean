module

public import DiskCovering.N13.Lower.Search.SearchPacking
public import DiskCovering.N13.Lower.Terminal

@[expose] public section

namespace DiskCovering.N13.GlobalSearch

open FacetSearch FacetGeometry

def checkFamily (b : Nat) : Bool :=
  let bits := allowedTable b
  let pass := fun f => bits.getD f false
  let table := pivotTables b pass
  let index := ImageIndex.build b
  check b pass (DualConnected.keep b (24-b)) (fastPivot table)
    (Terminal.leaf b index) (24-b) ∅

def checkFamilyPacked (b : Nat) : Bool :=
  let bits := allowedTable b
  let pass := fun f => bits.getD f false
  let tables := pivotTables b pass
  let index := ImageIndex.build b
  let rim := PresenceMasks.rimMask b
  SearchPacking.walk b rim (24-b) pass tables (Terminal.fastLeaf b index) (24-b) {}

@[csimp] theorem checkFamily_eq_packed : checkFamily = checkFamilyPacked := by
  funext b
  symm
  refine SearchPacking.walk_eq b (24-b) _ _ _ _ ?_ _ SearchPacking.valid_empty ?_
  · intro s hs hkeep
    rw [← hs] at hkeep
    exact (Terminal.leaf_eq_fastLeaf_of_keep hkeep).symm
  · change (∅ : Facets).card + (24-b) = 24-b
    simp

theorem family_sound {b : Nat} (hb : b=9 ∨ b=10 ∨ b=11 ∨ b=12)
    (h : checkFamily b = true) {s : Facets} (ht : s.card = 24-b)
    (top : ActualTarget.Topology s) (base : Target b (fun _ => true) s)
    (P : Metric.Physical b (ImageIndex.faces (ids s))) (hs : P.rho < radius) : False := by
  have target : Target b (allow b) s :=
    ⟨base.inRange,fun i hi => allowed_of_real P (base.inRange i hi) hi,base.fullEdge⟩
  have hk := DualConnected.keep_target target top ht
  unfold checkFamily at h
  have hleaf := checked_from_empty target ht hk h
  exact Terminal.excludes target top hb hleaf P hs

end DiskCovering.N13.GlobalSearch
