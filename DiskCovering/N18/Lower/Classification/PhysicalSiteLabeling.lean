module

public import DiskCovering.N18.Lower.Classification.CapFanLabeling

@[expose] public section

/-!
Join the actual owner order and actual inner labels into one bijection of
all eighteen sites. The two parts are complementary subsets of the SAME
prepared cover. No site is padded, duplicated, or manufactured.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi
noncomputable section

variable {R : ℝ} {P : StrictInput R}

namespace RawInnerLabeling

variable (L : RawInnerLabeling P)

theorem label_count : L.branch.B+(L.branch.k+L.branch.deep)=18 := by
  have hb := L.branch_mem
  simp only [DiskCovering.N18.Lower.Classification.Census.branches,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h | h | h | h | h <;> rw [h] <;> decide

theorem boundary_le_eighteen : L.branch.B≤18 := by
  have h := L.label_count
  omega

theorem inner_labels_le_eighteen : L.branch.B+(L.branch.k+L.branch.deep)≤18 :=
  L.label_count.le

def siteLabelValue (O : Fin L.branch.B ≃ Fin P.boundary.count) (i : Fin 18) : Vertex P :=
  if hi : i.val<L.branch.B then P.boundary.owner (O ⟨i.val,hi⟩)
  else (L.innerLabel ⟨i.val-L.branch.B,by
    have h := L.label_count
    have hi18 := i.isLt
    omega⟩).val

theorem siteLabelValue_owner (O : Fin L.branch.B ≃ Fin P.boundary.count)
    (i : Fin L.branch.B) :
    L.siteLabelValue O ⟨i.val,lt_of_lt_of_le i.isLt L.boundary_le_eighteen⟩=
      P.boundary.owner (O i) := by
  simp only [siteLabelValue,dite_eq_left i.isLt]

theorem siteLabelValue_inner (O : Fin L.branch.B ≃ Fin P.boundary.count)
    (i : Fin (L.branch.k+L.branch.deep)) :
    L.siteLabelValue O ⟨L.branch.B+i.val,by have := L.label_count; have := i.isLt; omega⟩=
      (L.innerLabel i).val := by
  have hn : ¬L.branch.B+i.val<L.branch.B := by omega
  simp only [siteLabelValue,dite_eq_right hn,Nat.add_sub_cancel_left]

theorem siteLabelValue_surjective (O : Fin L.branch.B ≃ Fin P.boundary.count) :
    Function.Surjective (L.siteLabelValue O) := by
  classical
  intro v
  by_cases hv : v∈P.diagram.toPreparedCover.boundaryOwners
  · have hv' : v∈unitBoundaryCells P.diagram.center := hv
    obtain ⟨j,hj⟩ := (P.boundary.owner_range v).1 hv'
    let i := O.symm j
    refine ⟨⟨i.val,lt_of_lt_of_le i.isLt L.boundary_le_eighteen⟩,?_⟩
    rw [L.siteLabelValue_owner]
    simpa only [i,Equiv.apply_symm_apply] using hj
  · have hi : v∈P.innerSites := by simp [DiskCovering.N18.Lower.Classification.StrictInput.innerSites,hv]
    let i := L.innerLabel.symm ⟨v,hi⟩
    refine ⟨⟨L.branch.B+i.val,by have := L.label_count; have := i.isLt; omega⟩,?_⟩
    rw [L.siteLabelValue_inner]
    simp only [i,Equiv.apply_symm_apply]

theorem siteLabelValue_injective (O : Fin L.branch.B ≃ Fin P.boundary.count) :
    Function.Injective (L.siteLabelValue O) := by
  let e : Fin 18 ≃ Vertex P := Equiv.cast (congrArg Fin L.actual_count.symm)
  have hs : Function.Surjective (e.symm ∘ L.siteLabelValue O) :=
    e.symm.surjective.comp (L.siteLabelValue_surjective O)
  have hi : Function.Injective (e.symm ∘ L.siteLabelValue O) :=
    Finite.injective_iff_surjective.mpr hs
  intro i j hij
  exact hi (congrArg e.symm hij)

/-- Literal complete site labeling, for any of the two cyclic owner orders. -/
def siteLabel (O : Fin L.branch.B ≃ Fin P.boundary.count) : Fin 18 ≃ Vertex P :=
  Equiv.ofBijective (L.siteLabelValue O)
    ⟨L.siteLabelValue_injective O,L.siteLabelValue_surjective O⟩

theorem siteLabel_owner (O : Fin L.branch.B ≃ Fin P.boundary.count)
    (i : Fin L.branch.B) :
    L.siteLabel O ⟨i.val,lt_of_lt_of_le i.isLt L.boundary_le_eighteen⟩=
      P.boundary.owner (O i) := L.siteLabelValue_owner O i

theorem siteLabel_inner (O : Fin L.branch.B ≃ Fin P.boundary.count)
    (i : Fin (L.branch.k+L.branch.deep)) :
    L.siteLabel O ⟨L.branch.B+i.val,by have := L.label_count; have := i.isLt; omega⟩=
      (L.innerLabel i).val := L.siteLabelValue_inner O i

end RawInnerLabeling


end
end DiskCovering.N18.Lower.Classification.ActualDisk
