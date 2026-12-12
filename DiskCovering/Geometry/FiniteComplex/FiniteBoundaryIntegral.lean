module

public import DiskCovering.Geometry.FiniteComplex.FiniteOrientedBoundary

@[expose] public section

/-!
Finite cancellation of an antisymmetric edge quantity.  Faces and edge
incidences are the original finite objects.  The unmatched directed edges
are computed from the whole chosen family; no claimed boundary list is
assumed to be complete.
-/

namespace DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral

open scoped BigOperators

def allEdges {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset β) (E : β→Finset (α×α)) : Finset (α×α) := F.biUnion E

def boundaryEdges {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset β) (E : β→Finset (α×α)) : Finset (α×α) :=
  (allEdges F E).filter (fun e=>e.swap∉allEdges F E)

theorem sum_faces_eq_boundary {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset β) (E : β→Finset (α×α)) (v : α×α→ℝ)
    (hunique : ∀ f∈F,∀ g∈F,∀ e,e∈E f→e∈E g→f=g)
    (hantisymm : ∀ e∈allEdges F E,v e+v e.swap=0) :
    (∑ f∈F,∑ e∈E f,v e)=∑ e∈boundaryEdges F E,v e := by
  classical
  let T:=allEdges F E
  let I:=T.filter (fun e=>e.swap∈T)
  have hdisj : (↑F : Set β).PairwiseDisjoint E := by
    intro f hf g hg hfg
    apply Finset.disjoint_left.mpr
    intro e hef heg
    exact hfg (hunique f hf g hg e hef heg)
  have hI : (∑ e∈I,v e)=0 := by
    apply Finset.sum_involution (fun e _=>e.swap)
    · intro e he
      exact hantisymm e (Finset.mem_filter.mp he).1
    · intro e he hnonzero hfixed
      apply hnonzero
      have hh := hantisymm e (Finset.mem_filter.mp he).1
      rw [hfixed] at hh
      linarith
    · intro e he
      exact Prod.swap_swap e
    · intro e he
      have hh:=Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hh.2,by simpa only [Prod.swap_swap] using hh.1⟩
  have hsplit : (∑ e∈I,v e)+(∑ e∈boundaryEdges F E,v e)=∑ e∈T,v e := by
    exact Finset.sum_filter_add_sum_filter_not T (fun e=>e.swap∈T) v
  calc
    _ = ∑ e∈T,v e := (Finset.sum_biUnion hdisj).symm
    _ = (∑ e∈I,v e)+(∑ e∈boundaryEdges F E,v e) := hsplit.symm
    _ = _ := by rw [hI,zero_add]

theorem boundary_sum_zero {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset β) (E : β→Finset (α×α)) (v : α×α→ℝ)
    (hunique : ∀ f∈F,∀ g∈F,∀ e,e∈E f→e∈E g→f=g)
    (hantisymm : ∀ e∈allEdges F E,v e+v e.swap=0)
    (hfaces : ∀ f∈F,(∑ e∈E f,v e)=0) :
    (∑ e∈boundaryEdges F E,v e)=0 := by
  rw [←sum_faces_eq_boundary F E v hunique hantisymm]
  exact Finset.sum_eq_zero hfaces

end DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
