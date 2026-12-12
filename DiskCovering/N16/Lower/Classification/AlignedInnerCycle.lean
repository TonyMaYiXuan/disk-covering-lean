module

public import DiskCovering.N16.Lower.Classification.InnerSmallCycle
public import DiskCovering.N16.Lower.Classification.AlignedSites

@[expose] public section

/-! Bind the actual nonzero III cycle to the inner slots of the same
anchor-aligned site bijection, retaining its cyclic order and pivot. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

private def innerSlots (B : ℕ) (hB : B ≤ 16) :
    Fin (16-B) ≃ {j : Fin 16 // B ≤ j.val} where
  toFun i := ⟨⟨B+i.val, by have := i.isLt; omega⟩, by
    change B ≤ B + i.val
    omega⟩
  invFun j := ⟨j.val.val-B, by have := j.val.isLt; have := j.prop; omega⟩
  left_inv i := by
    apply Fin.ext
    simp
  right_inv j := by
    apply Subtype.ext
    apply Fin.ext
    have := j.prop
    change B + (j.val.val - B) = j.val.val
    omega

/-- Any chosen pivot gives a bijection onto all inner slots, and every slot
is the same original cycle site transported by the actual anchor alignment. -/
theorem CyclicBoundaryOwnerWalk.innerCycle_aligned_order
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hB : model.ownerEntrySequence.length ≤ 16)
    (hfirst : ∀ i : Fin model.ownerEntrySequence.length,
      normalizedCoverCenters model (e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩) = model.anchorOwner i)
    (c : Geometry.FiniteComplex.FiniteDirectedCycles.SimpleCycle
      (actualDirectedBoundary (innerVoronoiFaces centers)))
    (hsize : model.ownerEntrySequence.length + c.length = 16)
    (hinner : ∀ i, ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers (c.vertex i) q)
    (pivot : Fin c.length) :
    ∃ order : Fin c.length ≃ {j : Fin 16 // model.ownerEntrySequence.length ≤ j.val},
      ∀ i, (order i).val = e.symm (c.vertex (finCycle pivot i)) := by
  classical
  let B := model.ownerEntrySequence.length
  let slot : Fin B → Fin 16 := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hB⟩
  have hidx (i : Fin B) : e (slot i) = model.boundaryCycleSiteIndex (model.nextEntryIndex i) := by
    apply model.normalized_cover_and_private.2.2.2
    exact (hfirst i).trans (model.anchorOwner_eq_center i)
  have hslot (i : Fin c.length) : B ≤ (e.symm (c.vertex i)).val := by
    by_contra h
    have hlt : (e.symm (c.vertex i)).val < B := by omega
    let j : Fin B := ⟨(e.symm (c.vertex i)).val, hlt⟩
    have hj : slot j = e.symm (c.vertex i) := Fin.ext rfl
    have hsite : model.boundaryCycleSiteIndex (model.nextEntryIndex j) = c.vertex i := by
      rw [←hidx j, hj]
      exact e.apply_symm_apply _
    have htie := model.owner_cycle_tie hnoBoundary (model.nextEntryIndex j)
    have hcell : VoronoiCell centers (c.vertex i)
        (boundaryPoint (model.entryTurn (model.nextEntryIndex j))) := by
      rw [←hsite]
      exact htie.2.1
    exact hinner i ⟨_, htie.1, hcell⟩
  let f : Fin c.length → {j : Fin 16 // B ≤ j.val} :=
    fun i => ⟨e.symm (c.vertex (finCycle pivot i)), hslot (finCycle pivot i)⟩
  have hinj : Function.Injective f := by
    intro i j hij
    apply (finCycle pivot).injective
    apply c.vertex_injective
    apply e.symm.injective
    exact congrArg Subtype.val hij
  have hcard : Fintype.card (Fin c.length) = Fintype.card {j : Fin 16 // B ≤ j.val} := by
    have hc := Fintype.card_congr (innerSlots B hB)
    simp only [Fintype.card_fin] at hc ⊢
    omega
  let order := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)
  exact ⟨order, fun _ => rfl⟩

end
end DiskCovering.N16.Lower.Classification
