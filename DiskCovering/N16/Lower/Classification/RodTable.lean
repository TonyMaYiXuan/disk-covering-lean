module

public import DiskCovering.Geometry.Rod.IndexedRodTable
public import DiskCovering.N16.Lower.Classification.FaceSlots

@[expose] public section

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

/-- The two anchor blocks followed by three rods for each face witness, in
the original certificate order. -/
def auxiliary (boundary : ℕ) (faces : List Face) : List (ℕ × ℕ) :=
  Geometry.Rod.IndexedRodTable.orderedEdges boundary 16 faces Face.sites Prod.mk

theorem mem_auxiliary {b : ℕ} {faces : List Face} {e : ℕ × ℕ} :
    e ∈ auxiliary b faces ↔
      (∃ i : Fin b, e = (i.val, b + i) ∨ e = (i.val, b + (i + 1) % b)) ∨
      ∃ (i : Fin faces.length) (v : ℕ), v ∈ Face.sites faces[i] ∧
        e = (b + 16 + i, b + v) := by
  rw [auxiliary, Geometry.Rod.IndexedRodTable.mem_orderedEdges]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨⟨row, k⟩, hrow, he⟩ := List.mem_flatMap.mp h
    obtain ⟨hk, hget⟩ := List.getElem?_eq_some_iff.mp
      (List.mk_mem_zipIdx_iff_getElem?.mp hrow)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    exact ⟨⟨k, hk⟩, v, hget.symm ▸ hv, rfl⟩
  · rintro ⟨i, v, hv, rfl⟩
    exact List.mem_flatMap.mpr
      ⟨(faces[i], i.val), List.mk_mem_zipIdx_iff_getElem?.mpr
        (List.getElem?_eq_getElem i.isLt), List.mem_map.mpr ⟨v, hv, rfl⟩⟩

theorem auxiliary_owner_mem (b : ℕ) (faces : List Face) (i : Fin b) :
    (i.val, b + i) ∈ auxiliary b faces :=
  mem_auxiliary.mpr (Or.inl ⟨i, Or.inl rfl⟩)

theorem auxiliary_next_owner_mem (b : ℕ) (faces : List Face) (i : Fin b) :
    (i.val, b + (i + 1) % b) ∈ auxiliary b faces :=
  mem_auxiliary.mpr (Or.inl ⟨i, Or.inr rfl⟩)

theorem auxiliary_witness_mem (b : ℕ) (faces : List Face) (i : Fin faces.length)
    (v : ℕ) (hv : v ∈ Face.sites faces[i]) :
    (b + 16 + i, b + v) ∈ auxiliary b faces :=
  mem_auxiliary.mpr (Or.inr ⟨i, v, hv, rfl⟩)

end DiskCovering.N16.Lower.Classification
