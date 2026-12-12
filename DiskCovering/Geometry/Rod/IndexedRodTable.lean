module

public import DiskCovering.Geometry.Basic.Plane
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace DiskCovering.Geometry.Rod.IndexedRodTable
open DiskCovering.Geometry.Basic (length vsub)

/-- Each listed face uses one witness slot, indexed by its row in the table. -/
def faceEdges {Face : Type*} (b n : ℕ) (faces : List Face)
    (sites : Face → List ℕ) (edge : ℕ → ℕ → ℕ × ℕ) : List (ℕ × ℕ) :=
  faces.zipIdx.flatMap fun (face, i) => (sites face).map fun v => edge (b + n + i) (b + v)

/-- The two anchor blocks precede the face rods. Order within each block and
within each face is significant for certificates indexed by this list. -/
def orderedEdges {Face : Type*} (b n : ℕ) (faces : List Face)
    (sites : Face → List ℕ) (edge : ℕ → ℕ → ℕ × ℕ) : List (ℕ × ℕ) :=
  ((List.range b).map fun i => edge i (b + i)) ++
  ((List.range b).map fun i => edge i (b + (i + 1) % b)) ++
  faceEdges b n faces sites edge

theorem mem_orderedEdges {Face : Type*} (b n : ℕ) (faces : List Face)
    (sites : Face → List ℕ) (edge : ℕ → ℕ → ℕ × ℕ) (e : ℕ × ℕ) :
    e ∈ orderedEdges b n faces sites edge ↔
      (∃ i : Fin b, e = edge i (b + i) ∨ e = edge i (b + (i + 1) % b)) ∨
      e ∈ faceEdges b n faces sites edge := by
  simp only [orderedEdges, List.mem_append, List.mem_map, List.mem_range, or_assoc]
  constructor
  · intro h
    rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | he
    · exact Or.inl ⟨⟨i, hi⟩, Or.inl rfl⟩
    · exact Or.inl ⟨⟨i, hi⟩, Or.inr rfl⟩
    · exact Or.inr he
  · intro h
    rcases h with ⟨i, rfl | rfl⟩ | he
    · exact Or.inl ⟨i, i.isLt, rfl⟩
    · exact Or.inr (Or.inl ⟨i, i.isLt, rfl⟩)
    · exact Or.inr (Or.inr he)

/-- Lift the actual owner and face incidences to all rods in the table.
The anchors lie between an owner and its cyclic successor. An edge encoding
may reorder endpoints as long as it preserves their distance. -/
theorem length_le {Face : Type*} (b n : ℕ) (faces : List Face)
    (sites : Face → List ℕ) (edge : ℕ → ℕ → ℕ × ℕ) (node : ℕ → Point) (r : ℝ)
    (edge_length : ∀ a c,
      length (vsub (node (edge a c).1) (node (edge a c).2)) = length (vsub (node a) (node c)))
    (owner : ∀ i : Fin b, length (vsub (node i) (node (b + i))) ≤ r)
    (nextOwner : ∀ i : Fin b, length (vsub (node i) (node (b + (i + 1) % b))) ≤ r)
    (witness : ∀ (i : Fin faces.length) v, v ∈ sites faces[i] →
      length (vsub (node (b + n + i)) (node (b + v))) ≤ r)
    {e : ℕ × ℕ}
    (he : (∃ i : Fin b, e = edge i (b + i) ∨ e = edge i (b + (i + 1) % b)) ∨
      e ∈ faceEdges b n faces sites edge) :
    length (vsub (node e.1) (node e.2)) ≤ r := by
  rcases he with ⟨i, rfl | rfl⟩ | he
  · rw [edge_length]
    exact owner i
  · rw [edge_length]
    exact nextOwner i
  · obtain ⟨⟨row, i⟩, hrow, he⟩ := List.mem_flatMap.mp he
    obtain ⟨hi, hroweq⟩ := List.getElem?_eq_some_iff.mp
      (List.mk_mem_zipIdx_iff_getElem?.mp hrow)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    rw [edge_length]
    apply witness ⟨i, hi⟩ v
    change v ∈ sites faces[i]
    rw [hroweq]
    exact hv

end DiskCovering.Geometry.Rod.IndexedRodTable
