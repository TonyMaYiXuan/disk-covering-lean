module

public import DiskCovering.N16.Lower.Classification.TwoCoreNodes
public import DiskCovering.N16.Lower.Classification.RodTable
public import DiskCovering.Geometry.Rod.OwnerFaceRod

@[expose] public section

/-! Every source auxiliary edge is an actual anchor or face-witness rod. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length length_vsub_swap vsub)

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem twoCoreNode_face_nat_rod (ρ : ℝ) (s : TwoCoreInput ρ)
    (h : Fin s.faces.length) (v : ℕ)
    (hv : v ∈ faceVertices (s.faces.get h)) :
    length (vsub (twoCoreNode ρ s (s.B+16+h.val)) (twoCoreNode ρ s (s.B+v))) ≤ ρ := by
  have hcanonical := s.faces_canonical (s.faces.get h) (List.get_mem s.faces h)
  have hv16 : v < 16 := by
    simp only [faceVertices, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv | hv <;> omega
  let site : Fin 16 := ⟨v, hv16⟩
  exact twoCoreNode_face_rod ρ s h site hv

/-- This is the actual source-side rod set; no model relabeling is assumed. -/
theorem twoCoreAuxiliary_rods (ρ : ℝ) (s : TwoCoreInput ρ) :
    ∀ e ∈ auxiliary s.B s.faces,
      length (vsub (twoCoreNode ρ s e.1) (twoCoreNode ρ s e.2)) ≤ ρ := by
  intro e he
  let slot : Geometry.Rod.OwnerFaceRod.Vertex (Fin s.B) ℕ (Fin s.faces.length) → ℕ
    | .anchor i => i.val
    | .center v => s.B + v
    | .face i => s.B + 16 + i.val
  let owns (i : Fin s.B) (v : ℕ) := v = i.val ∨ v = (next i).val
  let member (i : Fin s.faces.length) (v : ℕ) := v ∈ faceVertices (s.faces.get i)
  have physical {a b} (h : Geometry.Rod.OwnerFaceRod.Incidence owns member a b) :
      length (vsub (twoCoreNode ρ s (slot a)) (twoCoreNode ρ s (slot b))) ≤ ρ := by
    refine Geometry.Rod.OwnerFaceRod.bound (twoCoreNode ρ s ∘ slot) (fun p q => length (vsub p q))
      length_vsub_swap ?_ (twoCoreNode_face_nat_rod ρ s) h
    intro i v hv
    change v = i.val ∨ v = (next i).val at hv
    rcases hv with rfl | rfl
    · exact twoCoreNode_anchor_owner_rod ρ s i
    · exact twoCoreNode_anchor_next_rod ρ s i
  rcases mem_auxiliary.mp he with ⟨i, rfl | rfl⟩ | ⟨i, v, hv, rfl⟩
  · exact physical (a := .anchor i) (b := .center i.val) (Or.inl rfl)
  · exact physical (a := .anchor i) (b := .center ((i.val + 1) % s.B)) (Or.inr rfl)
  · apply physical (a := .face i) (b := .center v)
    change v ∈ faceVertices s.faces[i]
    simpa [Face.sites, faceVertices] using hv

end
end DiskCovering.N16.Lower.Classification
