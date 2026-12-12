module

public import DiskCovering.N16.Lower.Classification.Model

@[expose] public section

/-! Actual anchors, sites and face witnesses in the auxiliary rod layout. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length vsub)

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- Anchor `i` is the boundary point between owners `i` and `i+1`;
    site and witness slots retain the actual `TwoCoreInput` identities. -/
def twoCoreNode (ρ : ℝ) (s : TwoCoreInput ρ) (n : ℕ) : Point :=
  if h : n < s.B then
    circlePoint (s.boundary.angle ⟨n+1, by omega⟩)
  else if h : n < s.B+16 then
    s.centers ⟨n-s.B, by omega⟩
  else if h : n < s.B+16+s.faces.length then
    s.witness ⟨n-(s.B+16), by omega⟩
  else (0,0)

theorem twoCoreNode_anchor (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) :
    twoCoreNode ρ s i.val = circlePoint (s.boundary.angle ⟨i.val+1, by omega⟩) := by
  simp [twoCoreNode, i.isLt]

theorem twoCoreNode_site (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin 16) :
    twoCoreNode ρ s (s.B+i.val) = s.centers i := by
  simp [twoCoreNode, show ¬s.B+i.val < s.B by omega,
    show s.B+i.val < s.B+16 by omega]

theorem twoCoreNode_witness (ρ : ℝ) (s : TwoCoreInput ρ) (h : Fin s.faces.length) :
    twoCoreNode ρ s (s.B+16+h.val) = s.witness h := by
  simp [twoCoreNode, show ¬s.B+16+h.val < s.B by omega,
    show ¬s.B+16+h.val < s.B+16 by omega,
    show s.B+16+h.val < s.B+16+s.faces.length by omega]

/-- Actual anchor-to-owner rod in the source auxiliary layout. -/
theorem twoCoreNode_anchor_owner_rod (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) :
    length (vsub (twoCoreNode ρ s i.val) (twoCoreNode ρ s (s.B+i.val))) ≤ ρ := by
  rw [twoCoreNode_anchor]
  have h := s.boundary.right_rod i
  let j : Fin 16 := ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩
  rw [show s.B+i.val = s.B+j.val by rfl, twoCoreNode_site]
  exact h

theorem twoCore_next_anchor (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) :
    circlePoint (s.boundary.angle ⟨i.val+1, by omega⟩) =
      circlePoint (s.boundary.angle ⟨(next i).val, by omega⟩) := by
  have hB : 0 < s.B := by
    rcases s.counts with h | h <;> omega
  by_cases h : i.val+1 < s.B
  · have hn : (next i).val = i.val+1 := by simp [next, Nat.mod_eq_of_lt h]
    have he : (⟨i.val+1, by omega⟩ : Fin (s.B+1)) =
        ⟨(next i).val, by omega⟩ := Fin.ext hn.symm
    rw [he]
  · have heq : i.val+1 = s.B := by omega
    have hn : (next i).val = 0 := by simp [next, heq]
    have he : (⟨i.val+1, by omega⟩ : Fin (s.B+1)) =
        ⟨s.B, by omega⟩ := Fin.ext heq
    have hz : (⟨(next i).val, by omega⟩ : Fin (s.B+1)) = 0 := Fin.ext hn
    rw [he, s.boundary.last, hz, s.boundary.first]
    simp [circlePoint]

/-- The same actual anchor is also joined to the following owner, including
    the wrap from the last boundary arc back to angle zero. -/
theorem twoCoreNode_anchor_next_rod (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) :
    length (vsub (twoCoreNode ρ s i.val)
      (twoCoreNode ρ s (s.B+(next i).val))) ≤ ρ := by
  rw [twoCoreNode_anchor]
  let j : Fin 16 := ⟨(next i).val, lt_of_lt_of_le (next i).isLt s.boundary_le⟩
  rw [show s.B+(next i).val = s.B+j.val by rfl, twoCoreNode_site]
  rw [twoCore_next_anchor]
  exact s.boundary.left_rod (next i)

/-- Face-indexed witnesses and their actual center rods occupy the
    corresponding source auxiliary slots. -/
theorem twoCoreNode_face_rod (ρ : ℝ) (s : TwoCoreInput ρ)
    (h : Fin s.faces.length) (v : Fin 16)
    (hv : v.val ∈ faceVertices (s.faces.get h)) :
    length (vsub (twoCoreNode ρ s (s.B+16+h.val))
      (twoCoreNode ρ s (s.B+v.val))) ≤ ρ := by
  rw [twoCoreNode_witness, twoCoreNode_site]
  exact s.witness_rods h v hv

end
end DiskCovering.N16.Lower.Classification
