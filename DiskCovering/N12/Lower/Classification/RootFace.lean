module

public import DiskCovering.N12.Lower.Classification.LegalDisk

@[expose] public section

/-! The root face is extracted from the legal disk's actual incidence
counts.  Its third vertex, and the boundary/interior dichotomy, are not
additional hypotheses.  Subsequent deletion/gluing theorems must preserve
these same face and vertex identities. -/

namespace DiskCovering.N12.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N12.Lower.Energy.Metric

noncomputable section

namespace LegalDisk
open Geometry.Basic (length)

variable {B I : ℕ} {fs : List Face} (D : LegalDisk B I fs)
include D

def rootStart : Fin (B+I) := ⟨0, by have h := D.boundary_ge_three; omega⟩
def rootEnd : Fin (B+I) := ⟨B-1, by have h := D.boundary_ge_three; omega⟩

theorem rootStart_ne_rootEnd : D.rootStart ≠ D.rootEnd := by
  intro h
  have he := congrArg Fin.val h
  have hb := D.boundary_ge_three
  dsimp [rootStart,rootEnd] at he
  omega

theorem root_boundaryPair : boundaryPair B D.rootStart.val D.rootEnd.val := by
  have hb := D.boundary_ge_three
  dsimp [boundaryPair,rootStart,rootEnd]
  refine ⟨by omega,by omega,Or.inr ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ B),Nat.mod_self]

theorem root_pair_count : pairFaceCount fs 0 (B-1) = 1 := by
  have h := D.pair_incidence D.rootStart D.rootEnd D.rootStart_ne_rootEnd
  rw [ite_eq_left D.root_boundaryPair] at h
  exact h

theorem root_face_existsUnique : ∃! k : Fin fs.length,
    containsVertex fs k 0 ∧ containsVertex fs k (B-1) := by
  have h := D.root_pair_count
  unfold pairFaceCount at h
  obtain ⟨k,hk,hu⟩ := Finset.card_eq_one_iff_existsUnique.mp h
  refine ⟨k,(Finset.mem_filter.mp hk).2,?_⟩
  intro j hj
  exact hu j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)

def rootFaceIndex : Fin fs.length := Classical.choose D.root_face_existsUnique

theorem rootFace_contains :
    containsVertex fs D.rootFaceIndex 0 ∧
      containsVertex fs D.rootFaceIndex (B-1) :=
  (Classical.choose_spec D.root_face_existsUnique).1

theorem faceVertices_card {f : Face} (hf : f ∈ fs) : (faceVertices f).card = 3 := by
  obtain ⟨hab,hbc,_⟩ := D.sorted_faces f hf
  simp [faceVertices,hab.ne,hbc.ne,(hab.trans hbc).ne]

theorem root_third_existsUnique : ∃! v : ℕ,
    v ∈ faceVertices (fs.get D.rootFaceIndex) ∧ v ≠ 0 ∧ v ≠ B-1 := by
  let f := fs.get D.rootFaceIndex
  have hf : f ∈ fs := List.get_mem _ _
  have hb : (0 : ℕ) ≠ B-1 := by have h := D.boundary_ge_three; omega
  have hsub : ({0,B-1} : Finset ℕ) ⊆ faceVertices f := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact D.rootFace_contains.1
    · exact D.rootFace_contains.2
  have hcard : (faceVertices f \ {0,B-1}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub,D.faceVertices_card hf]
    simp [hb]
  obtain ⟨v,hv,hu⟩ := Finset.card_eq_one_iff_existsUnique.mp hcard
  have hv' : v ∈ faceVertices f ∧ v ≠ 0 ∧ v ≠ B-1 := by
    simpa only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,
      not_or] using hv
  refine ⟨v,hv',?_⟩
  intro w hw
  apply hu w
  simpa only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,
    not_or] using hw

def rootThirdNat : ℕ := Classical.choose D.root_third_existsUnique

theorem rootThird_spec :
    D.rootThirdNat ∈ faceVertices (fs.get D.rootFaceIndex) ∧
      D.rootThirdNat ≠ 0 ∧ D.rootThirdNat ≠ B-1 :=
  (Classical.choose_spec D.root_third_existsUnique).1

theorem rootThird_lt : D.rootThirdNat < B+I := by
  have hs := D.sorted_faces (fs.get D.rootFaceIndex) (List.get_mem _ _)
  have hm := D.rootThird_spec.1
  simp only [faceVertices,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with hm | hm | hm <;> omega

def rootThird : Fin (B+I) := ⟨D.rootThirdNat,D.rootThird_lt⟩

theorem rootFace_vertices :
    faceVertices (fs.get D.rootFaceIndex) = {0,B-1,D.rootThirdNat} := by
  have hsub : ({0,B-1,D.rootThirdNat} : Finset ℕ) ⊆
      faceVertices (fs.get D.rootFaceIndex) := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact D.rootFace_contains.1
    · exact D.rootFace_contains.2
    · exact D.rootThird_spec.1
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [D.faceVertices_card (List.get_mem _ _)]
  have hb : (0 : ℕ) ≠ B-1 := by have h := D.boundary_ge_three; omega
  simp [hb,
    Ne.symm D.rootThird_spec.2.1,Ne.symm D.rootThird_spec.2.2]

/-- These are exactly the two deletion cases in the original recurrence. -/
theorem root_third_dichotomy :
    (1 ≤ D.rootThirdNat ∧ D.rootThirdNat ≤ B-2) ∨
      (B ≤ D.rootThirdNat ∧ D.rootThirdNat < B+I) := by
  have h := D.rootThird_spec
  have hu := D.rootThird_lt
  by_cases hb : D.rootThirdNat < B
  · left; omega
  · right; omega

end LegalDisk
end
end DiskCovering.N12.Lower.Classification
