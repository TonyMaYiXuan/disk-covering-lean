module

public import DiskCovering.Geometry.Radial.BoundaryEarCount
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!

Complete finite classification for the actual outer-face family on a labeled
nine-cycle. The finite check ranges over one face at a time (512 subsets),
not over exponentially many families. A three-element face whose pairwise
cyclic distances are at most two is exactly one consecutive ear triangle.

The whole input family is proved equal to the image of its ear-middle set.
Unique ownership of each boundary edge then excludes adjacent ear middles,
and the common finite counting theorem gives at most four outer faces.

GEOMETRIC INTERFACE: the caller must identify `faces` with the complete family
of actual outer triangular faces, preserve the real boundary cyclic order,
prove the pairwise distance condition from arc capacity, and establish unique
boundary-edge incidence. This file does not replace those actual transports.
-/

namespace DiskCovering.N10.Lower.Classification.OuterFaceClassification

def advance (i : Fin 9) (k : ℕ) : Fin 9 :=
  ⟨(i.val + k) % 9, Nat.mod_lt _ (by decide)⟩

def next (i : Fin 9) : Fin 9 := advance i 1

def cyclicDistance (i j : Fin 9) : ℕ :=
  min ((j.val + 9 - i.val) % 9) ((i.val + 9 - j.val) % 9)

def pairwiseClose (face : Finset (Fin 9)) : Prop :=
  ∀ i ∈ face, ∀ j ∈ face, cyclicDistance i j ≤ 2

instance (face : Finset (Fin 9)) : Decidable (pairwiseClose face) := by
  unfold pairwiseClose
  infer_instance

def earTriangle (middle : Fin 9) : Finset (Fin 9) :=
  {advance middle 8, middle, advance middle 1}

instance (face : Finset (Fin 9)) :
    Decidable (∃! middle : Fin 9, face = earTriangle middle) := by
  unfold ExistsUnique
  infer_instance

def boundaryEdge (i : Fin 9) : Finset (Fin 9) := {i, next i}

/-- The only finite classification gate: all single three-label faces on
the actual nine-cycle. There is no family enumeration or external oracle. -/
def faceClassificationCheck : Bool := decide
  (∀ face : Finset (Fin 9), face.card = 3 → pairwiseClose face →
    ∃! middle : Fin 9, face = earTriangle middle)

theorem faceClassificationCheck_true : faceClassificationCheck = true := by
  decide +kernel

theorem faceClassificationCheck_sound (hcheck : faceClassificationCheck = true) :
    ∀ face : Finset (Fin 9), face.card = 3 → pairwiseClose face →
      ∃! middle : Fin 9, face = earTriangle middle := by
  unfold faceClassificationCheck at hcheck
  exact of_decide_eq_true hcheck

theorem short_face_unique_ear (face : Finset (Fin 9))
    (hcard : face.card = 3) (hclose : pairwiseClose face) :
    ∃! middle : Fin 9, face = earTriangle middle :=
  faceClassificationCheck_sound faceClassificationCheck_true face hcard hclose

theorem next_injective : Function.Injective next := by decide +kernel

theorem next_ne_self : ∀ i : Fin 9, next i ≠ i := by decide +kernel

theorem earTriangle_injective : Function.Injective earTriangle := by decide +kernel

theorem earTriangle_card : ∀ i : Fin 9, (earTriangle i).card = 3 := by decide +kernel

/-- Adjacent candidate ears share the actual intervening boundary edge. -/
theorem adjacent_ears_share_boundary_edge : ∀ i : Fin 9,
    boundaryEdge i ⊆ earTriangle i ∧ boundaryEdge i ⊆ earTriangle (next i) := by
  decide +kernel

def earMiddles (faces : Finset (Finset (Fin 9))) : Finset (Fin 9) :=
  Finset.univ.filter (fun i => earTriangle i ∈ faces)

theorem mem_earMiddles {faces : Finset (Finset (Fin 9))} {i : Fin 9} :
    i ∈ earMiddles faces ↔ earTriangle i ∈ faces := by
  simp [earMiddles]

/-- The full face family, not a selected subfamily of possible ears.
Each field has a direct geometric meaning in the actual labeled dual disk. -/
structure FamilyGeometry (faces : Finset (Finset (Fin 9))) : Prop where
  triangular : ∀ face ∈ faces, face.card = 3
  pairwise_close : ∀ face ∈ faces, pairwiseClose face
  boundary_edge_unique : ∀ i, ∀ face ∈ faces, ∀ other ∈ faces,
    boundaryEdge i ⊆ face → boundaryEdge i ⊆ other → face = other

/-- Every face in the entire family occurs, and every generated ear is a
face of that same family. This prevents a mere candidate subset from being
mistaken for the actual classification. -/
theorem faces_eq_image_earMiddles {faces : Finset (Finset (Fin 9))}
    (G : FamilyGeometry faces) : faces = (earMiddles faces).image earTriangle := by
  classical
  ext face
  constructor
  · intro hf
    obtain ⟨middle, heq, _⟩ := short_face_unique_ear face
      (G.triangular face hf) (G.pairwise_close face hf)
    apply Finset.mem_image.mpr
    refine ⟨middle, mem_earMiddles.mpr ?_, heq.symm⟩
    rw [← heq]
    exact hf
  · intro hf
    obtain ⟨middle, hm, heq⟩ := Finset.mem_image.mp hf
    have hmem := mem_earMiddles.mp hm
    simpa only [heq] using hmem

theorem earMiddles_no_adjacent {faces : Finset (Finset (Fin 9))}
    (G : FamilyGeometry faces) : ∀ i ∈ earMiddles faces, next i ∉ earMiddles faces := by
  intro i hi hnext
  have hf := mem_earMiddles.mp hi
  have hg := mem_earMiddles.mp hnext
  have hshared := adjacent_ears_share_boundary_edge i
  have heq : earTriangle i = earTriangle (next i) :=
    G.boundary_edge_unique i _ hf _ hg hshared.1 hshared.2
  have hiEq : i = next i := earTriangle_injective heq
  exact next_ne_self i hiEq.symm

theorem earMiddles_card_le_four {faces : Finset (Finset (Fin 9))}
    (G : FamilyGeometry faces) : (earMiddles faces).card ≤ 4 :=
  Geometry.Radial.BoundaryEarCount.nine_boundary_ears_le_four (earMiddles faces) next next_injective
    (earMiddles_no_adjacent G)

theorem faces_card_eq_earMiddles_card {faces : Finset (Finset (Fin 9))}
    (G : FamilyGeometry faces) : faces.card = (earMiddles faces).card := by
  calc
    faces.card = ((earMiddles faces).image earTriangle).card :=
      congrArg Finset.card (faces_eq_image_earMiddles G)
    _ = (earMiddles faces).card :=
      Finset.card_image_of_injective (earMiddles faces) earTriangle_injective

theorem outer_face_count_le_four {faces : Finset (Finset (Fin 9))}
    (G : FamilyGeometry faces) : faces.card ≤ 4 := by
  rw [faces_card_eq_earMiddles_card G]
  exact earMiddles_card_le_four G

theorem outer_face_count_cases {faces : Finset (Finset (Fin 9))}
    (G : FamilyGeometry faces) :
    faces.card = 0 ∨ faces.card = 1 ∨ faces.card = 2 ∨ faces.card = 3 ∨ faces.card = 4 := by
  have h := outer_face_count_le_four G
  omega

end DiskCovering.N10.Lower.Classification.OuterFaceClassification
