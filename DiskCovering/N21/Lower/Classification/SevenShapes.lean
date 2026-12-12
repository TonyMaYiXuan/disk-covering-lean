module

public import DiskCovering.N21.Lower.Residual.B14K7Data
meta import DiskCovering.N21.Lower.Residual.B14K7Data
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.Sublists

@[expose] public section

/-!
Finite completeness for the actual seven-cycle filling. The assumptions
are the number of true triangular faces and their physical pair incidence.
No geometric embedding, face existence, or pair incidence is supplied by
the finite evaluator: the geometric consumer must prove those separately.
The four representatives are bound to the original B14 certificate labels.
-/

namespace DiskCovering.N21.Lower.Classification.SevenShapes
open Geometry.Basic (length)

abbrev Vertex := Fin 7
abbrev Face := Finset Vertex
abbrev Family := Finset Face

def pairDegree (faces : Family) (i j : Vertex) : ℕ :=
  (faces.filter (fun f => i ∈ f ∧ j ∈ f)).card

def Compatible (faces : Family) : Prop :=
  (∀ i : Vertex, pairDegree faces i (i + 1) = 1) ∧
  (∀ i j : Vertex, i ≠ j → j ≠ i + 1 → i ≠ j + 1 →
    pairDegree faces i j = 0 ∨ pairDegree faces i j = 2)

instance (faces : Family) : Decidable (Compatible faces) := by
  unfold Compatible
  infer_instance

def kernel : Fin 4 → Family :=
  ![{{0,1,2},{0,2,3},{0,3,4},{0,4,5},{0,5,6}},
    {{0,1,2},{0,2,3},{0,3,4},{0,4,6},{4,5,6}},
    {{0,1,2},{0,2,3},{0,3,5},{0,5,6},{3,4,5}},
    {{0,1,2},{0,2,3},{0,3,6},{3,4,6},{4,5,6}}]

/-- This is the literal original source array, not an alternative set of
unbound triangulation representatives. -/
def originalKernel (g : Fin 4) : Family :=
  Finset.univ.image fun f : Fin 5 =>
    Finset.univ.image fun h : Fin 3 =>
      Residual.B14K7Data.innerVertex g f.val h.val

theorem kernel_original : ∀ g, kernel g = originalKernel g := by
  native_decide

/-- One common rotation and optional reflection of the cyclic labels. -/
def relabel (offset : Vertex) (reversed : Bool) (i : Vertex) : Vertex :=
  if reversed then offset - i else offset + i

def relabelFamily (faces : Family) (offset : Vertex) (reversed : Bool) : Family :=
  faces.image fun f => f.image (relabel offset reversed)

def FourTypes (faces : Family) : Prop :=
  ∃ g : Fin 4, ∃ offset : Vertex, ∃ reversed : Bool,
    faces = relabelFamily (kernel g) offset reversed

instance (faces : Family) : Decidable (FourTypes faces) := by
  unfold FourTypes
  infer_instance

def triangles : List Face :=
  [{0,1,2}, {0,1,3}, {0,1,4}, {0,1,5}, {0,1,6}, {0,2,3}, {0,2,4}, {0,2,5}, {0,2,6}, {0,3,4}, {0,3,5}, {0,3,6}, {0,4,5}, {0,4,6}, {0,5,6}, {1,2,3}, {1,2,4}, {1,2,5}, {1,2,6}, {1,3,4}, {1,3,5}, {1,3,6}, {1,4,5}, {1,4,6}, {1,5,6}, {2,3,4}, {2,3,5}, {2,3,6}, {2,4,5}, {2,4,6}, {2,5,6}, {3,4,5}, {3,4,6}, {3,5,6}, {4,5,6}]

theorem triangles_nodup : triangles.Nodup := by decide +kernel

theorem triangles_complete :
    triangles.toFinset = (Finset.univ : Finset Vertex).powersetCard 3 := by
  decide +kernel

/-- Every five-face family is tested. The compatible subfamily has 42
members, but completeness does not assume a Catalan enumeration. -/
def candidates : List Family :=
  (triangles.sublistsLen 5).map List.toFinset

def check (certificate : List Face) : Bool :=
  ((certificate.sublistsLen 5).map List.toFinset).all fun faces =>
    decide (Compatible faces → FourTypes faces)

theorem check_sound (hcheck : check triangles = true) (faces : Family)
    (hcard : faces.card = 5) (htriangles : ∀ f ∈ faces, f.card = 3)
    (hincidence : Compatible faces) : FourTypes faces := by
  have hsubset : faces ⊆ triangles.toFinset := by
    intro f hf
    rw [triangles_complete]
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htriangles f hf⟩
  let xs := triangles.filter fun f => decide (f ∈ faces)
  have hxs : xs.toFinset = faces := by
    ext f
    simp only [xs, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact And.right
    · intro hf
      exact ⟨List.mem_toFinset.mp (hsubset hf), hf⟩
  have hlen : xs.length = 5 := by
    rw [← List.toFinset_card_of_nodup (triangles_nodup.filter _), hxs, hcard]
  have hsub : List.Sublist xs triangles := by
    dsimp [xs]
    exact List.filter_sublist
  have hmem : faces ∈ candidates := by
    apply List.mem_map.mpr
    exact ⟨xs, List.mem_sublistsLen.mpr ⟨hsub, hlen⟩, hxs⟩
  exact (of_decide_eq_true ((List.all_eq_true.mp hcheck) faces hmem)) hincidence

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_check : check triangles = true := by
  native_decide

theorem classify (faces : Family)
    (hcard : faces.card = 5) (htriangles : ∀ f ∈ faces, f.card = 3)
    (hincidence : Compatible faces) : FourTypes faces :=
  check_sound actual_check faces hcard htriangles hincidence

theorem classify_original (faces : Family)
    (hcard : faces.card = 5) (htriangles : ∀ f ∈ faces, f.card = 3)
    (hincidence : Compatible faces) :
    ∃ g : Fin 4, ∃ offset : Vertex, ∃ reversed : Bool,
      faces = relabelFamily (originalKernel g) offset reversed := by
  obtain ⟨g,offset,reversed,h⟩ := classify faces hcard htriangles hincidence
  exact ⟨g,offset,reversed,by simpa only [kernel_original g] using h⟩

end DiskCovering.N21.Lower.Classification.SevenShapes

