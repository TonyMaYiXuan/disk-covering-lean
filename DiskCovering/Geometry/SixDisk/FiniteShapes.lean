module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
Finite combinatorics of a four-triangle family on a six-cycle.  This module
does not assume that an abstract family is realized by a Voronoi diagram.
The consumer must separately bind the actual face family to these hypotheses.
-/

namespace DiskCovering.Geometry.SixDisk.FiniteShapes

abbrev Vertex := Fin 6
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

def fan : Family := {{0,1,2}, {0,2,3}, {0,3,4}, {0,4,5}}
def path : Family := {{0,1,2}, {0,2,3}, {0,3,5}, {3,4,5}}
def star : Family := {{0,1,2}, {0,2,4}, {0,4,5}, {2,3,4}}

/-- Rotate the six labels, optionally reversing their cyclic order. -/
def relabel (offset : Vertex) (reversed : Bool) (i : Vertex) : Vertex :=
  if reversed then offset - i else offset + i

def relabelFamily (faces : Family) (offset : Vertex) (reversed : Bool) : Family :=
  faces.image fun f => f.image (relabel offset reversed)

def ThreeTypes (faces : Family) : Prop :=
  ∃ offset : Vertex, ∃ reversed : Bool,
    faces = relabelFamily fan offset reversed ∨
    faces = relabelFamily path offset reversed ∨
    faces = relabelFamily star offset reversed

instance (faces : Family) : Decidable (ThreeTypes faces) := by
  unfold ThreeTypes
  infer_instance

/-- The two geometric types left after the alternating central face is
excluded.  The labels remain the genuine cyclic owner labels; this is only
a rotation or reversal of those labels, not a symmetry of the centers. -/
def TwoTypes (faces : Family) : Prop :=
  ∃ offset : Vertex, ∃ reversed : Bool,
    faces = relabelFamily fan offset reversed ∨
    faces = relabelFamily path offset reversed

instance (faces : Family) : Decidable (TwoTypes faces) := by
  unfold TwoTypes
  infer_instance

theorem threeTypes_to_twoTypes (faces : Family) (h : ThreeTypes faces)
    (hstar : ∀ offset reversed, faces ≠ relabelFamily star offset reversed) :
    TwoTypes faces := by
  obtain ⟨offset, reversed, hfan | hpath | hthreeEar⟩ := h
  · exact ⟨offset, reversed, Or.inl hfan⟩
  · exact ⟨offset, reversed, Or.inr hpath⟩
  · exact False.elim (hstar offset reversed hthreeEar)

/-- Explicit list of the twenty three-element subsets.  Listing them keeps
the evaluator's outer traversal finite and independent of the enormous
type of all finite families. -/
def triangles : List Face :=
  [{0,1,2}, {0,1,3}, {0,1,4}, {0,1,5}, {0,2,3}, {0,2,4}, {0,2,5},
   {0,3,4}, {0,3,5}, {0,4,5}, {1,2,3}, {1,2,4}, {1,2,5}, {1,3,4},
   {1,3,5}, {1,4,5}, {2,3,4}, {2,3,5}, {2,4,5}, {3,4,5}]

theorem triangles_nodup : triangles.Nodup := by decide +kernel

theorem triangles_complete :
    triangles.toFinset = (Finset.univ : Finset Vertex).powersetCard 3 := by
  decide +kernel

/-- The 4845 four-element subfamilies of those twenty triangles. -/
def candidates : List Family :=
  (triangles.sublistsLen 4).map List.toFinset

def check (certificate : List Face) : Bool :=
  ((certificate.sublistsLen 4).map List.toFinset).all fun faces =>
    decide (Compatible faces → ThreeTypes faces)

theorem check_sound (hcheck : check triangles = true) (faces : Family)
    (hcard : faces.card = 4) (htriangles : ∀ f ∈ faces, f.card = 3)
    (hincidence : Compatible faces) : ThreeTypes faces := by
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
  have hlen : xs.length = 4 := by
    rw [← List.toFinset_card_of_nodup (triangles_nodup.filter _), hxs, hcard]
  have hsub : List.Sublist xs triangles := by
    dsimp [xs]
    exact List.filter_sublist
  have hmem : faces ∈ candidates := by
    apply List.mem_map.mpr
    exact ⟨xs, List.mem_sublistsLen.mpr ⟨hsub, hlen⟩, hxs⟩
  exact (of_decide_eq_true ((List.all_eq_true.mp hcheck) faces hmem)) hincidence



/-- The full admissible subfamily of the 4845 four-triangle candidates. -/
def triangulations : List Family :=
  candidates.filter (fun f => decide (Compatible f))

theorem actual_triangulations_count : triangulations.length = 14 := by
  native_decide

/-- The finite classification is checked on the complete bounded family. -/
theorem check_actual : check triangles = true := by
  native_decide

theorem classify (faces : Family) (hcard : faces.card = 4)
    (htriangles : ∀ f ∈ faces, f.card = 3)
    (hincidence : Compatible faces) : ThreeTypes faces :=
  check_sound check_actual faces hcard htriangles hincidence

end DiskCovering.Geometry.SixDisk.FiniteShapes
