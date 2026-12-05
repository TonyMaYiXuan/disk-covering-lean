module

public import DiskCovering.Energy.Graph.GraphEnergy
public import DiskCovering.Geometry.Rod.IndexedRodTable
public import Mathlib.Tactic

@[expose] public section

/-! The actual 93-rod candidate network. The 21 triples are copied from
the exact certificate input, checked against topology.json
by the data exporter. In Lean the triples themselves, not their digest or
count, determine every rod endpoint. All three rods at a face use one
common physical witness. No symmetry is assumed of a realization. -/
namespace DiskCovering.N27.Candidate
open scoped BigOperators

abbrev Anchor := Fin 15
abbrev Center := Fin 27
abbrev Face := Fin 21
abbrev Vertex := Anchor ⊕ (Center ⊕ Face)
abbrev Rod := (Anchor × Fin 2) ⊕ (Face × Fin 3)

def faceCorner : Face → Fin 3 → Center := ![
  ![0, 14, 18],
  ![0, 18, 19],
  ![1, 2, 20],
  ![1, 19, 20],
  ![3, 20, 21],
  ![4, 5, 21],
  ![5, 21, 22],
  ![6, 7, 23],
  ![6, 22, 23],
  ![8, 23, 24],
  ![9, 10, 24],
  ![10, 24, 25],
  ![11, 12, 26],
  ![11, 25, 26],
  ![13, 18, 26],
  ![15, 16, 19],
  ![15, 17, 25],
  ![15, 18, 26],
  ![16, 17, 22],
  ![16, 20, 21],
  ![17, 23, 24]]

def nextOwner (i : Anchor) : Anchor :=
  ⟨(i.val + 1) % 15, Nat.mod_lt _ (by decide)⟩

def owner (i : Anchor) : Center := ⟨i.val, by omega⟩

def boundaryCenter (i : Anchor) (j : Fin 2) : Center :=
  if j = 0 then owner i else owner (nextOwner i)

def endpoints : Rod → Vertex × Vertex
  | .inl (i, j) => (.inl i, .inr (.inl (boundaryCenter i j)))
  | .inr (f, j) => (.inr (.inr f), .inr (.inl (faceCorner f j)))

-- Keep the original names used by the response certificates. The numerical
-- row is defined with the physical network so both consumers use this input.
namespace Response

def vertexIndex : Vertex → Fin 63
  | .inl i => Fin.castAdd 48 i
  | .inr (.inl i) => Fin.natAdd 15 (Fin.castAdd 21 i)
  | .inr (.inr f) => Fin.natAdd 15 (Fin.natAdd 27 f)

def vertexAtIndex (v : Fin 63) : Vertex :=
  Fin.addCases Sum.inl
    (fun j => Sum.inr (Fin.addCases Sum.inl Sum.inr j)) v

@[simp] theorem vertexAtIndex_vertexIndex (v : Vertex) :
    vertexAtIndex (vertexIndex v) = v := by
  rcases v with i | (i | f) <;> simp [vertexIndex, vertexAtIndex]

@[simp] theorem vertexIndex_vertexAtIndex (v : Fin 63) :
    vertexIndex (vertexAtIndex v) = v := by
  refine Fin.addCases (m := 15) (n := 48) ?_ ?_ v
  · intro i; simp [vertexIndex, vertexAtIndex]
  · intro j
    refine Fin.addCases (m := 27) (n := 21) ?_ ?_ j
    · intro i; simp [vertexIndex, vertexAtIndex]
    · intro f; simp [vertexIndex, vertexAtIndex]

theorem vertexIndex_injective : Function.Injective vertexIndex := by
  intro u v h
  simpa using congrArg vertexAtIndex h

@[simp] theorem vertexIndex_eq (u v : Vertex) : vertexIndex u = vertexIndex v ↔ u = v :=
  vertexIndex_injective.eq_iff

/-- Index the endpoints of the original rod in the anchor, center, face order. -/
def indexedEndpoints (e : Rod) : Fin 63 × Fin 63 :=
  (vertexIndex (endpoints e).1, vertexIndex (endpoints e).2)

end Response

/-- Centers, anchors, and face witnesses belong to one realization. -/
structure Realization where
  anchors : Anchor → Point
  centers : Center → Point
  witnesses : Face → Point

namespace Realization

def position (p : Realization) : Vertex → Point
  | .inl i => p.anchors i
  | .inr (.inl i) => p.centers i
  | .inr (.inr f) => p.witnesses f

end Realization

namespace Response

noncomputable def indexedPosition (p : Realization) (v : Fin 63) : Point :=
  p.position (vertexAtIndex v)

private def indexedFaces : List (Fin 3 → Center) := List.ofFn faceCorner

private def faceSites (face : Fin 3 → Center) : List ℕ :=
  List.ofFn fun j => (face j).val

/-- The original rod order is kept. Each numbered row belongs to the common
incidence table, whose enumeration order is immaterial for this check. -/
private theorem indexedEndpoints_mem : ∀ e : Rod,
    ((indexedEndpoints e).1.val, (indexedEndpoints e).2.val) ∈
      IndexedRodTable.orderedEdges 15 27 indexedFaces faceSites Prod.mk := by
  decide +kernel

end Response

namespace Realization

/-- Exactly the geometrical common-witness hypotheses needed by the
candidate topology; the boundary angles are unrestricted here. -/
def Admissible (p : Realization) (s : ℝ) : Prop :=
  (∀ i, sqDist (p.anchors i) (p.centers (owner i)) ≤ s^2 ∧
    sqDist (p.anchors i) (p.centers (owner (nextOwner i))) ≤ s^2) ∧
  (∀ f j, sqDist (p.witnesses f) (p.centers (faceCorner f j)) ≤ s^2)

/-- Separate accessors to ease transport from an arbitrary strict cover. -/
theorem admissible_of_rods (p : Realization) (s : ℝ)
    (ha : ∀ i j, sqDist (p.anchors i) (p.centers (boundaryCenter i j)) ≤ s^2)
    (hf : ∀ f j, sqDist (p.witnesses f) (p.centers (faceCorner f j)) ≤ s^2) :
    p.Admissible s := by
  constructor
  · intro i
    constructor
    · simpa [boundaryCenter] using ha i 0
    · simpa [boundaryCenter] using ha i 1
  · exact hf

theorem rod_bound {p : Realization} {s : ℝ} (h : p.Admissible s) (e : Rod) :
    sqDist (p.position (endpoints e).1) (p.position (endpoints e).2) ≤ s^2 := by
  let node (v : ℕ) := if hv : v < 63 then Response.indexedPosition p ⟨v, hv⟩ else (0, 0)
  have atVertex (v : Vertex) : node (Response.vertexIndex v).val = p.position v := by
    simp only [node, dite_eq_left (Response.vertexIndex v).isLt, Response.indexedPosition]
    exact congrArg p.position (Response.vertexAtIndex_vertexIndex v)
  have anchor (i : Anchor) : node i.val = p.anchors i := atVertex (.inl i)
  have center (i : Center) : node (15 + i.val) = p.centers i := atVertex (.inr (.inl i))
  have witness (f : Face) : node (15 + 27 + f.val) = p.witnesses f := by
    simpa only [Response.vertexIndex, Fin.val_natAdd, Nat.add_assoc, position] using
      atVertex (.inr (.inr f))
  have length_le_abs {a b : Point} (h : sqDist a b ≤ s^2) :
      length (vsub a b) ≤ |s| := by
    apply length_le_of_sq_le (abs_nonneg s)
    change sqDist a b ≤ |s|^2
    simpa only [sq_abs] using h
  have hlength := IndexedRodTable.length_le 15 27 Response.indexedFaces Response.faceSites
    Prod.mk node |s| (fun _ _ => rfl)
    (fun i => by
      change length (vsub (node i.val) (node (15 + (owner i).val))) ≤ |s|
      rw [anchor i, center (owner i)]
      exact length_le_abs (h.1 i).1)
    (fun i => by
      change length (vsub (node i.val) (node (15 + (owner (nextOwner i)).val))) ≤ |s|
      rw [anchor i, center (owner (nextOwner i))]
      exact length_le_abs (h.1 i).2)
    (fun i v hv => by
      let f : Face := ⟨i.val, by simpa [Response.indexedFaces] using i.isLt⟩
      have row : Response.indexedFaces[i] = faceCorner f := by
        have hi : i.val < (List.ofFn faceCorner).length := i.isLt
        exact List.getElem_ofFn hi
      rw [row] at hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      rw [witness f, center (faceCorner f j)]
      exact length_le_abs (h.2 f j))
    ((IndexedRodTable.mem_orderedEdges _ _ _ _ _ _).mp (Response.indexedEndpoints_mem e))
  change length (vsub (node (Response.vertexIndex (endpoints e).1).val)
    (node (Response.vertexIndex (endpoints e).2).val)) ≤ |s| at hlength
  simp only [atVertex] at hlength
  change sqNorm (vsub (p.position (endpoints e).1) (p.position (endpoints e).2)) ≤ s^2
  rw [← length_sq, ← sq_abs s]
  exact pow_le_pow_left₀ (length_nonneg _) hlength 2

noncomputable def energy (p : Realization) (w : Rod → ℝ) : ℝ :=
  weightedEnergy endpoints w p.position

/-- A normalized nonnegative actual 93-rod stress yields E ≤ s².
This works for arbitrary nonsymmetric center positions. In particular,
independently chosen witnesses for different arms cannot satisfy this
interface: every face has a single `p.witnesses f`. -/
theorem energy_le_sq {p : Realization} {s : ℝ} (h : p.Admissible s)
    (w : Rod → ℝ) (hw : ∀ e, 0 ≤ w e) (hnorm : ∑ e, w e = 1) :
    p.energy w ≤ s^2 :=
  weightedEnergy_le endpoints w p.position (s^2) hw hnorm (rod_bound h)

/-- This final algebraic implication requires an actual lower-energy
proof. It does not declare that a given unverified stress is valid. -/
theorem radius_le_of_energy_lower {p : Realization} {r s : ℝ}
    (_hr : 0 ≤ r) (hs : 0 ≤ s) (h : p.Admissible s)
    (w : Rod → ℝ) (hw : ∀ e, 0 ≤ w e) (hnorm : ∑ e, w e = 1)
    (hlower : r^2 ≤ p.energy w) : r ≤ s := by
  have hupper := energy_le_sq h w hw hnorm
  nlinarith

end Realization

/-- A finite structural check of actual triples; no geometric conclusion
is encoded in this Boolean. -/
def checkTopology : Bool :=
  decide (Function.Injective faceCorner) &&
    decide (∀ f, Function.Injective (faceCorner f))

theorem checkTopology_eq_true : checkTopology = true := by decide

theorem faceCorner_injective : Function.Injective faceCorner := by
  have h : Function.Injective faceCorner ∧
      (∀ f, Function.Injective (faceCorner f)) := by
    simpa only [checkTopology, Bool.and_eq_true, decide_eq_true_eq]
      using checkTopology_eq_true
  exact h.1

theorem corners_distinct (f : Face) : Function.Injective (faceCorner f) := by
  have h : Function.Injective faceCorner ∧
      (∀ f, Function.Injective (faceCorner f)) := by
    simpa only [checkTopology, Bool.and_eq_true, decide_eq_true_eq]
      using checkTopology_eq_true
  exact h.2 f

theorem vertex_card : Fintype.card Vertex = 63 := by decide
theorem rod_card : Fintype.card Rod = 93 := by decide



end DiskCovering.N27.Candidate
