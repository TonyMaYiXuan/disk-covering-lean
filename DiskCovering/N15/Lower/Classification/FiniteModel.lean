module

public import DiskCovering.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Exact finite labels for the fifteen-disc auxiliary model.

The `B` anchors, fifteen centers and `28-B` face witnesses occupy the same
43 slots as the input certificates.  A model is discrete data.  Realization
is a separate predicate on one common family of actual points.
-/
namespace DiskCovering.N15.Lower.Classification

abbrev Face := Nat × Nat × Nat
abbrev Rod := Nat × Nat

def Face.vertices (f : Face) : List Nat := [f.1, f.2.1, f.2.2]

def Face.vertexSet (f : Face) : Finset Nat := {f.1, f.2.1, f.2.2}

structure Model where
  B : Nat
  faces : List Face
  deriving Repr, DecidableEq

def Model.rods (m : Model) : List Rod :=
  (List.range m.B).map (fun i => (i, m.B + i)) ++
  (List.range m.B).map (fun i => (i, m.B + (i + 1) % m.B)) ++
  m.faces.zipIdx.flatMap (fun (f, j) =>
    f.vertices.map (fun v => (m.B + 15 + j, m.B + v)))

def Model.Valid (m : Model) : Prop :=
  (m.B = 10 ∨ m.B = 11) ∧ m.faces.length = 28 - m.B ∧
  (m.faces.map Face.vertexSet).Nodup ∧
  (∀ f ∈ m.faces, f.vertexSet.card = 3 ∧ ∀ v ∈ f.vertices, v < 15)

instance (m : Model) : Decidable m.Valid := by
  unfold Model.Valid
  infer_instance

def Model.check (m : Model) : Bool := decide m.Valid

theorem Model.valid_of_check {m : Model} (h : m.check = true) : m.Valid :=
  of_decide_eq_true h

/-- All rods refer to the same points; no fresh realization is chosen per face. -/
def RodBounds (m : Model) (p : Nat → Point) (r : ℝ) : Prop :=
  ∀ e ∈ m.rods, sqDist (p e.1) (p e.2) ≤ r ^ 2

def UnitAnchors (m : Model) (p : Nat → Point) : Prop :=
  ∀ i ∈ List.range m.B, sqDist (p i) (0, 0) = 1

def edgeKey (e : Rod) : Rod := (min e.1 e.2, max e.1 e.2)

theorem sqDist_edgeKey (e : Rod) (p : Nat → Point) :
    sqDist (p (edgeKey e).1) (p (edgeKey e).2) =
      sqDist (p e.1) (p e.2) := by
  rcases le_total e.1 e.2 with h | h
  · simp [edgeKey, min_eq_left h, max_eq_right h]
  · simp only [edgeKey, min_eq_right h, max_eq_left h]
    unfold sqDist
    ring

def edgeImage (f : Nat → Nat) (e : Rod) : Rod := edgeKey (f e.1, f e.2)

/-- A literal endpoint transport is enough to transport every rod inequality.
No graph canonical key, hash or unproved isomorphism is used here. -/
theorem rodBounds_transport {source target : Model} {p : Nat → Point} {r : ℝ}
    (back : Nat → Nat)
    (hedges : ∀ e ∈ target.rods,
      edgeImage back e ∈ source.rods.map edgeKey)
    (hsource : RodBounds source p r) :
    RodBounds target (p ∘ back) r := by
  intro e he
  obtain ⟨d, hd, hde⟩ := List.mem_map.mp (hedges e he)
  have h := hsource d hd
  have hid : sqDist (p (back e.1)) (p (back e.2)) =
      sqDist (p d.1) (p d.2) := by
    calc
      _ = sqDist (p (edgeImage back e).1) (p (edgeImage back e).2) :=
        (sqDist_edgeKey (back e.1, back e.2) p).symm
      _ = sqDist (p (edgeKey d).1) (p (edgeKey d).2) := by rw [hde]
      _ = _ := sqDist_edgeKey d p
  simpa only [Function.comp_apply, hid] using h

end DiskCovering.N15.Lower.Classification
