module

public import DiskCovering.N16.Lower.Classification.CaseRealization
public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Root.Radius
public import DiskCovering.N16.Lower.Classification.Perturb
public import Mathlib.Analysis.Complex.Arg

@[expose] public section

/-! Actual ordered anchors, faces and links of the normalized two-core cover. -/

namespace DiskCovering.N16.Lower.Classification.Model
open Root (radius)
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular cross length sqNorm vadd vsmul vsub)
open Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell)

open DiskCovering.N16.Root

open scoped BigOperators
noncomputable section

/-- The next label in a nonempty finite cyclic family. -/
def next {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by have := i.isLt; omega)⟩

def circlePoint (θ : ℝ) : Point := (Real.cos θ, Real.sin θ)

/-- A closed, ordered chain of actual unit-circle anchors, in radians.
Owner `i` covers the anchors at `angle i` and `angle (i+1)`. -/
structure BoundaryAnchors (B : ℕ) (owner : Fin B → Point) (ρ : ℝ) where
  angle : Fin (B + 1) → ℝ
  first : angle 0 = 0
  last : angle ⟨B, by omega⟩ = 2 * Real.pi
  gap_pos : ∀ i : Fin B,
    0 < angle ⟨i.val + 1, by omega⟩ - angle ⟨i.val, by omega⟩
  gap_cap : ∀ i : Fin B,
    angle ⟨i.val + 1, by omega⟩ - angle ⟨i.val, by omega⟩ ≤
      2 * Real.pi * (DiskCovering.N16.Lower.Classification.Input.gapCapTurns : ℝ)
  left_rod : ∀ i : Fin B,
    length (vsub (circlePoint (angle ⟨i.val, by omega⟩)) (owner i)) ≤ ρ
  right_rod : ∀ i : Fin B,
    length (vsub (circlePoint (angle ⟨i.val + 1, by omega⟩)) (owner i)) ≤ ρ

def pointComplex (p : Point) : ℂ := ⟨p.1, p.2⟩

/-- The principal signed angle from `x` to `y`.  Consumers use it only when
both points are nonzero and the joining segment avoids the origin. -/
def signedIncrement (x y : Point) : ℝ :=
  Complex.arg (pointComplex y / pointComplex x)

/-- Actual local input for the triangle/quadrilateral capacity lemma.
The supporting owner need not be on a selected side of the cycle. -/
structure SmallCycleInput (k : ℕ) where
  ρ : ℝ
  radius_nonneg : 0 ≤ ρ
  radius_lt : ρ < radius
  B : ℕ
  boundary_ge : 11 ≤ B
  owner : Fin B → Point
  owner_injective : Function.Injective owner
  boundary : BoundaryAnchors B owner ρ
  point : Fin k → Point
  point_injective : Function.Injective point
  point_nonzero : ∀ i, point i ≠ (0, 0)
  edge_avoids_origin : ∀ i : Fin k, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    vadd (vsmul (1 - t) (point i)) (vsmul t (point (next i))) ≠ (0, 0)
  support : Fin k → Fin B
  witness : Fin k → Point
  witness_first : ∀ i,
    sqDist (witness i) (point i) = sqDist (witness i) (owner (support i))
  witness_second : ∀ i,
    sqDist (witness i) (point (next i)) = sqDist (witness i) (owner (support i))
  witness_first_rod : ∀ i, length (vsub (witness i) (point i)) ≤ ρ
  witness_second_rod : ∀ i, length (vsub (witness i) (point (next i))) ≤ ρ
  witness_owner_rod : ∀ i, length (vsub (witness i) (owner (support i))) ≤ ρ

/-- The classification exit proves this without any classification premise.
The geometry exit consumes it as a logical parameter without circular dependence. -/
def SmallCycleGoal : Prop :=
  ∀ k (s : SmallCycleInput k),
    (k = 3 ∨ (k = 4 ∧ s.B ≤ 11)) →
    |∑ i : Fin k, signedIncrement (s.point i) (s.point (next i))| < 2 * Real.pi

/-- Pure finite face operations; no real data or propositions are stored. -/
def faceVertices (f : Face) : Finset ℕ := {f.1, f.2.1, f.2.2}

def faceCode (f : Face) : ℕ := f.1 * 256 + f.2.1 * 16 + f.2.2

def edgeCount (faces : List Face) (a b : ℕ) : ℕ :=
  (faces.filter (fun f => decide (a ≠ b ∧ a ∈ faceVertices f ∧ b ∈ faceVertices f))).length

def IsBoundaryEdge (B a b : ℕ) : Prop :=
  ∃ i : Fin B,
    (a = i.val ∧ b = (next i).val) ∨ (b = i.val ∧ a = (next i).val)

/-- Actual geometric general position, independent of all classification
and price conclusions. -/
structure GeneralPosition (c : Fin 16 → Point) : Prop where
  distinct : Function.Injective c
  no_three : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    cross (vsub (c j) (c i)) (vsub (c k) (c i)) ≠ 0
  no_four : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ¬ FourPointCocircular (c i) (c j) (c k) (c l)
  no_boundary_triple : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    ¬ BoundaryCircumcenter (c i) (c j) (c k)

/-- Exact sorted three-center nearest-point condition. -/
def ActualFace (c : Fin 16 → Point) (f : Face) : Prop :=
  ∃ i j k : Fin 16,
    f = (i.val, j.val, k.val) ∧ i.val < j.val ∧ j.val < k.val ∧
    ∃ p : Point, inUnitDisk p ∧
      sqDist p (c i) = sqDist p (c j) ∧
      sqDist p (c i) = sqDist p (c k) ∧
      ∀ l : Fin 16, sqDist p (c i) ≤ sqDist p (c l)

def internalFace (B : ℕ) (f : Face) : Bool :=
  decide (B ≤ f.1 ∧ B ≤ f.2.1 ∧ B ≤ f.2.2)

/-- The one additional adjacency in a nonempty cyclic neighbor list. -/
def closingPair (xs : List (Fin 16)) : List (Fin 16 × Fin 16) :=
  match xs.head?, xs.getLast? with
  | some first, some last => [(last, first)]
  | _, _ => []

/-- A boundary link uses its listed path pairs; an internal link also uses
the last-to-first pair.  This is explicit finite data, not a topology axiom. -/
def linkPairs (B : ℕ) (v : Fin 16) (xs : List (Fin 16)) : List (Fin 16 × Fin 16) :=
  xs.zip xs.tail ++ if B ≤ v.val then closingPair xs else []

/-- Complete geometric output supplied to classification.  No census, price, angle-domain
membership or `CaseRealization` conclusion is an input field. -/
structure TwoCoreInput (ρ : ℝ) where
  radius_nonneg : 0 ≤ ρ
  radius_lt : ρ < radius
  B : ℕ
  I : ℕ
  counts : (B = 11 ∧ I = 5) ∨ (B = 12 ∧ I = 4)
  boundary_le : B ≤ 16
  inner_pos : 0 < I
  centers : Fin 16 → Point
  cover : covers 16 centers ρ
  normalized : ∀ i, inUnitDisk (centers i)
  private_points : PrivateWitnesses centers ρ
  general_position : GeneralPosition centers
  boundary : BoundaryAnchors B (fun i => centers ⟨i.val, lt_of_lt_of_le i.isLt boundary_le⟩) ρ
  boundary_owners : ∀ i : Fin 16,
    (∃ p : Point, sqNorm p = 1 ∧ VoronoiCell centers i p) ↔ i.val < B
  owner_arc : ∀ (i : Fin B) (θ : ℝ),
    boundary.angle ⟨i.val, by omega⟩ ≤ θ →
    θ ≤ boundary.angle ⟨i.val + 1, by omega⟩ →
    VoronoiCell centers ⟨i.val, lt_of_lt_of_le i.isLt boundary_le⟩ (circlePoint θ)
  faces : List Face
  faces_sorted : faces.Pairwise (fun f g => faceCode f < faceCode g)
  faces_nodup : faces.Nodup
  faces_canonical : ∀ f ∈ faces, f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < 16
  faces_complete : ∀ f, f ∈ faces ↔ ActualFace centers f
  witness : Fin faces.length → Point
  witness_in_disk : ∀ h, inUnitDisk (witness h)
  witness_equidistant : ∀ (h : Fin faces.length) (i j : Fin 16),
    i.val ∈ faceVertices (faces.get h) → j.val ∈ faceVertices (faces.get h) →
    sqDist (witness h) (centers i) = sqDist (witness h) (centers j)
  witness_nearest : ∀ (h : Fin faces.length) (i : Fin 16),
    i.val ∈ faceVertices (faces.get h) →
    ∀ j : Fin 16, sqDist (witness h) (centers i) ≤ sqDist (witness h) (centers j)
  witness_rods : ∀ (h : Fin faces.length) (i : Fin 16),
    i.val ∈ faceVertices (faces.get h) → length (vsub (witness h) (centers i)) ≤ ρ
  all_sites_used : ∀ i : Fin 16, ∃ f ∈ faces, i.val ∈ faceVertices f
  boundary_edge_once : ∀ a b : Fin 16, IsBoundaryEdge B a.val b.val →
    edgeCount faces a.val b.val = 1
  other_edge_zero_or_two : ∀ a b : Fin 16, ¬ IsBoundaryEdge B a.val b.val →
    edgeCount faces a.val b.val = 0 ∨ edgeCount faces a.val b.val = 2
  shared_edge_opposite : ∀ f ∈ faces, ∀ g ∈ faces, f ≠ g →
    ∀ a b c d : Fin 16,
      faceVertices f = {a.val, b.val, c.val} →
      faceVertices g = {a.val, b.val, d.val} →
      cross (vsub (centers b) (centers a)) (vsub (centers c) (centers a)) *
        cross (vsub (centers b) (centers a)) (vsub (centers d) (centers a)) < 0
  /-- Actual neighbor orders supplied by the geometry exit, avoiding any
  dependence on its implementation modules or repeating the finite valuation/link proof. -/
  link : Fin 16 → List (Fin 16)
  link_nodup : ∀ v, (link v).Nodup
  link_nonempty : ∀ v, link v ≠ []
  boundary_link_length : ∀ v : Fin 16, v.val < B → 2 ≤ (link v).length
  internal_link_length : ∀ v : Fin 16, B ≤ v.val → 3 ≤ (link v).length
  link_members : ∀ v j : Fin 16, j ∈ link v ↔
    j ≠ v ∧ ∃ f ∈ faces, v.val ∈ faceVertices f ∧ j.val ∈ faceVertices f
  /-- Equality binds both directions: every incident actual face occurs,
  and every consecutive neighbor pair supplies an incident actual face. -/
  link_faces : ∀ v : Fin 16,
    ((faces.filter (fun f => decide (v.val ∈ faceVertices f))).map faceVertices).toFinset =
      ((linkPairs B v (link v)).map
        (fun ab => ({v.val, ab.1.val, ab.2.val} : Finset ℕ))).toFinset
  /-- Boundary links start/end at the two neighboring actual boundary
  owners, allowing reversal of the entire listed path. -/
  boundary_link_endpoints : ∀ (v : Fin 16) (hv : v.val < B),
    let previous : Fin 16 :=
      ⟨(v.val + B - 1) % B, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) boundary_le⟩
    let following : Fin 16 :=
      ⟨(v.val + 1) % B, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) boundary_le⟩
    ((link v).head? = some previous ∧ (link v).getLast? = some following) ∨
      ((link v).head? = some following ∧ (link v).getLast? = some previous)
  /-- The actual V=16 triangulation Euler/edge-incidence consequence. -/
  euler : faces.length + B + 2 = 32
  /-- A genuine bijection onto all internal actual center labels. -/
  inner_order : Fin I ≃ {j : Fin 16 // B ≤ j.val}
  /-- The complete internal triangle set is exactly one of the two fans.
  Labels 0,...,I-1 below are transported by the above actual bijection. -/
  core_fan :
    let v := fun j : ℕ => (inner_order ⟨j % I, Nat.mod_lt _ inner_pos⟩).val.val
    ((faces.filter (internalFace B)).map faceVertices).toFinset =
      if I = 4 then
        ({ {v 0, v 1, v 2}, {v 0, v 2, v 3} } : Finset (Finset ℕ))
      else
        ({ {v 0, v 1, v 2}, {v 0, v 2, v 3}, {v 0, v 3, v 4} } : Finset (Finset ℕ))

/-- The geometry exit consumes only the independent local small-cycle lemma. -/
def GeometryGoal : Prop := SmallCycleGoal →
  ∀ (c : Fin 16 → Point) (r : ℝ), covers 16 c r → r < radius →
    ∃ ρ : ℝ, r < ρ ∧ ρ < radius ∧ Nonempty (TwoCoreInput ρ)

end
end DiskCovering.N16.Lower.Classification.Model
