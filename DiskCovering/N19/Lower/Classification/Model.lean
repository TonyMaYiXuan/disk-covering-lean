module

public import DiskCovering.N19.Root.Radius
public import DiskCovering.Geometry.UnitDiskVoronoi.Voronoi
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-! The actual circle, its filling, and the four lower-bound obligations.
The labels, nearest triples, and equidistant witnesses refer to the same cover. -/

namespace DiskCovering.N19.Lower.Classification.Model
open Root (radius radius_pos)
open Geometry.UnitDiskVoronoi (VoronoiCell)

noncomputable section

abbrev Face (m : ℕ) := Fin m × Fin m × Fin m
abbrev Edge (m : ℕ) := Fin m × Fin m

def orientation (p q r : Point) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

def toComplex (p : Point) : ℂ := ⟨p.1, p.2⟩

def unitPoint (θ : ℝ) : Point := (Real.cos θ, Real.sin θ)

def faceVertices {m : ℕ} (f : Face m) : Finset (Fin m) :=
  {f.1, f.2.1, f.2.2}

def orderedFace {m : ℕ} (f : Face m) : Prop :=
  f.1 < f.2.1 ∧ f.2.1 < f.2.2

/-- Sort the three actual site indices, keeping their identity. -/
def canonicalFace {m : ℕ} (a b c : Fin m) : Face m :=
  (min a (min b c), max (min a b) (min (max a b) c), max a (max b c))

theorem canonicalFace_vertices {m : ℕ} (a b c : Fin m) :
    faceVertices (canonicalFace a b c) = {a, b, c} := by
  ext i
  simp only [canonicalFace, faceVertices, Finset.mem_insert, Finset.mem_singleton]
  simp only [min_def, max_def]
  split_ifs <;> omega

def canonicalEdge {m : ℕ} (a b : Fin m) : Edge m :=
  if a ≤ b then (a, b) else (b, a)

def faceEdges {m : ℕ} (f : Face m) : Finset (Edge m) :=
  {canonicalEdge f.1 f.2.1, canonicalEdge f.2.1 f.2.2,
    canonicalEdge f.2.2 f.1}

def edgeCount {m : ℕ} (faces : Finset (Face m)) (e : Edge m) : ℕ :=
  (faces.filter fun f => e ∈ faceEdges f).card

def stepCoefficient {m : ℕ} (a b u v : Fin m) : ℤ :=
  if a = u ∧ b = v then 1 else if a = v ∧ b = u then -1 else 0

/-- The coefficient in the positively oriented geometric triangle boundary.
Sorting vertex indices does not determine its geometric orientation. -/
def ccwFaceCoefficient {m : ℕ} (sites : Fin m → Point) (f : Face m)
    (u v : Fin m) : ℤ :=
  let coefficient := stepCoefficient f.1 f.2.1 u v +
    stepCoefficient f.2.1 f.2.2 u v + stepCoefficient f.2.2 f.1 u v
  if 0 < orientation (sites f.1) (sites f.2.1) (sites f.2.2)
    then coefficient else -coefficient

def vertexHull {m : ℕ} (sites : Fin m → Point) (vertices : Finset (Fin m)) :
    Set Point :=
  convexHull ℝ (sites '' (vertices : Set (Fin m)))

def faceHull {m : ℕ} (sites : Fin m → Point) (f : Face m) : Set Point :=
  vertexHull sites (faceVertices f)

def boundaryIndex (B I : ℕ) (i : Fin B) : Fin (B + I) :=
  ⟨i.val, by omega⟩

def innerIndex (B I : ℕ) (i : Fin I) : Fin (B + I) :=
  ⟨B + i.val, by omega⟩

def nextIndex {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

def boundaryEdges (B I : ℕ) (hB : 0 < B) : Finset (Edge (B + I)) :=
  Finset.univ.image fun i : Fin B =>
    canonicalEdge (boundaryIndex B I i) (boundaryIndex B I (nextIndex hB i))

def leftAngle {B : ℕ} (angles : Fin (B + 1) → ℝ) (i : Fin B) : ℝ :=
  angles ⟨i.val, by omega⟩

def rightAngle {B : ℕ} (angles : Fin (B + 1) → ℝ) (i : Fin B) : ℝ :=
  angles ⟨i.val + 1, by omega⟩

def responsibility {B : ℕ} (angles : Fin (B + 1) → ℝ) (i : Fin B) : ℝ :=
  (rightAngle angles i - leftAngle angles i) / (2 * Real.pi)

def allInternal {B I : ℕ} (f : Face (B + I)) : Prop :=
  B ≤ f.1.val ∧ B ≤ f.2.1.val ∧ B ≤ f.2.2.val

def innerFaces {B I : ℕ} (faces : Finset (Face (B + I))) :
    Finset (Face (B + I)) := by
  classical
  exact faces.filter allInternal

/-- An actual nearest triple, including its circumradius bound. -/
def nearestTripleAt {m : ℕ} (sites : Fin m → Point) (ρ : ℝ)
    (f : Face m) (w : Point) : Prop :=
  sqDist w (0, 0) < 1 ∧
    sqDist w (sites f.1) = sqDist w (sites f.2.1) ∧
    sqDist w (sites f.1) = sqDist w (sites f.2.2) ∧
    sqDist w (sites f.1) ≤ ρ ^ 2 ∧
    ∀ j, sqDist w (sites f.1) ≤ sqDist w (sites j)

theorem nearestTripleAt.cell {m : ℕ} {sites : Fin m → Point} {ρ : ℝ}
    {f : Face m} {w : Point} (hf : nearestTripleAt sites ρ f w)
    {i : Fin m} (hi : i ∈ faceVertices f) : VoronoiCell sites i w := by
  obtain ⟨hw, hab, hac, _, hnearest⟩ := hf
  refine ⟨hw.le, ?_⟩
  simp only [faceVertices, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact hnearest
  · simpa only [← hab] using hnearest
  · simpa only [← hac] using hnearest

def A : ℝ := Real.arcsin radius / Real.pi

def Aplus : ℝ := 4473 / 50000

def T (a : ℝ) : ℝ :=
  (Real.cos (Real.pi * a) -
    Real.sqrt (radius ^ 2 - Real.sin (Real.pi * a) ^ 2)) / radius

def F (a : ℝ) : ℝ := Real.arcsin (1 / (T a - 1)) / Real.pi

def G (a : ℝ) : ℝ := Real.arcsin (2 / T a) / Real.pi

/-- The geometry-exit output: the one actual perturbed covering and its true face system.
No disk topology, Euler formula, owner continuity or polygon filling is assumed.
The source coefficient records precisely the directed III-boundary extraction.
-/
structure RawCircle (ρ : ℝ) where
  B : ℕ
  I : ℕ
  boundary_min : 12 ≤ B
  boundary_max : B ≤ 14
  interior_min : 5 ≤ I
  site_budget : B + I ≤ 19
  radius_pos : 0 < ρ
  radius_lt : ρ < radius
  sites : Fin (B + I) → Point
  sites_inside : ∀ i, sqDist (sites i) (0, 0) < 1
  /-- Retain the radial normalization actually constructed by the geometry exit.  Dropping
  this information prevented the true face-filling theory from consuming
  the same normalized cover.  This is supplied by `RawAssembly.geometry`,
  not an extra hypothesis on the original competing cover. -/
  radial_wall : ∀ i, sqDist (sites i) (0, 0) < 1 - ρ ^ 2
  sites_injective : Function.Injective sites
  origin_off_lines : ∀ i j, i ≠ j →
    orientation (0, 0) (sites i) (sites j) ≠ 0
  no_three_collinear : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    orientation (sites i) (sites j) (sites k) ≠ 0
  no_four_cocircular : ∀ i j k l,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ¬ ∃ w, sqDist w (sites i) = sqDist w (sites j) ∧
      sqDist w (sites i) = sqDist w (sites k) ∧
      sqDist w (sites i) = sqDist w (sites l)
  circumcenters_off_boundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    ∀ w, sqDist w (sites i) = sqDist w (sites j) →
      sqDist w (sites i) = sqDist w (sites k) → sqDist w (0, 0) ≠ 1
  covering : covers (B + I) sites ρ
  boundary_nearest_iff : ∀ i,
    (∃ q, sqDist q (0, 0) = 1 ∧
      ∀ j, sqDist q (sites i) ≤ sqDist q (sites j)) ↔ i.val < B
  angles : Fin (B + 1) → ℝ
  angle_first : angles ⟨0, by omega⟩ = 0
  angle_last : angles ⟨B, by omega⟩ = 2 * Real.pi
  angles_strictMono : StrictMono angles
  anchor_left_bound : ∀ i : Fin B,
    sqDist (unitPoint (leftAngle angles i)) (sites (boundaryIndex B I i)) ≤ ρ ^ 2
  anchor_right_bound : ∀ i : Fin B,
    sqDist (unitPoint (rightAngle angles i)) (sites (boundaryIndex B I i)) ≤ ρ ^ 2
  responsibility_lt : ∀ i, responsibility angles i < A
  responsibility_sum : ∑ i : Fin B, responsibility angles i = 1
  responsibility_nearest : ∀ (i : Fin B) (θ : ℝ),
    leftAngle angles i ≤ θ → θ ≤ rightAngle angles i →
    ∀ j, sqDist (unitPoint θ) (sites (boundaryIndex B I i)) ≤
      sqDist (unitPoint θ) (sites j)
  inner_core_cover : ∀ p, sqDist p (0, 0) ≤ radius ^ 2 →
    ∃ i : Fin I, sqDist p (sites (innerIndex B I i)) ≤ ρ ^ 2
  faces : Finset (Face (B + I))
  faces_ordered : ∀ f ∈ faces, orderedFace f
  faceWitness : Face (B + I) → Point
  face_witness : ∀ f ∈ faces, nearestTripleAt sites ρ f (faceWitness f)
  faces_complete : ∀ f, orderedFace f →
    (f ∈ faces ↔ ∃ w, nearestTripleAt sites ρ f w)
  face_intersections : ∀ f ∈ faces, ∀ g ∈ faces, f ≠ g →
    faceHull sites f ∩ faceHull sites g =
      vertexHull sites (faceVertices f ∩ faceVertices g)
  boundary_edge_counts : ∀ e ∈ boundaryEdges B I (by omega), edgeCount faces e = 1
  other_edge_counts : ∀ e, e ∉ boundaryEdges B I (by omega) →
    edgeCount faces e = 0 ∨ edgeCount faces e = 2
  k : ℕ
  cycle_min : 3 ≤ k
  cycle_le : k ≤ I
  cycleIndex : Fin k → Fin I
  cycle_injective : Function.Injective cycleIndex
  winding : ℕ
  winding_pos : 0 < winding
  cycle_turn :
    (∑ j : Fin k,
      Complex.arg (toComplex (sites (innerIndex B I
          (cycleIndex (nextIndex (by omega) j)))) /
        toComplex (sites (innerIndex B I (cycleIndex j))))) =
      2 * Real.pi * (winding : ℝ)
  supportOwner : Fin k → Fin B
  support_face : ∀ j,
    canonicalFace (boundaryIndex B I (supportOwner j))
      (innerIndex B I (cycleIndex j))
      (innerIndex B I (cycleIndex (nextIndex (by omega) j))) ∈ faces
  cycle_source : ∀ j,
    (∑ f ∈ innerFaces faces, ccwFaceCoefficient sites f
      (innerIndex B I (cycleIndex j))
      (innerIndex B I (cycleIndex (nextIndex (by omega) j)))) = 1

def RawCircle.boundarySite {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B) : Point :=
  raw.sites (boundaryIndex raw.B raw.I i)

def RawCircle.innerSite {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.I) : Point :=
  raw.sites (innerIndex raw.B raw.I i)

def RawCircle.next {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) : Fin raw.k :=
  nextIndex (by have := raw.cycle_min; omega) j

def RawCircle.cycleSiteIndex {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    Fin (raw.B + raw.I) :=
  innerIndex raw.B raw.I (raw.cycleIndex j)

def RawCircle.cycleNode {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) : Point :=
  raw.sites (raw.cycleSiteIndex j)

def RawCircle.arc {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B) : ℝ :=
  responsibility raw.angles i

def RawCircle.supportMultiplicity {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B) : ℕ :=
  (Finset.univ.filter fun j : Fin raw.k => raw.supportOwner j = i).card

def RawCircle.supportCount {ρ : ℝ} (raw : RawCircle ρ) : ℕ :=
  (Finset.univ.image raw.supportOwner).card

def RawCircle.cycleEdges {ρ : ℝ} (raw : RawCircle ρ) :
    Finset (Edge (raw.B + raw.I)) :=
  Finset.univ.image fun j : Fin raw.k =>
    canonicalEdge (raw.cycleSiteIndex j) (raw.cycleSiteIndex (raw.next j))

def RawCircle.cycleCoefficient {ρ : ℝ} (raw : RawCircle ρ)
    (u v : Fin (raw.B + raw.I)) : ℤ :=
  ∑ j : Fin raw.k,
    stepCoefficient (raw.cycleSiteIndex j) (raw.cycleSiteIndex (raw.next j)) u v

def FirstFourFamilies {ρ : ℝ} (raw : RawCircle ρ) : Prop :=
  (raw.B = 14 ∧ raw.I = 5 ∧ raw.k = 5 ∧ raw.supportCount = 5) ∨
  (raw.B = 12 ∧ raw.I = 7 ∧ raw.k = 7 ∧ raw.supportCount = 7) ∨
  (raw.B = 13 ∧ raw.I = 6 ∧ raw.k = 6 ∧ raw.supportCount = 5) ∨
  (raw.B = 12 ∧ raw.I = 7 ∧ raw.k = 7 ∧ raw.supportCount = 6)

def HexagonFamily {ρ : ℝ} (raw : RawCircle ρ) : Prop :=
  raw.B = 13 ∧ raw.I = 6 ∧ raw.k = 6 ∧ raw.supportCount = 6

/-- Concrete filling and support-continuity output on `raw`.  Every face and point
here is inherited from `raw`; neither a fake inner triangulation nor an
uninterpreted validity predicate can meet this contract. -/
structure FilledCircle {ρ : ℝ} (raw : RawCircle ρ) where
  uses_all : raw.k = raw.I
  nineteen_sites : raw.B + raw.I = 19
  families : FirstFourFamilies raw ∨ HexagonFamily raw
  owner_blocks : ∀ owner : Fin raw.B,
    ∃ start : Fin raw.k, ∃ len : ℕ, len ≤ raw.k ∧
      ∀ j : Fin raw.k, raw.supportOwner j = owner ↔
        ∃ t : ℕ, t < len ∧ j.val = (start.val + t) % raw.k
  inner_face_count : (innerFaces raw.faces).card = raw.k - 2
  inner_chain : ∀ u v,
    (∑ f ∈ innerFaces raw.faces, ccwFaceCoefficient raw.sites f u v) =
      raw.cycleCoefficient u v
  inner_boundary_counts : ∀ e ∈ raw.cycleEdges,
    edgeCount (innerFaces raw.faces) e = 1
  inner_other_counts : ∀ e, e ∉ raw.cycleEdges →
    edgeCount (innerFaces raw.faces) e = 0 ∨ edgeCount (innerFaces raw.faces) e = 2
  origin_face : ∃ f ∈ innerFaces raw.faces, ∃ l₁ l₂ l₃ : ℝ,
    0 < l₁ ∧ 0 < l₂ ∧ 0 < l₃ ∧ l₁ + l₂ + l₃ = 1 ∧
      l₁ * (raw.sites f.1).1 + l₂ * (raw.sites f.2.1).1 +
        l₃ * (raw.sites f.2.2).1 = 0 ∧
      l₁ * (raw.sites f.1).2 + l₂ * (raw.sites f.2.1).2 +
        l₃ * (raw.sites f.2.2).2 = 0

/-- Natural-number subtraction is deliberately absent from the real formula:
`B=12,K=7` contributes the genuine negative coefficient `B-2K=-2`. -/
def U (B k K : ℕ) : ℝ :=
  5 * (K : ℝ) / 12 - 3 / 2 +
    (3 / 2) * ((B : ℝ) - 2 * (K : ℝ)) * A + ((k : ℝ) - (K : ℝ)) / 14

/-- The shared scalar foundation is independent of the filling theorem.
Its capacity sum groups repeated owners before charging their responsibility.
The strict budget is an explicit S obligation derived from these same bounds,
not a finite-type or filling assumption. -/
structure ScalarBase : Prop where
  A_pos : 0 < A
  A_lt : A < 9 / 100
  A_precise : A < 8946 / 100000
  F_nonneg : ∀ a ∈ Set.Icc 0 A, 0 ≤ F a
  F_antitone : AntitoneOn F (Set.Icc 0 A)
  F_concave : ConcaveOn ℝ (Set.Icc 0 A) F
  F_tangent : ∀ a ∈ Set.Icc 0 A, F a ≤ 5 / 12 - 3 * A / 2 - 3 * a / 2
  G_loss : ∀ a ∈ Set.Icc 0 A, G a < F a + 1 / 14
  F_zero : F 0 < 3 / 14
  joint_capacity : ∀ {ρ : ℝ} (raw : RawCircle ρ),
    1 ≤ ∑ i : Fin raw.B,
      if raw.supportMultiplicity i = 0 then 0
      else if raw.supportMultiplicity i = 1 then F (raw.arc i) else G (raw.arc i)
  strict_budget : ∀ {ρ : ℝ} (raw : RawCircle ρ),
    1 < U raw.B raw.k raw.supportCount

/-- Geometry exit: slack, perturbation, true faces and directed III cycle extraction. -/
def GeometryGoal : Prop :=
  ∀ {centers : Fin 19 → Point} {r : ℝ},
    covers 19 centers r → r < radius →
    ∃ ρ : ℝ, r < ρ ∧ ρ < radius ∧ Nonempty (RawCircle ρ)

/-- Census/filling exit: consumes the scalar theorem as a parameter and does
not import its implementation or actual data. -/
def CensusGoal : Prop :=
  ScalarBase → ∀ {ρ : ℝ} (raw : RawCircle ρ), Nonempty (FilledCircle raw)

/-- S: the shared foundation plus all four whole-family exclusions. -/
def ScalarGoal : Prop :=
  ScalarBase ∧ ∀ {ρ : ℝ} (raw : RawCircle ρ),
    FilledCircle raw → FirstFourFamilies raw → False

/-- H: actual B13/I6/K6 filling, short weak-dual classification, central H,
and both two-ear roles.  Its scalar input is a public parameter. -/
def HexagonGoal : Prop :=
  ScalarBase → ∀ {ρ : ℝ} (raw : RawCircle ρ),
    FilledCircle raw → HexagonFamily raw → False

end
end DiskCovering.N19.Lower.Classification.Model
