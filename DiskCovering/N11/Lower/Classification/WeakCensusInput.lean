module

public import DiskCovering.N11.Configuration
public import DiskCovering.N11.Lower.Classification.CensusTypes
public import DiskCovering.N11.Lower.Classification.CandidateCaseBridge
public import DiskCovering.Proof.CaseCover

@[expose] public section

/-! The weak face-table record shared by geometric extraction and the finite census. -/

namespace DiskCovering.N11.Lower.Classification.WeakCensus11
open DiskCovering.Proof (StrictCaseCover)
open Geometry.Basic (length)

noncomputable section

abbrev Face := DiskCovering.N11.Lower.Classification.Face
abbrev Edge := DiskCovering.N11.Lower.Classification.Edge

def faceVertices (f : Face) : List ℕ := [f.1, f.2.1, f.2.2]

def orderedFace (a b c : ℕ) : Face :=
  let xs := ([a, b, c] : List ℕ).mergeSort (· ≤ ·)
  (xs[0]?.getD 0, xs[1]?.getD 0, xs[2]?.getD 0)

def compareFace (f g : Face) : Ordering :=
  match compare f.1 g.1 with
  | .eq =>
      match compare f.2.1 g.2.1 with
      | .eq => compare f.2.2 g.2.2
      | o => o
  | o => o

def faceLE (f g : Face) : Bool := decide (compareFace f g ≠ .gt)

def canonicalFaces (fs : List Face) : List Face :=
  (fs.map fun f => orderedFace f.1 f.2.1 f.2.2).mergeSort faceLE

def canonEdge (a b : ℕ) : Edge := if a ≤ b then (a, b) else (b, a)

def faceEdges (f : Face) : List Edge :=
  [canonEdge f.1 f.2.1, canonEdge f.1 f.2.2, canonEdge f.2.1 f.2.2]

def faceEdgeSet (f : Face) : Finset Edge := (faceEdges f).toFinset

def boundaryEdges (B : ℕ) : Finset Edge :=
  ((List.range B).map fun i => canonEdge i ((i + 1) % B)).toFinset

def incident (edges : Face → Finset Edge) (S : Finset Face) (e : Edge) :
    Finset Face :=
  S.filter fun f => e ∈ edges f

def countAt (edges : Face → Finset Edge) (S : Finset Face) (e : Edge) : ℕ :=
  (incident edges S e).card

/-- Every face can exit through the boundary or to a strictly higher face.
This is the complete R2 condition, including the strict height inequality. -/
def Escape (edges : Face → Finset Edge) (boundary : Finset Edge)
    (Q : Finset Face) (height : Face → ℝ) : Prop :=
  ∀ f ∈ Q, ∃ e ∈ edges f, e ∈ boundary ∨
    ∃ g ∈ Q, e ∈ edges g ∧ height f < height g

/-- The exact 51 old slots retained after all eleven sites are preserved.
The wheel is slot zero; precisely slots one, two and three are absent. -/
def keepSlots : Finset (Fin 54) := Finset.univ \ {1, 2, 3}

theorem keepSlots_card : keepSlots.card = 51 := by decide +kernel

theorem zero_mem_keepSlots : (0 : Fin 54) ∈ keepSlots := by decide +kernel

/-- R2's shared geometry/census type.  `Realization` includes the original
`OrderedDomain`, its nonnegative gaps, exact anchor positions and every rod
bound.  No shape checker is silently added to these explicitly listed fields. -/
structure WeakCensusRodInput11 (ρ : ℝ) where
  data : Residual.ResidualGeometry.CaseData
  families : (data.boundaryCount = 9 ∧ data.interiorCount = 2) ∨
    (data.boundaryCount = 10 ∧ data.interiorCount = 1)
  faces_canonical : data.faces = canonicalFaces data.faces
  faces_nodup : data.faces.Nodup
  faces_valid : ∀ f ∈ data.faces,
    f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < 11
  all_sites : ∀ v : ℕ, v < 11 → ∃ f ∈ data.faces, v ∈ faceVertices f
  face_budget : data.faces.length + data.boundaryCount + 2 ≤ 22
  boundary_counts : ∀ e ∈ boundaryEdges data.boundaryCount,
    countAt faceEdgeSet data.faces.toFinset e = 1
  other_counts : ∀ e, e ∉ boundaryEdges data.boundaryCount →
    countAt faceEdgeSet data.faces.toFinset e = 0 ∨
      countAt faceEdgeSet data.faces.toFinset e = 2
  height : Face → ℝ
  upward_exit : Escape faceEdgeSet (boundaryEdges data.boundaryCount)
    data.faces.toFinset height
  radius_slack : ρ < radius
  angles : Residual.ResidualGeometry.Angle
  nodePoint : ℕ → Point
  realization : Residual.ResidualGeometry.Realization data angles nodePoint ρ

/-- Geometry exit: any strict covering counterexample supplies the shared weak record,
using its strict slack for a possibly perturbed realization. -/
def GeometryGoal : Prop :=
  ∀ {centers : Fin 11 → Point} {r : ℝ},
    covers 11 centers r → r < radius →
    ∃ ρ : ℝ, r < ρ ∧ Nonempty (WeakCensusRodInput11 ρ)

/-- Census exit: classify the complete weak face record and transport the actual rods.
Orbit numbers, hashes and a subset of the faces do not satisfy this exit. -/
def CensusGoal : Prop :=
  ∀ {ρ : ℝ} (_input : WeakCensusRodInput11 ρ),
    (∃ (θ : Residual.ResidualGeometry.Angle) (z : ℕ → Point),
      Residual.ResidualGeometry.Realization Residual.ResidualGeometry.candidateCase θ z ρ) ∨
    ∃ k : Fin 54, k ∈ keepSlots ∧
      ∃ (θ : Residual.ResidualGeometry.Angle) (z : ℕ → Point),
        Residual.ResidualGeometry.Realization (Residual.ResidualGeometry.actualCases k) θ z ρ

def CensusRealization (ρ : ℝ) (branch : Option (Fin 54))
    (model : Residual.ResidualGeometry.Angle × (ℕ → Point)) : Prop :=
  match branch with
  | none => Residual.ResidualGeometry.Realization Residual.ResidualGeometry.candidateCase model.1 model.2 ρ
  | some k => k ∈ keepSlots ∧
      Residual.ResidualGeometry.Realization (Residual.ResidualGeometry.actualCases k) model.1 model.2 ρ

theorem case_cover_of_geometry_and_census (geometry : GeometryGoal) (census : CensusGoal) :
    StrictCaseCover 11 radius CensusRealization := by
  intro centers r hcover hr
  obtain ⟨ρ, hrρ, ⟨input⟩⟩ := geometry hcover hr
  rcases census input with ⟨θ, z, hreal⟩ | ⟨k, hk, θ, z, hreal⟩
  · exact ⟨ρ, none, (θ, z), hrρ, input.radius_slack, hreal⟩
  · exact ⟨ρ, some k, (θ, z), hrρ, input.radius_slack, hk, hreal⟩

end
end DiskCovering.N11.Lower.Classification.WeakCensus11
