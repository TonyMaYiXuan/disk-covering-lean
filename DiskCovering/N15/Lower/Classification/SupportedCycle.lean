module

public import DiskCovering.N15.Lower.Classification.DirectedBoundary
public import DiskCovering.N15.Lower.Classification.SupportedGeometry

@[expose] public section

/-!
The same actual reduced III boundary produced by `DirectedBoundary` is
fed to the F/G geometry.  The face, both endpoints, and the boundary owner
are chosen from the already proved real second-incidence theorem.
-/

namespace DiskCovering.N15.Lower.Classification
open Geometry.Basic (blend length)

open Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Wheel.PolarChordDistance

noncomputable section

namespace ActualBoundaryData
open Geometry.Basic (blend length)

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

def cycleSupport (c : SimpleCycle D.reducedInnerEdges) (i : Fin c.length) :
    D.InnerEdgeSupport (c.vertex i, c.vertex (finRotate c.length i)) :=
  Classical.choice (D.reducedInnerEdge_support (c.edge_mem i))

def supportedCycle (c : SimpleCycle D.reducedInnerEdges) : SupportedEdges D c.length where
  source := c.vertex
  target := fun i => c.vertex (finRotate c.length i)
  guard := fun i => (D.cycleSupport c i).guard
  face := fun i => (D.cycleSupport c i).outside
  source_mem := fun i => (D.cycleSupport c i).first_mem
  target_mem := fun i => (D.cycleSupport c i).second_mem
  guard_mem := fun i => (D.cycleSupport c i).guard_mem

@[simp] theorem supportedCycle_point (c : SimpleCycle D.reducedInnerEdges)
    (i : Fin c.length) (s : ℝ) :
    (D.supportedCycle c).point i s =
      blend s (D.prepared.center (c.vertex i))
        (D.prepared.center (c.vertex (finRotate c.length i))) := rfl

/-- Every point of every retained real supported edge avoids the origin,
including its endpoints.  This is derived before any angular weight is
assigned to the edge. -/
theorem reducedInnerCycle_point_nonzero (hρ : ρ < radiusMajorant)
    (c : SimpleCycle D.reducedInnerEdges) (i : Fin c.length)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < length (blend s (D.prepared.center (c.vertex i))
      (D.prepared.center (c.vertex (finRotate c.length i)))) :=
  (D.supportedCycle c).point_nonzero hρ i hs0 hs1

/-- A local counting lemma with explicit ray coverage of this actual
simple cycle. `SignedWinding` supplies that coverage in `InnerCycle`.
All counts, guard multiplicities, single F caps, merged G caps, and the
circle-length budget are derived here. -/
theorem reducedInnerCycle_counts (hρ : ρ < radiusMajorant)
    (c : SimpleCycle D.reducedInnerEdges)
    (hrays : ∀ θ : ℝ, ∃ i : Fin c.length, ∃ s R : ℝ,
      0 ≤ s ∧ s ≤ 1 ∧ 0 < R ∧
      blend s (D.prepared.center (c.vertex i))
        (D.prepared.center (c.vertex (finRotate c.length i))) = polarPoint R θ) :
    D.prepared.m = 15 ∧ c.length = D.innerCount ∧
      (guardOwners (D.supportedCycle c).guard).card = c.length ∧
      ((D.boundaryCount = 10 ∧ D.innerCount = 5) ∨
        (D.boundaryCount = 11 ∧ D.innerCount = 4)) := by
  apply (D.supportedCycle c).counts_of_direction_cover hρ
    (D.reducedInnerCycle_length_ge_three c) (D.reducedInnerCycle_length_le c)
  exact hrays

end ActualBoundaryData

end
end DiskCovering.N15.Lower.Classification
