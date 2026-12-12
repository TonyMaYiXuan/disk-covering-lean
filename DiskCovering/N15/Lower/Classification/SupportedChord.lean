module

public import DiskCovering.N15.Lower.Classification.InnerCycle
public import DiskCovering.N15.Lower.Classification.InnerFan

@[expose] public section

/-!
A genuine boundary-supported short closed walk cannot wind about the origin.
The conclusion consumes actual common-face rods and the actual responsibility
cycle through the F/G budget.  It is useful for excluding a BII chord of the
Hamiltonian inner ring: the chord splits the nonzero ring into shorter walks.
-/

namespace DiskCovering.N15.Lower.Classification
open Geometry.Basic (blend)

open scoped BigOperators
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Wheel.PolarChordDistance

noncomputable section

namespace ActualBoundaryData
open Geometry.Basic (blend)

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

/-- Existence of one actual face containing both endpoints and an original
boundary owner.  This is physical incidence data, with its true witness. -/
def HasBoundarySupport (u v : Fin D.prepared.m) : Prop :=
  ∃ f : D.ActualFace, ∃ b : Fin D.boundaryCount,
    u ∈ f.val ∧ v ∈ f.val ∧ D.cycle.owner b ∈ f.val

variable {D}

theorem HasBoundarySupport.symm {u v : Fin D.prepared.m}
    (h : D.HasBoundarySupport u v) : D.HasBoundarySupport v u := by
  obtain ⟨f,b,hu,hv,hb⟩ := h
  exact ⟨f,b,hv,hu,hb⟩

variable (D)

def supportedWalk {k : ℕ} (v : Fin k → Fin D.prepared.m)
    (hs : ∀ i, D.HasBoundarySupport (v i) (v (finRotate k i))) :
    SupportedEdges D k := by
  classical
  choose f b hv hw hb using hs
  exact {
    source := v
    target := fun i => v (finRotate k i)
    guard := b
    face := f
    source_mem := hv
    target_mem := hw
    guard_mem := hb
  }

@[simp] theorem supportedWalk_point {k : ℕ} (v : Fin k → Fin D.prepared.m)
    (hs : ∀ i, D.HasBoundarySupport (v i) (v (finRotate k i)))
    (i : Fin k) (s : ℝ) :
    (D.supportedWalk v hs).point i s =
      blend s (D.prepared.center (v i))
        (D.prepared.center (v (finRotate k i))) := rfl

/-- Any actual supported closed walk with fewer than the full number of
inner sites has zero angular sum.  The walk need not be simple. -/
theorem short_supported_walk_weight_zero (hρ : ρ < radiusMajorant)
    {k : ℕ} (hk3 : 3 ≤ k) (hkI : k < D.innerCount)
    (v : Fin k → Fin D.prepared.m)
    (hs : ∀ i, D.HasBoundarySupport (v i) (v (finRotate k i))) :
    (∑ i : Fin k, DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (v i))
      (D.prepared.center (v (finRotate k i)))) = 0 := by
  by_contra hw
  let E := D.supportedWalk v hs
  have hrays := DiskCovering.N15.Lower.Classification.SignedAngle.nonzero_cycle_meets_every_ray
    (fun i => D.prepared.center (v i))
    (by
      intro i s hs0 hs1
      exact E.point_nonzero hρ i hs0 hs1)
    hw
  have hcover : E.CoversDirections := by
    intro θ
    obtain ⟨i,s,R,hs0,hs1,hR,he⟩ := hrays θ
    exact ⟨i,s,R,hs0,hs1,hR,he⟩
  have hcount := E.counts_of_direction_cover hρ hk3 hkI.le hcover
  omega

/-- Every original reduced inner edge has the actual boundary support
proved from its second incidence, retaining the same original labels. -/
theorem reduced_edge_hasBoundarySupport {e : Fin D.prepared.m × Fin D.prepared.m}
    (he : e ∈ D.reducedInnerEdges) : D.HasBoundarySupport e.1 e.2 := by
  let S := Classical.choice (D.reducedInnerEdge_support he)
  exact ⟨S.outside,S.guard,S.first_mem,S.second_mem,S.guard_mem⟩

variable {D}

theorem HamiltonianInnerRing.edge_hasBoundarySupport {k : ℕ}
    (R : D.HamiltonianInnerRing k) (i : Fin k) :
    D.HasBoundarySupport (R.vertex i) (R.vertex (finRotate k i)) :=
  D.reduced_edge_hasBoundarySupport (R.edge_mem i)

end ActualBoundaryData

end
end DiskCovering.N15.Lower.Classification
