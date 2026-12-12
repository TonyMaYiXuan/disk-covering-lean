module

public import DiskCovering.N16.Lower.Classification.TwoCoreBoundaryBinding
public import DiskCovering.N16.Lower.Classification.ActualChordCycles

@[expose] public section

/-! The 2/3-step short cap uses the exact owner order of the given two-core
input, with its genuine Voronoi edges and the genuine BB chord. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open Root DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators Classical

noncomputable section

def twoCoreOwnerAfter (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) (k : ℕ) : Fin 16 :=
  twoCoreBoundaryOwner ρ s ((finRotate s.B)^[k] i)

def twoCoreShortChordWalk2 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) :
    (actualLinkSkeleton s.centers).Walk (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 0) := by
  have h0 : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 1) := by
    simpa [twoCoreOwnerAfter] using twoCoreBoundary_step ρ s i
  have h1 : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 1)
      (twoCoreOwnerAfter ρ s i 2) := by
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply'] using
      twoCoreBoundary_step ρ s (finRotate s.B i)
  exact .cons h0 (.cons h1 (.cons chord.symm .nil))

def twoCoreShortChordWalk3 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3)) :
    (actualLinkSkeleton s.centers).Walk (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 0) := by
  have h0 : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 1) := by
    simpa [twoCoreOwnerAfter] using twoCoreBoundary_step ρ s i
  have h1 : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 1)
      (twoCoreOwnerAfter ρ s i 2) := by
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply'] using
      twoCoreBoundary_step ρ s (finRotate s.B i)
  have h2 : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 2)
      (twoCoreOwnerAfter ρ s i 3) := by
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply'] using
      twoCoreBoundary_step ρ s (finRotate s.B (finRotate s.B i))
  exact .cons h0 (.cons h1 (.cons h2 (.cons chord.symm .nil)))

theorem twoCoreShortChordWalk2_edges (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) :
    (twoCoreShortChordWalk2 ρ s i chord).edges =
      [s(twoCoreOwnerAfter ρ s i 0,twoCoreOwnerAfter ρ s i 1),
       s(twoCoreOwnerAfter ρ s i 1,twoCoreOwnerAfter ρ s i 2),
       s(twoCoreOwnerAfter ρ s i 2,twoCoreOwnerAfter ρ s i 0)] := by
  simp [twoCoreShortChordWalk2,SimpleGraph.Walk.edges_cons]

theorem twoCoreShortChordWalk3_edges (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3)) :
    (twoCoreShortChordWalk3 ρ s i chord).edges =
      [s(twoCoreOwnerAfter ρ s i 0,twoCoreOwnerAfter ρ s i 1),
       s(twoCoreOwnerAfter ρ s i 1,twoCoreOwnerAfter ρ s i 2),
       s(twoCoreOwnerAfter ρ s i 2,twoCoreOwnerAfter ρ s i 3),
       s(twoCoreOwnerAfter ρ s i 3,twoCoreOwnerAfter ρ s i 0)] := by
  simp [twoCoreShortChordWalk3,SimpleGraph.Walk.edges_cons]

/-- The 2/3-step chain and unique actual-face filling share exactly the
centers and owner order of the given two-core input. -/
theorem twoCoreShortChord_filling2 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) :
    ∃! coeff : VoronoiFace s.centers → ZMod 2,
      (∑ f, coeff f • actualEdgeFaceBoundary f) =
        actualWalkChain (twoCoreShortChordWalk2 ρ s i chord) := by
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  exact model.actualCycle_existsUnique_filling s.general_position.no_three s.general_position.no_four
    s.general_position.no_boundary_triple _ (actualClosedWalkChain _)

theorem twoCoreShortChord_filling3 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3)) :
    ∃! coeff : VoronoiFace s.centers → ZMod 2,
      (∑ f, coeff f • actualEdgeFaceBoundary f) =
        actualWalkChain (twoCoreShortChordWalk3 ρ s i chord) := by
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  exact model.actualCycle_existsUnique_filling s.general_position.no_three s.general_position.no_four
    s.general_position.no_boundary_triple _ (actualClosedWalkChain _)

end
end DiskCovering.N16.Lower.Classification
