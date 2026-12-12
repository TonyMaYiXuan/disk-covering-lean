module

public import DiskCovering.N16.Lower.Classification.TwoCoreShortOwnerBinding
public import DiskCovering.N16.Lower.Classification.ActualFilledSide
public import DiskCovering.N16.Lower.Classification.TwoCoreShortColors

@[expose] public section

/-! Bind the actual filled short walk to the same angular ring of owners. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

theorem twoCoreShortRing2_adjacency (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) :
    ∀ j : Fin 3, (actualLinkSkeleton s.centers).Adj
      (twoCoreShortOwners ρ s i 2 (by have := i.isLt; rcases s.counts with h | h <;> omega) j)
      (twoCoreShortOwners ρ s i 2 (by rcases s.counts with h | h <;> omega) (finRotate 3 j)) := by
  have hstep (t : ℕ) : (actualLinkSkeleton s.centers).Adj
      (twoCoreOwnerAfter ρ s i t) (twoCoreOwnerAfter ρ s i (t+1)) := by
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply'] using
      twoCoreBoundary_step ρ s ((finRotate s.B)^[t] i)
  intro j
  fin_cases j
  · simpa [twoCoreShortOwner_eq_after,finRotate_apply,Fin.add_def] using hstep 0
  · simpa [twoCoreShortOwner_eq_after,finRotate_apply,Fin.add_def] using hstep 1
  · simpa [twoCoreShortOwner_eq_after,finRotate_apply,Fin.add_def] using chord.symm

theorem twoCoreShortRing3_adjacency (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3)) :
    ∀ j : Fin 4, (actualLinkSkeleton s.centers).Adj
      (twoCoreShortOwners ρ s i 3 (by rcases s.counts with h | h <;> omega) j)
      (twoCoreShortOwners ρ s i 3 (by rcases s.counts with h | h <;> omega) (finRotate 4 j)) := by
  have hstep (t : ℕ) : (actualLinkSkeleton s.centers).Adj
      (twoCoreOwnerAfter ρ s i t) (twoCoreOwnerAfter ρ s i (t+1)) := by
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply'] using
      twoCoreBoundary_step ρ s ((finRotate s.B)^[t] i)
  intro j
  fin_cases j
  · simpa [twoCoreShortOwner_eq_after,finRotate_apply,Fin.add_def] using hstep 0
  · simpa [twoCoreShortOwner_eq_after,finRotate_apply,Fin.add_def] using hstep 1
  · simpa [twoCoreShortOwner_eq_after,finRotate_apply,Fin.add_def] using hstep 2
  · simpa [twoCoreShortOwner_eq_after,finRotate_apply,Fin.add_def] using chord.symm

theorem twoCoreShortRing2_filling_support (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) (coeff : VoronoiFace s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) =
      actualWalkChain (twoCoreShortChordWalk2 ρ s i chord))
    (e : ActualEdge s.centers) :
    (∑ f ∈ actualFilledFaces coeff, actualEdgeFaceBoundary f e) ≠ 0 ↔
      ∃ j : Fin 3, e.val =
        s(twoCoreShortOwners ρ s i 2 (by rcases s.counts with h | h <;> omega) j,
          twoCoreShortOwners ρ s i 2 (by rcases s.counts with h | h <;> omega) (finRotate 3 j)) := by
  rw [actualFilledFaces_boundary coeff _ hfill e,twoCoreShortChord_support2]
  constructor
  · rintro (h | h | h)
    · refine ⟨0,?_⟩; simpa [twoCoreShortOwner_eq_after,finRotate_apply,Fin.add_def] using h
    · refine ⟨1,?_⟩; simpa [twoCoreShortOwner_eq_after,finRotate_apply,Fin.add_def] using h
    · refine ⟨2,?_⟩; simpa [twoCoreShortOwner_eq_after,finRotate_apply,Fin.add_def] using h
  · rintro ⟨j,h⟩
    fin_cases j <;> simp [twoCoreShortOwner_eq_after,finRotate_apply,Fin.add_def] at h ⊢ <;> aesop

theorem twoCoreShortRing3_filling_support (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3)) (coeff : VoronoiFace s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) =
      actualWalkChain (twoCoreShortChordWalk3 ρ s i chord))
    (e : ActualEdge s.centers) :
    (∑ f ∈ actualFilledFaces coeff, actualEdgeFaceBoundary f e) ≠ 0 ↔
      ∃ j : Fin 4, e.val =
        s(twoCoreShortOwners ρ s i 3 (by rcases s.counts with h | h <;> omega) j,
          twoCoreShortOwners ρ s i 3 (by rcases s.counts with h | h <;> omega) (finRotate 4 j)) := by
  rw [actualFilledFaces_boundary coeff _ hfill e,twoCoreShortChord_support3]
  constructor
  · rintro (h | h | h | h)
    · refine ⟨0,?_⟩; simpa [twoCoreShortOwner_eq_after,finRotate_apply,Fin.add_def] using h
    · refine ⟨1,?_⟩; simpa [twoCoreShortOwner_eq_after,finRotate_apply,Fin.add_def] using h
    · refine ⟨2,?_⟩; simpa [twoCoreShortOwner_eq_after,finRotate_apply,Fin.add_def] using h
    · refine ⟨3,?_⟩; simpa [twoCoreShortOwner_eq_after,finRotate_apply,Fin.add_def] using h
  · rintro ⟨j,h⟩
    fin_cases j <;> simp [twoCoreShortOwner_eq_after,finRotate_apply,Fin.add_def] at h ⊢ <;> aesop

end
end DiskCovering.N16.Lower.Classification
