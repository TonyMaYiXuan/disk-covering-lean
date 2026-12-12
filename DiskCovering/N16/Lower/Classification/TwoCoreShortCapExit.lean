module

public import DiskCovering.N16.Lower.Classification.TwoCoreShortRingBinding
public import DiskCovering.N16.Lower.Classification.TwoCoreShortSideInner

@[expose] public section

/-! A genuine 2/3-step BB face chord has an actual short-side filling
containing no internal site.  Every object uses the original two-core input. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

theorem twoCoreShortChord_inner_zero2 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2))
    (h : Fin s.faces.length) (hb : i.val ∈ faceVertices (s.faces.get h))
    (hc : ((finRotate s.B)^[2] i).val ∈ faceVertices (s.faces.get h))
    (coeff : VoronoiFace s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) =
      actualWalkChain (twoCoreShortChordWalk2 ρ s i chord)) :
    ∀ v : Fin 16, s.B ≤ v.val → ∀ f : VoronoiFace s.centers,
      v ∈ f.val → coeff f = 0 := by
  let j := (finRotate s.B)^[2] i
  have hB : 11 ≤ s.B := by rcases s.counts with h | h <;> omega
  have hj : j.val = cyclicTurnIndex s.B i.val 2 false := by
    rw [finRotate_iterate_val,cyclicTurnIndex_forward_mod s.B i.val 2 i.isLt (by omega)]
  have hz := twoCore_short_cap_side_weight_zero ρ s i j h hb hc 2 (Or.inl rfl)
    (by omega) hj (actualFilledFaces coeff)
    (twoCoreShortRing2_adjacency ρ s i chord)
    (twoCoreShortRing2_filling_support ρ s i chord coeff hfill)
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  let e := twoCoreShortChordEdge2 ρ s i chord
  have hend : ∀ v, v ∈ e.val → v.val < s.B := by
    intro v hv
    have hv' : v = twoCoreOwnerAfter ρ s i 0 ∨ v = twoCoreOwnerAfter ρ s i 2 := by
      simpa [e,twoCoreShortChordEdge2,Sym2.mem_iff] using hv
    rcases hv' with rfl | rfl
    · exact ((finRotate s.B)^[0] i).isLt
    · exact ((finRotate s.B)^[2] i).isLt
  exact (twoCore_zero_side_has_no_inner_site ρ s model coeff _ hfill e
    (twoCoreShortChord_support_subset2 ρ s model i chord) hend hz).2

theorem twoCoreShortChord_inner_zero3 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3))
    (h : Fin s.faces.length) (hb : i.val ∈ faceVertices (s.faces.get h))
    (hc : ((finRotate s.B)^[3] i).val ∈ faceVertices (s.faces.get h))
    (coeff : VoronoiFace s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) =
      actualWalkChain (twoCoreShortChordWalk3 ρ s i chord)) :
    ∀ v : Fin 16, s.B ≤ v.val → ∀ f : VoronoiFace s.centers,
      v ∈ f.val → coeff f = 0 := by
  let j := (finRotate s.B)^[3] i
  have hB : 11 ≤ s.B := by rcases s.counts with h | h <;> omega
  have hj : j.val = cyclicTurnIndex s.B i.val 3 false := by
    rw [finRotate_iterate_val,cyclicTurnIndex_forward_mod s.B i.val 3 i.isLt (by omega)]
  have hz := twoCore_short_cap_side_weight_zero ρ s i j h hb hc 3 (Or.inr rfl)
    (by omega) hj (actualFilledFaces coeff)
    (twoCoreShortRing3_adjacency ρ s i chord)
    (twoCoreShortRing3_filling_support ρ s i chord coeff hfill)
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  let e := twoCoreShortChordEdge3 ρ s i chord
  have hend : ∀ v, v ∈ e.val → v.val < s.B := by
    intro v hv
    have hv' : v = twoCoreOwnerAfter ρ s i 0 ∨ v = twoCoreOwnerAfter ρ s i 3 := by
      simpa [e,twoCoreShortChordEdge3,Sym2.mem_iff] using hv
    rcases hv' with rfl | rfl
    · exact ((finRotate s.B)^[0] i).isLt
    · exact ((finRotate s.B)^[3] i).isLt
  exact (twoCore_zero_side_has_no_inner_site ρ s model coeff _ hfill e
    (twoCoreShortChord_support_subset3 ρ s model i chord) hend hz).2

end
end DiskCovering.N16.Lower.Classification
