module

public import DiskCovering.N16.Lower.Classification.TwoCoreShortCapExit
public import DiskCovering.N16.Lower.Classification.TwoCoreShortBoundaryColors

@[expose] public section

/-! Every face in a short-side filling uses only the original three or four
short-arc owners.  Interior sites and complementary-arc owners are excluded
by their already derived actual face colors. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Root
open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

noncomputable section

theorem twoCoreShort_filled_face_vertices2 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2))
    (h : Fin s.faces.length) (hb : i.val ∈ faceVertices (s.faces.get h))
    (hc : ((finRotate s.B)^[2] i).val ∈ faceVertices (s.faces.get h))
    (coeff : VoronoiFace s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) =
      actualWalkChain (twoCoreShortChordWalk2 ρ s i chord))
    (f : VoronoiFace s.centers) (hf : coeff f = 1) :
    f.val ⊆ {twoCoreOwnerAfter ρ s i 0, twoCoreOwnerAfter ρ s i 1,
      twoCoreOwnerAfter ρ s i 2} := by
  intro v hv
  have hinner := twoCoreShortChord_inner_zero2 ρ s i chord h hb hc coeff hfill
  have hvb : v.val < s.B := by
    by_contra hh
    have hz := hinner v (by omega) f hv
    rw [hf] at hz
    norm_num at hz
  let j : Fin s.B := ⟨v.val,hvb⟩
  have he : twoCoreBoundaryOwner ρ s j = v := Fin.ext rfl
  by_cases h0 : j = i
  · simp only [Finset.mem_insert]
    left
    simpa [twoCoreOwnerAfter,h0] using he.symm
  by_cases h1 : j = finRotate s.B i
  · simp only [Finset.mem_insert]
    right; left
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply',h1] using he.symm
  by_cases h2 : j = finRotate s.B (finRotate s.B i)
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    right; right
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply',h2] using he.symm
  · have hz := twoCoreShort_long_owner_color2 ρ s i j chord coeff hfill h0 h1 h2 f (by rw [he]; exact hv)
    rw [hf] at hz
    norm_num at hz

theorem twoCoreShort_filled_face_vertices3 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3))
    (h : Fin s.faces.length) (hb : i.val ∈ faceVertices (s.faces.get h))
    (hc : ((finRotate s.B)^[3] i).val ∈ faceVertices (s.faces.get h))
    (coeff : VoronoiFace s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) =
      actualWalkChain (twoCoreShortChordWalk3 ρ s i chord))
    (f : VoronoiFace s.centers) (hf : coeff f = 1) :
    f.val ⊆ {twoCoreOwnerAfter ρ s i 0, twoCoreOwnerAfter ρ s i 1,
      twoCoreOwnerAfter ρ s i 2, twoCoreOwnerAfter ρ s i 3} := by
  intro v hv
  have hinner := twoCoreShortChord_inner_zero3 ρ s i chord h hb hc coeff hfill
  have hvb : v.val < s.B := by
    by_contra hh
    have hz := hinner v (by omega) f hv
    rw [hf] at hz
    norm_num at hz
  let j : Fin s.B := ⟨v.val,hvb⟩
  have he : twoCoreBoundaryOwner ρ s j = v := Fin.ext rfl
  by_cases h0 : j = i
  · simp only [Finset.mem_insert]
    left
    simpa [twoCoreOwnerAfter,h0] using he.symm
  by_cases h1 : j = finRotate s.B i
  · simp only [Finset.mem_insert]
    right; left
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply',h1] using he.symm
  by_cases h2 : j = finRotate s.B (finRotate s.B i)
  · simp only [Finset.mem_insert]
    right; right; left
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply',h2] using he.symm
  by_cases h3 : j = finRotate s.B (finRotate s.B (finRotate s.B i))
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    right; right; right
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply',h3] using he.symm
  · have hz := twoCoreShort_long_owner_color3 ρ s i j chord coeff hfill h0 h1 h2 h3 f (by rw [he]; exact hv)
    rw [hf] at hz
    norm_num at hz

end
end DiskCovering.N16.Lower.Classification
