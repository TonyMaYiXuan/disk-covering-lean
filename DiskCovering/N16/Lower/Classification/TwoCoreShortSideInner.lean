module

public import DiskCovering.N16.Lower.Classification.TwoCoreInnerFanPivot
public import DiskCovering.N16.Lower.Classification.TwoCoreShortSide
public import DiskCovering.N16.Lower.Classification.ActualFilledSide
public import DiskCovering.N16.Lower.Classification.ActualSidePropagation

@[expose] public section

/-! A zero-winding actual chord side contains no actual inner site.  The
common III-fan pivot replaces a second dual-connectivity construction. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

noncomputable section

theorem twoCore_zero_side_has_no_inner_site (ρ : ℝ) (s : TwoCoreInput ρ)
    (model : CyclicBoundaryOwnerWalk 16 ρ s.centers)
    (coeff : VoronoiFace s.centers → ZMod 2)
    (cycle : ActualEdge s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) = cycle)
    (chord : ActualEdge s.centers)
    (hsupport : ∀ e, e.val.toFinset ∉ model.boundaryEdges →
      e.val ≠ chord.val → cycle e = 0)
    (hchord : ∀ v, v ∈ chord.val → v.val < s.B)
    (hzero : (∑ e ∈ actualDirectedBoundary (actualFilledFaces coeff),
      boundaryAngleWeight s.centers e) = 0) :
    (∀ f ∈ innerVoronoiFaces s.centers, coeff f = 0) ∧
      (∀ v : Fin 16, s.B ≤ v.val → ∀ f : VoronoiFace s.centers,
        v ∈ f.val → coeff f = 0) := by
  classical
  let pivot := twoCoreInnerSite ρ s s.I rfl ⟨0,s.inner_pos⟩
  have hpivot : s.B ≤ pivot.val := by
    simpa [pivot,twoCoreInnerSite] using (s.inner_order ⟨0,s.inner_pos⟩).property
  have hpivotChord : pivot ∉ chord.val := by
    intro h
    have := hchord pivot h
    omega
  have hnot := twoCore_zero_boundary_side_omits_inner_face ρ s (actualFilledFaces coeff) hzero
  have hex : ∃ f ∈ innerVoronoiFaces s.centers, f ∉ actualFilledFaces coeff := by
    by_contra hn
    apply hnot
    intro f hf
    by_contra hout
    exact hn ⟨f,hf,hout⟩
  obtain ⟨f0,hf0,hf0out⟩ := hex
  have hbinary : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide +kernel
  have hf0zero : coeff f0 = 0 := by
    rcases hbinary (coeff f0) with h | h
    · exact h
    · exact (hf0out (by simp [actualFilledFaces,h])).elim
  have hall : ∀ f ∈ innerVoronoiFaces s.centers, coeff f = 0 := by
    intro f hf
    have hp0 : pivot ∈ f0.val := twoCore_inner_fan_pivot ρ s s.I rfl s.inner_pos f0 hf0
    have hpf : pivot ∈ f.val := twoCore_inner_fan_pivot ρ s s.I rfl s.inner_pos f hf
    have heq := model.actualFace_coeffs_constant_at_site s.general_position.no_three
      s.general_position.no_four s.general_position.no_boundary_triple coeff cycle hfill chord
      hsupport pivot hpivotChord f0 f hp0 hpf
    exact heq.symm.trans hf0zero
  refine ⟨hall,?_⟩
  intro v hv f hvf
  have hinner : ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell s.centers v q := by
    intro h
    have := (s.boundary_owners v).mp h
    omega
  obtain ⟨i,hi⟩ := twoCoreInnerSite_covers ρ s s.I rfl v hinner
  have hn45 : s.I = 4 ∨ s.I = 5 := by rcases s.counts with h | h <;> omega
  obtain ⟨g,hg,hvg⟩ := twoCore_inner_fan_covers ρ s s.I rfl hn45 i
  rw [hi] at hvg
  have hvChord : v ∉ chord.val := by
    intro h
    have := hchord v h
    omega
  have heq := model.actualFace_coeffs_constant_at_site s.general_position.no_three
    s.general_position.no_four s.general_position.no_boundary_triple coeff cycle hfill chord
    hsupport v hvChord g f hvg hvf
  exact heq.symm.trans (hall g hg)

end
end DiskCovering.N16.Lower.Classification
