module

public import DiskCovering.N16.Lower.Classification.TwoCoreShortSupport
public import DiskCovering.N16.Lower.Classification.ActualSidePropagation

@[expose] public section

/-! The short-cap face coefficients propagate through the very same
two-core sites and actual faces; the chord endpoints are excluded explicitly. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open Root DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators Classical

noncomputable section

def twoCoreArcEdge (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) (t : ℕ) :
    ActualEdge s.centers :=
  ⟨s(twoCoreOwnerAfter ρ s i t,twoCoreOwnerAfter ρ s i (t+1)), by
    have h := twoCoreBoundary_step ρ s ((finRotate s.B)^[t] i)
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply',SimpleGraph.mem_edgeSet] using h⟩

theorem twoCoreArcEdge_boundary (ρ : ℝ) (s : TwoCoreInput ρ)
    (model : CyclicBoundaryOwnerWalk 16 ρ s.centers) (i : Fin s.B) (t : ℕ) :
    (twoCoreArcEdge ρ s i t).val.toFinset ∈ model.boundaryEdges := by
  simpa [twoCoreArcEdge,twoCoreOwnerAfter,Sym2.toFinset_mk_eq,Function.iterate_succ_apply'] using
    twoCoreBoundary_step_mem ρ s model ((finRotate s.B)^[t] i)

/-- On a genuine s-boundary edge, the unique incident face has the same
coefficient as that original edge in the filled F₂ chain. -/
theorem twoCoreArcEdge_face_coeff (ρ : ℝ) (s : TwoCoreInput ρ)
    (coeff : VoronoiFace s.centers → ZMod 2) (cycle : ActualEdge s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) = cycle)
    (i : Fin s.B) (t : ℕ) (f : VoronoiFace s.centers)
    (ha : twoCoreOwnerAfter ρ s i t ∈ f.val)
    (hb : twoCoreOwnerAfter ρ s i (t+1) ∈ f.val) :
    coeff f = cycle (twoCoreArcEdge ρ s i t) := by
  classical
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  let e := twoCoreArcEdge ρ s i t
  have hboundary : e.val.toFinset ∈ model.boundaryEdges := twoCoreArcEdge_boundary ρ s model i t
  have hcount := model.actualEdge_face_count s.general_position.no_three s.general_position.no_four
    s.general_position.no_boundary_triple e
  have hone : (Finset.univ.filter (fun g : VoronoiFace s.centers =>
      e.val ∈ g.linkTriangle.edges)).card = 1 := by simpa [hboundary] using hcount
  have hadj : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i t)
      (twoCoreOwnerAfter ρ s i (t+1)) := by
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply'] using
      twoCoreBoundary_step ρ s ((finRotate s.B)^[t] i)
  have he : e.val ∈ f.linkTriangle.edges := (f.linkTriangle_edge _ _).mpr
    ⟨hadj.ne,ha,hb⟩
  exact actualFace_coeff_on_oneface_edge coeff cycle hfill e hone f he

def twoCoreShortChordEdge2 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) : ActualEdge s.centers :=
  ⟨s(twoCoreOwnerAfter ρ s i 0,twoCoreOwnerAfter ρ s i 2),
    by simpa only [SimpleGraph.mem_edgeSet] using chord⟩

def twoCoreShortChordEdge3 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3)) : ActualEdge s.centers :=
  ⟨s(twoCoreOwnerAfter ρ s i 0,twoCoreOwnerAfter ρ s i 3),
    by simpa only [SimpleGraph.mem_edgeSet] using chord⟩

theorem twoCoreShortChord_nonboundary2 (ρ : ℝ) (s : TwoCoreInput ρ)
    (model : CyclicBoundaryOwnerWalk 16 ρ s.centers) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) :
    (twoCoreShortChordEdge2 ρ s i chord).val.toFinset ∉ model.boundaryEdges := by
  intro h
  have hboundary := (twoCore_boundary_edge_iff_model ρ s model _ _ chord.ne).mpr (by
    simpa [twoCoreShortChordEdge2,Sym2.toFinset_mk_eq] using h)
  apply twoCore_short_chord_not_boundary ρ s i 2 (Or.inl rfl)
  simpa [twoCoreOwnerAfter,twoCoreBoundaryOwner] using hboundary

theorem twoCoreShortChord_nonboundary3 (ρ : ℝ) (s : TwoCoreInput ρ)
    (model : CyclicBoundaryOwnerWalk 16 ρ s.centers) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3)) :
    (twoCoreShortChordEdge3 ρ s i chord).val.toFinset ∉ model.boundaryEdges := by
  intro h
  have hboundary := (twoCore_boundary_edge_iff_model ρ s model _ _ chord.ne).mpr (by
    simpa [twoCoreShortChordEdge3,Sym2.toFinset_mk_eq] using h)
  apply twoCore_short_chord_not_boundary ρ s i 3 (Or.inr rfl)
  simpa [twoCoreOwnerAfter,twoCoreBoundaryOwner] using hboundary

theorem twoCoreShortChord_support_subset2 (ρ : ℝ) (s : TwoCoreInput ρ)
    (model : CyclicBoundaryOwnerWalk 16 ρ s.centers) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) :
    ∀ e : ActualEdge s.centers, e.val.toFinset ∉ model.boundaryEdges →
      e.val ≠ (twoCoreShortChordEdge2 ρ s i chord).val →
      actualWalkChain (twoCoreShortChordWalk2 ρ s i chord) e = 0 := by
  classical
  intro e hboundary hchord
  by_contra hn
  rcases (twoCoreShortChord_support2 ρ s i chord e).mp hn with h | h | h
  · apply hboundary
    rw [h]
    simpa [Sym2.toFinset_mk_eq,twoCoreOwnerAfter] using twoCoreBoundary_step_mem ρ s model i
  · apply hboundary
    rw [h]
    simpa [Sym2.toFinset_mk_eq,twoCoreOwnerAfter,Function.iterate_succ_apply'] using
      twoCoreBoundary_step_mem ρ s model (finRotate s.B i)
  · apply hchord
    simpa [twoCoreShortChordEdge2,Sym2.eq_swap] using h

theorem twoCoreShortChord_support_subset3 (ρ : ℝ) (s : TwoCoreInput ρ)
    (model : CyclicBoundaryOwnerWalk 16 ρ s.centers) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3)) :
    ∀ e : ActualEdge s.centers, e.val.toFinset ∉ model.boundaryEdges →
      e.val ≠ (twoCoreShortChordEdge3 ρ s i chord).val →
      actualWalkChain (twoCoreShortChordWalk3 ρ s i chord) e = 0 := by
  classical
  intro e hboundary hchord
  by_contra hn
  rcases (twoCoreShortChord_support3 ρ s i chord e).mp hn with h | h | h | h
  · apply hboundary
    rw [h]
    simpa [Sym2.toFinset_mk_eq,twoCoreOwnerAfter] using twoCoreBoundary_step_mem ρ s model i
  · apply hboundary
    rw [h]
    simpa [Sym2.toFinset_mk_eq,twoCoreOwnerAfter,Function.iterate_succ_apply'] using
      twoCoreBoundary_step_mem ρ s model (finRotate s.B i)
  · apply hboundary
    rw [h]
    simpa [Sym2.toFinset_mk_eq,twoCoreOwnerAfter,Function.iterate_succ_apply'] using
      twoCoreBoundary_step_mem ρ s model (finRotate s.B (finRotate s.B i))
  · apply hchord
    simpa [twoCoreShortChordEdge3,Sym2.eq_swap] using h

theorem twoCoreShortChord_arc_edge_one2 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) (t : ℕ) (ht : t < 2) :
    actualWalkChain (twoCoreShortChordWalk2 ρ s i chord) (twoCoreArcEdge ρ s i t) = 1 := by
  have hm : (twoCoreArcEdge ρ s i t).val ∈ (twoCoreShortChordWalk2 ρ s i chord).edges := by
    rw [twoCoreShortChordWalk2_edges]
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl <;> simp [twoCoreArcEdge]
  have hc := List.count_eq_one_of_mem (twoCoreShortChordWalk2_edges_nodup ρ s i chord) hm
  simp [actualWalkChain,hc]

theorem twoCoreShortChord_arc_edge_one3 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3)) (t : ℕ) (ht : t < 3) :
    actualWalkChain (twoCoreShortChordWalk3 ρ s i chord) (twoCoreArcEdge ρ s i t) = 1 := by
  have hm : (twoCoreArcEdge ρ s i t).val ∈ (twoCoreShortChordWalk3 ρ s i chord).edges := by
    rw [twoCoreShortChordWalk3_edges]
    have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht' with rfl | rfl | rfl <;> simp [twoCoreArcEdge]
  have hc := List.count_eq_one_of_mem (twoCoreShortChordWalk3_edges_nodup ρ s i chord) hm
  simp [actualWalkChain,hc]

/-- Every non-endpoint site of the 2-step cap has a single face color. -/
theorem twoCoreShortChord_site_colors2 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) (coeff : VoronoiFace s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) =
      actualWalkChain (twoCoreShortChordWalk2 ρ s i chord))
    (v : Fin 16) (h0 : v ≠ twoCoreOwnerAfter ρ s i 0)
    (h2 : v ≠ twoCoreOwnerAfter ρ s i 2) :
    ∀ f g : VoronoiFace s.centers, v ∈ f.val → v ∈ g.val → coeff f = coeff g := by
  classical
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  let e := twoCoreShortChordEdge2 ρ s i chord
  have hv : v ∉ e.val := by simpa [e,twoCoreShortChordEdge2,Sym2.mem_iff] using And.intro h0 h2
  exact model.actualFace_coeffs_constant_at_site s.general_position.no_three s.general_position.no_four
    s.general_position.no_boundary_triple coeff _ hfill e
    (twoCoreShortChord_support_subset2 ρ s model i chord) v hv

/-- Every non-endpoint site of the 3-step cap has a single face color. -/
theorem twoCoreShortChord_site_colors3 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3)) (coeff : VoronoiFace s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) =
      actualWalkChain (twoCoreShortChordWalk3 ρ s i chord))
    (v : Fin 16) (h0 : v ≠ twoCoreOwnerAfter ρ s i 0)
    (h3 : v ≠ twoCoreOwnerAfter ρ s i 3) :
    ∀ f g : VoronoiFace s.centers, v ∈ f.val → v ∈ g.val → coeff f = coeff g := by
  classical
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  let e := twoCoreShortChordEdge3 ρ s i chord
  have hv : v ∉ e.val := by simpa [e,twoCoreShortChordEdge3,Sym2.mem_iff] using And.intro h0 h3
  exact model.actualFace_coeffs_constant_at_site s.general_position.no_three s.general_position.no_four
    s.general_position.no_boundary_triple coeff _ hfill e
    (twoCoreShortChord_support_subset3 ρ s model i chord) v hv

end
end DiskCovering.N16.Lower.Classification
