module

public import DiskCovering.N16.Lower.Classification.CoreFanActualState

@[expose] public section

/-! The actual reduced III boundary is the input's own core ring, forward
or backward, and its actual signed angular sum is nonzero. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteTriangleFan
open Geometry.FiniteComplex.FiniteDirectedCycles
open Function
open scoped BigOperators

noncomputable section

/-- Translate a fully checked finite ring coefficient to the same actual
directed face set. No third-center or witness is silently changed. -/
theorem actualInner_boundary_eq_core_ring {m n t : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (site : Fin n → Fin m) (hsite : Function.Injective site)
    (hcover : ∀ v, (¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers v q) →
      ∃ i, site i = v)
    (slots : Fin t → Triangle n)
    (hslots : ∀ s : Finset (Fin n), s.card = 3 → ∃! j, vertices (slots j) = s)
    (hframes : ∀ (j : Fin t) (p q r u v : Fin n), frameEdgeMatch (slots j) p q r u v)
    (hn : n = 4 ∨ n = 5)
    (hring : coreFanRingCoefficients slots (actualInnerFaceState centers site slots)) :
    actualDirectedBoundary (innerVoronoiFaces centers) =
        Finset.univ.image (fun i : Fin n => (site i,site (finRotate n i))) ∨
      actualDirectedBoundary (innerVoronoiFaces centers) =
        Finset.univ.image (fun i : Fin n => (site (finRotate n i),site i)) := by
  classical
  let E := actualDirectedBoundary (innerVoronoiFaces centers)
  let state := actualInnerFaceState centers site slots
  have hcoeff (u v : Fin n) : boundaryCoefficient slots state u v =
      ∑ f ∈ innerVoronoiFaces centers,
        ((if (site u,site v) ∈ f.positiveEdges then (1 : ℤ) else 0) -
          (if (site v,site u) ∈ f.positiveEdges then 1 else 0)) :=
    actualInner_boundaryCoefficient site hsite hcover slots hslots hframes u v
  have hforward (u v : Fin n) (he : (site u,site v) ∈ E) :
      boundaryCoefficient slots state u v = 1 := by
    rw [hcoeff]
    exact actual_faces_signed_boundary hinj hnoThree hnoFour hnoBoundary
      (innerVoronoiFaces centers) (site u) (site v) he
  have hback (u v : Fin n) (he : boundaryCoefficient slots state u v = 1) :
      (site u,site v) ∈ E := by
    apply actualBoundary_of_signed_one hinj hnoThree hnoFour hnoBoundary
      (innerVoronoiFaces centers) (site u) (site v)
    rw [←hcoeff]
    exact he
  have hsites (e : Fin m × Fin m) (he : e ∈ E) :
      ∃ u v : Fin n, site u = e.1 ∧ site v = e.2 := by
    have he' := (Finset.mem_filter.mp he).1
    obtain ⟨f,hf,hfe⟩ := Finset.mem_biUnion.mp he'
    obtain ⟨_,_,_,_,hf1,hf2,_,_⟩ := f.positive_edge_side hnoThree e hfe
    have hinner := (Finset.mem_filter.mp hf).2
    obtain ⟨u,hu⟩ := hcover e.1 (hinner e.1 hf1)
    obtain ⟨v,hv⟩ := hcover e.2 (hinner e.2 hf2)
    exact ⟨u,v,hu,hv⟩
  have hrotate2 (i : Fin n) : i ≠ finRotate n (finRotate n i) := by
    rcases hn with rfl | rfl <;> fin_cases i <;> decide +kernel
  rcases hring with hring | hring
  · left
    ext e
    constructor
    · intro he
      obtain ⟨u,v,hu,hv⟩ := hsites e he
      have he' : (site u,site v) ∈ E := by simpa [hu,hv] using he
      have hc := hring u v
      rw [hforward u v he'] at hc
      have hnxt : v = finRotate n u := by
        by_contra hnxt
        simp only [hnxt, ite_false] at hc
        split_ifs at hc; norm_num at hc
      apply Finset.mem_image.mpr
      refine ⟨u,Finset.mem_univ _,?_⟩
      apply Prod.ext
      · exact hu
      · rw [←hnxt]
        exact hv
    · intro he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      apply hback
      simpa using hring i (finRotate n i)
  · right
    ext e
    constructor
    · intro he
      obtain ⟨u,v,hu,hv⟩ := hsites e he
      have he' : (site u,site v) ∈ E := by simpa [hu,hv] using he
      have hc := hring u v
      rw [hforward u v he'] at hc
      have hnxt : u = finRotate n v := by
        by_contra hnxt
        simp only [hnxt, ite_false] at hc
        split_ifs at hc; norm_num at hc
      apply Finset.mem_image.mpr
      refine ⟨v,Finset.mem_univ _,?_⟩
      apply Prod.ext
      · rw [←hnxt]
        exact hu
      · exact hv
    · intro he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      apply hback
      have hc := hring (finRotate n i) i
      simp only [hrotate2 i, ite_false] at hc
      change boundaryCoefficient slots state (finRotate n i) i = 1 at hc
      exact hc

/-- Once the real boundary is the selected site ring, its winding is
nonzero in that same direction. -/
theorem twoCore_ring_winding_from_coefficients (ρ : ℝ) (s : TwoCoreInput ρ)
    (n t : ℕ) (hn : n = s.I) (hn45 : n = 4 ∨ n = 5)
    (slots : Fin t → Triangle n)
    (hslots : ∀ f : Finset (Fin n), f.card = 3 → ∃! j, vertices (slots j) = f)
    (hframes : ∀ (j : Fin t) (p q r u v : Fin n), frameEdgeMatch (slots j) p q r u v)
    (hring : coreFanRingCoefficients slots
      (actualInnerFaceState s.centers (twoCoreInnerSite ρ s n hn) slots)) :
    let site := twoCoreInnerSite ρ s n hn
    let E := actualDirectedBoundary (innerVoronoiFaces s.centers)
    (E = Finset.univ.image (fun i : Fin n => (site i,site (finRotate n i))) ∧
      (∑ i : Fin n, signedIncrement (s.centers (site i))
        (s.centers (site (finRotate n i)))) ≠ 0) ∨
    (E = Finset.univ.image (fun i : Fin n => (site (finRotate n i),site i)) ∧
      (∑ i : Fin n, signedIncrement (s.centers (site (finRotate n i)))
        (s.centers (site i))) ≠ 0) := by
  let site := twoCoreInnerSite ρ s n hn
  let E := actualDirectedBoundary (innerVoronoiFaces s.centers)
  have hsite := twoCoreInnerSite_injective ρ s n hn
  have hcover := twoCoreInnerSite_covers ρ s n hn
  have he := actualInner_boundary_eq_core_ring s.general_position.distinct
    s.general_position.no_three s.general_position.no_four s.general_position.no_boundary_triple
    site hsite hcover slots hslots hframes hn45 hring
  have hsum := twoCore_inner_boundary_angle_nonzero ρ s
  change (∑ e ∈ E, boundaryAngleWeight s.centers e) ≠ 0 at hsum
  have hsmall : 3*ρ < 1 := by
    have hr := twoCore_radius_le_sharp ρ s
    nlinarith
  rcases he with hf | hr
  · left
    change E = Finset.univ.image (fun i : Fin n => (site i,site (finRotate n i))) at hf
    refine ⟨hf,?_⟩
    have hmap : Function.Injective (fun i : Fin n => (site i,site (finRotate n i))) := by
      intro i j h
      exact hsite (congrArg Prod.fst h)
    have hweight : (∑ e ∈ E, boundaryAngleWeight s.centers e) =
        ∑ i : Fin n, signedIncrement (s.centers (site i))
          (s.centers (site (finRotate n i))) := by
      rw [hf, Finset.sum_image hmap.injOn]
      apply Finset.sum_congr rfl
      intro i _
      have hi : (site i,site (finRotate n i)) ∈ E := by
        rw [hf]
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      exact (inner_boundary_angle_and_segment s.cover s.general_position.distinct s.normalized
        s.general_position.no_three s.general_position.no_four s.general_position.no_boundary_triple
        hsmall _ hi).1
    rw [hweight] at hsum
    exact hsum
  · right
    change E = Finset.univ.image (fun i : Fin n => (site (finRotate n i),site i)) at hr
    refine ⟨hr,?_⟩
    have hmap : Function.Injective (fun i : Fin n => (site (finRotate n i),site i)) := by
      intro i j h
      exact hsite (congrArg Prod.snd h)
    have hweight : (∑ e ∈ E, boundaryAngleWeight s.centers e) =
        ∑ i : Fin n, signedIncrement (s.centers (site (finRotate n i)))
          (s.centers (site i)) := by
      rw [hr, Finset.sum_image hmap.injOn]
      apply Finset.sum_congr rfl
      intro i _
      have hi : (site (finRotate n i),site i) ∈ E := by
        rw [hr]
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      exact (inner_boundary_angle_and_segment s.cover s.general_position.distinct s.normalized
        s.general_position.no_three s.general_position.no_four s.general_position.no_boundary_triple
        hsmall _ hi).1
    rw [hweight] at hsum
    exact hsum

theorem twoCore_actual_core_ring_winding (ρ : ℝ) (s : TwoCoreInput ρ) :
    ∃ (n : ℕ) (hn : n = s.I),
      let site := twoCoreInnerSite ρ s n hn
      let E := actualDirectedBoundary (innerVoronoiFaces s.centers)
      (E = Finset.univ.image (fun i : Fin n => (site i,site (finRotate n i))) ∧
        (∑ i : Fin n, signedIncrement (s.centers (site i))
          (s.centers (site (finRotate n i)))) ≠ 0) ∨
      (E = Finset.univ.image (fun i : Fin n => (site (finRotate n i),site i)) ∧
        (∑ i : Fin n, signedIncrement (s.centers (site (finRotate n i)))
          (s.centers (site i))) ≠ 0) := by
  rcases s.counts with h | h
  · have hn : 5 = s.I := h.2.symm
    exact ⟨5,hn,twoCore_ring_winding_from_coefficients ρ s 5 10 hn (Or.inr rfl)
      triangles5 triangles5_slots triangles5_frame_edge_match (twoCore_actualState5_ring ρ s hn)⟩
  · have hn : 4 = s.I := h.2.symm
    exact ⟨4,hn,twoCore_ring_winding_from_coefficients ρ s 4 4 hn (Or.inl rfl)
      triangles4 triangles4_slots triangles4_frame_edge_match (twoCore_actualState4_ring ρ s hn)⟩

end
end DiskCovering.N16.Lower.Classification
