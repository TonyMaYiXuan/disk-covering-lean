module

public import DiskCovering.Geometry.FiniteComplex.FiniteLink
public import DiskCovering.Geometry.UnitDiskVoronoi.Graph
public import DiskCovering.Geometry.UnitDiskVoronoi.Orientation
public import DiskCovering.Geometry.UnitDiskVoronoi.Euler

@[expose] public section

/-! Finite triangles and the actual clipped Voronoi complex.

The vertex, edge, and face types retain the original site labels.  The
free-edge and incidence conversions below require no particular disk count,
no boundary traversal, and no symmetry.  Their proofs factor the generic
portion of the earlier finite-link implementation.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve)

open FiniteComplex.FiniteLinkEuler

noncomputable section

def actualLinkSkeleton {m : ℕ} (centers : Fin m → Point) : SimpleGraph (Fin m) where
  Adj := voronoiDualGraph centers
  symm := ⟨fun _ _ h => voronoiDualGraph_symmetric centers h⟩
  loopless := ⟨voronoiDualGraph_irrefl centers⟩

def VoronoiFace.linkTriangle {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) : Triangle (Fin m) :=
  ⟨f.labels 0, f.labels 1, f.labels 2⟩

theorem sym2SiteSet_injective {m : ℕ} :
    Function.Injective (Sym2.toFinset : Sym2 (Fin m) → Finset (Fin m)) := by
  intro e d heq
  apply Sym2.ext
  intro i
  simpa using (Finset.ext_iff.mp heq i)

theorem VoronoiFace.linkTriangle_vertices {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) : f.linkTriangle.vertices = f.val := by
  ext i
  simp [linkTriangle, FiniteComplex.FiniteLinkEuler.Triangle.vertices, f.mem_iff_labels]

theorem VoronoiFace.linkTriangle_valid {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : VoronoiFace centers) : f.linkTriangle.Valid (actualLinkSkeleton centers) := by
  exact ⟨f.edge_is_voronoi_adjacent hnoThree 0 1 (by decide),
    f.edge_is_voronoi_adjacent hnoThree 1 2 (by decide),
    f.edge_is_voronoi_adjacent hnoThree 2 0 (by decide)⟩

/-- Each generic unordered edge is exactly the same pair of actual sites. -/
theorem VoronoiFace.linkTriangle_edge {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) (i j : Fin m) :
    s(i,j) ∈ f.linkTriangle.edges ↔ i ≠ j ∧ i ∈ f.val ∧ j ∈ f.val := by
  have h01 : f.labels 0 ≠ f.labels 1 := f.labels.injective.ne (by decide)
  have h02 : f.labels 0 ≠ f.labels 2 := f.labels.injective.ne (by decide)
  have h12 : f.labels 1 ≠ f.labels 2 := f.labels.injective.ne (by decide)
  simp only [linkTriangle, FiniteComplex.FiniteLinkEuler.Triangle.edges, Finset.mem_insert, Finset.mem_singleton,
    Sym2.eq_iff, f.mem_iff_labels]
  aesop

/-- The free edge selected for every nonempty generic face family is the
same actual site pair supplied by the existing Voronoi theorem. -/
theorem actualLink_faces_free {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (VoronoiFace centers)) (hne : faces.Nonempty) :
    ∃ e, (faces.filter (fun f => e ∈ f.linkTriangle.edges)).card = 1 := by
  classical
  obtain ⟨i, j, hij, hcard⟩ := actual_faces_have_free_edge
    hinj hnoThree hnoFour hnoBoundary faces hne
  refine ⟨s(i,j), ?_⟩
  have heq : faces.filter (fun f => s(i,j) ∈ f.linkTriangle.edges) =
      faces.filter (fun f => i ∈ f.val ∧ j ∈ f.val) := by
    ext f
    simp only [Finset.mem_filter, VoronoiFace.linkTriangle_edge]
    constructor
    · rintro ⟨hf,_,hi,hj⟩
      exact ⟨hf,hi,hj⟩
    · rintro ⟨hf,hi,hj⟩
      exact ⟨hf,hij,hi,hj⟩
  rw [heq]
  exact hcard

/-- Two different actual Voronoi faces cannot share two distinct edges. -/
theorem actualLink_unique_face_of_two_edges {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f g : VoronoiFace centers) (e d : Sym2 (Fin m)) (hfg : f ≠ g) (hed : e ≠ d)
    (hfe : e ∈ f.linkTriangle.edges) (hge : e ∈ g.linkTriangle.edges)
    (hfd : d ∈ f.linkTriangle.edges) (hgd : d ∈ g.linkTriangle.edges) : False := by
  have hsites := f.linkTriangle.eq_vertices_of_two_shared_edges
    (actualLinkSkeleton centers) g.linkTriangle (f.linkTriangle_valid hnoThree)
    (g.linkTriangle_valid hnoThree) hed hfe hge hfd hgd
  rw [f.linkTriangle_vertices, g.linkTriangle_vertices] at hsites
  exact hfg (Subtype.ext hsites)

/-- A real triangular face contributes either zero or exactly two edges at
a chosen actual site. -/
theorem VoronoiFace.local_edge_card {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) (v : Fin m) :
    (Finset.univ.filter (fun e : Sym2 (Fin m) => v ∈ e ∧ e ∈ f.linkTriangle.edges)).card = 0 ∨
      (Finset.univ.filter (fun e : Sym2 (Fin m) => v ∈ e ∧ e ∈ f.linkTriangle.edges)).card = 2 := by
  classical
  have heq : (Finset.univ.filter (fun e : Sym2 (Fin m) => v ∈ e ∧ e ∈ f.linkTriangle.edges)) =
      f.linkTriangle.edges.filter (fun e => v ∈ e) := by
    ext e
    simp [and_comm]
  rw [heq]
  by_cases hv : v ∈ f.val
  · have h01 : f.labels 0 ≠ f.labels 1 := f.labels.injective.ne (by decide)
    have h02 : f.labels 0 ≠ f.labels 2 := f.labels.injective.ne (by decide)
    have h12 : f.labels 1 ≠ f.labels 2 := f.labels.injective.ne (by decide)
    rcases (f.mem_iff_labels v).mp hv with rfl | rfl | rfl
    all_goals right
    all_goals simp [linkTriangle, FiniteComplex.FiniteLinkEuler.Triangle.edges, Finset.filter_insert,
      Finset.filter_singleton, Sym2.mem_iff, 
      h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12]
  · left
    apply Finset.card_eq_zero.mpr
    ext e
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro he hv_e
    apply hv
    rw [← f.linkTriangle_vertices]
    exact f.linkTriangle.edge_endpoint_mem he hv_e

/-- Filtering the generic real-face subtype by an unordered site pair has
the same cardinality as the pre-existing actual Voronoi pair-face table. -/
theorem actualLink_pair_faces_card {m : ℕ} (centers : Fin m → Point)
    (i j : Fin m) (hij : i ≠ j) :
    (Finset.univ.filter (fun f : VoronoiFace centers => s(i,j) ∈ f.linkTriangle.edges)).card =
      (voronoiPairFaces centers i j).card := by
  classical
  let S : Finset (VoronoiFace centers) :=
    Finset.univ.filter (fun f => s(i,j) ∈ f.linkTriangle.edges)
  have himage : S.image Subtype.val = voronoiPairFaces centers i j := by
    ext s
    constructor
    · intro hs
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hs
      have hpair := (VoronoiFace.linkTriangle_edge f i j).mp (Finset.mem_filter.mp hf).2
      change f.val ∈ (voronoiFaces centers).filter (fun s => i ∈ s ∧ j ∈ s)
      exact Finset.mem_filter.mpr ⟨f.property, hpair.2⟩
    · intro hs
      change s ∈ (voronoiFaces centers).filter (fun s => i ∈ s ∧ j ∈ s) at hs
      have hs' := Finset.mem_filter.mp hs
      let f : VoronoiFace centers := ⟨s, hs'.1⟩
      refine Finset.mem_image.mpr ⟨f, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (f.linkTriangle_edge i j).mpr
        ⟨hij, hs'.2.1, hs'.2.2⟩⟩
  have hcard := Finset.card_image_of_injective S (@Subtype.val_injective _ _)
  rw [himage] at hcard
  exact hcard.symm


/-- The generic graph's unordered-edge count is the existing actual Voronoi
edge count; converting a pair to a finite set is injective. -/
theorem actualLink_skeleton_edge_card {m : ℕ} (centers : Fin m → Point) :
    Nat.card (actualLinkSkeleton centers).edgeSet = (voronoiEdges centers).card := by
  classical
  have hinj := sym2SiteSet_injective (m := m)
  have himg : (actualLinkSkeleton centers).edgeFinset.image Sym2.toFinset =
      voronoiEdges centers := by
    ext s
    constructor
    · intro hs
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨i, j⟩ := e
      have hadj : voronoiDualGraph centers i j := SimpleGraph.mem_edgeFinset.mp he
      simpa [Sym2.toFinset_mk_eq] using (pair_mem_voronoiEdges_iff centers i j).mpr hadj
    · intro hs
      have hcard := ((mem_voronoiEdges_iff centers s).mp hs).1
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
      refine Finset.mem_image.mpr ⟨s(i,j), ?_, by simp [Sym2.toFinset_mk_eq]⟩
      apply SimpleGraph.mem_edgeFinset.mpr
      exact (pair_mem_voronoiEdges_iff centers i j).mp hs
  have hcard := Finset.card_image_of_injective (actualLinkSkeleton centers).edgeFinset hinj
  rw [himg] at hcard
  calc
    Nat.card (actualLinkSkeleton centers).edgeSet =
        (actualLinkSkeleton centers).edgeFinset.card := by
          simp [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
    _ = (voronoiEdges centers).card := hcard.symm

theorem actualLink_face_card {m : ℕ} (centers : Fin m → Point) :
    Fintype.card (VoronoiFace centers) = (voronoiFaces centers).card := by
  classical
  simp [VoronoiFace]


end
end DiskCovering.Geometry.UnitDiskVoronoi
