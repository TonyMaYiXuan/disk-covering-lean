module

public import DiskCovering.Geometry.UnitDiskVoronoi.FiniteComplex

public import DiskCovering.Geometry.FiniteComplex.FiniteLink
public import DiskCovering.N20.Lower.Classification.SupportedCycle.FreeEdges

@[expose] public section

/-! Finite-link incidence on the actual case-20 Voronoi complex. -/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve)
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteLinkEuler
noncomputable section

def actualLinkSkeleton {m : ℕ} (centers : Fin m → Point) : SimpleGraph (Fin m) where
  Adj := voronoiDualGraph centers
  symm := ⟨fun _ _ => voronoiDualGraph_symmetric centers⟩
  loopless := ⟨voronoiDualGraph_irrefl centers⟩

def ActualFace.linkTriangle {m : ℕ} {centers : Fin m → Point}
    (f : ActualFace centers) : Triangle (Fin m) :=
  ⟨f.labels 0, f.labels 1, f.labels 2⟩

theorem sym2SiteSet_injective {m : ℕ} :
    Function.Injective (Sym2.toFinset : Sym2 (Fin m) → Finset (Fin m)) :=
  @Geometry.UnitDiskVoronoi.sym2SiteSet_injective m

theorem ActualFace.linkTriangle_vertices {m : ℕ} {centers : Fin m → Point}
    (f : ActualFace centers) : f.linkTriangle.vertices = f.val :=
  @Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle_vertices m centers f

theorem ActualFace.linkTriangle_valid {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : ActualFace centers) : f.linkTriangle.Valid (actualLinkSkeleton centers) :=
  @Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle_valid m centers hnoThree f

/-- Each generic unordered edge is exactly the same pair of actual sites. -/
theorem ActualFace.linkTriangle_edge {m : ℕ} {centers : Fin m → Point}
    (f : ActualFace centers) (i j : Fin m) :
    s(i,j) ∈ f.linkTriangle.edges ↔ i ≠ j ∧ i ∈ f.val ∧ j ∈ f.val :=
  @Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle_edge m centers f i j

/-- The free edge selected for every nonempty generic face family is the
same actual site pair supplied by the existing Voronoi theorem. -/
theorem actualLink_faces_free {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (ActualFace centers)) (hne : faces.Nonempty) :
    ∃ e, (faces.filter (fun f => e ∈ f.linkTriangle.edges)).card = 1 :=
  @Geometry.UnitDiskVoronoi.actualLink_faces_free m centers hinj hnoThree hnoFour hnoBoundary faces hne

/-- Two different actual Voronoi faces cannot share two distinct edges. -/
theorem actualLink_unique_face_of_two_edges {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f g : ActualFace centers) (e d : Sym2 (Fin m)) (hfg : f ≠ g) (hed : e ≠ d)
    (hfe : e ∈ f.linkTriangle.edges) (hge : e ∈ g.linkTriangle.edges)
    (hfd : d ∈ f.linkTriangle.edges) (hgd : d ∈ g.linkTriangle.edges) : False :=
  @Geometry.UnitDiskVoronoi.actualLink_unique_face_of_two_edges m centers hnoThree f g e d hfg hed hfe
    hge hfd hgd

/-- A real triangular face contributes either zero or exactly two edges at
a chosen actual site. -/
theorem ActualFace.local_edge_card {m : ℕ} {centers : Fin m → Point}
    (f : ActualFace centers) (v : Fin m) :
    (Finset.univ.filter (fun e : Sym2 (Fin m) => v ∈ e ∧ e ∈ f.linkTriangle.edges)).card = 0 ∨
      (Finset.univ.filter (fun e : Sym2 (Fin m) => v ∈ e ∧ e ∈ f.linkTriangle.edges)).card = 2 :=
  @Geometry.UnitDiskVoronoi.VoronoiFace.local_edge_card m centers f v

/-- Filtering the generic real-face subtype by an unordered site pair has
the same cardinality as the pre-existing actual Voronoi pair-face table. -/
theorem actualLink_pair_faces_card {m : ℕ} (centers : Fin m → Point)
    (i j : Fin m) (hij : i ≠ j) :
    (Finset.univ.filter (fun f : ActualFace centers => s(i,j) ∈ f.linkTriangle.edges)).card =
      (voronoiPairFaces centers i j).card :=
  @Geometry.UnitDiskVoronoi.actualLink_pair_faces_card m centers i j hij

end
end DiskCovering.N20.Lower.Classification.SupportedCycle
