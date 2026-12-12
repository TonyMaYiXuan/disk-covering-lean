module

public import DiskCovering.N17.Lower.Classification.FiniteComplex
public import DiskCovering.N17.Lower.Classification.SupportedCycle
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkFaces

@[expose] public section

/-! The unique filling of an inner edge cycle contains only inner faces.
The proof propagates the actual F₂ coefficients through the connected
neighbor link at each outer owner and reads zero at a real boundary edge.
-/

namespace DiskCovering.N17.Lower.Classification.PreparedCover
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi
open Geometry.FiniteComplex.FiniteLinkEuler
open Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical

noncomputable section

variable {ρ : ℝ}

theorem active_link_connected (G : PreparedCover ρ) (v : Fin 17) :
    (activeLinkGraph (fun f : G.Face => f.linkTriangle)
      (actualLinkSkeleton G.centers) v).Connected := by
  have hconnected : (actualLinkSkeleton G.centers).Preconnected := by
    intro a b
    rw [SimpleGraph.reachable_iff_reflTransGen]
    exact G.graph_connected a b
  apply activeLinkGraph_connected _ _
    (fun f => f.linkTriangle_valid G.normalized.no_three_collinear) v
  · exact hconnected.exists_adj_of_nontrivial v
  · exact fun a b ha hb => G.neighbor_link_connected v a b ha hb

/-- If incident faces agree whenever they share a site edge at v, then all
actual faces incident with v have the same label.  The connectivity used here
is the already proved actual neighbor link, not an added link axiom. -/
theorem actualFace_labels_at_vertex
    {ρ : ℝ} {A : Type*} (P : PreparedCover ρ)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (P.centers i) (P.centers j) (P.centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (P.centers i) (P.centers j) (P.centers k) (P.centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (P.centers i) (P.centers j) (P.centers k))
    (label : VoronoiFace P.centers → A) (v : Fin 17)
    (hglue : ∀ a (f g : VoronoiFace P.centers),
      (actualLinkSkeleton P.centers).Adj v a →
      v ∈ f.val → a ∈ f.val → v ∈ g.val → a ∈ g.val → label f = label g) :
    ∀ f g : VoronoiFace P.centers, v ∈ f.val → v ∈ g.val → label f = label g := by
  classical
  let G := actualLinkSkeleton P.centers
  let tri : VoronoiFace P.centers → Triangle (Fin 17) := fun f => f.linkTriangle
  let L := activeLinkGraph tri G v
  have hconn : L.Connected := P.active_link_connected v
  have hex (a : {x // G.Adj v x}) : ∃ f : VoronoiFace P.centers,
      v ∈ f.val ∧ a.val ∈ f.val := by
    obtain ⟨f,hv,ha⟩ := P.actualLink_edge_has_face hnoThree hnoFour hnoBoundary v a.val a.property
    refine ⟨f,?_,?_⟩
    · simpa only [f.linkTriangle_vertices] using hv
    · simpa only [f.linkTriangle_vertices] using ha
  let chosen (a : {x // G.Adj v x}) := Classical.choose (hex a)
  let nodeLabel (a : {x // G.Adj v x}) := label (chosen a)
  have hchoice (a : {x // G.Adj v x}) (f : VoronoiFace P.centers)
      (hvf : v ∈ f.val) (haf : a.val ∈ f.val) : label f = nodeLabel a := by
    have hc := Classical.choose_spec (hex a)
    exact hglue a.val f (chosen a) a.property hvf haf hc.1 hc.2
  have hstep (a b : {x // G.Adj v x}) (hab : L.Adj a b) : nodeLabel a = nodeLabel b := by
    change (triangleLinkGraph tri v).Adj a.val b.val at hab
    obtain ⟨_,_,_,f,hv,ha,hb⟩ := hab
    have hv' : v ∈ f.val := by simpa only [tri, f.linkTriangle_vertices] using hv
    have ha' : a.val ∈ f.val := by simpa only [tri, f.linkTriangle_vertices] using ha
    have hb' : b.val ∈ f.val := by simpa only [tri, f.linkTriangle_vertices] using hb
    exact (hchoice a f hv' ha').symm.trans (hchoice b f hv' hb')
  have hall (a b : {x // G.Adj v x}) : nodeLabel a = nodeLabel b := by
    obtain ⟨p⟩ := hconn a b
    induction p with
    | nil => rfl
    | cons h p ih => exact (hstep _ _ h).trans ih
  intro f g hvf hvg
  have hf : v ∈ f.linkTriangle.vertices := by simpa only [f.linkTriangle_vertices] using hvf
  have hg : v ∈ g.linkTriangle.vertices := by simpa only [g.linkTriangle_vertices] using hvg
  obtain ⟨a,b,_,hva,_,hft⟩ := f.linkTriangle.exists_other_two G (f.linkTriangle_valid hnoThree) v hf
  obtain ⟨c,d,_,hvc,_,hgt⟩ := g.linkTriangle.exists_other_two G (g.linkTriangle_valid hnoThree) v hg
  let a' : {x // G.Adj v x} := ⟨a,hva⟩
  let c' : {x // G.Adj v x} := ⟨c,hvc⟩
  have haf : a ∈ f.val := by
    rw [← f.linkTriangle_vertices, hft]
    simp
  have hcg : c ∈ g.val := by
    rw [← g.linkTriangle_vertices, hgt]
    simp
  exact (hchoice a' f hvf haf).trans ((hall a' c').trans (hchoice c' g hvg hcg).symm)

/-- The exact one/two-face incidence count for an original edge subtype. -/
theorem edge_face_count (G : PreparedCover ρ) (e : ActualEdge G.centers) :
    (Finset.univ.filter (fun f : G.Face => e.val ∈ f.linkTriangle.edges)).card =
      if e.val.toFinset ∈ G.boundaryEdges then 1 else 2 := by
  have h := G.actualLink_pair_incidence G.normalized.no_three_collinear
    G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter
    (actualEdgeSrc e) (actualEdgeDst e) (actualEdge_adj e)
  have heq : ({actualEdgeSrc e,actualEdgeDst e} : Finset (Fin 17)) = e.val.toFinset := by
    rw [← Sym2.toFinset_mk_eq, actualEdge_endpoints]
  simpa only [actualEdge_endpoints,heq] using h

/-- A chain vanishing on every edge through a site has constant face
coefficients throughout that site's actual incident star. -/
theorem filling_constant_at_site (G : PreparedCover ρ)
    (c : G.Face → ZMod 2) (z : ActualEdge G.centers → ZMod 2)
    (hfill : (∑ f, c f • actualEdgeFaceBoundary f) = z)
    (v : Fin 17) (hz : ∀ e : ActualEdge G.centers, v ∈ e.val → z e = 0) :
    ∀ f g : G.Face, v ∈ f.val → v ∈ g.val → c f = c g := by
  apply G.actualFace_labels_at_vertex G.normalized.no_three_collinear
    G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter c v
  intro a f g hadj hvf haf hvg hag
  let e : ActualEdge G.centers := ⟨s(v,a), by
    simpa only [SimpleGraph.mem_edgeSet] using hadj⟩
  have hf : e.val ∈ f.linkTriangle.edges :=
    (f.linkTriangle_edge v a).mpr ⟨hadj.ne,hvf,haf⟩
  have hg : e.val ∈ g.linkTriangle.edges :=
    (g.linkTriangle_edge v a).mpr ⟨hadj.ne,hvg,hag⟩
  have hcount := G.edge_face_count e
  by_cases hb : e.val.toFinset ∈ G.boundaryEdges
  · have hone : (Finset.univ.filter (fun q : G.Face =>
        e.val ∈ q.linkTriangle.edges)).card = 1 := by simpa [hb] using hcount
    have hf0 := actualFace_coeff_on_oneface_edge c z hfill e hone f hf
    have hg0 := actualFace_coeff_on_oneface_edge c z hfill e hone g hg
    exact hf0.trans hg0.symm
  · have htwo : (Finset.univ.filter (fun q : G.Face =>
        e.val ∈ q.linkTriangle.edges)).card = 2 := by simpa [hb] using hcount
    exact actualFace_coeff_agree_on_twoface_edge c z hfill e htwo
      (hz e (by simp [e])) f g hf hg

def InnerEdge (G : PreparedCover ρ) (e : ActualEdge G.centers) : Prop :=
  G.InnerSite (actualEdgeSrc e) ∧ G.InnerSite (actualEdgeDst e)

theorem innerEdge_vertex (G : PreparedCover ρ) (e : ActualEdge G.centers)
    (he : G.InnerEdge e) (v : Fin 17) (hv : v ∈ e.val) : G.InnerSite v := by
  rcases (actualEdge_mem e v).mpr hv with rfl | rfl
  · exact he.1
  · exact he.2

/-- No coefficient on a face touching an actual outer owner can occur in
an inner-only chain filling.  This is a statement about the original
faces, not a fresh abstract filling. -/
theorem filling_zero_at_outer (G : PreparedCover ρ)
    (c : G.Face → ZMod 2) (z : ActualEdge G.centers → ZMod 2)
    (hfill : (∑ f, c f • actualEdgeFaceBoundary f) = z)
    (hz : ∀ e, ¬ G.InnerEdge e → z e = 0)
    (o : Fin G.boundary.count) (f : G.Face)
    (hof : G.boundary.owner o ∈ f.val) : c f = 0 := by
  let b := G.boundary.owner o
  let a := G.boundary.owner (G.next o)
  let e : ActualEdge G.centers := ⟨s(b,a), by
    simpa only [SimpleGraph.mem_edgeSet] using G.boundary_step_adj o⟩
  have hb : ¬ G.InnerSite b := by
    have hmem := (G.boundary.owner_range b).mpr ⟨o,rfl⟩
    simpa only [InnerSite,not_not] using hmem
  have hzero : ∀ q : ActualEdge G.centers, b ∈ q.val → z q = 0 := by
    intro q hq
    exact hz q (fun h => hb (G.innerEdge_vertex q h b hq))
  have heBoundary : e.val.toFinset ∈ G.boundaryEdges := by
    change (s(b,a)).toFinset ∈ G.boundaryEdges
    rw [Sym2.toFinset_mk_eq]
    exact Finset.mem_image.mpr ⟨o,Finset.mem_univ _,rfl⟩
  let f₀ := G.actualLink_boundaryFace G.normalized.no_three_collinear
    G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter o
  have hf₀ : e.val ∈ f₀.linkTriangle.edges :=
    G.actualLink_boundaryFace_incident G.normalized.no_three_collinear
      G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter o
  have hbf₀ : b ∈ f₀.val := ((f₀.linkTriangle_edge b a).mp hf₀).2.1
  have hone : (Finset.univ.filter (fun q : G.Face =>
      e.val ∈ q.linkTriangle.edges)).card = 1 := by
    simpa only [heBoundary,ite_true] using G.edge_face_count e
  have hc₀ : c f₀ = 0 :=
    (actualFace_coeff_on_oneface_edge c z hfill e hone f₀ hf₀).trans
      (hzero e (by simp [e]))
  exact (G.filling_constant_at_site c z hfill b hzero f f₀ hof hbf₀).trans hc₀

theorem filling_supported_on_inner_faces (G : PreparedCover ρ)
    (c : G.Face → ZMod 2) (z : ActualEdge G.centers → ZMod 2)
    (hfill : (∑ f, c f • actualEdgeFaceBoundary f) = z)
    (hz : ∀ e, ¬ G.InnerEdge e → z e = 0) :
    ∀ f, f ∉ innerVoronoiFaces G.centers → c f = 0 := by
  intro f hf
  have hnot : ¬ ∀ i ∈ f.val, G.InnerSite i := by rwa [← G.inner_face_iff f]
  push Not at hnot
  obtain ⟨i,hif,hi⟩ := hnot
  have hi' : i ∈ unitBoundaryCells G.centers := by
    simpa only [InnerSite,not_not] using hi
  obtain ⟨o,ho⟩ := (G.boundary.owner_range i).mp hi'
  exact G.filling_zero_at_outer c z hfill hz o f (by simpa only [ho] using hif)

/-- Every actual inner-only even edge chain has one and only one filling;
all non-III coefficients of that same filling are proved to be zero. -/
theorem inner_cycle_filling (G : PreparedCover ρ) (z : ActualEdge G.centers → ZMod 2)
    (hcycle : (incidence (@actualEdgeSrc 17 G.centers)
      (@actualEdgeDst 17 G.centers)).mulVecLin z = 0)
    (hsupport : ∀ e, ¬ G.InnerEdge e → z e = 0) :
    ∃! c : G.Face → ZMod 2,
      (∑ f, c f • actualEdgeFaceBoundary f) = z ∧
      ∀ f, f ∉ innerVoronoiFaces G.centers → c f = 0 := by
  obtain ⟨c,hc,hunique⟩ := G.cycle_filling z hcycle
  refine ⟨c,⟨hc,G.filling_supported_on_inner_faces c z hc hsupport⟩,?_⟩
  intro d hd
  exact hunique d hd.1

end
end DiskCovering.N17.Lower.Classification.PreparedCover
