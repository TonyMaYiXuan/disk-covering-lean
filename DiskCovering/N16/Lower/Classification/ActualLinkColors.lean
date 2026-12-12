module

public import DiskCovering.Geometry.FiniteComplex.FiniteLinkFaces
public import DiskCovering.N16.Lower.Classification.ActualLinkDegrees

@[expose] public section

/-! Propagation of labels through actual incident Voronoi faces. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular)

open DiskCovering.N16.Root

open Geometry.FiniteComplex.FiniteLinkEuler
open scoped Classical

noncomputable section

/-- If incident faces agree whenever they share a site edge at v, then all
actual faces incident with v have the same label.  The connectivity used here
is the already proved actual neighbor link, not an added link axiom. -/
theorem CyclicBoundaryOwnerWalk.actualFace_labels_at_vertex
    {m : ℕ} {r : ℝ} {centers : Fin m → Point} {A : Type*}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (label : VoronoiFace centers → A) (v : Fin m)
    (hglue : ∀ a (f g : VoronoiFace centers),
      (actualLinkSkeleton centers).Adj v a →
      v ∈ f.val → a ∈ f.val → v ∈ g.val → a ∈ g.val → label f = label g) :
    ∀ f g : VoronoiFace centers, v ∈ f.val → v ∈ g.val → label f = label g := by
  classical
  let G := actualLinkSkeleton centers
  let tri : VoronoiFace centers → Triangle (Fin m) := fun f => f.linkTriangle
  let L := activeLinkGraph tri G v
  have hconn : L.Connected := model.actualLink_active_connected hnoThree hnoFour hnoBoundary v
  have hex (a : {x // G.Adj v x}) : ∃ f : VoronoiFace centers,
      v ∈ f.val ∧ a.val ∈ f.val := by
    obtain ⟨f,hv,ha⟩ := model.actualLink_edge_has_face hnoThree hnoFour hnoBoundary v a.val a.property
    refine ⟨f,?_,?_⟩
    · simpa only [f.linkTriangle_vertices] using hv
    · simpa only [f.linkTriangle_vertices] using ha
  let chosen (a : {x // G.Adj v x}) := Classical.choose (hex a)
  let nodeLabel (a : {x // G.Adj v x}) := label (chosen a)
  have hchoice (a : {x // G.Adj v x}) (f : VoronoiFace centers)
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

end
end DiskCovering.N16.Lower.Classification
