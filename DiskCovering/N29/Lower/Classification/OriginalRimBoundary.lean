module

public import DiskCovering.N29.Lower.Classification.OriginalRimTrace

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (InTriangle blend cross)
open Geometry.Rod (orient orient_cyclic orient_first orient_second triangle_of_halfplanes)
open Geometry.UnitDiskVoronoi (VoronoiCell)
open Set Topology Geometry.Basic.PlaneTriangleTopology Geometry.Rod.AngularHolonomy Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section

private theorem edge_triangle {n : ℕ} {K : DiagramLabels n} {d : Fin n→Point}
    (a : Orientation K) (H : GeometricDisk d a) (f : ↥K.1) {e : Fin n × Fin n}
    (he : e∈tripleEdges (a.val f)) : ∃ k,0<orient (d e.1) (d e.2) (d k) ∧
      triangle (d e.1) (d e.2) (d k)=physicalTriangle d (a.val f) := by
  have h := H.positive f
  let v := a.val f
  change 0<orient (d v.1) (d v.2.1) (d v.2.2) at h
  change e∈({(v.1,v.2.1),(v.2.1,v.2.2),(v.2.2,v.1)}:Finset (Fin n × Fin n)) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact ⟨_,h,rfl⟩
  · refine ⟨v.1,?_,?_⟩
    · rw [←orient_cyclic (d v.1) (d v.2.1) (d v.2.2)]; exact h
    · ext p; exact Geometry.Rod.MeshCertificate.triangle_cycle.symm
  · refine ⟨v.2.1,?_,?_⟩
    · rw [orient_cyclic (d v.2.2) (d v.1) (d v.2.1)]; exact h
    · ext p; exact (Geometry.Rod.MeshCertificate.triangle_cycle.trans Geometry.Rod.MeshCertificate.triangle_cycle).symm

private theorem ends_mem {n : ℕ} {K : DiagramLabels n} (a : Orientation K)
    (f : ↥K.1) {e : Fin n × Fin n} (he : e∈tripleEdges (a.val f)) :
    e.1≠e.2 ∧ e.1∈f.val ∧ e.2∈f.val := by
  obtain ⟨verts,ab,ac,bc⟩ := a.property.1 f
  let v := a.val f
  change ({v.1,v.2.1,v.2.2}:Finset (Fin n))=f.val at verts
  rw [←verts]
  change e∈({(v.1,v.2.1),(v.2.1,v.2.2),(v.2.2,v.1)}:Finset (Fin n × Fin n)) at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact ⟨ab,by simp,by simp⟩
  · exact ⟨bc,by simp,by simp⟩
  · exact ⟨ac.symm,by simp,by simp⟩

private theorem boundary_of_triangle {n : ℕ} {K : DiagramLabels n} {d : Fin n→Point}
    (a : Orientation K) (H : GeometricDisk d a) (f : ↥K.1) {p : Point}
    (inFace : p∈physicalTriangle d (a.val f)) (outside : p∉strictFace d (a.val f))
    (nonSite : ∀ i,p≠d i) :
    ∃ e∈tripleEdges (a.val f),∃ t∈Ioo (0:ℝ) 1,p=blend t (d e.1) (d e.2) := by
  let v := a.val f
  have area := H.positive f
  have sides := (Geometry.Rod.InTriangle.halfplanes (hp := (show InTriangle (d v.1) (d v.2.1) (d v.2.2) p from inFace))) area
  have zero : ∃ e∈tripleEdges v,orient (d e.1) (d e.2) p=0 := by
    by_cases A : orient (d v.1) (d v.2.1) p=0
    · exact ⟨(v.1,v.2.1),by simp [tripleEdges,toTriangle,directedEdges],A⟩
    by_cases B : orient (d v.2.1) (d v.2.2) p=0
    · exact ⟨(v.2.1,v.2.2),by simp [tripleEdges,toTriangle,directedEdges],B⟩
    by_cases C : orient (d v.2.2) (d v.1) p=0
    · exact ⟨(v.2.2,v.1),by simp [tripleEdges,toTriangle,directedEdges],C⟩
    exact (outside ⟨lt_of_le_of_ne sides.1 (fun h => A h.symm),
      lt_of_le_of_ne sides.2.1 (fun h => B h.symm),
      lt_of_le_of_ne sides.2.2 (fun h => C h.symm)⟩).elim
  obtain ⟨e,he,hz⟩ := zero
  obtain ⟨k,hk,eq⟩ := edge_triangle a H f he
  have onTriangle : p ∈ triangle (d e.1) (d e.2) (d k) := by rw [eq]; exact inFace
  obtain ⟨t,h₀,h₁,pt⟩ := triangle_on_edge hk onTriangle hz (nonSite _) (nonSite _)
  exact ⟨e,he,t,⟨h₀,h₁⟩,pt⟩

/-- A point strictly between two consecutive owner sites belongs to exactly
one original closed triangle. This excludes hiding the owner rim inside the
union after a cocircular specialization. -/
private theorem unique_at_open_rim {M n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    {K : DiagramLabels n} (R : Recurs d mark r K) (L : CappedMinimum M n r d)
    (a : Orientation K) (H : GeometricDisk d a) {e : Fin n×Fin n} (rim : e∈K.2)
    (f : ↥K.1) (fe : e∈tripleEdges (a.val f)) {s : ℝ} (hs : s∈Ioo (0:ℝ) 1)
    {p : Point} (pt : p=blend s (d e.1) (d e.2)) (pf : p∈physicalTriangle d (a.val f))
    (g : ↥K.1) (pg : p∈physicalTriangle d (a.val g)) : g=f := by
  by_contra neq
  obtain ⟨ij,fi,fj⟩ := ends_mem a f fe
  obtain ⟨_,z,hz,hn⟩ := R.face_incidences f.property
  have nonSite (u : Fin n) : p≠d u := by
    intro eq
    exact no_site_in_open_chord (⟨hz,hn _ fi⟩ : VoronoiCell d e.1 z)
      (⟨hz,hn _ fj⟩ : VoronoiCell d e.2 z) (L.distinct.ne ij) hs.1 hs.2 u (eq.symm.trans pt)
  have boundary : p∉strictFace d (a.val g) := by
    intro strict
    obtain ⟨q,hq⟩ := strictTriangle_meets_open (H.positive f)
      (strictTriangle_isOpen (d (a.val g).1) (d (a.val g).2.1) (d (a.val g).2.2)) strict pf
    exact Set.disjoint_left.mp (H.disjoint f g (fun eq => neq eq.symm)) hq.1 hq.2
  obtain ⟨u,gu,t,ht,rep⟩ := boundary_of_triangle a H g pg boundary nonSite
  obtain ⟨kl,gk,gl⟩ := ends_mem a g gu
  have same := R.open_edges_meet L f.property g.property ij kl fi fj gk gl hs ht (pt.symm.trans rep)
  let edge : Finset (Fin n) := {e.1,e.2}
  have fsub : edge⊆f.val := Finset.insert_subset_iff.mpr ⟨fi, Finset.singleton_subset_iff.mpr fj⟩
  have gsub : edge⊆g.val := by
    rw [show edge={u.1,u.2} from same]
    exact Finset.insert_subset_iff.mpr ⟨gk, Finset.singleton_subset_iff.mpr gl⟩
  have count := R.edge_incidence f.property fsub (Finset.card_pair ij)
  rw [ite_eq_left (Finset.mem_image.mpr ⟨e,rim,rfl⟩)] at count
  obtain ⟨h,alone⟩ := Finset.card_eq_one.mp count
  have uniq (v : ↥K.1) (sub : edge⊆v.val) : v.val=h := by
    have mem : v.val∈K.1.filter (fun g => edge⊆g) := Finset.mem_filter.mpr ⟨v.property,sub⟩
    rw [alone] at mem
    exact Finset.mem_singleton.mp mem
  exact neq (Subtype.ext ((uniq g gsub).trans (uniq f fsub).symm))

theorem Recurs.rim_frontier {M n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    {K : DiagramLabels n} (R : Recurs d mark r K) (L : CappedMinimum M n r d)
    (a : Orientation K) (H : GeometricDisk d a) :
    frontier (polygonDomain d K.2)=rimTrace d K.2 := by
  apply Set.Subset.antisymm (H.frontier_subset L.distinct)
  rintro p ⟨e,he,t,ht,rfl⟩
  let D := polygonDomain d K.2
  let line := fun t : ℝ => blend t (d e.1) (d e.2)
  have along : Continuous line := by dsimp only [line]; fun_prop [blend]
  have outer := he
  rw [←a.property.2.2] at outer
  obtain ⟨f,_,fe⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp outer).1
  obtain ⟨k,hk,face⟩ := edge_triangle a H f fe
  have open_rim (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : line s∈frontier D := by
    let p := line s
    have hp : orient (d e.1) (d e.2) p=0 := by dsimp [p,line,orient,cross,Geometry.Basic.vsub,blend]; ring
    have F : p∈physicalTriangle d (a.val f) := by
      rw [←face]
      apply triangle_of_halfplanes hk (le_of_eq hp.symm)
      · rw [show p=blend s (d e.1) (d e.2) from rfl,orient_blend,orient_first,←orient_cyclic (d e.1)]
        nlinarith [mul_pos hs.1 hk]
      · rw [show p=blend s (d e.1) (d e.2) from rfl,orient_blend,orient_second,orient_cyclic (d k)]
        nlinarith [mul_pos (sub_pos.mpr hs.2) hk]
    have mem : p∈D := by
      change p ∈ polygonDomain d K.2
      rw [← H.filling]
      exact mem_iUnion.mpr ⟨f, F⟩
    apply (mem_frontier_iff_notMem_interior mem).mpr
    intro inn
    let T := ⋃ g : {g : ↥K.1 // g≠f},physicalTriangle d (a.val g.val)
    have closed : IsClosed T := isClosed_iUnion_of_finite fun g => triangle_isClosed (H.positive g.val)
    have miss : p∉T := by
      intro hT
      obtain ⟨g,hg⟩ := mem_iUnion.mp hT
      exact g.property (unique_at_open_rim R L a H he f fe hs rfl F g.val hg)
    let W := interior D ∩ Tᶜ
    have op : IsOpen W := isOpen_interior.inter closed.isOpen_compl
    have point : p∈W := ⟨inn,miss⟩
    let away := fun u : ℝ => blend (1+u) p (d k)
    have cont : Continuous away := by dsimp only [away]; fun_prop [blend]
    have zero : away 0=p := by simp [away,blend]
    have top : (0:ℝ)∈closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; simp
    obtain ⟨u,uw,hu⟩ := mem_closure_iff.mp top (away ⁻¹' W) (op.preimage cont) (by change away 0 ∈ W; simpa only [zero] using point)
    have inside : away u∈D := interior_subset uw.1
    have covered : away u ∈ ⋃ g, physicalTriangle d (a.val g) := by
      rw [H.filling]
      exact inside
    obtain ⟨g,hg⟩ := mem_iUnion.mp covered
    have gf : g=f := by
      by_contra ne
      exact uw.2 (mem_iUnion.mpr ⟨⟨g,ne⟩,hg⟩)
    subst g
    have earlier : away u ∈ triangle (d e.1) (d e.2) (d k) := by rw [face]; exact hg
    have plane := (Geometry.Rod.InTriangle.halfplanes (hp := (show InTriangle (d e.1) (d e.2) (d k) (away u) from earlier))) hk
    have side : orient (d e.1) (d e.2) (away u) = -u*orient (d e.1) (d e.2) (d k) := by
      dsimp only [away]; rw [orient_blend,hp]; ring
    linarith only [side,plane.1,mul_pos hu.1 hk]
  have close : t∈closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ht
  have Ht := along.continuousAt.continuousWithinAt.mem_closure close (fun s h => open_rim s h)
  simpa only [isClosed_frontier.closure_eq] using Ht

end
end DiskCovering.N29.Lower.Classification
