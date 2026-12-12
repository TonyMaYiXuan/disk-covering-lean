module

public import DiskCovering.N25.Lower.Classification.GeneralCentralCoreActual

@[expose] public section

/-! Transport finite edge/triangle codes through the one actual central
labeling.  The hypotheses below describe only a finite encoding of the
already constructed actual graph and the elementary sorted-triple pool;
they contain no geometric classification premise. -/

namespace DiskCovering.N25.Lower.Classification.GeneralCentralCoreActual

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N25.Lower.Classification.GeneralCentralCore
open scoped Classical
noncomputable section

variable {ρ : ℝ} {k d : Nat} (C : Prepared25 ρ)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock) (P : Parameters C k d)

def edgeImage (e : Edge) : Finset (Fin C.m) := transport C D P {e.1,e.2}

theorem edgeImage_sorted (a b : Fin (k+d)) :
    edgeImage C D P (sortedEdge a.val b.val)={label C D P a,label C D P b} := by
  rw [edgeImage,sortedEdge_pair,transport_pair]

theorem edgeImage_injective (E : Finset Edge)
    (hE : ∀ e∈E,e.1<e.2 ∧ e.2<k+d) :
    Set.InjOn (edgeImage C D P) E := by
  intro e he f hf hef
  have heB := hE e he
  have hfB := hE f hf
  apply pair_code_injective heB.1 hfB.1
  exact transport_injective C D P
    (by intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega))
    (by intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)) hef

theorem encoded_edges_transport (E : Finset Edge)
    (hE : ∀ e∈E,e.1<e.2 ∧ e.2<k+d)
    (hgraph : ∀ a b : Fin (k+d),sortedEdge a.val b.val∈E ↔ graph C D P a b) :
    E.image (edgeImage C D P)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges C.center C.centralBlock := by
  ext f
  constructor
  · intro hf
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
    have heB := hE e he
    let a : Fin (k+d) := ⟨e.1,by omega⟩
    let b : Fin (k+d) := ⟨e.2,heB.2⟩
    have heq : sortedEdge a.val b.val=e := by
      ext <;> simp only [sortedEdge,a,b,min_eq_left heB.1.le,max_eq_right heB.1.le]
    have hab : graph C D P a b := (hgraph a b).mp (by simpa only [heq] using he)
    rw [←heq,edgeImage_sorted]
    apply Finset.mem_filter.mpr
    refine ⟨(pair_mem_voronoiEdges_iff C.center _ _).mpr hab,?_⟩
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> exact label_mem C D P _
  · intro hf
    have hff := Finset.mem_filter.mp hf
    have hc := ((mem_voronoiEdges_iff C.center f).mp hff.1).1
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
    have haQ := hff.2 (by simp : a∈({a,b} : Finset (Fin C.m)))
    have hbQ := hff.2 (by simp : b∈({a,b} : Finset (Fin C.m)))
    rw [←label_image C D P] at haQ hbQ
    obtain ⟨u,hu,hua⟩ := Finset.mem_image.mp haQ
    obtain ⟨v,hv,hvb⟩ := Finset.mem_image.mp hbQ
    have hreal : graph C D P u v := by
      change VoronoiAdjacent C.center _ _
      rw [hua,hvb]
      exact (pair_mem_voronoiEdges_iff C.center a b).mp hff.1
    refine Finset.mem_image.mpr ⟨sortedEdge u.val v.val,(hgraph u v).mpr hreal,?_⟩
    rw [edgeImage_sorted,hua,hvb]

theorem encoded_edges_count (E : Finset Edge)
    (hE : ∀ e∈E,e.1<e.2 ∧ e.2<k+d)
    (hgraph : ∀ a b : Fin (k+d),sortedEdge a.val b.val∈E ↔ graph C D P a b) :
    E.card+k+3=3*(k+d) := by
  have h := central_edges_card C D P
  rwa [←encoded_edges_transport C D P E hE hgraph,
    Finset.card_image_of_injOn (edgeImage_injective C D P E hE)] at h

/-- A finite pool describes all sorted triples, independently of the
graph.  The actual geometry supplies both directions of face equality. -/
theorem encoded_faces_transport (E : Finset Edge) (T : Finset Face)
    (hT : ∀ t∈T,t.1<t.2.1 ∧ t.2.1<t.2.2 ∧ t.2.2<k+d)
    (hcomplete : ∀ f : Finset Nat,f⊆Finset.range (k+d) → f.card=3 →
      ∃ t∈T,faceVertices t=f)
    (hgraph : ∀ a b : Fin (k+d),sortedEdge a.val b.val∈E ↔ graph C D P a b) :
    actualFaces C D P=
      (T.filter (fun t => (t.1,t.2.1)∈E ∧ (t.1,t.2.2)∈E ∧ (t.2.1,t.2.2)∈E)).image
        faceVertices := by
  ext f
  constructor
  · intro hf
    obtain ⟨t,ht,htf⟩ := hcomplete f (actual_face_subset C D P hf)
      (actual_face_card C D P hf)
    have hb := hT t ht
    let a : Fin (k+d) := ⟨t.1,by omega⟩
    let b : Fin (k+d) := ⟨t.2.1,by omega⟩
    let c : Fin (k+d) := ⟨t.2.2,hb.2.2⟩
    have ha : a.val∈f := by rw [←htf]; simp [a,faceVertices]
    have hbf : b.val∈f := by rw [←htf]; simp [b,faceVertices]
    have hc : c.val∈f := by rw [←htf]; simp [c,faceVertices]
    have hab := (hgraph a b).mpr (actual_face_adjacency C D P hf a b ha hbf
      (by intro he; have := congrArg Fin.val he; change t.1=t.2.1 at this; omega))
    have hac := (hgraph a c).mpr (actual_face_adjacency C D P hf a c ha hc
      (by intro he; have := congrArg Fin.val he; change t.1=t.2.2 at this; omega))
    have hbc := (hgraph b c).mpr (actual_face_adjacency C D P hf b c hbf hc
      (by intro he; have := congrArg Fin.val he; change t.2.1=t.2.2 at this; omega))
    have he : (t.1,t.2.1)∈E ∧ (t.1,t.2.2)∈E ∧ (t.2.1,t.2.2)∈E := by
      simpa only [sortedEdge,a,b,c,Fin.val_mk,
        min_eq_left hb.1.le,max_eq_right hb.1.le,
        min_eq_left hb.2.1.le,max_eq_right hb.2.1.le,
        min_eq_left (lt_trans hb.1 hb.2.1).le,
        max_eq_right (lt_trans hb.1 hb.2.1).le] using And.intro hab (And.intro hac hbc)
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,he⟩,htf⟩
  · intro hf
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hf
    have htf := Finset.mem_filter.mp ht
    have hb := hT t htf.1
    let a : Fin (k+d) := ⟨t.1,by omega⟩
    let b : Fin (k+d) := ⟨t.2.1,by omega⟩
    let c : Fin (k+d) := ⟨t.2.2,hb.2.2⟩
    have hab : graph C D P a b := (hgraph a b).mp (by
      simpa only [sortedEdge,a,b,Fin.val_mk,
        min_eq_left hb.1.le,max_eq_right hb.1.le] using htf.2.1)
    have hbc : graph C D P b c := (hgraph b c).mp (by
      simpa only [sortedEdge,b,c,Fin.val_mk,
        min_eq_left hb.2.1.le,max_eq_right hb.2.1.le] using htf.2.2.2)
    have hac : graph C D P a c := (hgraph a c).mp (by
      simpa only [sortedEdge,a,c,Fin.val_mk,
        min_eq_left (lt_trans hb.1 hb.2.1).le,
        max_eq_right (lt_trans hb.1 hb.2.1).le] using htf.2.2.1)
    exact actual_triangle C D P a b c hab hbc (graph_symm C D P a c hac)


end
end DiskCovering.N25.Lower.Classification.GeneralCentralCoreActual
