module

public import DiskCovering.N12.Lower.Classification.InteriorRoot
public import DiskCovering.N12.Lower.Geometry.FiniteComplexEmbedding

@[expose] public section

/-! The complete face-system semantics of an existing `LegalDisk`.
This adapter changes neither labels nor face identities. -/

namespace DiskCovering.N12.Lower.Classification.LegalDisk
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N12.Lower.Geometry.FiniteGraphDeletion
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open scoped Classical

noncomputable section

variable {B I : ℕ} {fs : List DiskCovering.N12.Lower.Energy.Metric.Face} (h : LegalDisk B I fs)

def faceSystem (k : Fin fs.length) : Finset (Fin (B+I)) := (h.triangle k).vertices

theorem faceSystem_mem (k : Fin fs.length) (v : Fin (B+I)) :
    v ∈ h.faceSystem k ↔ containsVertex fs k v.val := h.triangle_mem k v

theorem faceSystem_card (k : Fin fs.length) : (h.faceSystem k).card = 3 :=
  (h.triangle k).card_vertices (siteGraph (B+I) fs) (h.triangle_valid k)

theorem faceSystem_injective : Function.Injective h.faceSystem := h.triangle_unique

theorem faceSystem_all (v : Fin (B+I)) : DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.Occurs h.faceSystem v := by
  obtain ⟨k,hk⟩ := h.all_vertices v
  exact ⟨k,(h.faceSystem_mem k v).2 hk⟩

theorem faceSystem_siteAdj (u v : Fin (B+I)) :
    DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.SiteAdj h.faceSystem u v ↔ siteAdj (B+I) fs u v := by
  simp only [DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.SiteAdj,siteAdj,h.faceSystem_mem]

theorem faceSystem_face_adj (j k : Fin fs.length) :
    (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.faceGraph h.faceSystem).Adj j k ↔ (faceGraph fs).Adj j k := by
  constructor
  · rintro ⟨hne,u,v,huv,huj,huk,hvj,hvk⟩
    exact h.face_adj_of_pair hne (fun heq => huv (Fin.ext heq))
      ((h.faceSystem_mem j u).1 huj) ((h.faceSystem_mem k u).1 huk)
      ((h.faceSystem_mem j v).1 hvj) ((h.faceSystem_mem k v).1 hvk)
  · intro hjk
    obtain ⟨hne,u,v,huv,huj,huk,hvj,hvk⟩ := h.face_adj_iff.mp hjk
    let u' : Fin (B+I) := ⟨u,h.contains_lt j u huj⟩
    let v' : Fin (B+I) := ⟨v,h.contains_lt j v hvj⟩
    exact ⟨hne,u',v',fun heq => huv (congrArg Fin.val heq),
      (h.faceSystem_mem j u').2 huj,(h.faceSystem_mem k u').2 huk,
      (h.faceSystem_mem j v').2 hvj,(h.faceSystem_mem k v').2 hvk⟩

theorem faceSystem_faces_connected : (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.faceGraph h.faceSystem).Connected := by
  have heq : DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.faceGraph h.faceSystem = faceGraph fs := by
    ext j k
    exact h.faceSystem_face_adj j k
  rw [heq]
  exact h.faces_connected

theorem faceSystem_links_connected (v : Fin (B+I)) :
    (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.linkGraph h.faceSystem v).Connected := by
  let f : {u : Fin (B+I) // siteAdj (B+I) fs v u} →
      {u : Fin (B+I) // DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.SiteAdj h.faceSystem v u} :=
    fun u => ⟨u.val,(h.faceSystem_siteAdj v u.val).2 u.property⟩
  have hs : Function.Surjective f := by
    intro u
    exact ⟨⟨u.val,(h.faceSystem_siteAdj v u.val).1 u.property⟩,Subtype.ext rfl⟩
  apply connected_of_surjective_reachable_map (linkGraph (B+I) fs v)
    (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.linkGraph h.faceSystem v) f hs ?_ (h.links_connected v)
  intro a b hab
  obtain ⟨hne,k,hv,ha,hb⟩ := hab
  have hh : (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.linkGraph h.faceSystem v).Adj (f a) (f b) := by
    refine ⟨?_,k,
      (h.faceSystem_mem k v).2 hv,(h.faceSystem_mem k a.val).2 ha,
      (h.faceSystem_mem k b.val).2 hb⟩
    intro heq
    exact hne (Subtype.ext (congrArg
      (fun c : {u : Fin (B+I) // DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.SiteAdj h.faceSystem v u} => c.val) heq))
  exact hh.reachable

theorem faceSystem_pair_count (u v : Fin (B+I)) :
    DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.pairCount h.faceSystem u v = pairFaceCount fs u.val v.val := by
  simp only [DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.pairCount,pairFaceCount,h.faceSystem_mem]

theorem faceSystem_pair_incidence (u v : Fin (B+I)) (hne : u ≠ v) :
    DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.pairCount h.faceSystem u v =
      if boundaryPair B u.val v.val then 1
      else if DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.SiteAdj h.faceSystem u v then 2 else 0 := by
  rw [h.faceSystem_pair_count,h.pair_incidence u v hne]
  simp only [h.faceSystem_siteAdj]

theorem boundary_edge_face (u v : Fin (B+I)) (hne : u ≠ v)
    (hb : boundaryPair B u.val v.val) :
    ∃ k : Fin fs.length, u ∈ h.faceSystem k ∧ v ∈ h.faceSystem k := by
  have hc := h.faceSystem_pair_incidence u v hne
  rw [ite_eq_left hb] at hc
  have hp : 0 < (Finset.univ.filter (fun k => u ∈ h.faceSystem k ∧ v ∈ h.faceSystem k)).card := by
    change 0 < DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.pairCount h.faceSystem u v
    rw [hc]
    decide
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hp
  exact ⟨k,(Finset.mem_filter.mp hk).2⟩

end
end DiskCovering.N12.Lower.Classification.LegalDisk
