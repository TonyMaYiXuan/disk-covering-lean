module

public import DiskCovering.N12.Lower.Classification.InteriorRoot
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkFaces

@[expose] public section

/-!
# The actual face deletion for an interior root

Faces retain their original indices.  `RemainingFace` removes precisely
the distinguished root face.  Incidence counts and dual connectivity are
proved for this literal deletion, before any boundary relabeling.
-/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.N12.Lower.Geometry.FiniteGraphDeletion

open scoped Classical

noncomputable section

namespace InteriorRoot
open DiskCovering.Geometry.Basic (length)

variable {B I : ℕ} {fs : List DiskCovering.N12.Lower.Energy.Metric.Face} {h : LegalDisk B I fs}
  (r : InteriorRoot h)

include r

abbrev RemainingFace := {k : Fin fs.length // k ≠ r.face}

def remainingFaceGraph : SimpleGraph r.RemainingFace :=
  (faceGraph fs).induce {k : Fin fs.length | k ≠ r.face}

def pairFaces (_r : InteriorRoot h) (u v : Fin (B+I)) : Finset (Fin fs.length) :=
  Finset.univ.filter (fun k => containsVertex fs k u.val ∧ containsVertex fs k v.val)

def remainingPairFaces (u v : Fin (B+I)) : Finset (Fin fs.length) :=
  (r.pairFaces u v).erase r.face

theorem mem_pairFaces (u v : Fin (B+I)) (k : Fin fs.length) :
    k ∈ r.pairFaces u v ↔ containsVertex fs k u.val ∧ containsVertex fs k v.val := by
  simp only [pairFaces,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mem_remainingPairFaces (u v : Fin (B+I)) (k : Fin fs.length) :
    k ∈ r.remainingPairFaces u v ↔ k ≠ r.face ∧
      containsVertex fs k u.val ∧ containsVertex fs k v.val := by
  simp only [remainingPairFaces,Finset.mem_erase,r.mem_pairFaces]

/-- Exact incidence loss: one face is lost precisely for the three edges
of the removed triangle. -/
theorem remaining_pair_count (u v : Fin (B+I)) :
    (r.remainingPairFaces u v).card +
      (if containsVertex fs r.face u.val ∧ containsVertex fs r.face v.val then 1 else 0) =
        pairFaceCount fs u.val v.val := by
  classical
  change ((r.pairFaces u v).erase r.face).card + _ = (r.pairFaces u v).card
  by_cases hm : r.face ∈ r.pairFaces u v
  · rw [ite_eq_left ((r.mem_pairFaces u v r.face).1 hm),Finset.card_erase_of_mem hm]
    have hp := Finset.card_pos.mpr ⟨r.face,hm⟩
    omega
  · rw [ite_eq_right (fun hp => hm ((r.mem_pairFaces u v r.face).2 hp)),
      Finset.erase_eq_of_notMem hm,Nat.add_zero]

theorem remaining_face_card : Fintype.card r.RemainingFace + 1 = fs.length := by
  classical
  have hcard : Fintype.card r.RemainingFace =
      ((Finset.univ : Finset (Fin fs.length)).erase r.face).card := by
    let e : r.RemainingFace ≃
        ↑((Finset.univ : Finset (Fin fs.length)).erase r.face) :=
      { toFun := fun k => ⟨k.val,Finset.mem_erase.mpr ⟨k.property,Finset.mem_univ _⟩⟩
        invFun := fun k => ⟨k.val,(Finset.mem_erase.mp k.property).1⟩
        left_inv := fun k => Subtype.ext rfl
        right_inv := fun k => Subtype.ext rfl }
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  rw [hcard,Finset.card_erase_of_mem (Finset.mem_univ r.face),Finset.card_univ,
    Fintype.card_fin]
  have hp := r.face.is_lt
  omega

theorem remaining_euler : Fintype.card r.RemainingFace + (B+1) + 2 = 2*(B+I) := by
  have he := h.euler_faces
  have hc := r.remaining_face_card
  omega

theorem interior_pos : 1 ≤ I := by
  have hv := r.vertex.is_lt
  have hb := r.interior
  omega

theorem new_vertex_count : (B+1)+(I-1) = B+I := by
  have hi := r.interior_pos
  omega

theorem root_contains_iff (x : Fin (B+I)) : containsVertex fs r.face x.val ↔
    x = h.rootLeft ∨ x = h.rootRight ∨ x = r.vertex := by
  unfold containsVertex
  rw [r.face_eq]
  simp [faceVertices,DiskCovering.N12.Lower.Classification.LegalDisk.rootLeft,DiskCovering.N12.Lower.Classification.LegalDisk.rootRight,Fin.ext_iff,or_left_comm,
    or_comm]

theorem root_pair_unique (k : Fin fs.length)
    (hl : containsVertex fs k h.rootLeft.val)
    (hr : containsVertex fs k h.rootRight.val) : k = r.face := by
  classical
  have hc : (r.pairFaces h.rootLeft h.rootRight).card = 1 := by
    change pairFaceCount fs h.rootLeft.val h.rootRight.val = 1
    rw [h.pair_incidence h.rootLeft h.rootRight h.root_endpoints_ne]
    simp only [h.root_boundary_pair,ite_true]
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hc
  have hk : k = j := by
    have hm := (r.mem_pairFaces h.rootLeft h.rootRight k).2 ⟨hl,hr⟩
    simpa only [hj,Finset.mem_singleton] using hm
  have hf : r.face = j := by
    have hm := (r.mem_pairFaces h.rootLeft h.rootRight r.face).2
      ⟨r.root_contains_left,r.root_contains_right⟩
    simpa only [hj,Finset.mem_singleton] using hm
  exact hk.trans hf.symm

theorem remaining_pair_exists_of_two (u v : Fin (B+I))
    (hc : pairFaceCount fs u.val v.val = 2) :
    ∃ k : r.RemainingFace, containsVertex fs k.val u.val ∧ containsVertex fs k.val v.val := by
  classical
  have hlo : 1 < (r.pairFaces u v).card := by
    change 1 < pairFaceCount fs u.val v.val
    rw [hc]; decide
  obtain ⟨j,hj,k,hk,hjk⟩ := Finset.one_lt_card.mp hlo
  by_cases hjr : j = r.face
  · exact ⟨⟨k,fun hkr => hjk (hjr.trans hkr.symm)⟩,
      (r.mem_pairFaces u v k).1 hk⟩
  · exact ⟨⟨j,hjr⟩,(r.mem_pairFaces u v j).1 hj⟩

theorem remaining_vertex_neighbor
    (a : {u : Fin (B+I) // siteAdj (B+I) fs r.vertex u}) :
    ∃ k : r.RemainingFace, containsVertex fs k.val r.vertex.val ∧
      containsVertex fs k.val a.val.val := by
  apply r.remaining_pair_exists_of_two
  rw [← h.link_degree]
  exact h.interior_link_degree_two r.vertex r.interior a

theorem root_link_vertices
    (a : {u : Fin (B+I) // siteAdj (B+I) fs r.vertex u})
    (ha : containsVertex fs r.face a.val.val) :
    a = r.leftAtVertex ∨ a = r.rightAtVertex := by
  rcases (r.root_contains_iff a.val).1 ha with ha | ha | ha
  · exact Or.inl (Subtype.ext ha)
  · exact Or.inr (Subtype.ext ha)
  · exact False.elim (a.property.1 ha.symm)

/-- Every edge of the punctured interior link is witnessed by an actual
remaining face; the removed edge is the unique root-face witness. -/
theorem deleted_link_witness
    (a b : {u : Fin (B+I) // siteAdj (B+I) fs r.vertex u})
    (hab : ((linkGraph (B+I) fs r.vertex).deleteEdges
      {s(r.leftAtVertex,r.rightAtVertex)}).Adj a b) :
    ∃ k : r.RemainingFace, containsVertex fs k.val r.vertex.val ∧
      containsVertex fs k.val a.val.val ∧ containsVertex fs k.val b.val.val := by
  simp only [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff] at hab
  obtain ⟨hne,k,hv,ha,hb⟩ := hab.1
  have hkr : k ≠ r.face := by
    intro hkr
    subst k
    have hsym : s(a,b) = s(r.leftAtVertex,r.rightAtVertex) := by
      rcases r.root_link_vertices a ha with rfl | rfl <;>
        rcases r.root_link_vertices b hb with rfl | rfl
      · exact False.elim (hne rfl)
      · rfl
      · simp
      · exact False.elim (hne rfl)
    exact hab.2 hsym
  exact ⟨⟨k,hkr⟩,hv,ha,hb⟩

theorem remaining_faces_pair_reachable
    (a : {u : Fin (B+I) // siteAdj (B+I) fs r.vertex u})
    (j k : r.RemainingFace)
    (hj : containsVertex fs j.val r.vertex.val ∧ containsVertex fs j.val a.val.val)
    (hk : containsVertex fs k.val r.vertex.val ∧ containsVertex fs k.val a.val.val) :
    r.remainingFaceGraph.Reachable j k := by
  by_cases heq : j = k
  · subst k
    exact SimpleGraph.Reachable.rfl
  · have hadj : r.remainingFaceGraph.Adj j k := h.face_adj_of_pair
      (fun hjk => heq (Subtype.ext hjk))
      (fun hva => a.property.1 (Fin.ext hva)) hj.1 hk.1 hj.2 hk.2
    exact hadj.reachable

theorem remaining_incident_face_reachable (j k : r.RemainingFace)
    (hj : containsVertex fs j.val r.vertex.val)
    (hk : containsVertex fs k.val r.vertex.val) :
    r.remainingFaceGraph.Reachable j k := by
  let G := (linkGraph (B+I) fs r.vertex).deleteEdges
    {s(r.leftAtVertex,r.rightAtVertex)}
  let P := fun (a : {u : Fin (B+I) // siteAdj (B+I) fs r.vertex u})
    (f : r.RemainingFace) => containsVertex fs f.val r.vertex.val ∧
      containsVertex fs f.val a.val.val
  have hex (a) : ∃ f : r.RemainingFace, P a f := r.remaining_vertex_neighbor a
  have hp (a) (f g) (hf : P a f) (hg : P a g) :
      r.remainingFaceGraph.Reachable f g := r.remaining_faces_pair_reachable a f g hf hg
  have he (a b) (hab : G.Adj a b) : ∃ f : r.RemainingFace, P a f ∧ P b f := by
    obtain ⟨f,hv,ha,hb⟩ := r.deleted_link_witness a b hab
    exact ⟨f,⟨hv,ha⟩,⟨hv,hb⟩⟩
  have hi (f : r.RemainingFace) (hf : containsVertex fs f.val r.vertex.val) :
      ∃ a, P a f := by
    obtain ⟨a,b,hab,hva,hvb,hset⟩ := (h.triangle f.val).exists_other_two
      (siteGraph (B+I) fs) (h.triangle_valid f.val) r.vertex
      ((h.triangle_mem f.val r.vertex).2 hf)
    refine ⟨⟨a,hva⟩,hf,?_⟩
    apply (h.triangle_mem f.val a).1
    rw [hset]
    simp
  exact connected_incidence_reachable G r.remainingFaceGraph P
    r.interior_link_delete_connected hex hp he (hi j hj) (hi k hk)

/-- A face adjacent to the root through a non-root edge contains its
interior third vertex.  The boundary root edge has only the root face. -/
theorem root_neighbor_contains_vertex (k : Fin fs.length)
    (hk : (faceGraph fs).Adj r.face k) : containsVertex fs k r.vertex.val := by
  obtain ⟨hne,u,w,huw,hur,huk,hwr,hwk⟩ := h.face_adj_iff.mp hk
  let u' : Fin (B+I) := ⟨u,h.contains_lt r.face u hur⟩
  let w' : Fin (B+I) := ⟨w,h.contains_lt r.face w hwr⟩
  have hu := (r.root_contains_iff u').1 hur
  have hw := (r.root_contains_iff w').1 hwr
  rcases hu with hu | hu | hu
  · rcases hw with hw | hw | hw
    · exact False.elim (huw (congrArg Fin.val (hu.trans hw.symm)))
    · have hroot := r.root_pair_unique k (by simpa only [← hu] using huk)
        (by simpa only [← hw] using hwk)
      exact False.elim (hne hroot.symm)
    · simpa only [← hw] using hwk
  · rcases hw with hw | hw | hw
    · have hroot := r.root_pair_unique k (by simpa only [← hw] using hwk)
        (by simpa only [← hu] using huk)
      exact False.elim (hne hroot.symm)
    · exact False.elim (huw (congrArg Fin.val (hu.trans hw.symm)))
    · simpa only [← hw] using hwk
  · simpa only [← hu] using huk

/-- Removing the root face leaves the full dual face graph connected.
All bypasses come from the original interior vertex's punctured link. -/
theorem remaining_faces_connected : r.remainingFaceGraph.Connected := by
  obtain ⟨j,hjv,hjl⟩ := r.remaining_vertex_neighbor r.leftAtVertex
  apply connected_delete_vertex_of_neighbors_reachable (faceGraph fs)
    h.faces_connected r.face j
  intro k hk hkr
  exact r.remaining_incident_face_reachable j ⟨k,hkr⟩ hjv
    (r.root_neighbor_contains_vertex k hk)

end InteriorRoot


end
end DiskCovering.N12.Lower.Classification
