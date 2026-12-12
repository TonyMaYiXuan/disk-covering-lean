module

public import DiskCovering.N12.Lower.Classification.InteriorLabels
public import DiskCovering.N12.Lower.Classification.SortedFace

@[expose] public section

/-!
# The actual legal child of an interior root-face deletion

The list below enumerates every remaining original face once, applying
the same site permutation to each face and sorting its three labels.
Every `LegalDisk` field is transported from the proved literal deletion.
-/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N12.Lower.Geometry.FiniteGraphDeletion
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler

open scoped Classical

noncomputable section

private theorem three_inter_card_two {s t : Finset ℕ}
    (hs : s.card = 3) (ht : t.card = 3) (hne : s ≠ t)
    {a b : ℕ} (hab : a ≠ b) (has : a ∈ s) (hat : a ∈ t)
    (hbs : b ∈ s) (hbt : b ∈ t) : (s ∩ t).card = 2 := by
  have hlo : 1 < (s ∩ t).card := Finset.one_lt_card.mpr
    ⟨a,Finset.mem_inter.mpr ⟨has,hat⟩,b,Finset.mem_inter.mpr ⟨hbs,hbt⟩,hab⟩
  have hup : (s ∩ t).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans hs.le
  have hnot : (s ∩ t).card ≠ 3 := by
    intro heq
    have hs' : s ∩ t = s := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_left (by rw [hs,heq])
    have ht' : s ∩ t = t := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_right (by rw [ht,heq])
    exact hne (hs'.symm.trans ht')
  omega

namespace InteriorRoot
open DiskCovering.Geometry.Basic (length)

variable {B I : ℕ} {fs : List DiskCovering.N12.Lower.Energy.Metric.Face} {h : LegalDisk B I fs}
  (r : InteriorRoot h)

def childRow (k : r.RemainingFace) : DiskCovering.N12.Lower.Energy.Metric.Face :=
  let t := h.triangle k.val
  sortedFace (r.newLabels.symm t.a).val (r.newLabels.symm t.b).val
    (r.newLabels.symm t.c).val

theorem childRow_sorted (k : r.RemainingFace) :
    (r.childRow k).a < (r.childRow k).b ∧
    (r.childRow k).b < (r.childRow k).c ∧
    (r.childRow k).c < (B+1)+(I-1) := by
  let t := h.triangle k.val
  have ht := h.triangle_valid k.val
  apply sortedFace_strict
    (r.newLabels.symm t.a).is_lt (r.newLabels.symm t.b).is_lt (r.newLabels.symm t.c).is_lt
  · intro heq
    exact ht.1.ne (r.newLabels.symm.injective (Fin.ext heq))
  · intro heq
    exact ht.2.1.ne (r.newLabels.symm.injective (Fin.ext heq))
  · intro heq
    exact ht.2.2.ne.symm (r.newLabels.symm.injective (Fin.ext heq))

theorem childRow_contains (k : r.RemainingFace) (x : Fin ((B+1)+(I-1))) :
    x.val ∈ faceVertices (r.childRow k) ↔ containsVertex fs k.val (r.newLabels x).val := by
  have heq (z : Fin (B+I)) : x.val = (r.newLabels.symm z).val ↔ r.newLabels x = z := by
    constructor
    · intro hx
      have hx' : x = r.newLabels.symm z := Fin.ext hx
      rw [hx',Equiv.apply_symm_apply]
    · intro hx
      rw [← hx,Equiv.symm_apply_apply]
  rw [← h.triangle_mem]
  simp only [childRow,sortedFace_members,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,
    Finset.mem_singleton,heq]

theorem childRow_injective : Function.Injective r.childRow := by
  intro j k hjk
  apply Subtype.ext
  apply h.triangle_unique
  ext x
  have hm : (r.newLabels.symm x).val ∈ faceVertices (r.childRow j) ↔
      (r.newLabels.symm x).val ∈ faceVertices (r.childRow k) := by rw [hjk]
  simpa only [r.childRow_contains,Equiv.apply_symm_apply,← h.triangle_mem] using hm

def childEnum : Fin (Fintype.card r.RemainingFace) ≃ r.RemainingFace :=
  (Fintype.equivFin r.RemainingFace).symm

def childFaces : List DiskCovering.N12.Lower.Energy.Metric.Face :=
  List.ofFn (fun k : Fin (Fintype.card r.RemainingFace) => r.childRow (r.childEnum k))

theorem childFaces_length : r.childFaces.length = Fintype.card r.RemainingFace := by
  simp only [childFaces,List.length_ofFn]

def childSlot : Fin r.childFaces.length ≃ r.RemainingFace :=
  (finCongr r.childFaces_length).trans r.childEnum

theorem childFaces_get (k : Fin r.childFaces.length) :
    r.childFaces.get k = r.childRow (r.childSlot k) := by
  exact List.get_ofFn
    (fun k : Fin (Fintype.card r.RemainingFace) => r.childRow (r.childEnum k)) k

theorem child_contains_iff (k : Fin r.childFaces.length) (x : Fin ((B+1)+(I-1))) :
    containsVertex r.childFaces k x.val ↔
      containsVertex fs (r.childSlot k).val (r.newLabels x).val := by
  unfold containsVertex
  rw [r.childFaces_get]
  exact r.childRow_contains (r.childSlot k) x

theorem child_sorted : ∀ f ∈ r.childFaces,
    f.a < f.b ∧ f.b < f.c ∧ f.c < (B+1)+(I-1) := by
  intro f hf
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hf
  exact r.childRow_sorted _

theorem child_nodup : r.childFaces.Nodup := by
  apply List.nodup_ofFn.mpr
  exact r.childRow_injective.comp r.childEnum.injective

theorem child_face_card (k : Fin r.childFaces.length) :
    (faceVertices (r.childFaces.get k)).card = 3 := by
  have hk := r.child_sorted _ (List.get_mem r.childFaces k)
  generalize r.childFaces.get k = f at hk ⊢
  simp [faceVertices,ne_of_lt hk.1,ne_of_lt hk.2.1,ne_of_lt (hk.1.trans hk.2.1)]

theorem child_face_set_injective : Function.Injective
    (fun k : Fin r.childFaces.length => faceVertices (r.childFaces.get k)) := by
  intro j k hjk
  apply r.childSlot.injective
  apply Subtype.ext
  apply h.triangle_unique
  ext x
  have hm := Finset.ext_iff.mp hjk (r.newLabels.symm x).val
  change containsVertex r.childFaces j (r.newLabels.symm x).val ↔
    containsVertex r.childFaces k (r.newLabels.symm x).val at hm
  simpa only [r.child_contains_iff,Equiv.apply_symm_apply,← h.triangle_mem] using hm

theorem child_all_vertices (x : Fin ((B+1)+(I-1))) :
    ∃ k : Fin r.childFaces.length, containsVertex r.childFaces k x.val := by
  obtain ⟨j,hj⟩ := r.remaining_all_vertices (r.newLabels x)
  refine ⟨r.childSlot.symm j,(r.child_contains_iff _ x).2 ?_⟩
  simpa only [Equiv.apply_symm_apply] using hj

theorem child_siteAdj_iff (u v : Fin ((B+1)+(I-1))) :
    siteAdj ((B+1)+(I-1)) r.childFaces u v ↔
      r.remainingSiteAdj (r.newLabels u) (r.newLabels v) := by
  constructor
  · rintro ⟨hne,k,hu,hv⟩
    exact ⟨r.newLabels.injective.ne hne,r.childSlot k,
      (r.child_contains_iff k u).1 hu,(r.child_contains_iff k v).1 hv⟩
  · rintro ⟨hne,k,hu,hv⟩
    refine ⟨fun heq => hne (congrArg r.newLabels heq),r.childSlot.symm k,
      (r.child_contains_iff _ u).2 ?_,(r.child_contains_iff _ v).2 ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hu
    · simpa only [Equiv.apply_symm_apply] using hv

theorem child_pair_count (u v : Fin ((B+1)+(I-1))) :
    pairFaceCount r.childFaces u.val v.val =
      (r.remainingPairFaces (r.newLabels u) (r.newLabels v)).card := by
  classical
  let S := Finset.univ.filter (fun k : Fin r.childFaces.length =>
    containsVertex r.childFaces k u.val ∧ containsVertex r.childFaces k v.val)
  let f : Fin r.childFaces.length → Fin fs.length := fun k => (r.childSlot k).val
  have hinj : Function.Injective f := Subtype.val_injective.comp r.childSlot.injective
  have himage : S.image f = r.remainingPairFaces (r.newLabels u) (r.newLabels v) := by
    ext j
    constructor
    · intro hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      have hp := (Finset.mem_filter.mp hk).2
      exact (r.mem_remainingPairFaces _ _ _).2 ⟨(r.childSlot k).property,
        (r.child_contains_iff k u).1 hp.1,(r.child_contains_iff k v).1 hp.2⟩
    · intro hj
      obtain ⟨hjr,hju,hjv⟩ := (r.mem_remainingPairFaces _ _ _).1 hj
      let k : r.RemainingFace := ⟨j,hjr⟩
      refine Finset.mem_image.mpr ⟨r.childSlot.symm k,?_,?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (r.child_contains_iff _ u).2 ?_,(r.child_contains_iff _ v).2 ?_⟩
        · simpa only [Equiv.apply_symm_apply] using hju
        · simpa only [Equiv.apply_symm_apply] using hjv
      · simp only [f,Equiv.apply_symm_apply,k]
  have hc := Finset.card_image_of_injective S hinj
  rw [himage] at hc
  exact hc.symm

theorem child_pair_incidence (u v : Fin ((B+1)+(I-1))) (hne : u ≠ v) :
    pairFaceCount r.childFaces u.val v.val =
      if boundaryPair (B+1) u.val v.val then 1
      else if siteAdj ((B+1)+(I-1)) r.childFaces u v then 2 else 0 := by
  classical
  rw [r.child_pair_count,r.remaining_pair_incidence _ _ (r.newLabels.injective.ne hne)]
  simp only [r.newLabels_boundary,r.child_siteAdj_iff]

theorem child_face_adj_of_pair {j k : Fin r.childFaces.length} (hjk : j ≠ k)
    {u v : ℕ} (huv : u ≠ v)
    (huj : containsVertex r.childFaces j u) (huk : containsVertex r.childFaces k u)
    (hvj : containsVertex r.childFaces j v) (hvk : containsVertex r.childFaces k v) :
    (faceGraph r.childFaces).Adj j k :=
  ⟨hjk,three_inter_card_two (r.child_face_card j) (r.child_face_card k)
    (r.child_face_set_injective.ne hjk) huv huj huk hvj hvk⟩

theorem child_source_face_adj (j k : r.RemainingFace)
    (hjk : r.remainingFaceGraph.Adj j k) :
    (faceGraph r.childFaces).Adj (r.childSlot.symm j) (r.childSlot.symm k) := by
  obtain ⟨hne,u,v,huv,huj,huk,hvj,hvk⟩ := h.face_adj_iff.mp hjk
  let u' : Fin (B+I) := ⟨u,h.contains_lt j.val u huj⟩
  let v' : Fin (B+I) := ⟨v,h.contains_lt j.val v hvj⟩
  have hn : (r.newLabels.symm u').val ≠ (r.newLabels.symm v').val := by
    intro heq
    have he := congrArg Fin.val (r.newLabels.symm.injective (Fin.ext heq))
    exact huv he
  have hm (f : r.RemainingFace) (x : Fin (B+I))
      (hx : containsVertex fs f.val x.val) :
      containsVertex r.childFaces (r.childSlot.symm f) (r.newLabels.symm x).val := by
    apply (r.child_contains_iff _ _).2
    simpa only [Equiv.apply_symm_apply] using hx
  exact r.child_face_adj_of_pair (r.childSlot.symm.injective.ne hjk.ne) hn
    (hm j u' huj) (hm k u' huk) (hm j v' hvj) (hm k v' hvk)

theorem child_faces_connected : (faceGraph r.childFaces).Connected := by
  apply connected_of_surjective_reachable_map r.remainingFaceGraph (faceGraph r.childFaces)
    r.childSlot.symm r.childSlot.symm.surjective ?_ r.remaining_faces_connected
  intro j k hjk
  exact (r.child_source_face_adj j k hjk).reachable

theorem child_links_connected (v : Fin ((B+1)+(I-1))) :
    (linkGraph ((B+1)+(I-1)) r.childFaces v).Connected := by
  let G := r.remainingLinkGraph (r.newLabels v)
  let f : {x : Fin (B+I) // r.remainingSiteAdj (r.newLabels v) x} →
      {u : Fin ((B+1)+(I-1)) // siteAdj ((B+1)+(I-1)) r.childFaces v u} := fun x =>
    ⟨r.newLabels.symm x.val,(r.child_siteAdj_iff v _).2 (by
      simpa only [Equiv.apply_symm_apply] using x.property)⟩
  have hs : Function.Surjective f := by
    intro u
    let x : {x : Fin (B+I) // r.remainingSiteAdj (r.newLabels v) x} :=
      ⟨r.newLabels u.val,(r.child_siteAdj_iff v u.val).1 u.property⟩
    refine ⟨x,?_⟩
    apply Subtype.ext
    simp only [f,x,Equiv.symm_apply_apply]
  apply connected_of_surjective_reachable_map G
    (linkGraph ((B+1)+(I-1)) r.childFaces v) f hs ?_
    (r.remaining_links_connected (r.newLabels v))
  intro x y hxy
  obtain ⟨hne,k,hvk,hxk,hyk⟩ := hxy
  have hh : (linkGraph ((B+1)+(I-1)) r.childFaces v).Adj (f x) (f y) := by
    refine ⟨?_,r.childSlot.symm k,(r.child_contains_iff _ v).2 ?_,
      (r.child_contains_iff _ _).2 ?_,(r.child_contains_iff _ _).2 ?_⟩
    · intro heq
      exact hne (Subtype.ext (r.newLabels.symm.injective (congrArg Subtype.val heq)))
    · simpa only [Equiv.apply_symm_apply] using hvk
    · simpa only [f,Equiv.apply_symm_apply] using hxk
    · simpa only [f,Equiv.apply_symm_apply] using hyk
  exact hh.reachable

/-- Interior-root deletion produces a literal legal disk in the next
root-recursion family. -/
theorem child_legal : LegalDisk (B+1) (I-1) r.childFaces := {
  boundary_ge_three := by have hB := h.boundary_ge_three; omega
  sorted_faces := r.child_sorted
  nodup := r.child_nodup
  all_vertices := r.child_all_vertices
  pair_incidence := r.child_pair_incidence
  faces_connected := r.child_faces_connected
  links_connected := r.child_links_connected
  euler_faces := by
    rw [r.childFaces_length,r.new_vertex_count]
    exact r.remaining_euler
}

/-- The missing old root edge is retained as an explicit condition on the
child; this is the `Z` subclass needed by the root-face recurrence. -/
theorem child_forbidden_root_edge :
    ¬ siteAdj ((B+1)+(I-1)) r.childFaces r.newLeft r.newRight := by
  intro he
  have he' := (r.child_siteAdj_iff r.newLeft r.newRight).1 he
  rw [r.newLabels_left,r.newLabels_right] at he'
  have hn := ((r.remainingSiteAdj_iff h.rootLeft h.rootRight).1 he').2
  exact hn (Or.inl ⟨rfl,rfl⟩)

end InteriorRoot


end
end DiskCovering.N12.Lower.Classification
