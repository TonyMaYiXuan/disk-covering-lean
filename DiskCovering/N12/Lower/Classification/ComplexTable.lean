module

public import DiskCovering.N12.Lower.Classification.LegalDisk
public import DiskCovering.N12.Lower.Geometry.FiniteComplexEmbedding

@[expose] public section

/-!
# Enumerating a literal finite triangular complex as a legal face table

Only sorted labels and a bijective enumeration are introduced here.
Incidences, face adjacency, all vertex links, and Euler's equation retain
the original complete face system.  This is shared by root recursion and
the inverse edge gluing.
-/

namespace DiskCovering.N12.Lower.Classification.ComplexTable
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N12.Lower.Geometry.FiniteGraphDeletion
open scoped Classical

noncomputable section

variable {B I : ℕ} {F : Type*}
  (s : F → Finset (Fin (B+I))) (hcard : ∀ f, (s f).card = 3)

def labels (f : F) : Fin 3 ↪o Fin (B+I) := (s f).orderEmbOfFin (hcard f)

theorem labels_mem (f : F) (i : Fin 3) : labels s hcard f i ∈ s f :=
  (s f).orderEmbOfFin_mem (hcard f) i

theorem mem_labels (f : F) (v : Fin (B+I)) : v ∈ s f ↔
    v = labels s hcard f 0 ∨ v = labels s hcard f 1 ∨ v = labels s hcard f 2 := by
  constructor
  · intro hv
    have hm : v ∈ Finset.univ.image (labels s hcard f) := by
      unfold labels
      rw [Finset.image_orderEmbOfFin_univ]
      exact hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl) <;> exact labels_mem s hcard f _

def row (f : F) : DiskCovering.N12.Lower.Energy.Metric.Face :=
  ⟨(labels s hcard f 0).val,(labels s hcard f 1).val,(labels s hcard f 2).val⟩

theorem row_sorted (f : F) : (row s hcard f).a < (row s hcard f).b ∧
    (row s hcard f).b < (row s hcard f).c ∧ (row s hcard f).c < B+I :=
  ⟨(labels s hcard f).strictMono (by decide : (0 : Fin 3) < 1),
    (labels s hcard f).strictMono (by decide : (1 : Fin 3) < 2),
    (labels s hcard f 2).is_lt⟩

theorem row_contains (f : F) (v : Fin (B+I)) :
    v.val ∈ faceVertices (row s hcard f) ↔ v ∈ s f := by
  rw [mem_labels s hcard f v]
  simp only [row,faceVertices,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff]

theorem row_injective (hinj : Function.Injective s) : Function.Injective (row s hcard) := by
  intro f g heq
  apply hinj
  ext v
  rw [← row_contains s hcard f v,← row_contains s hcard g v,heq]

variable [Fintype F]

def enumeration : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm

def rows : List DiskCovering.N12.Lower.Energy.Metric.Face :=
  List.ofFn (fun k : Fin (Fintype.card F) => row s hcard (enumeration k))

theorem rows_length : (rows s hcard).length = Fintype.card F := by
  simp only [rows,List.length_ofFn]

def slot : Fin (rows s hcard).length ≃ F :=
  (finCongr (rows_length s hcard)).trans enumeration

theorem rows_get (k : Fin (rows s hcard).length) :
    (rows s hcard).get k = row s hcard (slot s hcard k) := by
  exact List.get_ofFn (fun k : Fin (Fintype.card F) => row s hcard (enumeration k)) k

theorem contains_iff (k : Fin (rows s hcard).length) (v : Fin (B+I)) :
    containsVertex (rows s hcard) k v.val ↔ v ∈ s (slot s hcard k) := by
  unfold containsVertex
  rw [rows_get]
  exact row_contains s hcard _ v

theorem rows_sorted : ∀ f ∈ rows s hcard,
    f.a < f.b ∧ f.b < f.c ∧ f.c < B+I := by
  intro f hf
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hf
  exact row_sorted s hcard _

theorem rows_nodup (hinj : Function.Injective s) : (rows s hcard).Nodup := by
  apply List.nodup_ofFn.mpr
  exact (row_injective s hcard hinj).comp enumeration.injective

theorem rows_card_three (k : Fin (rows s hcard).length) :
    (faceVertices ((rows s hcard).get k)).card = 3 := by
  have hk := rows_sorted s hcard _ (List.get_mem _ k)
  let f := (rows s hcard).get k
  change f.a < f.b ∧ f.b < f.c ∧ f.c < B+I at hk
  change ({f.a,f.b,f.c} : Finset ℕ).card = 3
  rw [Finset.card_insert_of_notMem (show f.a ∉ ({f.b,f.c} : Finset ℕ) by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨ne_of_lt hk.1,ne_of_lt (hk.1.trans hk.2.1)⟩),
    Finset.card_insert_of_notMem (show f.b ∉ ({f.c} : Finset ℕ) by
      simpa only [Finset.mem_singleton] using ne_of_lt hk.2.1),Finset.card_singleton]

theorem rows_set_injective (hinj : Function.Injective s) : Function.Injective
    (fun k : Fin (rows s hcard).length => faceVertices ((rows s hcard).get k)) := by
  intro j k hjk
  apply (slot s hcard).injective
  apply hinj
  ext v
  have hm := Finset.ext_iff.mp hjk v.val
  change containsVertex (rows s hcard) j v.val ↔ containsVertex (rows s hcard) k v.val at hm
  simpa only [contains_iff] using hm

theorem rows_siteAdj (u v : Fin (B+I)) :
    siteAdj (B+I) (rows s hcard) u v ↔ DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.SiteAdj s u v := by
  constructor
  · rintro ⟨hne,k,hu,hv⟩
    exact ⟨hne,slot s hcard k,(contains_iff s hcard k u).1 hu,
      (contains_iff s hcard k v).1 hv⟩
  · rintro ⟨hne,f,hu,hv⟩
    refine ⟨hne,(slot s hcard).symm f,(contains_iff s hcard _ u).2 ?_,
      (contains_iff s hcard _ v).2 ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hu
    · simpa only [Equiv.apply_symm_apply] using hv

theorem rows_pairCount (u v : Fin (B+I)) :
    pairFaceCount (rows s hcard) u.val v.val = DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.pairCount s u v := by
  let S := Finset.univ.filter (fun k : Fin (rows s hcard).length =>
    containsVertex (rows s hcard) k u.val ∧ containsVertex (rows s hcard) k v.val)
  have him : S.image (slot s hcard) = Finset.univ.filter (fun f => u ∈ s f ∧ v ∈ s f) := by
    ext f
    constructor
    · rintro hf
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hf
      have hp := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (contains_iff s hcard k u).1 hp.1,(contains_iff s hcard k v).1 hp.2⟩
    · intro hf
      have hp := (Finset.mem_filter.mp hf).2
      refine Finset.mem_image.mpr ⟨(slot s hcard).symm f,?_,Equiv.apply_symm_apply _ _⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,(contains_iff s hcard _ u).2 ?_,
        (contains_iff s hcard _ v).2 ?_⟩
      · simpa only [Equiv.apply_symm_apply] using hp.1
      · simpa only [Equiv.apply_symm_apply] using hp.2
  have hc := Finset.card_image_of_injective S (slot s hcard).injective
  rw [him] at hc
  exact hc.symm

theorem rows_face_adj (hinj : Function.Injective s) {f g : F}
    (hfg : (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.faceGraph s).Adj f g) :
    (faceGraph (rows s hcard)).Adj ((slot s hcard).symm f) ((slot s hcard).symm g) := by
  obtain ⟨hne,u,v,huv,huf,hug,hvf,hvg⟩ := hfg
  let j := (slot s hcard).symm f
  let k := (slot s hcard).symm g
  have hidx : j ≠ k := (slot s hcard).symm.injective.ne hne
  have hm (a : F) (x : Fin (B+I)) (hx : x ∈ s a) :
      containsVertex (rows s hcard) ((slot s hcard).symm a) x.val := by
    apply (contains_iff s hcard _ x).2
    simpa only [Equiv.apply_symm_apply] using hx
  have hlo : 1 < (faceVertices ((rows s hcard).get j) ∩
      faceVertices ((rows s hcard).get k)).card := Finset.one_lt_card.mpr
    ⟨u.val,Finset.mem_inter.mpr ⟨hm f u huf,hm g u hug⟩,
      v.val,Finset.mem_inter.mpr ⟨hm f v hvf,hm g v hvg⟩,
      fun heq => huv (Fin.ext heq)⟩
  have hup : (faceVertices ((rows s hcard).get j) ∩
      faceVertices ((rows s hcard).get k)).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (rows_card_three s hcard j).le
  have hn : (faceVertices ((rows s hcard).get j) ∩
      faceVertices ((rows s hcard).get k)).card ≠ 3 := by
    intro heq
    have hj : faceVertices ((rows s hcard).get j) ∩ faceVertices ((rows s hcard).get k) =
        faceVertices ((rows s hcard).get j) := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_left (by rw [rows_card_three,heq])
    have hk : faceVertices ((rows s hcard).get j) ∩ faceVertices ((rows s hcard).get k) =
        faceVertices ((rows s hcard).get k) := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_right (by rw [rows_card_three,heq])
    exact hidx (rows_set_injective s hcard hinj (hj.symm.trans hk))
  have hc : (faceVertices ((rows s hcard).get j) ∩
      faceVertices ((rows s hcard).get k)).card = 2 := by omega
  exact ⟨hidx,hc⟩

theorem rows_faces_connected (hinj : Function.Injective s)
    (hc : (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.faceGraph s).Connected) : (faceGraph (rows s hcard)).Connected :=
  connected_of_surjective_reachable_map (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.faceGraph s)
    (faceGraph (rows s hcard)) (slot s hcard).symm (slot s hcard).symm.surjective
    (fun _ _ he => (rows_face_adj s hcard hinj he).reachable) hc

theorem rows_link_connected (v : Fin (B+I))
    (hc : (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.linkGraph s v).Connected) :
    (linkGraph (B+I) (rows s hcard) v).Connected := by
  let f : {u : Fin (B+I) // DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.SiteAdj s v u} →
      {u : Fin (B+I) // siteAdj (B+I) (rows s hcard) v u} :=
    fun u => ⟨u.val,(rows_siteAdj s hcard v u.val).2 u.property⟩
  have hs : Function.Surjective f := by
    intro u
    exact ⟨⟨u.val,(rows_siteAdj s hcard v u.val).1 u.property⟩,Subtype.ext rfl⟩
  apply connected_of_surjective_reachable_map (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.linkGraph s v)
    (linkGraph (B+I) (rows s hcard) v) f hs ?_ hc
  intro a b hab
  obtain ⟨hne,k,hv,ha,hb⟩ := hab
  have hh : (linkGraph (B+I) (rows s hcard) v).Adj (f a) (f b) := by
    refine ⟨?_,(slot s hcard).symm k,
      (contains_iff s hcard _ v).2 ?_,(contains_iff s hcard _ _).2 ?_,
      (contains_iff s hcard _ _).2 ?_⟩
    · intro heq
      exact hne (Subtype.ext (congrArg
        (fun c : {u : Fin (B+I) // siteAdj (B+I) (rows s hcard) v u} => c.val) heq))
    · simpa only [Equiv.apply_symm_apply] using hv
    · simpa only [Equiv.apply_symm_apply] using ha
    · simpa only [Equiv.apply_symm_apply] using hb
  exact hh.reachable

theorem legal (hB : 3 ≤ B) (hinj : Function.Injective s)
    (hall : ∀ v, DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.Occurs s v)
    (hpair : ∀ u v, u ≠ v → DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.pairCount s u v =
      if boundaryPair B u.val v.val then 1 else if DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.SiteAdj s u v then 2 else 0)
    (hfaces : (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.faceGraph s).Connected)
    (hlinks : ∀ v, (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.linkGraph s v).Connected)
    (heuler : Fintype.card F+B+2 = 2*(B+I)) : LegalDisk B I (rows s hcard) := {
  boundary_ge_three := hB
  sorted_faces := rows_sorted s hcard
  nodup := rows_nodup s hcard hinj
  all_vertices := by
    intro v
    obtain ⟨f,hf⟩ := hall v
    refine ⟨(slot s hcard).symm f,(contains_iff s hcard _ v).2 ?_⟩
    simpa only [Equiv.apply_symm_apply] using hf
  pair_incidence := by
    intro u v huv
    rw [rows_pairCount,hpair u v huv]
    simp only [rows_siteAdj]
  faces_connected := rows_faces_connected s hcard hinj hfaces
  links_connected := fun v => rows_link_connected s hcard v (hlinks v)
  euler_faces := by rw [rows_length]; exact heuler
}


end
end DiskCovering.N12.Lower.Classification.ComplexTable
