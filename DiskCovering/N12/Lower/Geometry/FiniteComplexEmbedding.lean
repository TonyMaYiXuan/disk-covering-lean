module

public import DiskCovering.N12.Lower.Geometry.FiniteComplexGlue

@[expose] public section

/-! Injective vertex relabeling of literal finite face systems.  Faces
retain their indices; only their actual vertex sets are mapped. -/

namespace DiskCovering.N12.Lower.Geometry.FiniteComplexGlue

open DiskCovering.N12.Lower.Geometry.FiniteGraphDeletion
open scoped Classical

noncomputable section

variable {V W F : Type*}

def mappedFaces (e : V ↪ W) (s : F → Finset V) : F → Finset W :=
  fun f => (s f).map e

theorem mapped_mem (e : V ↪ W) (s : F → Finset V) (f : F) (w : W) :
    w ∈ mappedFaces e s f ↔ ∃ v, v ∈ s f ∧ e v = w := by
  simp only [mappedFaces,Finset.mem_map]

theorem mapped_mem_apply (e : V ↪ W) (s : F → Finset V) (f : F) (v : V) :
    e v ∈ mappedFaces e s f ↔ v ∈ s f := by
  rw [mapped_mem]
  constructor
  · rintro ⟨u,hu,he⟩
    have heq := e.injective he
    simpa only [heq] using hu
  · intro hv
    exact ⟨v,hv,rfl⟩

theorem mapped_card (e : V ↪ W) (s : F → Finset V) (f : F) :
    (mappedFaces e s f).card = (s f).card := Finset.card_map _

theorem mapped_injective (e : V ↪ W) (s : F → Finset V) (hs : Function.Injective s) :
    Function.Injective (mappedFaces e s) := by
  intro f g heq
  apply hs
  ext v
  have hm : e v ∈ mappedFaces e s f ↔ e v ∈ mappedFaces e s g := by rw [heq]
  simpa only [mapped_mem_apply] using hm

theorem mapped_occurs (e : V ↪ W) (s : F → Finset V) (w : W) :
    Occurs (mappedFaces e s) w ↔ ∃ v, e v = w ∧ Occurs s v := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨v,hv,he⟩ := (mapped_mem e s f w).1 hf
    exact ⟨v,he,f,hv⟩
  · rintro ⟨v,rfl,f,hf⟩
    exact ⟨f,(mapped_mem_apply e s f v).2 hf⟩

theorem mapped_siteAdj (e : V ↪ W) (s : F → Finset V) (u v : V) :
    SiteAdj (mappedFaces e s) (e u) (e v) ↔ SiteAdj s u v := by
  constructor
  · rintro ⟨hne,f,hu,hv⟩
    exact ⟨fun heq => hne (congrArg e heq),f,
      (mapped_mem_apply e s f u).1 hu,(mapped_mem_apply e s f v).1 hv⟩
  · rintro ⟨hne,f,hu,hv⟩
    exact ⟨e.injective.ne hne,f,
      (mapped_mem_apply e s f u).2 hu,(mapped_mem_apply e s f v).2 hv⟩

theorem mapped_face_adj (e : V ↪ W) (s : F → Finset V) {f g : F}
    (hfg : (faceGraph s).Adj f g) : (faceGraph (mappedFaces e s)).Adj f g := by
  obtain ⟨hne,u,v,huv,huf,hug,hvf,hvg⟩ := hfg
  exact ⟨hne,e u,e v,e.injective.ne huv,
    (mapped_mem_apply e s f u).2 huf,(mapped_mem_apply e s g u).2 hug,
    (mapped_mem_apply e s f v).2 hvf,(mapped_mem_apply e s g v).2 hvg⟩

theorem mapped_faces_connected (e : V ↪ W) (s : F → Finset V)
    (hs : (faceGraph s).Connected) : (faceGraph (mappedFaces e s)).Connected :=
  connected_of_surjective_reachable_map (faceGraph s) (faceGraph (mappedFaces e s))
    id (fun f => ⟨f,rfl⟩) (fun _ _ hf => (mapped_face_adj e s hf).reachable) hs

theorem mapped_link_connected (e : V ↪ W) (s : F → Finset V) (v : V)
    (hs : (linkGraph s v).Connected) : (linkGraph (mappedFaces e s) (e v)).Connected := by
  let f : {u : V // SiteAdj s v u} → {w : W // SiteAdj (mappedFaces e s) (e v) w} :=
    fun u => ⟨e u.val,(mapped_siteAdj e s v u.val).2 u.property⟩
  have hsurj : Function.Surjective f := by
    intro w
    obtain ⟨hne,k,hvk,hwk⟩ := w.property
    obtain ⟨u,hu,heu⟩ := (mapped_mem e s k w.val).1 hwk
    have hv := (mapped_mem_apply e s k v).1 hvk
    have hne' : v ≠ u := by
      intro heq
      exact hne ((congrArg e heq).trans heu)
    refine ⟨⟨u,hne',k,hv,hu⟩,Subtype.ext heu⟩
  apply connected_of_surjective_reachable_map (linkGraph s v)
    (linkGraph (mappedFaces e s) (e v)) f hsurj ?_ hs
  intro a b hab
  obtain ⟨hne,k,hv,ha,hb⟩ := hab
  have hh : (linkGraph (mappedFaces e s) (e v)).Adj (f a) (f b) := by
    refine ⟨?_,k,(mapped_mem_apply e s k v).2 hv,
      (mapped_mem_apply e s k a.val).2 ha,(mapped_mem_apply e s k b.val).2 hb⟩
    intro heq
    exact hne (Subtype.ext (e.injective (congrArg Subtype.val heq)))
  exact hh.reachable

theorem mapped_links_at_occurring (e : V ↪ W) (s : F → Finset V)
    (hs : ∀ v, Occurs s v → (linkGraph s v).Connected)
    (w : W) (hw : Occurs (mappedFaces e s) w) :
    (linkGraph (mappedFaces e s) w).Connected := by
  obtain ⟨v,rfl,hv⟩ := (mapped_occurs e s w).1 hw
  exact mapped_link_connected e s v (hs v hv)

def mappedBoundary (e : V ↪ W) (boundary : V → V → Prop) (u v : W) : Prop :=
  ∃ a b, e a = u ∧ e b = v ∧ boundary a b

theorem mappedBoundary_apply (e : V ↪ W) (boundary : V → V → Prop) (u v : V) :
    mappedBoundary e boundary (e u) (e v) ↔ boundary u v := by
  constructor
  · rintro ⟨a,b,ha,hb,hbnd⟩
    have hau := e.injective ha
    have hbv := e.injective hb
    simpa only [hau,hbv] using hbnd
  · intro hb
    exact ⟨u,v,rfl,rfl,hb⟩

section Finite

variable [Fintype F] [DecidableEq V] [DecidableEq W]

theorem mapped_pairCount (e : V ↪ W) (s : F → Finset V) (u v : V) :
    pairCount (mappedFaces e s) (e u) (e v) = pairCount s u v := by
  simp only [pairCount,mapped_mem_apply]

theorem mapped_pair_incidence (e : V ↪ W) (s : F → Finset V)
    (boundary : V → V → Prop)
    (hs : ∀ u v, u ≠ v → pairCount s u v =
      if boundary u v then 1 else if SiteAdj s u v then 2 else 0)
    (u v : W) (hne : u ≠ v) :
    pairCount (mappedFaces e s) u v =
      if mappedBoundary e boundary u v then 1
      else if SiteAdj (mappedFaces e s) u v then 2 else 0 := by
  by_cases hu : ∃ a, e a = u
  · by_cases hv : ∃ b, e b = v
    · obtain ⟨a,rfl⟩ := hu
      obtain ⟨b,rfl⟩ := hv
      rw [mapped_pairCount,hs a b (fun hab => hne (congrArg e hab))]
      simp only [mappedBoundary_apply,mapped_siteAdj]
    · have hb : ¬ mappedBoundary e boundary u v := by
        rintro ⟨a,b,_,hb,_⟩
        exact hv ⟨b,hb⟩
      have ha : ¬ SiteAdj (mappedFaces e s) u v := by
        rintro ⟨_,f,_,hfv⟩
        obtain ⟨b,_,hb⟩ := (mapped_mem e s f v).1 hfv
        exact hv ⟨b,hb⟩
      rw [pairCount_eq_zero_of_not_adj _ hne ha]
      simp only [hb,ha,ite_false]
  · have hb : ¬ mappedBoundary e boundary u v := by
      rintro ⟨a,b,ha,_,_⟩
      exact hu ⟨a,ha⟩
    have ha : ¬ SiteAdj (mappedFaces e s) u v := by
      rintro ⟨_,f,hfu,_⟩
      obtain ⟨a,_,ha⟩ := (mapped_mem e s f u).1 hfu
      exact hu ⟨a,ha⟩
    rw [pairCount_eq_zero_of_not_adj _ hne ha]
    simp only [hb,ha,ite_false]

end Finite
end
end DiskCovering.N12.Lower.Geometry.FiniteComplexGlue
