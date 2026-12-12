module

public import DiskCovering.N12.Lower.Geometry.FiniteComplexPuncture

@[expose] public section

/-!
# Intrinsic recovery of both face systems after edge gluing

Equality of the complete glued face sets gives equality of the actual
skeleton.  Its component containing a fixed non-common boundary vertex
recovers the first site set.  Three-vertex faces cannot migrate to the
other side, whose intersection with it has only two vertices.
-/

namespace DiskCovering.N12.Lower.Geometry.FiniteComplexGlue

open scoped Classical

noncomputable section

variable {V F G H K : Type*} [DecidableEq V]

def SameFaces (s : F → Finset V) (t : G → Finset V) : Prop :=
  (∀ f, ∃ g, s f = t g) ∧ (∀ g, ∃ f, s f = t g)

omit [DecidableEq V] in
theorem SameFaces.symm {s : F → Finset V} {t : G → Finset V}
    (h : SameFaces s t) : SameFaces t s := by
  constructor
  · intro g
    obtain ⟨f,hf⟩ := h.2 g
    exact ⟨f,hf.symm⟩
  · intro f
    obtain ⟨g,hg⟩ := h.1 f
    exact ⟨g,hg.symm⟩

omit [DecidableEq V] in
theorem SameFaces.occurs {s : F → Finset V} {t : G → Finset V}
    (h : SameFaces s t) (v : V) : Occurs s v ↔ Occurs t v := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨g,hfg⟩ := h.1 f
    exact ⟨g,hfg ▸ hf⟩
  · rintro ⟨g,hg⟩
    obtain ⟨f,hfg⟩ := h.2 g
    exact ⟨f,hfg.symm ▸ hg⟩

omit [DecidableEq V] in
theorem SameFaces.siteGraph {s : F → Finset V} {t : G → Finset V}
    (h : SameFaces s t) : siteGraph s = siteGraph t := by
  ext u v
  constructor
  · rintro ⟨hne,f,hu,hv⟩
    obtain ⟨g,heq⟩ := h.1 f
    exact ⟨hne,g,heq ▸ hu,heq ▸ hv⟩
  · rintro ⟨hne,g,hu,hv⟩
    obtain ⟨f,heq⟩ := h.2 g
    exact ⟨hne,f,heq.symm ▸ hu,heq.symm ▸ hv⟩

omit [DecidableEq V] in
theorem SameFaces.union_swap {s : F → Finset V} {t : G → Finset V}
    {s' : H → Finset V} {t' : K → Finset V}
    (h : SameFaces (unionFaces s t) (unionFaces s' t')) :
    SameFaces (unionFaces t s) (unionFaces t' s') := by
  constructor
  · intro f
    cases f with
    | inl g =>
        obtain ⟨q,hq⟩ := h.1 (Sum.inr g)
        cases q with
        | inl u => exact ⟨Sum.inr u,hq⟩
        | inr v => exact ⟨Sum.inl v,hq⟩
    | inr g =>
        obtain ⟨q,hq⟩ := h.1 (Sum.inl g)
        cases q with
        | inl u => exact ⟨Sum.inr u,hq⟩
        | inr v => exact ⟨Sum.inl v,hq⟩
  · intro f
    cases f with
    | inl g =>
        obtain ⟨q,hq⟩ := h.2 (Sum.inr g)
        cases q with
        | inl u => exact ⟨Sum.inr u,hq⟩
        | inr v => exact ⟨Sum.inl v,hq⟩
    | inr g =>
        obtain ⟨q,hq⟩ := h.2 (Sum.inl g)
        cases q with
        | inl u => exact ⟨Sum.inr u,hq⟩
        | inr v => exact ⟨Sum.inl v,hq⟩

theorem left_occurs_recovered (s : F → Finset V) (t : G → Finset V)
    (s' : H → Finset V) (t' : K → Finset V) (a b p : V)
    (hfaces : SameFaces (unionFaces s t) (unionFaces s' t'))
    (hcommon : ∀ f g v, v ∈ s f → v ∈ t g → v = a ∨ v = b)
    (hcommon' : ∀ f g v, v ∈ s' f → v ∈ t' g → v = a ∨ v = b)
    (hc : (awaySiteGraph s a b).Connected) (hc' : (awaySiteGraph s' a b).Connected)
    (hpa : p ≠ a) (hpb : p ≠ b) (hp : Occurs s p) (hp' : Occurs s' p)
    (ha : Occurs s a) (hb : Occurs s b) (ha' : Occurs s' a) (hb' : Occurs s' b) :
    ∀ v, Occurs s v ↔ Occurs s' v := by
  intro v
  by_cases hva : v = a
  · subst v
    exact iff_of_true ha ha'
  by_cases hvb : v = b
  · subst v
    exact iff_of_true hb hb'
  have he : puncturedGraph (unionFaces s t) a b = puncturedGraph (unionFaces s' t') a b := by
    unfold puncturedGraph
    rw [hfaces.siteGraph]
  have h1 := punctured_left_component s t a b hcommon hc
    ⟨p,hpa,hpb⟩ ⟨v,hva,hvb⟩ hp
  have h2 := punctured_left_component s' t' a b hcommon' hc'
    ⟨p,hpa,hpb⟩ ⟨v,hva,hvb⟩ hp'
  rw [he] at h1
  exact h1.symm.trans h2

omit [DecidableEq V] in
theorem right_occurs_iff_not_left (s : F → Finset V) (t : G → Finset V) (a b v : V)
    (hcommon : ∀ f g v, v ∈ s f → v ∈ t g → v = a ∨ v = b)
    (hcover : Occurs s v ∨ Occurs t v) (hva : v ≠ a) (hvb : v ≠ b) :
    Occurs t v ↔ ¬ Occurs s v := by
  constructor
  · rintro ⟨g,hg⟩ ⟨f,hf⟩
    rcases hcommon f g v hf hg with ha | hb
    · exact hva ha
    · exact hvb hb
  · intro hn
    exact hcover.resolve_left hn

theorem right_occurs_recovered (s : F → Finset V) (t : G → Finset V)
    (s' : H → Finset V) (t' : K → Finset V) (a b : V)
    (hleft : ∀ v, Occurs s v ↔ Occurs s' v)
    (hcommon : ∀ f g v, v ∈ s f → v ∈ t g → v = a ∨ v = b)
    (hcommon' : ∀ f g v, v ∈ s' f → v ∈ t' g → v = a ∨ v = b)
    (hcover : ∀ v, Occurs s v ∨ Occurs t v)
    (hcover' : ∀ v, Occurs s' v ∨ Occurs t' v)
    (ha : Occurs t a) (hb : Occurs t b) (ha' : Occurs t' a) (hb' : Occurs t' b) :
    ∀ v, Occurs t v ↔ Occurs t' v := by
  intro v
  by_cases hva : v = a
  · subst v
    exact iff_of_true ha ha'
  by_cases hvb : v = b
  · subst v
    exact iff_of_true hb hb'
  rw [right_occurs_iff_not_left s t a b v hcommon (hcover v) hva hvb,
    right_occurs_iff_not_left s' t' a b v hcommon' (hcover' v) hva hvb,hleft v]

theorem no_cross_face (s : F → Finset V) (s' : H → Finset V) (t' : K → Finset V)
    (a b : V) (hab : a ≠ b)
    (hleft : ∀ v, Occurs s v → Occurs s' v)
    (hcommon : ∀ f g v, v ∈ s' f → v ∈ t' g → v = a ∨ v = b)
    (hcard : ∀ g, (t' g).card = 3) (f : F) (g : K) : s f ≠ t' g := by
  intro heq
  have hsub : t' g ⊆ {a,b} := by
    intro v hv
    have hv' : v ∈ s f := heq.symm ▸ hv
    obtain ⟨q,hq⟩ := hleft v ⟨f,hv'⟩
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hcommon q g v hq hv
  have hc := Finset.card_le_card hsub
  rw [hcard g] at hc
  have hp : ({a,b} : Finset V).card = 2 := by simp [hab]
  rw [hp] at hc
  omega

/-- Once the site side is intrinsically identified, every entire face on
that side is recovered, in both directions. -/
theorem side_faces_recovered (s : F → Finset V) (t : G → Finset V)
    (s' : H → Finset V) (t' : K → Finset V) (a b : V) (hab : a ≠ b)
    (hfaces : SameFaces (unionFaces s t) (unionFaces s' t'))
    (hleft : ∀ v, Occurs s v ↔ Occurs s' v)
    (hcommon : ∀ f g v, v ∈ s f → v ∈ t g → v = a ∨ v = b)
    (hcommon' : ∀ f g v, v ∈ s' f → v ∈ t' g → v = a ∨ v = b)
    (ht : ∀ g, (t g).card = 3) (ht' : ∀ g, (t' g).card = 3) : SameFaces s s' := by
  constructor
  · intro f
    obtain ⟨q,hq⟩ := hfaces.1 (Sum.inl f)
    cases q with
    | inl f' => exact ⟨f',hq⟩
    | inr g' =>
      exact False.elim
        (no_cross_face s s' t' a b hab (fun v => (hleft v).1) hcommon' ht' f g' hq)
  · intro f'
    obtain ⟨q,hq⟩ := hfaces.2 (Sum.inl f')
    cases q with
    | inl f => exact ⟨f,hq⟩
    | inr g =>
      exact False.elim
        (no_cross_face s' s t a b hab (fun v => (hleft v).2) hcommon ht f' g hq.symm)

theorem SameFaces.of_image_eq [Fintype F] [Fintype G]
    {s : F → Finset V} {t : G → Finset V}
    (he : Finset.univ.image s = Finset.univ.image t) : SameFaces s t := by
  constructor
  · intro f
    have hm : s f ∈ Finset.univ.image t := by rw [← he]; exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩
    obtain ⟨g,_,hg⟩ := Finset.mem_image.mp hm
    exact ⟨g,hg.symm⟩
  · intro g
    have hm : t g ∈ Finset.univ.image s := by rw [he]; exact Finset.mem_image.mpr ⟨g,Finset.mem_univ _,rfl⟩
    obtain ⟨f,_,hf⟩ := Finset.mem_image.mp hm
    exact ⟨f,hf⟩

theorem SameFaces.image_eq [Fintype F] [Fintype G]
    {s : F → Finset V} {t : G → Finset V} (h : SameFaces s t) :
    Finset.univ.image s = Finset.univ.image t := by
  ext q
  constructor
  · rintro hq
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨g,hg⟩ := h.1 f
    exact Finset.mem_image.mpr ⟨g,Finset.mem_univ _,hg.symm⟩
  · rintro hq
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨f,hf⟩ := h.2 g
    exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,hf⟩


end
end DiskCovering.N12.Lower.Geometry.FiniteComplexGlue
