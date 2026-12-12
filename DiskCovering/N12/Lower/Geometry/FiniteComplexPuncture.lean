module

public import DiskCovering.N12.Lower.Geometry.FiniteComplexGlue

@[expose] public section

/-!
# Recovering the two sides of an edge gluing

Deleting the two endpoints of a boundary edge leaves the actual
skeleton of a triangular disk connected.  Adjacent distinct faces still
share a surviving vertex, since the removed edge had only one incident
face.  Therefore the two sides of a glued edge are exactly the two
components after deletion of its endpoints, and can be recovered without
remembering the original vertex partition.
-/

namespace DiskCovering.N12.Lower.Geometry.FiniteComplexGlue

open DiskCovering.N12.Lower.Geometry.FiniteGraphDeletion
open scoped Classical

noncomputable section

variable {V F G : Type*} [DecidableEq V]

abbrev Away (a b : V) := {v : V // v ≠ a ∧ v ≠ b}

abbrev AwaySite (s : F → Finset V) (a b : V) :=
  {v : V // Occurs s v ∧ v ≠ a ∧ v ≠ b}

def awaySiteGraph (s : F → Finset V) (a b : V) : SimpleGraph (AwaySite s a b) :=
  (siteGraph s).induce {v | Occurs s v ∧ v ≠ a ∧ v ≠ b}

def puncturedGraph (s : F → Finset V) (a b : V) : SimpleGraph (Away a b) :=
  (siteGraph s).induce {v | v ≠ a ∧ v ≠ b}

theorem face_has_away (s : F → Finset V) (hcard : ∀ f, (s f).card = 3)
    (a b : V) (hab : a ≠ b) (f : F) : ∃ v, v ∈ s f ∧ v ≠ a ∧ v ≠ b := by
  by_contra hn
  have hsub : s f ⊆ {a,b} := by
    intro v hv
    by_cases ha : v = a
    · simp only [ha,Finset.mem_insert_self]
    · by_cases hb : v = b
      · simp only [hb,Finset.mem_insert,Finset.mem_singleton,or_true]
      · exact False.elim (hn ⟨v,hv,ha,hb⟩)
  have hc := Finset.card_le_card hsub
  rw [hcard f] at hc
  have hp : ({a,b} : Finset V).card = 2 := by simp [hab]
  rw [hp] at hc
  omega

theorem adjacent_faces_share_away (s : F → Finset V) (a b : V)
    (hunique : ∀ f g, a ∈ s f → b ∈ s f → a ∈ s g → b ∈ s g → f = g)
    {f g : F} (hfg : (faceGraph s).Adj f g) :
    ∃ v, v ≠ a ∧ v ≠ b ∧ v ∈ s f ∧ v ∈ s g := by
  obtain ⟨hne,u,v,huv,huf,hug,hvf,hvg⟩ := hfg
  by_contra hn
  have hu : u = a ∨ u = b := by
    by_cases ha : u = a
    · exact Or.inl ha
    · by_cases hb : u = b
      · exact Or.inr hb
      · exact False.elim (hn ⟨u,ha,hb,huf,hug⟩)
  have hv : v = a ∨ v = b := by
    by_cases ha : v = a
    · exact Or.inl ha
    · by_cases hb : v = b
      · exact Or.inr hb
      · exact False.elim (hn ⟨v,ha,hb,hvf,hvg⟩)
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact huv rfl
  · exact hne (hunique f g huf hvf hug hvg)
  · exact hne (hunique f g hvf huf hvg hug)
  · exact huv rfl

theorem away_in_face_reachable (s : F → Finset V) (a b : V) (f : F)
    (u v : AwaySite s a b) (hu : u.val ∈ s f) (hv : v.val ∈ s f) :
    (awaySiteGraph s a b).Reachable u v := by
  by_cases heq : u = v
  · subst v
    exact SimpleGraph.Reachable.rfl
  · have he : (awaySiteGraph s a b).Adj u v :=
      ⟨fun hval => heq (Subtype.ext hval),f,hu,hv⟩
    exact he.reachable

/-- The actual surviving site set is connected after deletion of the
endpoints of a boundary edge. -/
theorem away_sites_connected (s : F → Finset V)
    (hcard : ∀ f, (s f).card = 3) (hc : (faceGraph s).Connected)
    (a b : V) (hab : a ≠ b)
    (hunique : ∀ f g, a ∈ s f → b ∈ s f → a ∈ s g → b ∈ s g → f = g) :
    (awaySiteGraph s a b).Connected := by
  let pick : F → AwaySite s a b := fun f =>
    let v := Classical.choose (face_has_away s hcard a b hab f)
    let hv := Classical.choose_spec (face_has_away s hcard a b hab f)
    ⟨v,⟨f,hv.1⟩,hv.2⟩
  have hp (f : F) : (pick f).val ∈ s f :=
    (Classical.choose_spec (face_has_away s hcard a b hab f)).1
  have hstep (f g : F) (hfg : (faceGraph s).Adj f g) :
      (awaySiteGraph s a b).Reachable (pick f) (pick g) := by
    obtain ⟨v,hva,hvb,hvf,hvg⟩ := adjacent_faces_share_away s a b hunique hfg
    let w : AwaySite s a b := ⟨v,⟨f,hvf⟩,hva,hvb⟩
    exact (away_in_face_reachable s a b f (pick f) w (hp f) hvf).trans
      (away_in_face_reachable s a b g w (pick g) hvg (hp g))
  obtain ⟨f⟩ := hc.nonempty
  let : Nonempty (AwaySite s a b) := ⟨pick f⟩
  refine ⟨?_⟩
  intro u v
  obtain ⟨f,huf⟩ := u.property.1
  obtain ⟨g,hvg⟩ := v.property.1
  exact (away_in_face_reachable s a b f u (pick f) huf (hp f)).trans
    ((reachable_map (faceGraph s) (awaySiteGraph s a b) pick hstep (hc.preconnected f g)).trans
      (away_in_face_reachable s a b g (pick g) v (hp g) hvg))

theorem pairCount_one_unique [Fintype F] (s : F → Finset V) (a b : V)
    (hc : pairCount s a b = 1) :
    ∀ f g, a ∈ s f → b ∈ s f → a ∈ s g → b ∈ s g → f = g := by
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hc
  intro f g haf hbf hag hbg
  have hf : f = k := by
    have hm : f ∈ Finset.univ.filter (fun q => a ∈ s q ∧ b ∈ s q) := by
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨haf,hbf⟩
    simpa only [hk,Finset.mem_singleton] using hm
  have hg : g = k := by
    have hm : g ∈ Finset.univ.filter (fun q => a ∈ s q ∧ b ∈ s q) := by
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨hag,hbg⟩
    simpa only [hk,Finset.mem_singleton] using hm
  exact hf.trans hg.symm

omit [DecidableEq V] in
theorem punctured_edge_side (s : F → Finset V) (t : G → Finset V) (a b : V)
    (hcommon : ∀ f g v, v ∈ s f → v ∈ t g → v = a ∨ v = b)
    {u v : Away a b} (huv : (puncturedGraph (unionFaces s t) a b).Adj u v) :
    Occurs s u.val ↔ Occurs s v.val := by
  rcases (union_siteAdj_iff s t u.val v.val).1 huv with hs | ht
  · obtain ⟨_,f,huf,hvf⟩ := hs
    exact ⟨fun _ => ⟨f,hvf⟩,fun _ => ⟨f,huf⟩⟩
  · obtain ⟨_,g,hug,hvg⟩ := ht
    constructor
    · rintro ⟨f,huf⟩
      rcases hcommon f g u.val huf hug with ha | hb
      · exact False.elim (u.property.1 ha)
      · exact False.elim (u.property.2 hb)
    · rintro ⟨f,hvf⟩
      rcases hcommon f g v.val hvf hvg with ha | hb
      · exact False.elim (v.property.1 ha)
      · exact False.elim (v.property.2 hb)

omit [DecidableEq V] in
/-- The left-side site set is one intrinsic component of the glued
skeleton with the common endpoints removed. -/
theorem punctured_left_component (s : F → Finset V) (t : G → Finset V) (a b : V)
    (hcommon : ∀ f g v, v ∈ s f → v ∈ t g → v = a ∨ v = b)
    (hc : (awaySiteGraph s a b).Connected)
    (u v : Away a b) (hu : Occurs s u.val) :
    (puncturedGraph (unionFaces s t) a b).Reachable u v ↔ Occurs s v.val := by
  constructor
  · intro hreach
    have hprop : Occurs s u.val ↔ Occurs s v.val := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
      induction hreach with
      | refl => exact Iff.rfl
      | @tail x y hxy hadj ih =>
          exact ih.trans (punctured_edge_side s t a b hcommon hadj)
    exact hprop.1 hu
  · intro hv
    let f : AwaySite s a b → Away a b := fun w => ⟨w.val,w.property.2⟩
    have hstep (x y : AwaySite s a b) (hxy : (awaySiteGraph s a b).Adj x y) :
        (puncturedGraph (unionFaces s t) a b).Reachable (f x) (f y) := by
      have he : (puncturedGraph (unionFaces s t) a b).Adj (f x) (f y) :=
        (union_siteAdj_iff s t x.val y.val).2 (Or.inl hxy)
      exact he.reachable
    let u' : AwaySite s a b := ⟨u.val,hu,u.property⟩
    let v' : AwaySite s a b := ⟨v.val,hv,v.property⟩
    have hr := reachable_map (awaySiteGraph s a b)
      (puncturedGraph (unionFaces s t) a b) f hstep (hc.preconnected u' v')
    simpa only [f,u',v'] using hr


end
end DiskCovering.N12.Lower.Geometry.FiniteComplexGlue
