module

public import DiskCovering.N12.Lower.Geometry.FiniteGraphDeletion
public import Mathlib.Data.Finset.Sum

@[expose] public section

/-!
# Gluing actual finite triangular complexes along a common edge

The input is the literal vertex set of every face.  The union uses a
tagged disjoint sum of the face indices, retaining both face identities.
The only intersection hypothesis is that a vertex in faces from both
sides is one of the two specified common endpoints.
-/

namespace DiskCovering.N12.Lower.Geometry.FiniteComplexGlue

open DiskCovering.N12.Lower.Geometry.FiniteGraphDeletion

open scoped Classical

noncomputable section

variable {V F G : Type*} [DecidableEq V]

def Occurs (s : F → Finset V) (v : V) : Prop := ∃ f, v ∈ s f

def SiteAdj (s : F → Finset V) (u v : V) : Prop :=
  u ≠ v ∧ ∃ f, u ∈ s f ∧ v ∈ s f

def siteGraph (s : F → Finset V) : SimpleGraph V where
  Adj := SiteAdj s
  symm := ⟨by rintro u v ⟨hne,f,hu,hv⟩; exact ⟨hne.symm,f,hv,hu⟩⟩
  loopless := ⟨by intro u hu; exact hu.1 rfl⟩

def faceGraph (s : F → Finset V) : SimpleGraph F where
  Adj f g := f ≠ g ∧ ∃ u v, u ≠ v ∧ u ∈ s f ∧ u ∈ s g ∧ v ∈ s f ∧ v ∈ s g
  symm := ⟨by
    rintro f g ⟨hne,u,v,huv,huf,hug,hvf,hvg⟩
    exact ⟨hne.symm,u,v,huv,hug,huf,hvg,hvf⟩⟩
  loopless := ⟨by intro f hf; exact hf.1 rfl⟩

def linkGraph (s : F → Finset V) (v : V) : SimpleGraph {u : V // SiteAdj s v u} where
  Adj a b := a ≠ b ∧ ∃ f, v ∈ s f ∧ a.val ∈ s f ∧ b.val ∈ s f
  symm := ⟨by rintro a b ⟨hne,f,hv,ha,hb⟩; exact ⟨hne.symm,f,hv,hb,ha⟩⟩
  loopless := ⟨by intro a ha; exact ha.1 rfl⟩

def unionFaces (s : F → Finset V) (t : G → Finset V) : F ⊕ G → Finset V :=
  Sum.elim s t

omit [DecidableEq V] in
theorem union_siteAdj_iff (s : F → Finset V) (t : G → Finset V) (u v : V) :
    SiteAdj (unionFaces s t) u v ↔ SiteAdj s u v ∨ SiteAdj t u v := by
  constructor
  · rintro ⟨hne,f,hu,hv⟩
    cases f with
    | inl f => exact Or.inl ⟨hne,f,hu,hv⟩
    | inr g => exact Or.inr ⟨hne,g,hu,hv⟩
  · rintro (⟨hne,f,hu,hv⟩ | ⟨hne,g,hu,hv⟩)
    · exact ⟨hne,Sum.inl f,hu,hv⟩
    · exact ⟨hne,Sum.inr g,hu,hv⟩

omit [DecidableEq V] in
theorem union_card_three (s : F → Finset V) (t : G → Finset V)
    (hs : ∀ f, (s f).card = 3) (ht : ∀ g, (t g).card = 3)
    (f : F ⊕ G) : (unionFaces s t f).card = 3 := by
  cases f with
  | inl f => exact hs f
  | inr g => exact ht g

theorem union_injective (s : F → Finset V) (t : G → Finset V)
    (hs : ∀ f, (s f).card = 3) (_ht : ∀ g, (t g).card = 3)
    (his : Function.Injective s) (hit : Function.Injective t)
    (a b : V) (hab : a ≠ b)
    (hcommon : ∀ f g v, v ∈ s f → v ∈ t g → v = a ∨ v = b) :
    Function.Injective (unionFaces s t) := by
  have hcross (f : F) (g : G) : s f ≠ t g := by
    intro heq
    have hsub : s f ⊆ {a,b} := by
      intro v hv
      have ht' : v ∈ t g := heq ▸ hv
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hcommon f g v hv ht'
    have hc := Finset.card_le_card hsub
    rw [hs f] at hc
    have hp : ({a,b} : Finset V).card = 2 := by simp [hab]
    rw [hp] at hc
    omega
  intro x y hxy
  cases x with
  | inl f =>
      cases y with
      | inl g => exact congrArg Sum.inl (his hxy)
      | inr g => exact False.elim (hcross f g hxy)
  | inr f =>
      cases y with
      | inl g => exact False.elim (hcross g f hxy.symm)
      | inr g => exact congrArg Sum.inr (hit hxy)

omit [DecidableEq V] in
theorem union_all_vertices (s : F → Finset V) (t : G → Finset V)
    (hcover : ∀ v, Occurs s v ∨ Occurs t v) : ∀ v, Occurs (unionFaces s t) v := by
  intro v
  rcases hcover v with ⟨f,hf⟩ | ⟨g,hg⟩
  · exact ⟨Sum.inl f,hf⟩
  · exact ⟨Sum.inr g,hg⟩

omit [DecidableEq V] in
theorem left_face_adj (s : F → Finset V) (t : G → Finset V)
    {f g : F} (hfg : (faceGraph s).Adj f g) :
    (faceGraph (unionFaces s t)).Adj (Sum.inl f) (Sum.inl g) := by
  obtain ⟨hne,u,v,huv,huf,hug,hvf,hvg⟩ := hfg
  exact ⟨fun heq => hne (Sum.inl.inj heq),u,v,huv,huf,hug,hvf,hvg⟩

omit [DecidableEq V] in
theorem right_face_adj (s : F → Finset V) (t : G → Finset V)
    {f g : G} (hfg : (faceGraph t).Adj f g) :
    (faceGraph (unionFaces s t)).Adj (Sum.inr f) (Sum.inr g) := by
  obtain ⟨hne,u,v,huv,huf,hug,hvf,hvg⟩ := hfg
  exact ⟨fun heq => hne (Sum.inr.inj heq),u,v,huv,huf,hug,hvf,hvg⟩

omit [DecidableEq V] in
theorem union_faces_connected (s : F → Finset V) (t : G → Finset V)
    (hs : (faceGraph s).Connected) (ht : (faceGraph t).Connected)
    (a b : V) (hab : a ≠ b)
    (heL : ∃ f, a ∈ s f ∧ b ∈ s f) (heR : ∃ g, a ∈ t g ∧ b ∈ t g) :
    (faceGraph (unionFaces s t)).Connected := by
  apply connected_of_two_images (faceGraph s) (faceGraph t)
    (faceGraph (unionFaces s t)) Sum.inl Sum.inr hs ht
    (fun _ _ he => (left_face_adj s t he).reachable)
    (fun _ _ he => (right_face_adj s t he).reachable)
  · intro f
    cases f with
    | inl f => exact Or.inl ⟨f,rfl⟩
    | inr g => exact Or.inr ⟨g,rfl⟩
  · obtain ⟨f,haf,hbf⟩ := heL
    obtain ⟨g,hag,hbg⟩ := heR
    refine ⟨f,g,?_⟩
    have he : (faceGraph (unionFaces s t)).Adj (Sum.inl f) (Sum.inr g) := by
      refine ⟨?_,a,b,hab,haf,hag,hbf,hbg⟩
      intro h
      cases h
    exact he.reachable

def leftNeighbor (s : F → Finset V) (t : G → Finset V) (v : V) :
    {u : V // SiteAdj s v u} → {u : V // SiteAdj (unionFaces s t) v u} :=
  fun u => ⟨u.val,(union_siteAdj_iff s t v u.val).2 (Or.inl u.property)⟩

def rightNeighbor (s : F → Finset V) (t : G → Finset V) (v : V) :
    {u : V // SiteAdj t v u} → {u : V // SiteAdj (unionFaces s t) v u} :=
  fun u => ⟨u.val,(union_siteAdj_iff s t v u.val).2 (Or.inr u.property)⟩

omit [DecidableEq V] in
theorem left_link_adj (s : F → Finset V) (t : G → Finset V) (v : V)
    {a b : {u : V // SiteAdj s v u}} (hab : (linkGraph s v).Adj a b) :
    (linkGraph (unionFaces s t) v).Adj (leftNeighbor s t v a) (leftNeighbor s t v b) := by
  obtain ⟨hne,f,hv,ha,hb⟩ := hab
  exact ⟨fun heq => hne (Subtype.ext (congrArg
    (fun x : {u : V // SiteAdj (unionFaces s t) v u} => x.val) heq)),
    Sum.inl f,hv,ha,hb⟩

omit [DecidableEq V] in
theorem right_link_adj (s : F → Finset V) (t : G → Finset V) (v : V)
    {a b : {u : V // SiteAdj t v u}} (hab : (linkGraph t v).Adj a b) :
    (linkGraph (unionFaces s t) v).Adj (rightNeighbor s t v a) (rightNeighbor s t v b) := by
  obtain ⟨hne,f,hv,ha,hb⟩ := hab
  exact ⟨fun heq => hne (Subtype.ext (congrArg
    (fun x : {u : V // SiteAdj (unionFaces s t) v u} => x.val) heq)),
    Sum.inr f,hv,ha,hb⟩

omit [DecidableEq V] in
theorem union_link_connected (s : F → Finset V) (t : G → Finset V) (v : V)
    (hcover : Occurs s v ∨ Occurs t v)
    (hs : Occurs s v → (linkGraph s v).Connected)
    (ht : Occurs t v → (linkGraph t v).Connected)
    (hcommon : Occurs s v → Occurs t v → ∃ w, SiteAdj s v w ∧ SiteAdj t v w) :
    (linkGraph (unionFaces s t) v).Connected := by
  classical
  by_cases hl : Occurs s v
  · by_cases hr : Occurs t v
    · apply connected_of_two_images (linkGraph s v) (linkGraph t v)
        (linkGraph (unionFaces s t) v) (leftNeighbor s t v) (rightNeighbor s t v)
        (hs hl) (ht hr)
        (fun _ _ he => (left_link_adj s t v he).reachable)
        (fun _ _ he => (right_link_adj s t v he).reachable)
      · intro z
        rcases (union_siteAdj_iff s t v z.val).1 z.property with hz | hz
        · exact Or.inl ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
        · exact Or.inr ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
      · obtain ⟨w,hwL,hwR⟩ := hcommon hl hr
        refine ⟨⟨w,hwL⟩,⟨w,hwR⟩,?_⟩
        have he : leftNeighbor s t v ⟨w,hwL⟩ = rightNeighbor s t v ⟨w,hwR⟩ :=
          Subtype.ext rfl
        rw [he]
    · have hsurj : Function.Surjective (leftNeighbor s t v) := by
        intro z
        rcases (union_siteAdj_iff s t v z.val).1 z.property with hz | hz
        · exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
        · obtain ⟨_,f,hv,_⟩ := hz
          exact False.elim (hr ⟨f,hv⟩)
      exact connected_of_surjective_reachable_map (linkGraph s v)
        (linkGraph (unionFaces s t) v) (leftNeighbor s t v) hsurj
        (fun _ _ he => (left_link_adj s t v he).reachable) (hs hl)
  · have hr : Occurs t v := hcover.resolve_left hl
    have hsurj : Function.Surjective (rightNeighbor s t v) := by
      intro z
      rcases (union_siteAdj_iff s t v z.val).1 z.property with hz | hz
      · obtain ⟨_,f,hv,_⟩ := hz
        exact False.elim (hl ⟨f,hv⟩)
      · exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
    exact connected_of_surjective_reachable_map (linkGraph t v)
      (linkGraph (unionFaces s t) v) (rightNeighbor s t v) hsurj
      (fun _ _ he => (right_link_adj s t v he).reachable) (ht hr)

omit [DecidableEq V] in
theorem union_links_connected (s : F → Finset V) (t : G → Finset V)
    (hs : ∀ v, Occurs s v → (linkGraph s v).Connected)
    (ht : ∀ v, Occurs t v → (linkGraph t v).Connected)
    (hcover : ∀ v, Occurs s v ∨ Occurs t v)
    (a b : V) (hab : a ≠ b)
    (hinter : ∀ v, Occurs s v → Occurs t v → v = a ∨ v = b)
    (heL : ∃ f, a ∈ s f ∧ b ∈ s f) (heR : ∃ g, a ∈ t g ∧ b ∈ t g) :
    ∀ v, (linkGraph (unionFaces s t) v).Connected := by
  intro v
  apply union_link_connected s t v (hcover v) (hs v) (ht v)
  intro hvL hvR
  obtain ⟨f,haL,hbL⟩ := heL
  obtain ⟨g,haR,hbR⟩ := heR
  rcases hinter v hvL hvR with rfl | rfl
  · exact ⟨b,⟨hab,f,haL,hbL⟩,⟨hab,g,haR,hbR⟩⟩
  · exact ⟨a,⟨hab.symm,f,hbL,haL⟩,⟨hab.symm,g,hbR,haR⟩⟩

section Incidence

variable [Fintype F] [Fintype G]

def pairCount (s : F → Finset V) (u v : V) : ℕ :=
  (Finset.univ.filter (fun f => u ∈ s f ∧ v ∈ s f)).card

theorem union_pairCount (s : F → Finset V) (t : G → Finset V) (u v : V) :
    pairCount (unionFaces s t) u v = pairCount s u v + pairCount t u v := by
  classical
  have he : (Finset.univ.filter (fun f : F ⊕ G => u ∈ unionFaces s t f ∧
      v ∈ unionFaces s t f)) =
      (Finset.univ.filter (fun f => u ∈ s f ∧ v ∈ s f)).disjSum
        (Finset.univ.filter (fun g => u ∈ t g ∧ v ∈ t g)) := by
    ext f
    constructor
    · intro hf
      have hm := (Finset.mem_filter.mp hf).2
      cases f with
      | inl f =>
        exact Finset.inl_mem_disjSum.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩)
      | inr g =>
        exact Finset.inr_mem_disjSum.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩)
    · intro hf
      cases f with
      | inl f =>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hf)).2⟩
      | inr g =>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hf)).2⟩
  unfold pairCount
  rw [he,Finset.card_disjSum]

theorem pairCount_eq_zero_of_not_adj (s : F → Finset V) {u v : V}
    (hne : u ≠ v) (ha : ¬ SiteAdj s u v) : pairCount s u v = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro f _ hf
  exact ha ⟨hne,f,hf⟩

def commonPair (a b u v : V) : Prop := (u = a ∧ v = b) ∨ (u = b ∧ v = a)

omit [DecidableEq V] [Fintype F] [Fintype G] in
theorem common_pair_of_overlap (s : F → Finset V) (t : G → Finset V)
    (a b : V) (hcommon : ∀ f g v, v ∈ s f → v ∈ t g → v = a ∨ v = b)
    {u v : V} (hs : SiteAdj s u v) (ht : SiteAdj t u v) : commonPair a b u v := by
  obtain ⟨hne,f,huf,hvf⟩ := hs
  obtain ⟨_,g,hug,hvg⟩ := ht
  rcases hcommon f g u huf hug with rfl | rfl <;>
    rcases hcommon f g v hvf hvg with rfl | rfl <;>
    simp_all [commonPair]

/-- The glued boundary consists of the two source boundaries with their
common edge removed.  The common edge has incidence two after gluing. -/
theorem union_pair_incidence (s : F → Finset V) (t : G → Finset V)
    (boundaryL boundaryR : V → V → Prop) (a b : V)
    (hs : ∀ u v, u ≠ v → pairCount s u v =
      if boundaryL u v then 1 else if SiteAdj s u v then 2 else 0)
    (ht : ∀ u v, u ≠ v → pairCount t u v =
      if boundaryR u v then 1 else if SiteAdj t u v then 2 else 0)
    (hcommon : ∀ f g v, v ∈ s f → v ∈ t g → v = a ∨ v = b)
    (hedge : ∀ u v, commonPair a b u v → boundaryL u v ∧ boundaryR u v)
    (u v : V) (hne : u ≠ v) :
    pairCount (unionFaces s t) u v =
      if (boundaryL u v ∨ boundaryR u v) ∧ ¬ commonPair a b u v then 1
      else if SiteAdj (unionFaces s t) u v then 2 else 0 := by
  classical
  have hbs : boundaryL u v → SiteAdj s u v := by
    intro hb
    by_contra hn
    have hz := pairCount_eq_zero_of_not_adj s hne hn
    rw [hs u v hne,ite_eq_left hb] at hz
    omega
  have hbt : boundaryR u v → SiteAdj t u v := by
    intro hb
    by_contra hn
    have hz := pairCount_eq_zero_of_not_adj t hne hn
    rw [ht u v hne,ite_eq_left hb] at hz
    omega
  rw [union_pairCount,hs u v hne,ht u v hne]
  by_cases hp : commonPair a b u v
  · have hb := hedge u v hp
    have ha : SiteAdj (unionFaces s t) u v :=
      (union_siteAdj_iff s t u v).2 (Or.inl (hbs hb.1))
    simp only [hb.1,hb.2,hp,ha,not_true_eq_false,and_false,ite_true,ite_false]
  · have hover : ¬ (SiteAdj s u v ∧ SiteAdj t u v) :=
      fun ha => hp (common_pair_of_overlap s t a b hcommon ha.1 ha.2)
    rw [union_siteAdj_iff]
    by_cases hL : SiteAdj s u v <;> by_cases hR : SiteAdj t u v <;>
      by_cases hbL : boundaryL u v <;> by_cases hbR : boundaryR u v <;>
      simp_all

end Incidence


end
end DiskCovering.N12.Lower.Geometry.FiniteComplexGlue
