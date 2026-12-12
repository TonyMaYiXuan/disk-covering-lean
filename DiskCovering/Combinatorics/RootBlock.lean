module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.ByContra

@[expose] public section

/-!
The finite root block, expressed using deletion of one original vertex.
All paths use the original relation.  In particular, there is no graph
reconstruction after a disk is removed.  A least root-side component gives
an actual separator belonging to the root block itself.
-/

namespace DiskCovering.Combinatorics.RootBlock

open Relation
open scoped Classical
noncomputable section

variable {V : Type*} (R : V → V → Prop)

def edgeWithout (s x y : V) : Prop := x≠s ∧ y≠s ∧ R x y

def Avoid (s x y : V) : Prop :=
  x≠s ∧ y≠s ∧ ReflTransGen (edgeWithout R s) x y

def NonCut (s : V) : Prop :=
  ∀ x y, x≠s → y≠s → ReflTransGen R x y → Avoid R s x y

theorem reachable_map {W : Type*} (S : W → W → Prop) (f : V → W)
    (hf : ∀ x y, R x y → S (f x) (f y)) {x y : V}
    (h : ReflTransGen R x y) : ReflTransGen S (f x) (f y) := by
  induction h with
  | refl => exact .refl
  | tail hp he ih => exact ih.tail (hf _ _ he)

theorem reachable_symm (hsymm : ∀ x y, R x y → R y x) {x y : V}
    (h : ReflTransGen R x y) : ReflTransGen R y x := by
  induction h with
  | refl => exact .refl
  | tail hp he ih => exact (ReflTransGen.single (hsymm _ _ he)).trans ih

theorem avoid_refl {s x : V} (hx : x≠s) : Avoid R s x x := ⟨hx,hx,.refl⟩

theorem avoid_single {s x y : V} (hx : x≠s) (hy : y≠s) (hxy : R x y) :
    Avoid R s x y := ⟨hx,hy,.single ⟨hx,hy,hxy⟩⟩

theorem Avoid.trans {s x y z : V} (hxy : Avoid R s x y) (hyz : Avoid R s y z) :
    Avoid R s x z := ⟨hxy.1,hyz.2.1,hxy.2.2.trans hyz.2.2⟩

theorem Avoid.tail {s x y z : V} (hxy : Avoid R s x y) (hz : z≠s) (hyz : R y z) :
    Avoid R s x z := ⟨hxy.1,hz,hxy.2.2.tail ⟨hxy.2.1,hz,hyz⟩⟩

theorem Avoid.reachable {s x y : V} (h : Avoid R s x y) : ReflTransGen R x y := by
  exact reachable_map (edgeWithout R s) R id (fun _ _ he => he.2.2) h.2.2

theorem Avoid.symm (hsymm : ∀ x y, R x y → R y x)
    {s x y : V} (h : Avoid R s x y) : Avoid R s y x := by
  refine ⟨h.2.1,h.1,?_⟩
  exact reachable_symm (edgeWithout R s)
    (fun _ _ he => ⟨he.2.1,he.1,hsymm _ _ he.2.2⟩) h.2.2

/-- A path either avoids s, or its first encounter with s has a predecessor
reachable without s.  Repeated vertices do not affect the statement. -/
theorem reachable_or_boundary {s root x : V} (hroot : root≠s)
    (h : ReflTransGen R root x) :
    Avoid R s root x ∨ ∃ p, Avoid R s root p ∧ R p s := by
  induction h with
  | refl => exact Or.inl (avoid_refl R hroot)
  | @tail x y hp he ih =>
      rcases ih with ih | ih
      · by_cases hy : y=s
        · exact Or.inr ⟨x,ih,hy ▸ he⟩
        · exact Or.inl (ih.tail R hy he)
      · exact Or.inr ih

theorem cut_reachable {s root x : V} (hroot : root≠s)
    (hx : ReflTransGen R root x) (hcut : ¬Avoid R s root x) :
    ReflTransGen R root s := by
  rcases reachable_or_boundary R hroot hx with h | ⟨p,hp,hps⟩
  · exact False.elim (hcut h)
  · exact (hp.reachable R).tail hps

/-- If the t-component of root does not meet s, its paths also avoid s. -/
theorem avoid_component_mono {s t root : V} (hroot : root≠s) (hst : s≠t)
    (hsep : ¬Avoid R t root s) :
    ∀ x, Avoid R t root x → Avoid R s root x := by
  intro x hx
  have hn (y : V) (hy : ReflTransGen (edgeWithout R t) root y) : y≠s := by
    intro he
    subst y
    exact hsep ⟨hx.1,hst,hy⟩
  have hp : ∀ {y}, ReflTransGen (edgeWithout R t) root y →
      ReflTransGen (edgeWithout R s) root y := by
    intro y hy
    induction hy with
    | refl => exact .refl
    | @tail y z hy he ih =>
        exact ih.tail ⟨hn y hy,hn z (hy.tail he),he.2.2⟩
  exact ⟨hroot,hn x hx.2.2,hp hx.2.2⟩

/-- In an undirected graph, two distinct vertices cannot each separate the
other from root.  The proof only uses a path reaching the first vertex. -/
theorem cut_before {s t root : V} (hrootS : root≠s) (hrootT : root≠t)
    (hst : s≠t) (hs : ReflTransGen R root s)
    (hsep : ¬Avoid R t root s) : Avoid R s root t := by
  by_contra hnot
  rcases reachable_or_boundary R hrootS hs with hav | ⟨p,hp,hps⟩
  · exact hav.2.1 rfl
  · have hpt : Avoid R t root p :=
      avoid_component_mono R hrootT hst.symm hnot p hp
    exact hsep (hpt.tail R hst hps)

variable [Fintype V] [DecidableEq V]

def component (s root : V) : Finset V := Finset.univ.filter (Avoid R s root)

def InBlock (root x : V) : Prop :=
  ReflTransGen R root x ∧ ∀ s, s≠root → s≠x → Avoid R s root x

def block (root : V) : Finset V := Finset.univ.filter (InBlock R root)

omit [DecidableEq V] in
@[simp] theorem mem_component {s root x : V} :
    x∈component R s root ↔ Avoid R s root x := by simp [component]

omit [DecidableEq V] in
@[simp] theorem mem_block {root x : V} : x∈block R root ↔ InBlock R root x := by
  simp [block]

omit [DecidableEq V] in
theorem root_mem (root : V) : root∈block R root := by
  apply (mem_block R).mpr
  exact ⟨.refl,fun s hs _ => avoid_refl R hs.symm⟩

omit [DecidableEq V] in
theorem neighbor_mem {root x : V} (h : R root x) : x∈block R root := by
  apply (mem_block R).mpr
  exact ⟨.single h,fun s hs hx => avoid_single R hs.symm hx.symm h⟩

theorem noncut_neighbor_mem {root i j : V} (hi : i∈block R root)
    (hnoncut : NonCut R i) (hij : R i j) : j∈block R root := by
  obtain ⟨hreach,hcut⟩ := (mem_block R).mp hi
  apply (mem_block R).mpr
  refine ⟨hreach.tail hij,?_⟩
  intro s hs hj
  by_cases hsi : s=i
  · subst s
    exact hnoncut root j hs.symm hj.symm (hreach.tail hij)
  · exact (hcut s hs hsi).tail R hj.symm hij

/-- A reachable vertex outside the root block has a genuine single-vertex
separator in the root block.  Minimality is by the finite root-component
cardinality, not by a supplied block-cut tree. -/
theorem separator_in_block {root v : V} (hv : ReflTransGen R root v)
    (hout : v∉block R root) :
    ∃ s∈block R root, s≠root ∧ s≠v ∧ ¬Avoid R s root v ∧ ¬NonCut R s := by
  have hex : ∃ s, s≠root ∧ s≠v ∧ ¬Avoid R s root v := by
    by_contra! hnone
    exact hout ((mem_block R).mpr ⟨hv,fun s hs hsv => hnone s hs hsv⟩)
  let cuts : Finset V := Finset.univ.filter fun s =>
    s≠root ∧ s≠v ∧ ¬Avoid R s root v
  have hcuts : cuts.Nonempty := by
    obtain ⟨s,hs⟩ := hex
    exact ⟨s,by simpa [cuts] using hs⟩
  obtain ⟨s,hs,hmin⟩ := cuts.exists_min_image (fun s => (component R s root).card) hcuts
  have hs' : s≠root ∧ s≠v ∧ ¬Avoid R s root v := by simpa [cuts] using hs
  have hsreach : ReflTransGen R root s := cut_reachable R hs'.1.symm hv hs'.2.2
  have hsblock : s∈block R root := by
    apply (mem_block R).mpr
    refine ⟨hsreach,?_⟩
    intro t htroot hts
    by_contra htcut
    have hst : s≠t := hts.symm
    have htSide : Avoid R s root t :=
      cut_before R hs'.1.symm htroot.symm hst hsreach htcut
    have htv : t≠v := by
      intro he
      exact hs'.2.2 (he ▸ htSide)
    have hmono : ∀ x, Avoid R t root x → Avoid R s root x :=
      avoid_component_mono R hs'.1.symm hst htcut
    have htsep : ¬Avoid R t root v := fun h => hs'.2.2 (hmono v h)
    have htmem : t∈cuts := by simpa [cuts] using And.intro htroot ⟨htv,htsep⟩
    have hsubset : component R t root ⊆ component R s root := by
      intro x hx
      exact (mem_component R).mpr (hmono x ((mem_component R).mp hx))
    have hproper : component R t root ⊂ component R s root := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubset,?_⟩
      intro he
      have ht : t∈component R t root := by
        rw [he]
        exact (mem_component R).mpr htSide
      exact ((mem_component R).mp ht).2.1 rfl
    exact (not_lt_of_ge (hmin t htmem)) (Finset.card_lt_card hproper)
  refine ⟨s,hsblock,hs'.1,hs'.2.1,hs'.2.2,?_⟩
  intro hnoncut
  exact hs'.2.2 (hnoncut root v hs'.1.symm hs'.2.1.symm hv)

omit [Fintype V] in
/-- A connected neighbor link supplies the local bypass at every visit to
the deleted vertex.  This is the only local graph fact needed by the root
block constructor for deep vertices. -/
theorem noncut_of_neighbor_paths
    (hloop : ∀ v, ¬R v v) (hsymm : ∀ x y, R x y → R y x)
    (s : V)
    (hlink : ∀ a b, R s a → R s b → Avoid R s a b) : NonCut R s := by
  intro x y hx hy hpath
  have haux : ∀ {z}, ReflTransGen R x z →
      (z≠s → Avoid R s x z) ∧
      (z=s → ∃ a, Avoid R s x a ∧ R a s) := by
    intro z hz
    induction hz with
    | refl =>
        exact ⟨fun _ => avoid_refl R hx,fun he => False.elim (hx he)⟩
    | @tail a b hp hab ih =>
        constructor
        · intro hb
          by_cases ha : a=s
          · obtain ⟨p,hp',hps⟩ := ih.2 ha
            have hsb : R s b := ha ▸ hab
            exact hp'.trans R (hlink p b (hsymm _ _ hps) hsb)
          · exact (ih.1 ha).tail R hb hab
        · intro hb
          have ha : a≠s := by
            intro he
            apply hloop s
            simpa [he,hb] using hab
          exact ⟨a,ih.1 ha,hb ▸ hab⟩
  exact (haux hpath).1 hy


end
end DiskCovering.Combinatorics.RootBlock
