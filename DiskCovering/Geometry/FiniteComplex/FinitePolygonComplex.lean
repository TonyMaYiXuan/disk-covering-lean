module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation
public import DiskCovering.Geometry.FiniteComplex.FiniteFaceCount
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIndependence
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling

@[expose] public section

/-!
Finite incidence data of an oriented triangular complex whose computed
boundary is one cycle through all its vertices.  The input retains its
original face type and requires a free edge for every nonempty subfamily.
All edge sets, incidence counts and the Euler identity are derived here.
In particular no planar drawing or polygon triangulation is an input.
-/

namespace DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex

open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F]

def ring (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i => (i,finRotate n i))

theorem mem_ring (a b : Fin n) : (a,b) ∈ ring n ↔ b = finRotate n a := by
  simp only [ring,Finset.mem_image,Finset.mem_univ,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨i,rfl,rfl⟩; rfl
  · intro h; exact ⟨a,rfl,h.symm⟩

theorem next_ne (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  intro he
  have hv := congrArg Fin.val he
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
  by_cases hi : i.val+1 < n
  · rw [Nat.mod_eq_of_lt hi] at hv
    omega
  · have heq : i.val+1=n := by omega
    rw [heq,Nat.mod_self] at hv
    omega

theorem next_next_ne (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  intro he
  have hv := congrArg Fin.val he
  have hiter : (finRotate n (finRotate n i)).val = (i.val+2)%n := by
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using
      DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val 2 i
  rw [hiter] at hv
  by_cases hi : i.val+2 < n
  · rw [Nat.mod_eq_of_lt hi] at hv
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hv
    omega

theorem pair_eq_pair {V : Type*} [DecidableEq V] {a b c d : V}
    (hab : a ≠ b) (hcd : c ≠ d) :
    ({a,b} : Finset V) = {c,d} ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  constructor
  · intro he
    have ha : a=c ∨ a=d := by
      have : a ∈ ({c,d} : Finset V) := he ▸ (by simp)
      simpa using this
    have hb : b=c ∨ b=d := by
      have : b ∈ ({c,d} : Finset V) := he ▸ (by simp)
      simpa using this
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hab rfl)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact False.elim (hab rfl)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

structure Data (n : ℕ) (F : Type*) [Fintype F] [DecidableEq F] where
  size_ge_three : 3 ≤ n
  tri : F → Triangle (Fin n)
  distinct : ∀ f, (tri f).a ≠ (tri f).b ∧ (tri f).b ≠ (tri f).c ∧
    (tri f).c ≠ (tri f).a
  face_injective : Function.Injective (fun f => (tri f).vertices)
  directed_unique : ∀ f g e, e ∈ directedEdges (tri f) →
    e ∈ directedEdges (tri g) → f=g
  free : ∀ S : Finset F, S.Nonempty →
    ∃ e ∈ S.biUnion (fun f => directedEdges (tri f)),
      (S.filter (fun f => e ∈ directedEdges (tri f) ∨
        e.swap ∈ directedEdges (tri f))).card = 1
  boundary : boundaryEdges (Finset.univ : Finset F) (fun f => directedEdges (tri f)) = ring n
  face_count : Fintype.card F + 2 = n

namespace Data

variable (C : Data n F)

def graph : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ∃ f, a ∈ (C.tri f).vertices ∧ b ∈ (C.tri f).vertices
  symm := ⟨by rintro a b ⟨hne,f,ha,hb⟩; exact ⟨hne.symm,f,hb,ha⟩⟩
  loopless := ⟨by rintro a ⟨hne,_⟩; exact hne rfl⟩

theorem valid (f : F) : (C.tri f).Valid C.graph := by
  have hd := C.distinct f
  exact ⟨⟨hd.1,f,by simp [FiniteLinkEuler.Triangle.vertices],by simp [FiniteLinkEuler.Triangle.vertices]⟩,
    ⟨hd.2.1,f,by simp [FiniteLinkEuler.Triangle.vertices],by simp [FiniteLinkEuler.Triangle.vertices]⟩,
    ⟨hd.2.2,f,by simp [FiniteLinkEuler.Triangle.vertices],by simp [FiniteLinkEuler.Triangle.vertices]⟩⟩

theorem vertices_card (f : F) : (C.tri f).vertices.card=3 :=
  (C.tri f).card_vertices C.graph (C.valid f)

theorem directed_no_reverse (f : F) {a b : Fin n}
    (hab : (a,b) ∈ directedEdges (C.tri f)) :
    (b,a) ∉ directedEdges (C.tri f) := by
  have hd := C.distinct f
  simp only [directedEdges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hab ⊢
  rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all [eq_comm]

def faces : Finset (Finset (Fin n)) := Finset.univ.image (fun f => (C.tri f).vertices)

def edges : Finset (Finset (Fin n)) :=
  Finset.univ.biUnion (fun f => (C.tri f).vertices.powersetCard 2)

def rim (_C : Data n F) : Finset (Finset (Fin n)) :=
  Finset.univ.image (fun i : Fin n => ({i,finRotate n i} : Finset (Fin n)))

theorem mem_edges (e : Finset (Fin n)) :
    e ∈ C.edges ↔ e.card=2 ∧ ∃ f, e ⊆ (C.tri f).vertices := by
  simp only [edges,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_powersetCard]
  tauto

theorem edge_card {e : Finset (Fin n)} (he : e ∈ C.edges) : e.card=2 :=
  ((C.mem_edges e).mp he).1

theorem pair_mem_edges (a b : Fin n) : {a,b} ∈ C.edges ↔ C.graph.Adj a b := by
  rw [C.mem_edges]
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  constructor
  · rintro ⟨hc,f,ha,hb⟩
    have hne : a≠b := by intro he; subst b; simp at hc
    exact ⟨hne,f,ha,hb⟩
  · rintro ⟨hne,f,ha,hb⟩
    exact ⟨by simp [hne],f,ha,hb⟩

theorem faces_card : C.faces.card=Fintype.card F := by
  rw [faces,Finset.card_image_of_injective _ C.face_injective,Finset.card_univ]

include C in
theorem rim_injective : Function.Injective
    (fun i : Fin n => ({i,finRotate n i} : Finset (Fin n))) := by
  intro i j he
  rcases (pair_eq_pair (next_ne (by have := C.size_ge_three; omega) i).symm (next_ne (by have := C.size_ge_three; omega) j).symm).mp he with
    ⟨hij,_⟩ | ⟨hij,hji⟩
  · exact hij
  · have hh : finRotate n (finRotate n j)=j := by rw [← hij,hji]
    exact False.elim (next_next_ne C.size_ge_three j hh)

theorem rim_card : C.rim.card=n := by
  rw [rim,Finset.card_image_of_injective _ C.rim_injective,Finset.card_univ,Fintype.card_fin]

theorem pair_mem_rim {a b : Fin n} (hab : a≠b) :
    {a,b} ∈ C.rim ↔ (a,b) ∈ ring n ∨ (b,a) ∈ ring n := by
  simp only [rim,Finset.mem_image,Finset.mem_univ,true_and,mem_ring]
  constructor
  · rintro ⟨i,hi⟩
    rcases (pair_eq_pair hab (next_ne (by have := C.size_ge_three; omega) i).symm).mp hi.symm with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (hb | ha)
    · exact ⟨a,by rw [hb]⟩
    · exact ⟨b,by rw [ha]; exact Finset.pair_comm _ _⟩

theorem boundary_step (i : Fin n) : C.graph.Adj i (finRotate n i) := by
  have hi : (i,finRotate n i) ∈ boundaryEdges (Finset.univ : Finset F)
      (fun f => directedEdges (C.tri f)) := by rw [C.boundary]; exact (mem_ring _ _).mpr rfl
  obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hi).1
  have hp := (directed_or_swap_iff C.graph (C.tri f) (C.valid f) _ _).mp (Or.inl hf)
  exact ⟨hp.1,f,hp.2⟩

theorem rim_subset : C.rim ⊆ C.edges := by
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact (C.pair_mem_edges _ _).mpr (C.boundary_step i)

theorem pair_touch_iff {a b : Fin n} (hab : a≠b) (f : F) :
    {a,b} ⊆ (C.tri f).vertices ↔
      (a,b) ∈ directedEdges (C.tri f) ∨ (b,a) ∈ directedEdges (C.tri f) := by
  rw [directed_or_swap_iff C.graph (C.tri f) (C.valid f)]
  simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hab]

theorem incident_count {e : Finset (Fin n)} (he : e ∈ C.edges) :
    ((Finset.univ : Finset F).filter (fun f => e ⊆ (C.tri f).vertices)).card =
      if e ∈ C.rim then 1 else 2 := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (C.edge_card he)
  obtain ⟨_,f,hf⟩ := (C.mem_edges {a,b}).mp he
  have hcount (a b : Fin n) (hab : a≠b) (f : F)
      (hf : (a,b) ∈ directedEdges (C.tri f)) :
      ((Finset.univ : Finset F).filter (fun g => {a,b} ⊆ (C.tri g).vertices)).card =
        if ({a,b} : Finset (Fin n)) ∈ C.rim then 1 else 2 := by
    let A := allEdges (Finset.univ : Finset F) (fun g => directedEdges (C.tri g))
    have hfA : (a,b) ∈ A := Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,hf⟩
    by_cases hrev : (b,a) ∈ A
    · obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp hrev
      have hfg : f≠g := by
        intro heq; subst g
        exact C.directed_no_reverse f hf hg
      have hb : ({a,b} : Finset (Fin n)) ∉ C.rim := by
        intro hb
        rcases (C.pair_mem_rim hab).mp hb with hb | hb
        · rw [← C.boundary] at hb
          exact (Finset.mem_filter.mp hb).2 hrev
        · rw [← C.boundary] at hb
          exact (Finset.mem_filter.mp hb).2 hfA
      have hs : (Finset.univ.filter (fun k : F => {a,b} ⊆ (C.tri k).vertices))={f,g} := by
        ext k
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
        rw [C.pair_touch_iff hab]
        constructor
        · rintro (hk | hk)
          · exact Or.inl (C.directed_unique k f _ hk hf)
          · exact Or.inr (C.directed_unique k g _ hk hg)
        · rintro (rfl | rfl)
          · exact Or.inl hf
          · exact Or.inr hg
      rw [hs,ite_eq_right hb]
      simp [hfg]
    · have hb : ({a,b} : Finset (Fin n)) ∈ C.rim := by
        apply (C.pair_mem_rim hab).mpr
        left
        rw [← C.boundary]
        exact Finset.mem_filter.mpr ⟨hfA,hrev⟩
      have hs : (Finset.univ.filter (fun k : F => {a,b} ⊆ (C.tri k).vertices))={f} := by
        ext k
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        rw [C.pair_touch_iff hab]
        constructor
        · rintro (hk | hk)
          · exact C.directed_unique k f _ hk hf
          · exact False.elim (hrev (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,hk⟩))
        · rintro rfl; exact Or.inl hf
      rw [hs,ite_eq_left hb,Finset.card_singleton]
  rcases (C.pair_touch_iff hab f).mp hf with hf | hf
  · exact hcount a b hab f hf
  · simpa only [Finset.pair_comm b a] using hcount b a hab.symm f hf

theorem face_set_incident_count {e : Finset (Fin n)} (he : e ∈ C.edges) :
    (C.faces.filter (fun f => e⊆f)).card = if e∈C.rim then 1 else 2 := by
  have hs : ((Finset.univ : Finset F).filter (fun f => e⊆(C.tri f).vertices)).image
      (fun f => (C.tri f).vertices) = C.faces.filter (fun f => e⊆f) := by
    ext t
    simp only [faces,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨f,hf,rfl⟩; exact ⟨⟨f,rfl⟩,hf⟩
    · rintro ⟨⟨f,rfl⟩,hf⟩; exact ⟨f,hf,rfl⟩
  rw [← hs,Finset.card_image_of_injective _ C.face_injective]
  exact C.incident_count he

theorem edge_face_count : 3 * Fintype.card F + n = 2 * C.edges.card := by
  have hsum := DiskCovering.Geometry.FiniteComplex.FiniteFaceCount.sum_face_incidences C.edges C.faces
    (fun _ he => C.edge_card he)
    (by rintro _ hf; obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hf; exact C.vertices_card f)
    (by
      rintro _ hf e hef he
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hf
      exact (C.mem_edges e).mpr ⟨he,f,hef⟩)
  have hsumZ : (∑ e ∈ C.edges, ((C.faces.filter (fun f => e⊆f)).card : ℤ)) =
      3 * (Fintype.card F : ℤ) := by
    rw [← C.faces_card]
    exact_mod_cast hsum
  have hr : C.edges ∩ C.rim=C.rim := Finset.inter_eq_right.mpr C.rim_subset
  have hs : (∑ e ∈ C.edges, ((C.faces.filter (fun f => e⊆f)).card : ℤ)) =
      2 * (C.edges.card : ℤ) - (n : ℤ) := by
    calc
      _ = ∑ e ∈ C.edges, ((2 : ℤ) - if e∈C.rim then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro e he
        rw [C.face_set_incident_count he]
        split_ifs <;> norm_num
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        simp [hr,C.rim_card,mul_comm]
  have hh : 3 * (Fintype.card F : ℤ) + (n : ℤ)=2*(C.edges.card : ℤ) := by omega
  exact_mod_cast hh

theorem euler : Fintype.card F + n = C.edges.card + 1 := by
  have h₁ := C.edge_face_count
  have h₂ := C.face_count
  omega

abbrev Edge := ↥C.edges

namespace Edge

def labels (e : C.Edge) : Fin 2 ↪o Fin n := e.val.orderEmbOfFin (C.edge_card e.property)
def src (e : C.Edge) : Fin n := Edge.labels C e 0
def dst (e : C.Edge) : Fin n := Edge.labels C e 1

theorem labels_mem (e : C.Edge) (i : Fin 2) : Edge.labels C e i ∈ e.val :=
  e.val.orderEmbOfFin_mem (C.edge_card e.property) i

theorem ne (e : C.Edge) : Edge.src C e ≠ Edge.dst C e :=
  (Edge.labels C e).injective.ne (by decide)

theorem mem_iff (e : C.Edge) (i : Fin n) : i∈e.val ↔ i=Edge.src C e ∨ i=Edge.dst C e := by
  constructor
  · intro hi
    have hm : i ∈ Finset.univ.image (Edge.labels C e) := by
      unfold labels
      rw [Finset.image_orderEmbOfFin_univ]
      exact hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    fin_cases j <;> simp [src,dst]
  · rintro (rfl | rfl) <;> exact Edge.labels_mem C e _

theorem val_eq (e : C.Edge) : e.val={Edge.src C e,Edge.dst C e} := by
  ext i
  simpa using Edge.mem_iff C e i

theorem adjacent (e : C.Edge) : C.graph.Adj (Edge.src C e) (Edge.dst C e) := by
  apply (C.pair_mem_edges _ _).mp
  rw [← Edge.val_eq C e]
  exact e.property

end Edge

def edgeOfAdj {a b : Fin n} (hab : C.graph.Adj a b) : C.Edge :=
  ⟨{a,b},(C.pair_mem_edges a b).mpr hab⟩

def touch (f : F) (e : C.Edge) : Prop := e.val ⊆ (C.tri f).vertices

theorem touch_iff (f : F) (e : C.Edge) :
    C.touch f e ↔ Edge.src C e ∈ (C.tri f).vertices ∧ Edge.dst C e ∈ (C.tri f).vertices := by
  rw [touch,Edge.val_eq C e]
  simp [Finset.insert_subset_iff,Finset.singleton_subset_iff]

theorem free_edge (S : Finset F) (hS : S.Nonempty) :
    ∃ e : C.Edge, (S.filter (fun f => C.touch f e)).card=1 := by
  obtain ⟨⟨a,b⟩,he,hfree⟩ := C.free S hS
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp he
  have hp := (directed_or_swap_iff C.graph (C.tri f) (C.valid f) a b).mp (Or.inl hef)
  let e : C.Edge := C.edgeOfAdj ⟨hp.1,f,hp.2⟩
  refine ⟨e,?_⟩
  have hs : S.filter (fun f => C.touch f e) = S.filter
      (fun f => (a,b)∈directedEdges (C.tri f) ∨ (b,a)∈directedEdges (C.tri f)) := by
    apply Finset.filter_congr
    intro g _
    simpa only [touch,e,edgeOfAdj] using C.pair_touch_iff hp.1 g
  rw [hs]
  exact hfree

def faceBoundary (f : F) : C.Edge → ZMod 2 := fun e => if C.touch f e then 1 else 0

theorem independent : LinearIndependent (ZMod 2) C.faceBoundary :=
  DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIndependence.boundaries_linearIndependent C.touch C.free_edge

theorem edge_type_card : Fintype.card C.Edge=C.edges.card := Fintype.card_coe _

theorem euler_types : Fintype.card F + Fintype.card (Fin n) = Fintype.card C.Edge+1 := by
  rw [Fintype.card_fin,C.edge_type_card]
  exact C.euler

end Data
end
end DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex
