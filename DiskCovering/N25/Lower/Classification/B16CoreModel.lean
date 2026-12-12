module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic

@[expose] public section

/-!
The complete finite model for the actual B16 central block. There are eight
ordered shell labels and the original deep label. A certificate is a small
array of face tables; soundness separately consumes true graph incidence,
the shell-degree quota and the proved sixteen-edge count.

The twenty possible shell chords and hub subsets are enumerated before any
catalog lookup. This model does not import actual arithmetic tables, geometry
or the earlier 39-core cap generator. D8 acts only by relabeling; geometric
symmetry is never assumed.
-/

namespace DiskCovering.N25.Lower.Classification.B16CoreModel

open scoped BigOperators

abbrev Face := Nat × Nat × Nat

def faceVertices (f : Face) : Finset Nat := {f.1, f.2.1, f.2.2}

abbrev Edge := Nat × Nat
abbrev Shell := Fin 8
abbrev Vertex := Fin 9

def sortedEdge (a b : Nat) : Edge := (min a b,max a b)

def rimEdges : Finset Edge :=
  (Finset.range 8).image (fun i => sortedEdge i ((i+1)%8))

def chordPool : Finset Edge :=
  ((Finset.range 8) ×ˢ (Finset.range 8)).filter
    (fun e => e.1<e.2 ∧ e∉rimEdges)

theorem chordPool_card : chordPool.card=20 := by decide +kernel

def edges (M : Finset Edge) (N : Finset Nat) : Finset Edge :=
  rimEdges ∪ M ∪ N.image (fun i => (i,8))

def rimEdge (a b : Vertex) : Prop :=
  a.val<8 ∧ b.val<8 ∧ ((a.val+1)%8=b.val ∨ (b.val+1)%8=a.val)

instance (a b : Vertex) : Decidable (rimEdge a b) := by unfold rimEdge; infer_instance

def shellVertex (v : Shell) : Vertex := ⟨v.val,by have := v.isLt; omega⟩

def Adj (M : Finset Edge) (N : Finset Nat) (a b : Vertex) : Prop :=
  sortedEdge a.val b.val∈edges M N

instance (M : Finset Edge) (N : Finset Nat) (a b : Vertex) : Decidable (Adj M N a b) := by
  unfold Adj
  infer_instance

def commonNeighbors (M : Finset Edge) (N : Finset Nat) (a b : Vertex) : Finset Vertex :=
  Finset.univ.filter (fun v => Adj M N a v ∧ Adj M N b v)

def GraphIncidences (M : Finset Edge) (N : Finset Nat) : Prop :=
  ∀ a b : Vertex,Adj M N a b →
    (commonNeighbors M N a b).card=if rimEdge a b then 1 else 2

instance (M : Finset Edge) (N : Finset Nat) : Decidable (GraphIncidences M N) := by
  unfold GraphIncidences
  infer_instance

theorem rimEdge_iff (a b : Vertex) :
    sortedEdge a.val b.val∈rimEdges ↔ rimEdge a b := by
  have hh : ∀ a b : Vertex,sortedEdge a.val b.val∈rimEdges ↔ rimEdge a b := by decide +kernel
  exact hh a b

theorem rimEdges_card : rimEdges.card=8 := by decide +kernel

theorem rim_edge_bounds {e : Edge} (he : e∈rimEdges) : e.1<e.2 ∧ e.2<8 := by
  have hh : ∀ e∈rimEdges,e.1<e.2 ∧ e.2<8 := by decide +kernel
  exact hh e he

theorem chord_bounds {e : Edge} (he : e∈chordPool) :
    e.1<e.2 ∧ e.2<8 ∧ e∉rimEdges := by
  have hh := Finset.mem_filter.mp he
  exact ⟨hh.2.1,Finset.mem_range.mp (Finset.mem_product.mp hh.1).2,hh.2.2⟩

theorem edges_bounds {M : Finset Edge} {N : Finset Nat}
    (hM : M⊆chordPool) (hN : N⊆Finset.range 8) {e : Edge}
    (he : e∈edges M N) : e.1<e.2 ∧ e.2<9 := by
  rcases Finset.mem_union.mp he with he | he
  · rcases Finset.mem_union.mp he with he | he
    · have hh := rim_edge_bounds he; omega
    · have hh := chord_bounds (hM he); omega
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have hh := Finset.mem_range.mp (hN hi)
    exact ⟨hh,by omega⟩

theorem edges_card {M : Finset Edge} {N : Finset Nat}
    (hM : M⊆chordPool) (_hN : N⊆Finset.range 8) :
    (edges M N).card=8+M.card+N.card := by
  have hd : Disjoint rimEdges M := by
    apply Finset.disjoint_left.mpr
    intro e he hm
    exact (chord_bounds (hM hm)).2.2 he
  have hs : Disjoint (rimEdges∪M) (N.image (fun i => (i,8))) := by
    apply Finset.disjoint_left.mpr
    intro e he hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    rcases Finset.mem_union.mp he with he | he
    · have hh := rim_edge_bounds he; omega
    · have hh := chord_bounds (hM he); omega
  rw [edges,Finset.card_union_of_disjoint hs,Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (by intro a b h; exact congrArg Prod.fst h),rimEdges_card]

/-- Bounded unordered pairs have a unique increasing pair code. -/
def edgePool : Finset Edge :=
  ((Finset.range 9) ×ˢ (Finset.range 9)).filter (fun e => e.1<e.2)

theorem edgePool_mem {e : Edge} (h : e.1<e.2 ∧ e.2<9) : e∈edgePool := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr h.2⟩,h.1⟩

theorem edge_pair_injective :
    Set.InjOn (fun e : Edge => ({e.1,e.2} : Finset Nat)) edgePool := by
  have hh : ∀ e∈edgePool,∀ f∈edgePool,
      ({e.1,e.2} : Finset Nat)={f.1,f.2} → e=f := by decide +kernel
  exact hh

theorem sortedEdge_pair (a b : Nat) :
    ({(sortedEdge a b).1,(sortedEdge a b).2} : Finset Nat)={a,b} := by
  rcases le_total a b with hab | hba
  · simp only [sortedEdge,min_eq_left hab,max_eq_right hab]
  · simp only [sortedEdge,min_eq_right hba,max_eq_left hba,Finset.pair_comm]

/-- Nat labels are converted only by membership in the finite vertex set;
no out-of-range label is reduced modulo nine. -/
def localVertices (s : Finset Nat) : Finset Vertex :=
  Finset.univ.filter (fun v => v.val∈s)

@[simp] theorem mem_localVertices (v : Vertex) (s : Finset Nat) :
    v∈localVertices s ↔ v.val∈s := by simp only [localVertices,Finset.mem_filter,
      Finset.mem_univ,true_and]

theorem localVertices_image {s : Finset Nat} (hs : s⊆Finset.range 9) :
    (localVertices s).image Fin.val=s := by
  ext i
  constructor
  · intro hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
    exact (mem_localVertices v s).mp hv
  · intro hi
    let v : Vertex := ⟨i,Finset.mem_range.mp (hs hi)⟩
    exact Finset.mem_image.mpr ⟨v,(mem_localVertices v s).mpr hi,rfl⟩

theorem localVertices_card {s : Finset Nat} (hs : s⊆Finset.range 9) :
    (localVertices s).card=s.card := by
  calc
    (localVertices s).card=((localVertices s).image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    _=s.card := congrArg Finset.card (localVertices_image hs)

theorem localVertices_pair (a b : Vertex) :
    localVertices {a.val,b.val}={a,b} := by
  ext v
  simp only [mem_localVertices,Finset.mem_insert,Finset.mem_singleton]
  exact ⟨fun h => h.elim (fun hh => Or.inl (Fin.ext hh))
    (fun hh => Or.inr (Fin.ext hh)),
    fun h => h.elim (fun hh => Or.inl (congrArg Fin.val hh))
      (fun hh => Or.inr (congrArg Fin.val hh))⟩

theorem localVertices_triple (a b c : Vertex) :
    localVertices {a.val,b.val,c.val}={a,b,c} := by
  ext v
  simp only [mem_localVertices,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  · rintro (rfl | rfl | rfl) <;> simp

def trianglePool : Finset Face :=
  ((Finset.range 9) ×ˢ ((Finset.range 9) ×ˢ (Finset.range 9))).filter
    (fun f => f.1<f.2.1 ∧ f.2.1<f.2.2)

theorem triangle_bounds {f : Face} (hf : f∈trianglePool) :
    f.1<f.2.1 ∧ f.2.1<f.2.2 ∧ f.2.2<9 := by
  have hh := Finset.mem_filter.mp hf
  exact ⟨hh.2.1,hh.2.2,Finset.mem_range.mp
    (Finset.mem_product.mp (Finset.mem_product.mp hh.1).2).2⟩

theorem triangle_vertices_subset {f : Face} (hf : f∈trianglePool) :
    faceVertices f⊆Finset.range 9 := by
  have hh := triangle_bounds hf
  intro i hi
  simp only [faceVertices,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)

theorem triangle_vertices_card {f : Face} (hf : f∈trianglePool) :
    (faceVertices f).card=3 := by
  have hh := triangle_bounds hf
  simp [faceVertices,ne_of_lt hh.1,ne_of_lt hh.2.1,
    ne_of_lt (lt_trans hh.1 hh.2.1)]

/-- Exhaustiveness of sorted triple codes, independently of any proposed
graph or face list. There are only 84 codes in this elementary gate. -/
theorem triangle_complete {s : Finset Nat} (hs : s⊆Finset.range 9)
    (hc : s.card=3) : ∃ f∈trianglePool,faceVertices f=s := by
  have hh : ∀ s∈(Finset.range 9).powerset,s.card=3 →
      ∃ f∈trianglePool,faceVertices f=s := by decide +kernel
  exact hh s (Finset.mem_powerset.mpr hs) hc

def cliqueTriples (M : Finset Edge) (N : Finset Nat) : Finset Face :=
  trianglePool.filter (fun f =>
    (f.1,f.2.1)∈edges M N ∧ (f.1,f.2.2)∈edges M N ∧ (f.2.1,f.2.2)∈edges M N)

def cliqueFaces (M : Finset Edge) (N : Finset Nat) : Finset (Finset Nat) :=
  (cliqueTriples M N).image faceVertices

def faceIncidence (F : Finset (Finset Nat)) (e : Edge) : Nat :=
  (F.filter (fun f => e.1∈f ∧ e.2∈f)).card

def shellNeighbors (M : Finset Edge) (i : Nat) : Finset Nat :=
  (Finset.range 8).filter (fun j => j≠i ∧ sortedEdge i j∈rimEdges∪M)

/-- The degree in the actual S-induced graph. The hub spoke is counted
separately in the full sixteen-edge graph. -/
def ShellDegree (M : Finset Edge) : Prop :=
  ∀ i∈Finset.range 8,(shellNeighbors M i).card≤4

def Incidences (M : Finset Edge) (N : Finset Nat) : Prop :=
  ∀ e∈edges M N,faceIncidence (cliqueFaces M N) e=
    if e∈rimEdges then 1 else 2

def Good (M : Finset Edge) (N : Finset Nat) : Prop :=
  ShellDegree M ∧ Incidences M N

instance (M : Finset Edge) : Decidable (ShellDegree M) := by
  unfold ShellDegree
  infer_instance

instance (M : Finset Edge) (N : Finset Nat) : Decidable (Incidences M N) := by
  unfold Incidences
  infer_instance

instance (M : Finset Edge) (N : Finset Nat) : Decidable (Good M N) := by
  unfold Good
  infer_instance

/-- A certificate contains the complete unordered face table of each core.
The execution layer is independent of the continuous geometric transport. -/
abbrev Certificate := Array (Array Face)

def catalogFaces (cert : Certificate) (i : Fin cert.size) : Finset (Finset Nat) :=
  (cert[i].toList.map faceVertices).toFinset

def turnVertex (shift : Nat) (reverse : Bool) (v : Nat) : Nat :=
  if v < 8 then if reverse then (shift+8-v)%8 else (shift+v)%8 else v

def SameCore (A B : Finset (Finset Nat)) : Prop :=
  ∃ q ∈ Finset.range 8, ∃ reverse ∈ ([false,true] : List Bool),
    A.image (fun f => f.image (turnVertex q reverse)) = B

instance (A B : Finset (Finset Nat)) : Decidable (SameCore A B) := by
  unfold SameCore
  infer_instance

def CatalogHit (cert : Certificate) (F : Finset (Finset Nat)) : Prop :=
  ∃ i : Fin cert.size, SameCore (catalogFaces cert i) F

instance (cert : Certificate) (F : Finset (Finset Nat)) : Decidable (CatalogHit cert F) := by
  unfold CatalogHit
  infer_instance

def checkShape (cert : Certificate) : Bool := cert.toList.all fun row =>
  decide (row.size = 8) && row.toList.all fun f =>
    decide (f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < 9)

def checkConfiguration (cert : Certificate) (M : Finset Edge) (N : Finset Nat) : Bool :=
  if ShellDegree M ∧ GraphIncidences M N then
    decide (CatalogHit cert (cliqueFaces M N)) else true

/-- The five shards partition the entire necessary chord/hub domain by
chord count. Every subset is generated from the fixed twenty diagonals. -/
def DegreeSpec (cert : Certificate) (m : Nat) : Prop :=
  ∀ M ∈ chordPool.powersetCard m, ∀ N ∈ (Finset.range 8).powersetCard (8-m),
    checkConfiguration cert M N = true

instance (cert : Certificate) (m : Nat) : Decidable (DegreeSpec cert m) := by
  unfold DegreeSpec
  letI (M : Finset Edge) : Decidable (∀ N ∈ (Finset.range 8).powersetCard (8-m),
      checkConfiguration cert M N = true) := Finset.decidableDforallFinset
  exact Finset.decidableDforallFinset

def checkDegree (cert : Certificate) (m : Nat) : Bool := decide (DegreeSpec cert m)

def check (cert : Certificate) : Bool :=
  checkShape cert && (List.range 5).all (checkDegree cert)

theorem sound (cert : Certificate) (hc : check cert = true)
    {M : Finset Edge} {N : Finset Nat}
    (hM : M ⊆ chordPool) (hN : N ⊆ Finset.range 8)
    (hcount : M.card + N.card = 8) (hdeep : 4 ≤ N.card)
    (hdegree : ShellDegree M) (hinc : GraphIncidences M N) :
    CatalogHit cert (cliqueFaces M N) := by
  have hm : M.card < 5 := by omega
  have hMc : M ∈ chordPool.powersetCard M.card :=
    Finset.mem_powersetCard.mpr ⟨hM,rfl⟩
  have hNc : N ∈ (Finset.range 8).powersetCard (8-M.card) :=
    Finset.mem_powersetCard.mpr ⟨hN,by omega⟩
  have hdegrees := (Bool.and_eq_true_iff.mp hc).2
  have hcD := List.all_eq_true.mp hdegrees M.card (List.mem_range.mpr hm)
  have hcN := (of_decide_eq_true hcD) M hMc N hNc
  have hgood : ShellDegree M ∧ GraphIncidences M N := ⟨hdegree,hinc⟩
  exact of_decide_eq_true (by
    simpa only [checkConfiguration,ite_eq_left hgood] using hcN)

/-- Cardinality of the complete prefilter domain, with no symmetry
assumption on its geometric realization. -/
theorem candidate_count :
    (∑ m ∈ Finset.range 5, (chordPool.powersetCard m).card *
      ((Finset.range 8).powersetCard (8-m)).card) = 408471 := by
  simp only [Finset.card_powersetCard,chordPool_card,Finset.card_range]
  decide +kernel

theorem wheel_of_degree_eight {M : Finset Edge} {N : Finset Nat}
    (hN : N ⊆ Finset.range 8) (hcount : M.card+N.card=8) (hK : N.card=8) :
    M=∅ ∧ N=Finset.range 8 := by
  have hM : M.card=0 := by omega
  refine ⟨Finset.card_eq_zero.mp hM,?_⟩
  exact Finset.eq_of_subset_of_card_le hN (by simp only [Finset.card_range]; omega)

noncomputable section
open scoped Classical

def pullChords (A : Vertex→Vertex→Prop) : Finset Edge :=
  chordPool.filter (fun e => if h:e.1<9 ∧ e.2<9 then A ⟨e.1,h.1⟩ ⟨e.2,h.2⟩ else False)

def pullHub (A : Vertex→Vertex→Prop) : Finset Shell :=
  Finset.univ.filter (fun v => A 8 (shellVertex v))

def pullNeighbors (A : Vertex→Vertex→Prop) : Finset Nat :=
  (pullHub A).image Fin.val

theorem pullChords_subset (A : Vertex→Vertex→Prop) : pullChords A⊆chordPool :=
  Finset.filter_subset _ _

theorem pullNeighbors_subset (A : Vertex→Vertex→Prop) : pullNeighbors A⊆Finset.range 8 := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_range.mpr i.isLt

theorem pullNeighbors_card (A : Vertex→Vertex→Prop) :
    (pullNeighbors A).card=(pullHub A).card :=
  Finset.card_image_of_injective _ Fin.val_injective

/-- Reconstruct all original pairs, not merely a chord count. -/
theorem pull_adjacency (A : Vertex→Vertex→Prop)
    (hsym : ∀ a b,A a b→A b a) (hloop : ∀ a,¬A a a)
    (hrim : ∀ a b,rimEdge a b→A a b) (a b : Vertex) :
    Adj (pullChords A) (pullNeighbors A) a b ↔ A a b := by
  have symAdj (x y : Vertex) :
      Adj (pullChords A) (pullNeighbors A) x y ↔
      Adj (pullChords A) (pullNeighbors A) y x := by
    simp only [Adj, sortedEdge, min_comm, max_comm]
  have ordered (x y : Vertex) (hxy : x.val < y.val) :
      Adj (pullChords A) (pullNeighbors A) x y ↔ A x y := by
    have hx : x.val < 8 := by have := y.isLt; omega
    have he : sortedEdge x.val y.val = (x.val, y.val) := by
      simp [sortedEdge, Nat.min_eq_left (Nat.le_of_lt hxy), Nat.max_eq_right (Nat.le_of_lt hxy)]
    by_cases hy : y.val < 8
    · have hc : (x.val,y.val) ∈ pullChords A ↔
          (x.val,y.val) ∉ rimEdges ∧ A x y := by
        simp [pullChords, chordPool, hxy, hx, hy]
      have hn : (x.val,y.val) ∉ (pullNeighbors A).image (fun i => (i,8)) := by
        intro h
        obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
        have := congrArg Prod.snd eq
        omega
      have hr : (x.val,y.val) ∈ rimEdges → A x y := by
        intro h
        apply hrim x y
        exact (rimEdge_iff x y).mp (by simpa only [he] using h)
      simp only [Adj, edges, he, Finset.mem_union, hn, or_false, hc]
      tauto
    · have hy8 : y = (8 : Vertex) := Fin.ext (by have := y.isLt; omega)
      subst y
      have hnr : (x.val,8) ∉ rimEdges := by
        intro h
        have hh := rim_edge_bounds h
        omega
      have hnc : (x.val,8) ∉ pullChords A := by
        intro h
        have hh := chord_bounds ((pullChords_subset A) h)
        omega
      have hmem : x.val ∈ pullNeighbors A ↔ A 8 x := by
        simp only [pullNeighbors, Finset.mem_image, pullHub, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, hi'⟩
          have hh : shellVertex i = x := Fin.ext hi'
          simpa only [hh] using hi
        · intro h
          let i : Shell := ⟨x.val, hx⟩
          refine ⟨i, ?_, rfl⟩
          change A 8 (shellVertex i)
          simpa only [shellVertex, i] using h
      rw [Adj, he]
      change (x.val,8) ∈ edges (pullChords A) (pullNeighbors A) ↔ A x 8
      simp only [edges, Finset.mem_union, hnr, hnc, false_or]
      have hi : (x.val,8) ∈ (pullNeighbors A).image (fun i => (i,8)) ↔
          x.val ∈ pullNeighbors A := by simp
      rw [hi, hmem]
      exact ⟨hsym 8 x, hsym x 8⟩
  by_cases hab : a = b
  · subst b
    have hn : sortedEdge a.val a.val ∉ edges (pullChords A) (pullNeighbors A) := by
      intro h
      have hh := edges_bounds (pullChords_subset A) (pullNeighbors_subset A) h
      simp [sortedEdge] at hh
    exact ⟨fun h => False.elim (hn h), fun h => False.elim (hloop a h)⟩
  · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ordered a b h
    · rw [symAdj a b, ordered b a h]
      exact ⟨hsym b a, hsym a b⟩

theorem adjacency_shell (M : Finset Edge) (N : Finset Nat) (v w : Shell) :
    Adj M N (shellVertex v) (shellVertex w) ↔
      sortedEdge v.val w.val∈rimEdges∪M := by
  have hmax : max v.val w.val<8 := max_lt v.isLt w.isLt
  have hno : sortedEdge v.val w.val∉N.image (fun i => (i,8)) := by
    intro hh
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
    have hs := congrArg Prod.snd he
    change 8=max v.val w.val at hs
    omega
  simp only [Adj,edges,shellVertex,Fin.val_mk,Finset.mem_union,hno,or_false]

theorem pull_shell_degree (A : Vertex→Vertex→Prop)
    (hsym : ∀ a b,A a b→A b a) (hloop : ∀ a,¬A a a)
    (hrim : ∀ a b,rimEdge a b→A a b)
    (hdegree : ∀ v : Shell,
      (Finset.univ.filter (fun w : Shell => A (shellVertex v) (shellVertex w))).card≤4) :
    ShellDegree (pullChords A) := by
  intro i hi
  let v : Shell := ⟨i,Finset.mem_range.mp hi⟩
  let T : Finset Shell := Finset.univ.filter (fun w => A (shellVertex v) (shellVertex w))
  have he : shellNeighbors (pullChords A) i=T.image Fin.val := by
    ext j
    constructor
    · intro hj
      obtain ⟨hj8,hji,hjM⟩ := Finset.mem_filter.mp hj
      let w : Shell := ⟨j,Finset.mem_range.mp hj8⟩
      refine Finset.mem_image.mpr ⟨w,?_,rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      apply (pull_adjacency A hsym hloop hrim _ _).mp
      exact (adjacency_shell _ _ v w).mpr hjM
    · intro hj
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hj
      have ha := (Finset.mem_filter.mp hw).2
      have hneq : w.val≠i := by
        intro hh
        have hvw : w=v := Fin.ext hh
        exact hloop _ (by simpa only [hvw] using ha)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr w.isLt,hneq,
        (adjacency_shell _ _ v w).mp ((pull_adjacency A hsym hloop hrim _ _).mpr ha)⟩
  rw [he,Finset.card_image_of_injective _ Fin.val_injective]
  exact hdegree v

theorem pull_graph_incidences (A : Vertex→Vertex→Prop)
    (hsym : ∀ a b,A a b→A b a) (hloop : ∀ a,¬A a a)
    (hrim : ∀ a b,rimEdge a b→A a b)
    (hfaces : ∀ a b,A a b→
      (Finset.univ.filter (fun v : Vertex=>A a v ∧ A b v)).card=
        if rimEdge a b then 1 else 2) :
    GraphIncidences (pullChords A) (pullNeighbors A) := by
  intro a b hab
  have hreal := (pull_adjacency A hsym hloop hrim a b).mp hab
  have he : commonNeighbors (pullChords A) (pullNeighbors A) a b=
      Finset.univ.filter (fun v : Vertex => A a v ∧ A b v) := by
    ext v
    simp only [commonNeighbors,Finset.mem_filter,Finset.mem_univ,true_and,
      pull_adjacency A hsym hloop hrim]
  rw [he]
  exact hfaces a b hreal

end


end DiskCovering.N25.Lower.Classification.B16CoreModel
