module

public import DiskCovering.Exact.Certificate.FinsetCheck
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-! Finite source model for a nine-shell, one-deep original central patch.
Its labels, face incidence and eighteen-edge count are transported in Actual. -/

namespace DiskCovering.N25.Lower.B15.K9.Core.NineCore
open scoped BigOperators

abbrev Face := Nat × Nat × Nat

def faceVertices (f : Face) : Finset Nat := {f.1, f.2.1, f.2.2}

abbrev Edge := Nat × Nat
abbrev Shell := Fin 9
abbrev Vertex := Fin 10

def sortedEdge (a b : Nat) : Edge := (min a b,max a b)

def rimEdges : Finset Edge :=
  (Finset.range 9).image (fun i => sortedEdge i ((i+1)%9))

def chordPool : Finset Edge :=
  ((Finset.range 9) ×ˢ (Finset.range 9)).filter
    (fun e => e.1<e.2 ∧ e∉rimEdges)

theorem chordPool_card : chordPool.card=27 := by decide +kernel

def edges (M : Finset Edge) (N : Finset Nat) : Finset Edge :=
  rimEdges ∪ M ∪ N.image (fun i => (i,9))

def rimEdge (a b : Vertex) : Prop :=
  a.val<9 ∧ b.val<9 ∧ ((a.val+1)%9=b.val ∨ (b.val+1)%9=a.val)

instance (a b : Vertex) : Decidable (rimEdge a b) := by dsimp only [rimEdge]; infer_instance

def shellVertex (v : Shell) : Vertex := ⟨v.val,by have := v.isLt; omega⟩

def Adj (M : Finset Edge) (N : Finset Nat) (a b : Vertex) : Prop :=
  sortedEdge a.val b.val∈edges M N

instance (M : Finset Edge) (N : Finset Nat) (a b : Vertex) : Decidable (Adj M N a b) := by
  dsimp only [Adj]
  infer_instance

def commonNeighbors (M : Finset Edge) (N : Finset Nat) (a b : Vertex) : Finset Vertex :=
  Finset.univ.filter (fun v => Adj M N a v ∧ Adj M N b v)

def GraphIncidences (M : Finset Edge) (N : Finset Nat) : Prop :=
  ∀ a b : Vertex,Adj M N a b →
    (commonNeighbors M N a b).card=if rimEdge a b then 1 else 2

instance (M : Finset Edge) (N : Finset Nat) : Decidable (GraphIncidences M N) := by
  dsimp only [GraphIncidences]
  infer_instance

theorem rimEdge_iff (a b : Vertex) :
    sortedEdge a.val b.val∈rimEdges ↔ rimEdge a b := by
  have hh : ∀ a b : Vertex,sortedEdge a.val b.val∈rimEdges ↔ rimEdge a b := by decide +kernel
  exact hh a b

theorem rimEdges_card : rimEdges.card=9 := by decide +kernel

theorem rim_edge_bounds {e : Edge} (he : e∈rimEdges) : e.1<e.2 ∧ e.2<9 := by
  have hh : rimEdges.checkAll (fun p => decide (p.1 < p.2 ∧ p.2 < 9)) = true := by decide +kernel
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp hh e he)

theorem chord_bounds {e : Edge} (he : e∈chordPool) :
    e.1<e.2 ∧ e.2<9 ∧ e∉rimEdges := by
  have hh := Finset.mem_filter.mp he
  exact ⟨hh.2.1,Finset.mem_range.mp (Finset.mem_product.mp hh.1).2,hh.2.2⟩

theorem edges_bounds {M : Finset Edge} {N : Finset Nat}
    (hM : M⊆chordPool) (hN : N⊆Finset.range 9) {e : Edge}
    (he : e∈edges M N) : e.1<e.2 ∧ e.2<10 := by
  rcases Finset.mem_union.mp he with he | he
  · rcases Finset.mem_union.mp he with he | he
    · have hh := rim_edge_bounds he; omega
    · have hh := chord_bounds (hM he); omega
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have hh := Finset.mem_range.mp (hN hi)
    exact ⟨hh,by omega⟩

theorem edges_card {M : Finset Edge} {N : Finset Nat}
    (hM : M⊆chordPool) (_hN : N⊆Finset.range 9) :
    (edges M N).card=9+M.card+N.card := by
  have hd : Disjoint rimEdges M := by
    apply Finset.disjoint_left.mpr
    intro e he hm
    exact (chord_bounds (hM hm)).2.2 he
  have hs : Disjoint (rimEdges∪M) (N.image (fun i => (i,9))) := by
    apply Finset.disjoint_left.mpr
    intro e he hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    rcases Finset.mem_union.mp he with he | he
    · have hh := rim_edge_bounds he; omega
    · have hh := chord_bounds (hM he); omega
  rw [edges,Finset.card_union_of_disjoint hs,Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (by intro a b h; exact congrArg Prod.fst h),rimEdges_card]

def trianglePool : Finset Face :=
  ((Finset.range 10) ×ˢ ((Finset.range 10) ×ˢ (Finset.range 10))).filter
    (fun f => f.1<f.2.1 ∧ f.2.1<f.2.2)

theorem triangle_bounds {f : Face} (hf : f∈trianglePool) :
    f.1<f.2.1 ∧ f.2.1<f.2.2 ∧ f.2.2<10 := by
  have hh := Finset.mem_filter.mp hf
  exact ⟨hh.2.1,hh.2.2,Finset.mem_range.mp
    (Finset.mem_product.mp (Finset.mem_product.mp hh.1).2).2⟩

theorem triangle_complete {s : Finset Nat} (hs : s ⊆ Finset.range 10)
    (hc : s.card = 3) : ∃ f ∈ trianglePool, faceVertices f = s := by
  have ht : ((Finset.range 10).powersetCard 3).checkAll (fun t =>
      trianglePool.checkAny (fun f => decide (faceVertices f = t))) = true := by decide +kernel
  have h := (Finset.checkAll_eq_true _ _).mp ht s (Finset.mem_powersetCard.mpr ⟨hs,hc⟩)
  obtain ⟨f,hf,he⟩ := (Finset.checkAny_eq_true _ _).mp h
  exact ⟨f,hf,of_decide_eq_true he⟩

def cliqueTriples (M : Finset Edge) (N : Finset Nat) : Finset Face :=
  trianglePool.filter (fun f =>
    (f.1,f.2.1)∈edges M N ∧ (f.1,f.2.2)∈edges M N ∧ (f.2.1,f.2.2)∈edges M N)

def cliqueFaces (M : Finset Edge) (N : Finset Nat) : Finset (Finset Nat) :=
  (cliqueTriples M N).image faceVertices

def shellNeighbors (M : Finset Edge) (i : Nat) : Finset Nat :=
  (Finset.range 9).filter (fun j => j≠i ∧ sortedEdge i j∈rimEdges∪M)

/-- The degree in the actual S-induced graph. The hub spoke is counted
separately in the full eighteen-edge graph. -/
def ShellDegree (M : Finset Edge) : Prop :=
  ∀ i∈Finset.range 9,(shellNeighbors M i).card≤5

instance (M : Finset Edge) : Decidable (ShellDegree M) := by
  dsimp only [ShellDegree]
  infer_instance

noncomputable section
open scoped Classical

def pullChords (A : Vertex→Vertex→Prop) : Finset Edge :=
  chordPool.filter (fun e => if h:e.1<10 ∧ e.2<10 then A ⟨e.1,h.1⟩ ⟨e.2,h.2⟩ else False)

def pullHub (A : Vertex→Vertex→Prop) : Finset Shell :=
  Finset.univ.filter (fun v => A 9 (shellVertex v))

def pullNeighbors (A : Vertex→Vertex→Prop) : Finset Nat :=
  (pullHub A).image Fin.val

theorem pullChords_subset (A : Vertex→Vertex→Prop) : pullChords A⊆chordPool :=
  Finset.filter_subset _ _

theorem pullNeighbors_subset (A : Vertex→Vertex→Prop) : pullNeighbors A⊆Finset.range 9 := by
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
    have hx : x.val < 9 := by have := y.isLt; omega
    have he : sortedEdge x.val y.val = (x.val, y.val) := by
      simp [sortedEdge, Nat.min_eq_left (Nat.le_of_lt hxy), Nat.max_eq_right (Nat.le_of_lt hxy)]
    by_cases hy : y.val < 9
    · have hc : (x.val,y.val) ∈ pullChords A ↔
          (x.val,y.val) ∉ rimEdges ∧ A x y := by
        simp [pullChords, chordPool, hxy, hx, hy]
      have hn : (x.val,y.val) ∉ (pullNeighbors A).image (fun i => (i,9)) := by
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
    · have hy8 : y = (9 : Vertex) := Fin.ext (by have := y.isLt; omega)
      subst y
      have hnr : (x.val,9) ∉ rimEdges := by
        intro h
        have hh := rim_edge_bounds h
        omega
      have hnc : (x.val,9) ∉ pullChords A := by
        intro h
        have hh := chord_bounds ((pullChords_subset A) h)
        omega
      have hmem : x.val ∈ pullNeighbors A ↔ A 9 x := by
        simp only [pullNeighbors, Finset.mem_image, pullHub, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, hi'⟩
          have hh : shellVertex i = x := Fin.ext hi'
          simpa only [hh] using hi
        · intro h
          let i : Shell := ⟨x.val, hx⟩
          refine ⟨i, ?_, rfl⟩
          change A 9 (shellVertex i)
          simpa only [shellVertex, i] using h
      rw [Adj, he]
      change (x.val,9) ∈ edges (pullChords A) (pullNeighbors A) ↔ A x 9
      simp only [edges, Finset.mem_union, hnr, hnc, false_or]
      have hi : (x.val,9) ∈ (pullNeighbors A).image (fun i => (i,9)) ↔
          x.val ∈ pullNeighbors A := by simp
      rw [hi, hmem]
      exact ⟨hsym 9 x, hsym x 9⟩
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
  have hmax : max v.val w.val<9 := max_lt v.isLt w.isLt
  have hno : sortedEdge v.val w.val∉N.image (fun i => (i,9)) := by
    intro hh
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
    have hs := congrArg Prod.snd he
    change 9=max v.val w.val at hs
    omega
  simp only [Adj,edges,shellVertex,Fin.val_mk,Finset.mem_union,hno,or_false]

theorem pull_shell_degree (A : Vertex→Vertex→Prop)
    (hsym : ∀ a b,A a b→A b a) (hloop : ∀ a,¬A a a)
    (hrim : ∀ a b,rimEdge a b→A a b)
    (hdegree : ∀ v : Shell,
      (Finset.univ.filter (fun w : Shell => A (shellVertex v) (shellVertex w))).card≤5) :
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

end DiskCovering.N25.Lower.B15.K9.Core.NineCore
