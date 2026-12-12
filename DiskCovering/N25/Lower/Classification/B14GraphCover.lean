module

public import DiskCovering.N25.Lower.Classification.B14FullDiagram

@[expose] public section

/-! A finite graph obstruction uses only the actual rim, deep degree and
edge incidence. Each undecided edge is split once on a path. A partial
graph can stop as soon as the forced graph contains a priced source, or
the interval for an original incidence can no longer include its target. -/

namespace DiskCovering.N25.Lower.Classification.B14GraphCover

open DiskCovering.N25.Lower.Classification.GeneralCentralCore
abbrev Vertex := Fin 11
abbrev Network := Vertex → Vertex → Bool
abbrev Pair := Vertex × Vertex

def vertices (p : Vertex → Bool) := Finset.univ.filter fun i=>p i=true

def degree (G : Network) (i : Vertex) := (vertices (G i)).card

def count (G : Network) (i j : Vertex) := (vertices (fun c=>G i c && G j c)).card

def target (k : Nat) (a b : Vertex) : Nat := if rimEdge k a b then 1 else 2

structure Original (k : Nat) (G : Network) : Prop where
  irrefl : ∀ i,G i i=false
  symm : ∀ i j,G i j=G j i
  rim : ∀ a b,rimEdge k a b → G a b=true
  deep : ∀ a,k≤a.val → 4≤degree G a
  incident : ∀ a b,G a b=true → count G a b=target k a b

theorem fromActual {ρ : ℝ} {C : Prepared25 ρ} {k d : Nat} [NeZero k]
    (A : DiskCovering.N25.Lower.Classification.B14FullDiagram.Actual C k d) (n : k+d=11) :
    Original k (fun i j=>A.graph (Fin.cast n.symm i) (Fin.cast n.symm j)) := by
  let e := finCongr n.symm
  have cardinal (p : Fin (k+d) → Prop) [DecidablePred p] :
      (Finset.univ.filter (fun a:Vertex=>p (e a))).card=(Finset.univ.filter p).card := by
    simp only [Finset.card_filter]
    exact Equiv.sum_comp e (fun v => if p v then (1 : Nat) else 0)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    exact Bool.eq_false_iff.mpr fun h=>((A.adj _ _).mp h).1 rfl
  · intro i j
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h=>(A.adj _ _).mpr ((A.adj _ _).mp h).symm,
      fun h=>(A.adj _ _).mpr ((A.adj _ _).mp h).symm⟩
  · exact fun a b h=>A.boundary _ _ h
  · intro a ha
    let i : Fin d := ⟨a.val-k,by have := a.isLt; omega⟩
    have he : e a=deepVertex i := Fin.ext (by change a.val=k+(a.val-k); omega)
    change 4≤(Finset.univ.filter (fun t:Vertex=>A.graph (e a) (e t)=true)).card
    rw [he,cardinal (fun v => A.graph (deepVertex i) v=true)]
    exact A.degrees i
  · intro a b h
    change (Finset.univ.filter (fun t:Vertex=>(A.graph (e a) (e t) && A.graph (e b) (e t))=true)).card=_
    simp only [Bool.and_eq_true]
    rw [cardinal (fun v => A.graph (e a) v=true ∧ A.graph (e b) v=true)]
    exact A.counts (e a) (e b) h

def Ordered (G H : Network) : Prop := ∀a b,G a b=true → H a b=true

theorem degree_le {G H : Network} (h : Ordered G H) (i : Vertex) :
    degree G i≤degree H i := by
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h i j (Finset.mem_filter.mp hj).2⟩

theorem count_le {G H : Network} (h : Ordered G H) (i j : Vertex) :
    count G i j≤count H i j := by
  apply Finset.card_le_card
  intro t ht
  have p := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp ht).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Bool.and_eq_true_iff.mpr ⟨h i t p.1,h j t p.2⟩⟩

structure Range where
  lo : Network
  hi : Network

def Range.admits (r : Range) (G : Network) : Prop := Ordered r.lo G ∧ Ordered G r.hi

def initial (k : Nat) : Range := ⟨fun a b=>decide (rimEdge k a b),fun a b=>decide (a≠b)⟩

theorem initial_admits {k : Nat} {G : Network} (h : Original k G) : (initial k).admits G := by
  refine ⟨fun a b hab=>h.rim a b (of_decide_eq_true hab),?_⟩
  intro a b hab
  apply decide_eq_true_eq.mpr
  rintro rfl
  simp only [h.irrefl,Bool.false_eq_true] at hab

def pairEq (e : Pair) (a b : Vertex) : Bool := decide ((a,b)=e ∨ (b,a)=e)

def pin (r : Range) (e : Pair) (v : Bool) : Range :=
  ⟨fun a b=>if pairEq e a b then v else r.lo a b,
   fun a b=>if pairEq e a b then v else r.hi a b⟩

theorem pin_admits {k : Nat} {G : Network} (h : Original k G)
    (e : Pair) {r : Range} (hr : r.admits G) : (pin r e (G e.1 e.2)).admits G := by
  have eq (a b : Vertex) (p : pairEq e a b=true) : G a b=G e.1 e.2 := by
    rcases of_decide_eq_true p with p|p
    · cases p; rfl
    · cases p; exact h.symm _ _
  constructor
  · intro a b he
    by_cases p : pairEq e a b=true
    · simpa only [pin,p,ite_true,←eq a b p] using he
    · exact hr.1 a b (by simpa only [pin,ite_eq_right p] using he)
  · intro a b he
    by_cases p : pairEq e a b=true
    · simpa only [pin,p,ite_true,←eq a b p] using he
    · simpa only [pin,ite_eq_right p] using hr.2 a b he

def Consistent (k : Nat) (r : Range) : Prop :=
  (∀ i:Vertex,k ≤ i.val → 4≤degree r.hi i) ∧
  ∀ i j:Vertex,r.lo i j=true → count r.lo i j≤target k i j ∧ target k i j≤count r.hi i j

instance (k : Nat) (r : Range) : Decidable (Consistent k r) := by
  dsimp only [Consistent]; infer_instance

theorem consistent {k : Nat} {G : Network} (h : Original k G) {r : Range} (hr : r.admits G) :
    Consistent k r := by
  refine ⟨fun i hi=>(h.deep i hi).trans (degree_le hr.2 i),?_⟩
  intro a b hab
  rw [←h.incident a b (hr.1 a b hab)]
  exact ⟨count_le hr.1 a b,count_le hr.2 a b⟩

def supports (G : Network) (demand : List Pair) : Bool := demand.all (fun e=>G e.1 e.2)

theorem supports_mono {G H : Network} (h : Ordered G H) (row : List Pair) :
    supports G row=true → supports H row=true :=
  fun ht=>List.all_eq_true.mpr fun e he=>h _ _ (List.all_eq_true.mp ht e he)

def check (k : Nat) (sources : List (List Pair)) : List Pair → Range → Bool
  | [],r => !decide (Consistent k r) || sources.any (supports r.lo)
  | e::rest,r =>
    if sources.any (supports r.lo) then true else if !decide (Consistent k r) then true else
      check k sources rest (pin r e false) && check k sources rest (pin r e true)

theorem checked_cover {k : Nat} {G : Network} (h : Original k G) (sources : List (List Pair))
    (vars : List Pair) (r : Range) (hr : r.admits G) (ok : check k sources vars r=true) :
    ∃ L∈sources,supports G L=true := by
  have hit {r : Range} (hr : r.admits G) (hh : sources.any (supports r.lo)=true) :
      ∃ L∈sources,supports G L=true := by
    obtain ⟨L,hL,hs⟩ := List.any_eq_true.mp hh
    exact ⟨L,hL,supports_mono hr.1 L hs⟩
  induction vars generalizing r with
  | nil =>
    have cons := decide_eq_true_eq.mpr (consistent h hr)
    exact hit hr (by simpa only [check,cons,Bool.not_true,Bool.false_or] using ok)
  | cons e rest ih =>
    have cons := decide_eq_true_eq.mpr (consistent h hr)
    by_cases hh : sources.any (supports r.lo)=true
    · exact hit hr hh
    · have pair := Bool.and_eq_true_iff.mp (by
         simpa only [check,hh,ite_false,cons,Bool.not_true,Bool.false_eq_true] using ok)
      have hp := pin_admits h e hr
      cases v : G e.1 e.2 with
      | false => rw [v] at hp; exact ih _ hp pair.1
      | true => rw [v] at hp; exact ih _ hp pair.2

/-- A source normalization is an actual permutation preserving rim and deep
labels. Every cardinality is transported by the same equivalence. -/
def Relabels (k : Nat) (p : Vertex → Vertex) : Prop :=
  Function.Injective p ∧ (∀a b,rimEdge k a b ↔ rimEdge k (p a) (p b)) ∧
  ∀a,k≤a.val → k≤(p a).val

instance (k : Nat) (p : Vertex → Vertex) : Decidable (Relabels k p) := by
  dsimp only [Relabels,Function.Injective]; infer_instance

theorem reindex {k : Nat} {G : Network} (h : Original k G) (p : Vertex → Vertex)
    (hp : Relabels k p) : Original k (fun i j=>G (p i) (p j)) := by
  let e := Equiv.ofBijective p ⟨hp.1,Finite.surjective_of_injective hp.1⟩
  have cardinal (f : Vertex → Bool) :
      (vertices (fun a=>f (p a))).card=(vertices f).card := by
    simp only [vertices,Finset.card_filter]
    exact Equiv.sum_comp e (fun v => if f v = true then (1 : Nat) else 0)
  refine ⟨fun i=>h.irrefl _,fun i j=>h.symm _ _,
    fun a b hab=>h.rim _ _ ((hp.2.1 a b).mp hab),fun a ha=>?_,fun a b hab=>?_⟩
  · change 4≤(vertices (fun j=>G (p a) (p j))).card
    rw [cardinal]
    exact h.deep _ (hp.2.2 _ ha)
  · change (vertices (fun j=>G (p a) (p j) && G (p b) (p j))).card=_
    rw [cardinal (fun v => G (p a) v && G (p b) v)]
    change count G (p a) (p b)=target k a b
    rw [h.incident _ _ hab]
    simp only [target,hp.2.1 a b]

end DiskCovering.N25.Lower.Classification.B14GraphCover
