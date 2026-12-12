module

public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation

@[expose] public section

namespace DiskCovering.N24.Lower.B13.CoreExtension
open Geometry.Basic (cross)
open scoped BigOperators
open Geometry.FiniteComplex.FiniteBoundaryIntegral

variable {V : Type*} [DecidableEq V]
abbrev Edge (V : Type*) := V×V
abbrev Face (V : Type*) := Finset (Edge V)
abbrev Family (V : Type*) := Finset (Face V)

def triangle (e : Edge V) (v : V) : Face V := {e,(e.2,v),(v,e.1)}
def edges (P : Family V) : Finset (Edge V) := P.biUnion id
def rim (P : Family V) := boundaryEdges P id

/-- The unfilled directed sides of the real patch. Reverse rim sides
belong to exterior faces and are never requested from the center. -/
def pending (B : Finset (Edge V)) (P : Family V) : Finset (Edge V) :=
  ((B ∪ (edges P).image Prod.swap) \ edges P).filter (fun e => e.swap∉B)

def edgeOrder (L : List V) := L.flatMap (fun a=>L.map (fun b=>(a,b)))
def choice (L : List V) (B : Finset (Edge V)) (P : Family V) :=
  let openEdges:=pending B P
  (edgeOrder L).find? (fun e => decide (e∈openEdges))

def eligible (B : Finset (Edge V)) (P : Family V) (e : Edge V) (v : V) : Bool :=
  decide (e.1≠e.2 ∧ e.1≠v ∧ e.2≠v ∧
    Disjoint (triangle e v) (edges P ∪ B.image Prod.swap))

/-- The predicate at a leaf may check a table, or another finite problem.
Every branch uses one third label of the chosen directed edge. -/
def check (L : List V) (B : Finset (Edge V)) (keep : Family V→ℕ→Bool)
    (leaf : Family V→Bool) : ℕ→Family V→Bool
  | 0,P => if keep P 0 then leaf P else true
  | n+1,P => if keep P (n+1) then
      match choice L B P with
      | none => true
      | some e => L.all (fun v=>if eligible B P e v then
          check L B keep leaf n (insert (triangle e v) P) else true)
    else true

def child (L : List V) (B : Finset (Edge V)) (keep : Family V→ℕ→Bool)
    (leaf : Family V→Bool) (n : ℕ) (P : Family V) (e : Edge V) (v : V) : Bool :=
  if eligible B P e v then check L B keep leaf n (insert (triangle e v) P) else true

theorem check_children {L : List V} {B : Finset (Edge V)} {keep : Family V→ℕ→Bool}
    {leaf : Family V→Bool} {n : ℕ} {P : Family V} {e : Edge V}
    (he : choice L B P=some e) (done : ∀ v∈L,child L B keep leaf n P e v=true) :
    check L B keep leaf (n+1) P=true := by
  simp only [check,he]
  split
  · exact List.all_eq_true.mpr done
  · rfl

/-- Each certified geometric face is a positive oriented cycle. The
vertex list can be arbitrarily relabelled provided it lists all face ends. -/
structure Realization (L : List V) (F : Family V) where
  point : V → Point
  positive : ∀ f∈F, 0 < ∑ e∈f, cross (point e.1) (point e.2)
  unique : ∀ f∈F,∀ g∈F,∀ e,e∈f→e∈g→f=g
  vertices : ∀ f∈F,∀ e∈f,e.1∈L ∧ e.2∈L
  cyclic : ∀ f∈F,∀ e∈f,∃ v∈L,e.1≠e.2 ∧ e.1≠v ∧ e.2≠v ∧ f=triangle e v

private theorem sub_edges {P F : Family V} (h : P⊆F) : edges P ⊆ edges F := by
  intro e he
  obtain ⟨t,ht,he⟩:=Finset.mem_biUnion.mp he
  exact Finset.mem_biUnion.mpr ⟨t,h ht,he⟩

private theorem edge_rest {L : List V} {P F : Family V} (H : Realization L F)
    (hP : P⊆F) {f : Face V} (hf : f∈F\P) {e : Edge V} (he : e∈f) : e∉edges P := by
  intro placed
  obtain ⟨g,hg,hge⟩:=Finset.mem_biUnion.mp placed
  obtain ⟨hF,hn⟩:=Finset.mem_sdiff.mp hf
  exact hn ((H.unique _ hF _ (hP hg) _ he hge).symm ▸ hg)

theorem pending_subset {L : List V} {P F : Family V} (_H : Realization L F)
    (hP : P⊆F) : pending (rim F) P ⊆ edges (F\P) := by
  intro e he
  obtain ⟨hs,notR⟩:=Finset.mem_filter.mp he
  obtain ⟨how,notP⟩:=Finset.mem_sdiff.mp hs
  have full : e∈edges F := by
    rcases Finset.mem_union.mp how with b|b
    · exact (Finset.mem_filter.mp b).1
    · obtain ⟨d,hd,de⟩:=Finset.mem_image.mp b
      have hs : e.swap∈edges F := by simpa only [←de,Prod.swap_swap] using sub_edges hP hd
      by_contra miss
      exact notR (Finset.mem_filter.mpr ⟨hs,by
        change e.swap.swap ∉ edges F
        simpa only [Prod.swap_swap] using miss⟩)
  obtain ⟨f,hf,hit⟩:=Finset.mem_biUnion.mp full
  exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_sdiff.mpr ⟨hf,fun hp=>notP
    (Finset.mem_biUnion.mpr ⟨f,hp,hit⟩)⟩,hit⟩

/-- A proper prefix always has a pending side. Otherwise the positive
area of the remaining original triangles would be an empty boundary sum. -/
theorem pending_nonempty {L : List V} {P F : Family V} (H : Realization L F)
    (hP : P⊆F) (hne : (F\P).Nonempty) : (pending (rim F) P).Nonempty := by
  let T:=F\P
  have lt0 : 0<∑ f∈T,∑ e∈f,cross (H.point e.1) (H.point e.2) :=
    Finset.sum_pos (fun f hf=>H.positive f (Finset.mem_sdiff.mp hf).1) hne
  have formula := sum_faces_eq_boundary T id (fun e=>cross (H.point e.1) (H.point e.2))
    (fun f hf g hg e he hh=>H.unique f (Finset.mem_sdiff.mp hf).1 g (Finset.mem_sdiff.mp hg).1 e he hh)
    (fun e _=>by simp only [Prod.fst_swap,Prod.snd_swap,cross]; ring)
  have existsEdge : (rim T).Nonempty := by
    by_contra empty
    have zero : rim T=∅ := Finset.not_nonempty_iff_eq_empty.mp empty
    change (∑ f ∈ T, ∑ e ∈ f, cross (H.point e.1) (H.point e.2)) =
      (∑ e ∈ rim T, cross (H.point e.1) (H.point e.2)) at formula
    rw [formula,zero,Finset.sum_empty] at lt0
    exact lt_irrefl _ lt0
  obtain ⟨e,he⟩:=existsEdge
  obtain ⟨et,there⟩:=Finset.mem_filter.mp he
  obtain ⟨t,ht,hit⟩:=Finset.mem_biUnion.mp et
  have full : e∈edges F := sub_edges Finset.sdiff_subset et
  have absent : e∉edges P := edge_rest H hP ht hit
  refine ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_,absent⟩,?_⟩⟩
  · by_cases b : e∈rim F
    · exact Finset.mem_union_left _ b
    · have rev : e.swap∈edges F := by
        by_contra miss; exact b (Finset.mem_filter.mpr ⟨full,miss⟩)
      obtain ⟨g,hg,hge⟩:=Finset.mem_biUnion.mp rev
      have good : g∈P := by
        by_contra notg
        exact there (Finset.mem_biUnion.mpr ⟨g,Finset.mem_sdiff.mpr ⟨hg,notg⟩,hge⟩)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨e.swap,Finset.mem_biUnion.mpr ⟨g,good,hge⟩,Prod.swap_swap e⟩)
  · intro rev
    apply (Finset.mem_filter.mp rev).2
    change e.swap.swap ∈ edges F
    simpa only [Prod.swap_swap] using full

omit [DecidableEq V] in
private theorem order_mem {L : List V} {e : Edge V} (h : e.1∈L ∧ e.2∈L) : e∈edgeOrder L := by
  exact List.mem_flatMap.mpr ⟨e.1,h.1,List.mem_map.mpr ⟨e.2,h.2,rfl⟩⟩

/-- Acceptance transfers to the actual family. The recursion follows
exactly one geometrically realized branch at each unfilled side. -/
theorem sound {L : List V} {F : Family V} (H : Realization L F)
    {keep : Family V→ℕ→Bool} {leaf : Family V→Bool}
    (hk : ∀ P⊆F,keep P (F.card-P.card)=true) {P : Family V} {n : ℕ}
    (hp : P⊆F) (size : n+P.card=F.card) (accept : check L (rim F) keep leaf n P=true) :
    leaf F=true := by
  induction n generalizing P with
  | zero =>
      have eq := Finset.eq_of_subset_of_card_le hp (by omega)
      subst P
      have k0 : keep F 0=true := by simpa only [Nat.sub_self] using hk F (Finset.Subset.refl _)
      simpa only [check,k0,ite_true] using accept
  | succ n ih =>
      have rem : (F\P).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset hp]; omega)
      have yes := hk P hp
      rw [show F.card-P.card=n+1 by omega] at yes
      obtain ⟨d,hd⟩:=pending_nonempty H hp rem
      have td:=pending_subset H hp hd
      obtain ⟨f,hf,hd'⟩:=Finset.mem_biUnion.mp td
      have ord:=order_mem (H.vertices f (Finset.mem_sdiff.mp hf).1 d hd')
      cases hchoice : choice L (rim F) P with
      | none =>
          have no := (List.find?_eq_none.mp hchoice) d ord
          exact False.elim (no (by simpa only [decide_eq_true_eq] using hd))
      | some e =>
          have findChoice := hchoice
          unfold choice at findChoice
          have hit := List.find?_some findChoice
          have active : e∈pending (rim F) P := of_decide_eq_true hit
          obtain ⟨g,hg,he⟩:=Finset.mem_biUnion.mp (pending_subset H hp active)
          obtain ⟨inF,notP⟩:=Finset.mem_sdiff.mp hg
          obtain ⟨v,hv,ab,av,bv,eq⟩:=H.cyclic g inF e he
          have yesE : eligible (rim F) P e v=true := by
            apply decide_eq_true
            refine ⟨ab,av,bv,Finset.disjoint_left.mpr ?_⟩
            intro z hz zbad
            rw [←eq] at hz
            rcases Finset.mem_union.mp zbad with zp|zr
            · exact edge_rest H hp hg hz zp
            · obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp zr
              exact (Finset.mem_filter.mp hu).2 (Finset.mem_biUnion.mpr ⟨g,inF,hz⟩)
          simp only [check,yes,ite_true,hchoice] at accept
          have next := List.all_eq_true.mp accept v hv
          rw [yesE, ite_eq_left (rfl : true = true), ← eq] at next
          exact ih (P:=insert g P) (Finset.insert_subset inF hp)
            (by rw [Finset.card_insert_of_notMem notP]; omega) next

end DiskCovering.N24.Lower.B13.CoreExtension
