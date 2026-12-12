module

public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.N20.Lower.Classification.CoreData
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
meta import DiskCovering.N20.Lower.Classification.CoreData

@[expose] public section

/-!
A complete finite bridge from a small genuine oriented face family to the
36-core presentation generator.  The search does not assume a disk, a
Jordan theorem, an Euler face count, or a root-edge recursion.  It uses the
actual local properties: directed edges occur once; the prescribed outer
ring has no reverse edge; every nonempty face subfamily has a free edge;
every three-clique is a face; and the signed boundary is the given ring.

At most eight labels occur.  A missing three-clique is forced first;
otherwise one positive residual directed edge is filled.  Every step adds
an actual face.  Fuel is the full finite universe of oriented triangles,
not the desired polygonal face count.  The pure checker compares every
complete output with the already independently generated full face sets.
-/

namespace DiskCovering.N20.Lower.Classification.FiniteCoreBridge

open DiskCovering.N20.Lower.Classification.CoreEnumeration

abbrev Edge := ℕ × ℕ
abbrev Tri := ℕ × ℕ × ℕ
abbrev State := Finset Tri

def sites (t : Tri) : Face := {t.1,t.2.1,t.2.2}
def directedEdges (t : Tri) : Finset Edge :=
  {(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}
def faceSet (S : State) : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex := S.image sites

def edgeList (n : ℕ) : List Edge :=
  (List.range n).flatMap fun a =>
    ((List.range n).filter fun b => decide (a≠b)).map fun b => (a,b)

def triangleList (n : ℕ) : List Tri :=
  (List.range n).flatMap fun a => (List.range n).flatMap fun b =>
    ((List.range n).filter fun c => decide (a<b ∧ a<c ∧ b≠c)).map fun c => (a,b,c)

def «universe» (n : ℕ) : State := (triangleList n).toFinset

theorem mem_edgeList (n a b : ℕ) :
    (a,b) ∈ edgeList n ↔ a<n ∧ b<n ∧ a≠b := by
  simp [edgeList,List.mem_flatMap,List.mem_map,List.mem_filter]

theorem mem_triangleList (n a b c : ℕ) :
    (a,b,c) ∈ triangleList n ↔ a<n ∧ b<n ∧ c<n ∧ a<b ∧ a<c ∧ b≠c := by
  simp [triangleList,List.mem_flatMap,List.mem_map,List.mem_filter]

theorem directed_edge_valid {n : ℕ} {t : Tri} (ht : t ∈ «universe» n)
    {e : Edge} (he : e ∈ directedEdges t) : e ∈ edgeList n := by
  rcases t with ⟨a,b,c⟩
  have hv := (mem_triangleList n a b c).mp (List.mem_toFinset.mp ht)
  simp only [directedEdges,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact (mem_edgeList n a b).mpr ⟨hv.1,hv.2.1,ne_of_lt hv.2.2.2.1⟩
  · exact (mem_edgeList n b c).mpr ⟨hv.2.1,hv.2.2.1,hv.2.2.2.2.2⟩
  · exact (mem_edgeList n c a).mpr ⟨hv.2.2.1,hv.1,(ne_of_lt hv.2.2.2.2.1).symm⟩

theorem edgeList_swap {n : ℕ} {e : Edge} (he : e ∈ edgeList n) :
    e.swap ∈ edgeList n := by
  rcases e with ⟨a,b⟩
  have h := (mem_edgeList n a b).mp he
  exact (mem_edgeList n b a).mpr ⟨h.2.1,h.1,h.2.2.symm⟩

def count (S : State) (e : Edge) : ℕ := (S.filter fun t => e ∈ directedEdges t).card
def signedCount (S : State) (e : Edge) : ℤ := (count S e : ℤ)-(count S e.swap : ℤ)

def ring (k : ℕ) : Finset Edge := (Finset.range k).image fun i => (i,(i+1)%k)
def boundary (k : ℕ) (e : Edge) : ℤ :=
  (if e ∈ ring k then 1 else 0)-(if e.swap ∈ ring k then 1 else 0)

theorem signedCount_swap (S : State) (e : Edge) : signedCount S e.swap = -signedCount S e := by
  simp only [signedCount,Prod.swap_swap]
  ring

theorem boundary_swap (k : ℕ) (e : Edge) : boundary k e.swap = -boundary k e := by
  simp only [boundary,Prod.swap_swap]
  ring

theorem count_mono {S T : State} (h : S ⊆ T) (e : Edge) : count S e ≤ count T e := by
  apply Finset.card_le_card
  intro t ht
  obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨h ht,he⟩

theorem count_split {S T : State} (h : S ⊆ T) (e : Edge) :
    count T e = count S e+count (T\S) e := by
  have hfilter : T.filter (fun t => e ∈ directedEdges t)=
      S.filter (fun t => e ∈ directedEdges t) ∪
        (T\S).filter (fun t => e ∈ directedEdges t) := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro ⟨ht,he⟩
      by_cases hs : t ∈ S
      · exact Or.inl ⟨hs,he⟩
      · exact Or.inr ⟨⟨ht,hs⟩,he⟩
    · rintro (⟨ht,he⟩ | ⟨⟨ht,_⟩,he⟩)
      · exact ⟨h ht,he⟩
      · exact ⟨ht,he⟩
  have hd : Disjoint (S.filter (fun t => e ∈ directedEdges t))
      ((T\S).filter (fun t => e ∈ directedEdges t)) := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 (Finset.mem_filter.mp ht).1
  unfold count
  rw [hfilter,Finset.card_union_of_disjoint hd]

theorem signedCount_split {S T : State} (h : S ⊆ T) (e : Edge) :
    signedCount T e=signedCount S e+signedCount (T\S) e := by
  unfold signedCount
  rw [count_split h e,count_split h e.swap]
  push_cast
  ring

def first {α : Type*} (p : α → Bool) : List α → Option α
  | [] => none
  | a::xs => if p a then some a else first p xs

theorem first_none_iff {α : Type*} (p : α → Bool) (xs : List α) :
    first p xs=none ↔ ∀ a ∈ xs, p a=false := by
  induction xs with
  | nil => simp [first]
  | cons a xs ih =>
      cases hp : p a <;> simp [first,hp,ih]

theorem first_some_spec {α : Type*} {p : α → Bool} {xs : List α} {a : α}
    (h : first p xs=some a) : a ∈ xs ∧ p a=true := by
  induction xs with
  | nil => simp [first] at h
  | cons b xs ih =>
      cases hp : p b
      · have hh : first p xs=some a := by simpa [first,hp] using h
        obtain ⟨ha,hh⟩ := ih hh
        exact ⟨List.mem_cons_of_mem b ha,hh⟩
      · have he : b=a := Option.some.inj (by simpa [first,hp] using h)
        subst a
        exact ⟨List.mem_cons_self,hp⟩

theorem first_exists {α : Type*} {p : α → Bool} {xs : List α} {a : α}
    (ha : a ∈ xs) (hp : p a=true) : ∃ b, first p xs=some b := by
  cases he : first p xs with
  | none =>
      have hfalse := (first_none_iff p xs).mp he a ha
      rw [hp] at hfalse
      cases hfalse
  | some b => exact ⟨b,rfl⟩

/-- Hereditary freeness is the geometric free-edge theorem, expressed on
the same oriented triples. It will also justify the executable peeling. -/
def Free (n : ℕ) (T : State) : Prop :=
  ∀ S ⊆ T, S.Nonempty → ∃ e ∈ edgeList n, count S e=1 ∧ count S e.swap=0

def removable (S : State) (t : Tri) : Bool := decide
  (t ∈ S ∧ ∃ e ∈ directedEdges t, count S e=1 ∧ count S e.swap=0)

def peel : ℕ → ℕ → State → Bool
  | 0,_,S => decide (S=∅)
  | fuel+1,n,S => if S=∅ then true else
      match first (removable S) (triangleList n) with
      | none => false
      | some t => peel fuel n (S.erase t)

theorem peel_of_free (fuel n : ℕ) (S : State) (hsize : S.card ≤ fuel)
    (hvalid : S ⊆ «universe» n) (hfree : Free n S) : peel fuel n S=true := by
  induction fuel generalizing S with
  | zero =>
      have hs : S=∅ := Finset.card_eq_zero.mp (by omega)
      simp [peel,hs]
  | succ fuel ih =>
      by_cases hs : S=∅
      · simp [peel,hs]
      have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
      obtain ⟨e,he,hcount,hreverse⟩ := hfree S (Finset.Subset.refl _) hne
      have hpos : 0 < (S.filter fun t => e ∈ directedEdges t).card := by
        change 0 < count S e
        omega
      obtain ⟨t,ht⟩ := Finset.card_pos.mp hpos
      have htS := (Finset.mem_filter.mp ht).1
      have hte := (Finset.mem_filter.mp ht).2
      have hrem : removable S t=true := by
        simp only [removable,decide_eq_true_eq]
        exact ⟨htS,e,hte,hcount,hreverse⟩
      obtain ⟨u,hu⟩ := first_exists (List.mem_toFinset.mp (hvalid htS)) hrem
      have htest := (first_some_spec hu).2
      unfold removable at htest
      have huS : u ∈ S := (of_decide_eq_true htest).1
      rw [peel,ite_eq_right hs,hu]
      apply ih
      · rw [Finset.card_erase_of_mem huS]
        omega
      · exact (Finset.erase_subset u S).trans hvalid
      · intro A hA hAne
        exact hfree A (hA.trans (Finset.erase_subset u S)) hAne

def legal (n k : ℕ) (S : State) : Bool :=
  ((edgeList n).all (fun e => decide (count S e ≤ 1)) &&
    (List.range k).all (fun i => decide (count S (((i+1)%k),i)=0))) &&
    peel S.card n S

def Unique (n : ℕ) (T : State) : Prop := ∀ e ∈ edgeList n, count T e ≤ 1
def NoReverse (k : ℕ) (T : State) : Prop := ∀ i < k, count T (((i+1)%k),i)=0
def Boundary (n k : ℕ) (T : State) : Prop :=
  ∀ e ∈ edgeList n, signedCount T e=boundary k e

theorem ring_next_ne {k i : ℕ} (hk : 2 ≤ k) (hi : i<k) : (i+1)%k ≠ i := by
  by_cases hlast : i+1<k
  · rw [Nat.mod_eq_of_lt hlast]
    omega
  · have he : i+1=k := by omega
    rw [he,Nat.mod_self]
    omega

theorem ring_no_reverse {k i : ℕ} (hk : 3 ≤ k) (hi : i<k) :
    (((i+1)%k),i) ∉ ring k := by
  intro he
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp he
  have hjk := Finset.mem_range.mp hj
  have hja : j=(i+1)%k := congrArg Prod.fst he
  have hjb : (j+1)%k=i := congrArg Prod.snd he
  by_cases hi1 : i+1<k
  · rw [Nat.mod_eq_of_lt hi1] at hja
    by_cases hj1 : j+1<k
    · rw [Nat.mod_eq_of_lt hj1] at hjb
      omega
    · have heq : j+1=k := by omega
      rw [heq,Nat.mod_self] at hjb
      omega
  · have heq : i+1=k := by omega
    rw [heq,Nat.mod_self] at hja
    rw [hja] at hjb
    norm_num at hjb
    rw [Nat.mod_eq_of_lt (by omega : 1<k)] at hjb
    omega

/-- The reverse-boundary rejection is automatic from the actual signed
ring boundary and directed-edge uniqueness. -/
theorem noReverse_of_boundary {n k : ℕ} {T : State}
    (hk : 3 ≤ k) (hkn : k ≤ n) (hu : Unique n T) (hb : Boundary n k T) :
    NoReverse k T := by
  intro i hi
  let j := (i+1)%k
  have hj : j<k := Nat.mod_lt _ (by omega)
  have hij : i≠j := (ring_next_ne (by omega) hi).symm
  have he : (i,j) ∈ edgeList n := (mem_edgeList n i j).mpr ⟨by omega,by omega,hij⟩
  have hr : (i,j) ∈ ring k := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hn : (j,i) ∉ ring k := ring_no_reverse hk hi
  have hbound := hb (i,j) he
  have hcount := hu (i,j) he
  simp [signedCount,boundary,hr,hn] at hbound
  change count T (j,i)=0
  omega

theorem legal_of_subset {n k : ℕ} {S T : State} (hST : S ⊆ T)
    (hvalid : T ⊆ «universe» n) (hu : Unique n T) (hr : NoReverse k T)
    (hf : Free n T) : legal n k S=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro e he
    simp only [decide_eq_true_eq]
    exact (count_mono hST e).trans (hu e he)
  · apply List.all_eq_true.mpr
    intro i hi
    have h := count_mono hST (((i+1)%k),i)
    rw [hr i (List.mem_range.mp hi)] at h
    simp only [decide_eq_true_eq]
    omega
  · apply peel_of_free S.card n S le_rfl (hST.trans hvalid)
    intro A hA hAne
    exact hf A (hA.trans hST) hAne

def hasEdge (S : State) (e : Edge) : Prop := 0 < count S e+count S e.swap
instance (S : State) (e : Edge) : Decidable (hasEdge S e) := by unfold hasEdge; infer_instance

def Flag (n : ℕ) (T : State) : Prop := ∀ t ∈ «universe» n,
  (∀ e ∈ directedEdges t, hasEdge T e) → sites t ∈ faceSet T

def forced (S : State) (t : Tri) : Bool :=
  (directedEdges t).checkAll (fun e => decide (hasEdge S e)) && decide (sites t ∉ faceSet S)

def residualPositive (k : ℕ) (S : State) (e : Edge) : Bool :=
  decide (0 < boundary k e-signedCount S e)

inductive Request where
  | face : Face → Request
  | edge : Edge → Request
  deriving DecidableEq

def «matches» : Request → Tri → Prop
  | .face f,t => sites t=f
  | .edge e,t => e ∈ directedEdges t
instance (r : Request) (t : Tri) : Decidable («matches» r t) := by cases r <;> dsimp [«matches»] <;> infer_instance

def needed (n k : ℕ) (S : State) : Option Request :=
  match first (forced S) (triangleList n) with
  | some t => some (.face (sites t))
  | none => (first (residualPositive k S) (edgeList n)).map Request.edge

def search : ℕ → ℕ → ℕ → State → Finset DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex
  | 0,n,k,S => if needed n k S=none then {faceSet S} else ∅
  | fuel+1,n,k,S =>
      match needed n k S with
      | none => {faceSet S}
      | some r => ((«universe» n).filter (fun t =>
          t ∉ S ∧ «matches» r t ∧ legal n k (insert t S)=true)).biUnion
            (fun t => search fuel n k (insert t S))

theorem needed_none_of_complete {n k : ℕ} {T : State}
    (hflag : Flag n T) (hb : Boundary n k T) : needed n k T=none := by
  have hforced : first (forced T) (triangleList n)=none := by
    apply (first_none_iff _ _).mpr
    intro t ht
    apply Bool.eq_false_iff.mpr
    intro htrue
    unfold forced at htrue
    simp only [Bool.and_eq_true, Finset.checkAll_eq_true, decide_eq_true_eq] at htrue
    have h := htrue
    exact h.2 (hflag t (List.mem_toFinset.mpr ht) h.1)
  have hresidual : first (residualPositive k T) (edgeList n)=none := by
    apply (first_none_iff _ _).mpr
    intro e he
    simp [residualPositive,hb e he]
  simp [needed,hforced,hresidual]

theorem residual_nonpos_of_needed_none {n k : ℕ} {S : State}
    (hneed : needed n k S=none) {e : Edge} (he : e ∈ edgeList n) :
    boundary k e-signedCount S e ≤ 0 := by
  have hres : first (residualPositive k S) (edgeList n)=none := by
    cases hf : first (forced S) (triangleList n) with
    | some t => simp [needed,hf] at hneed
    | none =>
        cases hr : first (residualPositive k S) (edgeList n) with
        | none => rfl
        | some a => simp [needed,hf,hr] at hneed
  have hf := (first_none_iff _ _).mp hres e he
  by_contra! hpos
  have ht : residualPositive k S e=true := by
    unfold residualPositive
    exact decide_eq_true hpos
  rw [ht] at hf
  cases hf

/-- Hereditary freeness prevents the search from stopping with an unseen
closed face component.  This is where the actual free-edge theorem is used. -/
theorem eq_of_needed_none {n k : ℕ} {S T : State} (hST : S ⊆ T)
    (hb : Boundary n k T) (hf : Free n T) (hneed : needed n k S=none) : S=T := by
  have hempty : T\S=∅ := by
    by_contra hn
    obtain ⟨e,he,hcount,hreverse⟩ := hf (T\S) (Finset.sdiff_subset)
      (Finset.nonempty_iff_ne_empty.mpr hn)
    have h := signedCount_split hST e
    rw [hb e he] at h
    have hrem : signedCount (T\S) e=1 := by simp [signedCount,hcount,hreverse]
    rw [hrem] at h
    have hnonpos := residual_nonpos_of_needed_none hneed he
    omega
  apply Finset.Subset.antisymm hST
  intro t ht
  by_contra hs
  have hmem : t ∈ T\S := Finset.mem_sdiff.mpr ⟨ht,hs⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty t hmem

theorem hasEdge_mono {S T : State} (hST : S ⊆ T) {e : Edge}
    (h : hasEdge S e) : hasEdge T e := by
  have h1 := count_mono hST e
  have h2 := count_mono hST e.swap
  unfold hasEdge at *
  omega

/-- Every request has a witness in the same unseen actual face family.
Forced triangles use the genuine clique-to-face theorem; edge requests use
the exact signed boundary, retaining their orientation. -/
theorem needed_witness {n k : ℕ} {S T : State} (hST : S ⊆ T)
    (hflag : Flag n T) (hb : Boundary n k T) {r : Request}
    (hneed : needed n k S=some r) : ∃ t ∈ T\S, «matches» r t := by
  cases hforced : first (forced S) (triangleList n) with
  | some u =>
      have hr : Request.face (sites u)=r := Option.some.inj (by
        simpa [needed,hforced] using hneed)
      subst r
      have hu := first_some_spec hforced
      have huf := hu.2
      unfold forced at huf
      simp only [Bool.and_eq_true, Finset.checkAll_eq_true, decide_eq_true_eq] at huf
      have hface : sites u ∈ faceSet T := hflag u (List.mem_toFinset.mpr hu.1)
        (fun e he => hasEdge_mono hST (huf.1 e he))
      obtain ⟨t,ht,hsites⟩ := Finset.mem_image.mp hface
      have htS : t ∉ S := by
        intro htS
        exact huf.2 (Finset.mem_image.mpr ⟨t,htS,hsites⟩)
      exact ⟨t,Finset.mem_sdiff.mpr ⟨ht,htS⟩,hsites⟩
  | none =>
      cases hedge : first (residualPositive k S) (edgeList n) with
      | none => simp [needed,hforced,hedge] at hneed
      | some e =>
          have hr : Request.edge e=r := Option.some.inj (by
            simpa [needed,hforced,hedge] using hneed)
          subst r
          have he := first_some_spec hedge
          have htest := he.2
          unfold residualPositive at htest
          have hpos : 0 < boundary k e-signedCount S e := of_decide_eq_true htest
          have hs := signedCount_split hST e
          rw [hb e he.1] at hs
          have hcount : 0 < count (T\S) e := by
            unfold signedCount at hs hpos
            omega
          obtain ⟨t,ht⟩ := Finset.card_pos.mp hcount
          exact ⟨t,(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2⟩

/-- Complete search over the real family's remaining faces.  Fuel is only
a count of unseen actual triples; no planar-disk face bound is assumed. -/
theorem search_complete (fuel n k : ℕ) {T S : State}
    (hvalid : T ⊆ «universe» n) (hu : Unique n T) (hr : NoReverse k T)
    (hf : Free n T) (hflag : Flag n T) (hb : Boundary n k T)
    (hST : S ⊆ T) (hsize : (T\S).card ≤ fuel) :
    faceSet T ∈ search fuel n k S := by
  induction fuel generalizing S with
  | zero =>
      have hempty : T\S=∅ := Finset.card_eq_zero.mp (by omega)
      have heq : S=T := by
        apply Finset.Subset.antisymm hST
        intro t ht
        by_contra hs
        have hmem : t ∈ T\S := Finset.mem_sdiff.mpr ⟨ht,hs⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty t hmem
      subst S
      simp [search,needed_none_of_complete hflag hb]
  | succ fuel ih =>
      cases hneed : needed n k S with
      | none =>
          have heq := eq_of_needed_none hST hb hf hneed
          subst S
          simp [search,hneed]
      | some r =>
          obtain ⟨t,ht,htmatch⟩ := needed_witness hST hflag hb hneed
          have htT := (Finset.mem_sdiff.mp ht).1
          have htS := (Finset.mem_sdiff.mp ht).2
          have hsub : insert t S ⊆ T := Finset.insert_subset_iff.mpr ⟨htT,hST⟩
          have hlegal := legal_of_subset hsub hvalid hu hr hf
          have hremain : T\insert t S=(T\S).erase t := by
            ext u
            simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
            tauto
          have hsize' : (T\insert t S).card ≤ fuel := by
            rw [hremain,Finset.card_erase_of_mem ht]
            omega
          rw [search,hneed]
          exact Finset.mem_biUnion.mpr ⟨t,
            Finset.mem_filter.mpr ⟨hvalid htT,htS,htmatch,hlegal⟩,ih hsub hsize'⟩

def vertexCount (k : ℕ) (deep : Bool) : ℕ := k+(if deep then 1 else 0)

def generated (k : ℕ) (deep : Bool) : Finset DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex :=
  let n := vertexCount k deep
  search («universe» n).card n k ∅

def deepNeighbors (k : ℕ) (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) : Finset ℕ :=
  F.biUnion fun f => if k ∈ f then f.erase k else ∅

def check (c : Catalogue) : Bool :=
  (generated c.circle c.deep).checkAll fun F => decide (
  (c.deep=true → 4 ≤ (deepNeighbors c.circle F).card) →
    F ∈ cores c.circle c.deep)

/-- These five checks exhaust the actual oriented-clique search.  Each
leaf is compared as a complete face set, rather than by a count or hash. -/
theorem actual_check (i : Fin 5) : check (DiskCovering.N20.Lower.Classification.CoreData.actual i)=true := by
  revert i
  native_decide

theorem generated_complete {k : ℕ} {deep : Bool} {T : State}
    (hvalid : T ⊆ «universe» (vertexCount k deep))
    (hu : Unique (vertexCount k deep) T) (hr : NoReverse k T)
    (hf : Free (vertexCount k deep) T) (hflag : Flag (vertexCount k deep) T)
    (hb : Boundary (vertexCount k deep) k T) : faceSet T ∈ generated k deep := by
  apply search_complete («universe» (vertexCount k deep)).card (vertexCount k deep) k
    hvalid hu hr hf hflag hb (Finset.empty_subset _)
  simpa only [Finset.sdiff_empty] using Finset.card_le_card hvalid

/-- The resulting presentation is a theorem about the given actual full
oriented face family. No presentation or membership premise is supplied. -/
theorem actual_presentation (i : Fin 5) {T : State}
    (hvalid : T ⊆ «universe» (vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle (DiskCovering.N20.Lower.Classification.CoreData.actual i).deep))
    (hu : Unique (vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle (DiskCovering.N20.Lower.Classification.CoreData.actual i).deep) T)
    (hr : NoReverse (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle T)
    (hf : Free (vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle (DiskCovering.N20.Lower.Classification.CoreData.actual i).deep) T)
    (hflag : Flag (vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle (DiskCovering.N20.Lower.Classification.CoreData.actual i).deep) T)
    (hb : Boundary (vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle (DiskCovering.N20.Lower.Classification.CoreData.actual i).deep)
      (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle T)
    (hdegree : (DiskCovering.N20.Lower.Classification.CoreData.actual i).deep=true →
      4 ≤ (deepNeighbors (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle (faceSet T)).card) :
    CorePresentation (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle (DiskCovering.N20.Lower.Classification.CoreData.actual i).deep (faceSet T) := by
  have h := actual_check i
  unfold check at h
  simp only [Finset.checkAll_eq_true, decide_eq_true_eq] at h
  exact cores_sound (h (faceSet T) (generated_complete hvalid hu hr hf hflag hb) hdegree)

/-! One-step extension rejection.  This identifies the complete III face
family after a supported filling has been identified with a template. -/

def edges (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) : Finset Face := F.biUnion fun f => f.powersetCard 2
def unorderedTriangles (n : ℕ) : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex := (Finset.range n).powersetCard 3

theorem count_pos_iff (T : State) (e : Edge) :
    0 < count T e ↔ ∃ t ∈ T,e ∈ directedEdges t := by
  simp [count,Finset.card_pos,Finset.Nonempty]

theorem pair_orientation (t : Tri) {a b : ℕ} (hab : a≠b) :
    (a ∈ sites t ∧ b ∈ sites t) ↔
      ((a,b) ∈ directedEdges t ∨ (b,a) ∈ directedEdges t) := by
  rcases t with ⟨x,y,z⟩
  simp only [sites,directedEdges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  constructor <;> aesop

theorem hasEdge_iff_pair (T : State) {a b : ℕ} (hab : a≠b) :
    hasEdge T (a,b) ↔ ({a,b} : Face) ∈ edges (faceSet T) := by
  constructor
  · intro h
    have hex : ∃ t ∈ T,a ∈ sites t ∧ b ∈ sites t := by
      rcases Nat.add_pos_iff_pos_or_pos.mp h with h | h
      · obtain ⟨t,ht,he⟩ := (count_pos_iff T (a,b)).1 h
        exact ⟨t,ht,(pair_orientation t hab).2 (Or.inl he)⟩
      · obtain ⟨t,ht,he⟩ := (count_pos_iff T (b,a)).1 h
        exact ⟨t,ht,(pair_orientation t hab).2 (Or.inr he)⟩
    obtain ⟨t,ht,ha,hb⟩ := hex
    refine Finset.mem_biUnion.mpr ⟨sites t,Finset.mem_image.mpr ⟨t,ht,rfl⟩,?_⟩
    apply Finset.mem_powersetCard.mpr
    exact ⟨by exact Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩,by simp [hab]⟩
  · intro h
    obtain ⟨f,hf,hpair⟩ := Finset.mem_biUnion.mp h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hf
    have hs := (Finset.mem_powersetCard.mp hpair).1
    have ha : a ∈ sites t := hs (by simp)
    have hb : b ∈ sites t := hs (by simp)
    rcases (pair_orientation t hab).1 ⟨ha,hb⟩ with he | he
    · have hp := (count_pos_iff T (a,b)).2 ⟨t,ht,he⟩
      unfold hasEdge
      omega
    · have hp := (count_pos_iff T (b,a)).2 ⟨t,ht,he⟩
      unfold hasEdge
      change 0 < count T (a,b)+count T (b,a)
      omega

theorem unordered_flag {n : ℕ} {T : State} (hflag : Flag n T)
    {f : Face} (hf : f ∈ unorderedTriangles n)
    (hedges : ∀ e ∈ f.powersetCard 2,e ∈ edges (faceSet T)) : f ∈ faceSet T := by
  have hfc := Finset.mem_powersetCard.mp hf
  let p : Fin 3 ↪o ℕ := f.orderEmbOfFin hfc.2
  have hp (i : Fin 3) : p i ∈ f := f.orderEmbOfFin_mem hfc.2 i
  have hbound (i : Fin 3) : p i<n := Finset.mem_range.mp (hfc.1 (hp i))
  have h01 : p 0 < p 1 := p.strictMono (by decide)
  have h02 : p 0 < p 2 := p.strictMono (by decide)
  have h12 : p 1≠p 2 := p.injective.ne (by decide)
  let t : Tri := (p 0,p 1,p 2)
  have ht : t ∈ «universe» n := List.mem_toFinset.mpr
    ((mem_triangleList n (p 0) (p 1) (p 2)).2
      ⟨hbound 0,hbound 1,hbound 2,h01,h02,h12⟩)
  have hs : sites t=f := by
    ext x
    constructor
    · intro hx
      simp only [t,sites,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact hp _
    · intro hx
      have himage : x ∈ Finset.univ.image p := by
        dsimp [p]
        rw [Finset.image_orderEmbOfFin_univ]
        exact hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp himage
      fin_cases i <;> simp [t,sites]
  rw [← hs]
  apply hflag t ht
  intro e he
  rcases e with ⟨a,b⟩
  have hvalid := (mem_edgeList n a b).1 (directed_edge_valid ht he)
  apply (hasEdge_iff_pair T hvalid.2.2).2
  apply hedges
  apply Finset.mem_powersetCard.mpr
  have hp := (pair_orientation t hvalid.2.2).2 (Or.inl he)
  constructor
  · rw [← hs]
    exact Finset.insert_subset_iff.mpr ⟨hp.1, Finset.singleton_subset_iff.mpr hp.2⟩
  · simp [hvalid.2.2]

def cliqueClosure (n : ℕ) (E : Finset Face) : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex :=
  (unorderedTriangles n).filter fun f => ∀ e ∈ f.powersetCard 2, e ∈ E

def extensionConflict (n : ℕ) (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (t : Face) : Prop :=
  ∃ g ∈ cliqueClosure n (edges F ∪ t.powersetCard 2),
    g ∉ F ∧ ∃ e ∈ g.powersetCard 2, e ∈ edges F

instance (n : ℕ) (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (t : Face) : Decidable (extensionConflict n F t) := by
  unfold extensionConflict
  infer_instance

def extensionCheck (c : Catalogue) : Bool :=
  (cores c.circle c.deep).checkAll fun F =>
    (unorderedTriangles (vertexCount c.circle c.deep)).checkAll fun t => decide (
      Disjoint (t.powersetCard 2) (edges F) →
        extensionConflict (vertexCount c.circle c.deep) F t)

theorem actual_extensionCheck (i : Fin 5) : extensionCheck (DiskCovering.N20.Lower.Classification.CoreData.actual i)=true := by
  revert i; native_decide

theorem edges_mono {F G : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex} (h : F ⊆ G) : edges F ⊆ edges G := by
  intro e he
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_biUnion.mpr ⟨f,h hf,hef⟩

/-- Any additional III face would be edge-disjoint from the filling by
actual one/two-face incidence.  Its three-clique closure immediately forces
a new face sharing an old edge, contradicting that same incidence fact. -/
theorem no_extension (i : Fin 5) {F T : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex}
    (hF : F ∈ cores (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle (DiskCovering.N20.Lower.Classification.CoreData.actual i).deep)
    (hsub : F ⊆ T)
    (hvalid : T ⊆ unorderedTriangles
      (vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle (DiskCovering.N20.Lower.Classification.CoreData.actual i).deep))
    (hflag : ∀ f ∈ unorderedTriangles
      (vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle (DiskCovering.N20.Lower.Classification.CoreData.actual i).deep),
      (∀ e ∈ f.powersetCard 2, e ∈ edges T) → f ∈ T)
    (hnew : ∀ f ∈ T, f ∉ F → Disjoint (f.powersetCard 2) (edges F)) : T=F := by
  apply Finset.Subset.antisymm _ hsub
  intro t ht
  by_contra htF
  have hcheck := actual_extensionCheck i
  unfold extensionCheck at hcheck
  simp only [Finset.checkAll_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨g,hg,hgF,e,heg,heF⟩ := hcheck F hF t (hvalid ht) (hnew t ht htF)
  have hparts := Finset.mem_filter.mp hg
  have hgT : g ∈ T := hflag g hparts.1 (by
    intro e he
    rcases Finset.mem_union.mp (hparts.2 e he) with he | he
    · exact edges_mono hsub he
    · exact Finset.mem_biUnion.mpr ⟨t,ht,he⟩)
  exact Finset.disjoint_left.mp (hnew g hgT hgF) heg heF

/-! Connectivity is also checked on complete face sets.  The growing set
is an executable finite relation closure, with its own semantic induction;
no decision procedure for an infinite walk type is used. -/

def reached (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) : ℕ → ℕ → Finset ℕ
  | 0,a => {a}
  | fuel+1,a =>
      let S := reached F fuel a
      S ∪ F.biUnion (fun f => if ∃ v ∈ S,v ∈ f then f else ∅)

theorem reached_sound {α : Type*} (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (p : ℕ → α) (r : α → α → Prop)
    (hr : ∀ a, r a a) (ht : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    (he : ∀ f ∈ F,∀ a ∈ f,∀ b ∈ f,r (p a) (p b))
    (fuel a b : ℕ) (hb : b ∈ reached F fuel a) : r (p a) (p b) := by
  induction fuel generalizing b with
  | zero =>
      have hba : b=a := Finset.mem_singleton.mp hb
      subst b
      exact hr _
  | succ fuel ih =>
      rcases Finset.mem_union.mp hb with hb | hb
      · exact ih b hb
      · obtain ⟨f,hf,hbf⟩ := Finset.mem_biUnion.mp hb
        by_cases hex : ∃ v ∈ reached F fuel a,v ∈ f
        · rw [ite_eq_left hex] at hbf
          obtain ⟨v,hv,hvf⟩ := hex
          exact ht (ih v hv) (he f hf v hvf b hbf)
        · simp only [ite_eq_right hex,Finset.notMem_empty] at hbf

def connectedCheck (c : Catalogue) : Bool :=
  let n := vertexCount c.circle c.deep
  (cores c.circle c.deep).checkAll fun F =>
    (Finset.range n).checkAll fun a =>
      (Finset.range n).checkAll fun b => decide (b ∈ reached F n a)

theorem actual_connectedCheck (i : Fin 5) : connectedCheck (DiskCovering.N20.Lower.Classification.CoreData.actual i)=true := by
  revert i; native_decide

theorem connected_sound (i : Fin 5) {F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex}
    (hF : F ∈ cores (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle (DiskCovering.N20.Lower.Classification.CoreData.actual i).deep)
    {α : Type*} (p : ℕ → α) (r : α → α → Prop)
    (hr : ∀ a, r a a) (ht : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    (he : ∀ f ∈ F,∀ a ∈ f,∀ b ∈ f,r (p a) (p b))
    (a b : ℕ)
    (ha : a < vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle (DiskCovering.N20.Lower.Classification.CoreData.actual i).deep)
    (hb : b < vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle (DiskCovering.N20.Lower.Classification.CoreData.actual i).deep) :
    r (p a) (p b) := by
  have hc := actual_connectedCheck i
  unfold connectedCheck at hc
  simp only [Finset.checkAll_eq_true, decide_eq_true_eq] at hc
  exact reached_sound F p r hr ht he _ a b
    (hc F hF a (Finset.mem_range.mpr ha) b (Finset.mem_range.mpr hb))

end DiskCovering.N20.Lower.Classification.FiniteCoreBridge

