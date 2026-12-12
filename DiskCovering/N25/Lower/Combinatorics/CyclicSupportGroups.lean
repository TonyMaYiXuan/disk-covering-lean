module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic



@[expose] public section

/-! Supports of the eight edges of one actual cyclic rim. A support can
touch at most three rim vertices. This finite quota forces its edges to be
one singleton or one consecutive pair. All grouping and counting results
below are then proved for the actual support map, not for a supplied list
of supposedly exhaustive support roles. -/

namespace DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups

open scoped BigOperators

def next (i : Fin 8) : Fin 8 := ⟨(i.val+1)%8,by omega⟩

def endpoints (S : Finset (Fin 8)) : Finset (Fin 8) := S ∪ S.image next

theorem next_ne (i : Fin 8) : i≠next i := by
  have hh : ∀ i : Fin 8,i≠next i := by decide +kernel
  exact hh i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The complete 256-subset finite assertion. No geometrically valid
support is removed by a search heuristic. -/
theorem subset_shape (S : Finset (Fin 8)) (hS : (endpoints S).card≤3) :
    S.card≤2 ∧ (S.card=2 → ∃ i : Fin 8,S={i,next i}) := by
  have hh : ∀ S : Finset (Fin 8),(endpoints S).card≤3 →
      S.card≤2 ∧ (S.card=2 → ∃ i : Fin 8,S={i,next i}) := by
    decide +kernel
  exact hh S hS

variable {α : Type*} [DecidableEq α]

def supports (owner : Fin 8→α) : Finset α := Finset.univ.image owner

def fiber (owner : Fin 8→α) (a : α) : Finset (Fin 8) :=
  Finset.univ.filter (fun i => owner i=a)

def Quota (owner : Fin 8→α) : Prop :=
  ∀ a∈supports owner,(endpoints (fiber owner a)).card≤3

theorem owner_mem (owner : Fin 8→α) (i : Fin 8) : owner i∈supports owner :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem mem_fiber (owner : Fin 8→α) (a : α) (i : Fin 8) :
    i∈fiber owner a ↔ owner i=a := by simp [fiber]

theorem fiber_nonempty (owner : Fin 8→α) {a : α} (ha : a∈supports owner) :
    (fiber owner a).Nonempty := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨i,(mem_fiber owner _ i).mpr rfl⟩

theorem fibers_disjoint (owner : Fin 8→α) {a b : α} (hab : a≠b) :
    Disjoint (fiber owner a) (fiber owner b) := by
  apply Finset.disjoint_left.mpr
  intro i hia hib
  exact hab (((mem_fiber owner a i).mp hia).symm.trans ((mem_fiber owner b i).mp hib))

theorem fiber_shape (owner : Fin 8→α) (hq : Quota owner) {a : α}
    (ha : a∈supports owner) :
    (∃ i : Fin 8,fiber owner a={i}) ∨
      (∃ i : Fin 8,fiber owner a={i,next i}) := by
  have hh := subset_shape (fiber owner a) (hq a ha)
  have hn := Finset.card_pos.mpr (fiber_nonempty owner ha)
  by_cases h1 : (fiber owner a).card=1
  · exact Or.inl (Finset.card_eq_one.mp h1)
  · exact Or.inr (hh.2 (by omega))

def singleSupports (owner : Fin 8→α) : Finset α :=
  (supports owner).filter (fun a => (fiber owner a).card=1)

def doubleSupports (owner : Fin 8→α) : Finset α :=
  (supports owner).filter (fun a => (fiber owner a).card=2)

theorem supports_partition (owner : Fin 8→α) (hq : Quota owner) :
    supports owner=singleSupports owner ∪ doubleSupports owner := by
  ext a
  simp only [singleSupports,doubleSupports,Finset.mem_union,Finset.mem_filter]
  constructor
  · intro ha
    have hc := (subset_shape (fiber owner a) (hq a ha)).1
    have hp := Finset.card_pos.mpr (fiber_nonempty owner ha)
    by_cases h1 : (fiber owner a).card=1
    · exact Or.inl ⟨ha,h1⟩
    · exact Or.inr ⟨ha,by omega⟩
  · rintro (⟨ha,_⟩ | ⟨ha,_⟩) <;> exact ha

theorem single_double_disjoint (owner : Fin 8→α) :
    Disjoint (singleSupports owner) (doubleSupports owner) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  omega

theorem sum_fiber_card (owner : Fin 8→α) :
    (∑ a∈supports owner,(fiber owner a).card)=8 := by
  classical
  simp only [fiber,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  have hone (i : Fin 8) :
      (∑ a∈supports owner,if owner i=a then (1:Nat) else 0)=1 := by
    simp [owner_mem owner i]
  simp only [hone]
  norm_num

theorem counts (owner : Fin 8→α) (hq : Quota owner) :
    (singleSupports owner).card+2*(doubleSupports owner).card=8 ∧
    (supports owner).card+(doubleSupports owner).card=8 ∧
    (supports owner).card=8-(doubleSupports owner).card ∧
    (doubleSupports owner).card≤4 := by
  have hc : (supports owner).card=(singleSupports owner).card+(doubleSupports owner).card := by
    rw [supports_partition owner hq,Finset.card_union_of_disjoint (single_double_disjoint owner)]
  have hs : (∑ a∈singleSupports owner,(fiber owner a).card)=(singleSupports owner).card := by
    calc
      _ = ∑ a∈singleSupports owner,(1:Nat) := Finset.sum_congr rfl
        (fun a ha => (Finset.mem_filter.mp ha).2)
      _ = _ := by simp
  have hd : (∑ a∈doubleSupports owner,(fiber owner a).card)=2*(doubleSupports owner).card := by
    calc
      _ = ∑ a∈doubleSupports owner,(2:Nat) := Finset.sum_congr rfl
        (fun a ha => (Finset.mem_filter.mp ha).2)
      _ = _ := by simp [Nat.mul_comm]
  have ht := sum_fiber_card owner
  rw [supports_partition owner hq,Finset.sum_union (single_double_disjoint owner),hs,hd] at ht
  omega

theorem double_pairs_disjoint (owner : Fin 8→α) {a b : α} (hab : a≠b)
    {i j : Fin 8} (hi : fiber owner a={i,next i}) (hj : fiber owner b={j,next j}) :
    Disjoint ({i,next i} : Finset (Fin 8)) {j,next j} := by
  simpa only [hi,hj] using fibers_disjoint owner hab

structure Group (owner : Fin 8→α) (a : α) where
  edges : List (Fin 8)
  nodup : edges.Nodup
  exact_fiber : edges.toFinset=fiber owner a
  shape : (∃ i,edges=[i]) ∨ (∃ i,edges=[i,next i])

theorem exists_group (owner : Fin 8→α) (hq : Quota owner) {a : α}
    (ha : a∈supports owner) : Nonempty (Group owner a) := by
  rcases fiber_shape owner hq ha with ⟨i,hi⟩ | ⟨i,hi⟩
  · exact ⟨⟨[i],by simp,by simp [hi],Or.inl ⟨i,rfl⟩⟩⟩
  · exact ⟨⟨[i,next i],by simp [next_ne i],by simp [hi],Or.inr ⟨i,rfl⟩⟩⟩

noncomputable def group (owner : Fin 8→α) (hq : Quota owner)
    (a : {a // a∈supports owner}) : Group owner a.val :=
  Classical.choice (exists_group owner hq a.property)

noncomputable def supportEquiv (owner : Fin 8→α) :
    {a // a∈supports owner} ≃ Fin (supports owner).card :=
  Finset.equivFinOfCardEq rfl

noncomputable def supportLabel (owner : Fin 8→α) (i : Fin (supports owner).card) : α :=
  ((supportEquiv owner).symm i).val

noncomputable def groups (owner : Fin 8→α) (hq : Quota owner) :
    Array (Array Nat) :=
  Array.ofFn (fun i : Fin (supports owner).card =>
    ((group owner hq ((supportEquiv owner).symm i)).edges.map Fin.val).toArray)

theorem supportLabel_injective (owner : Fin 8→α) :
    Function.Injective (supportLabel owner) := by
  intro i j hij
  apply (supportEquiv owner).symm.injective
  exact Subtype.ext hij

theorem supportLabel_surjective (owner : Fin 8→α) {a : α} (ha : a∈supports owner) :
    ∃ i,supportLabel owner i=a := by
  exact ⟨supportEquiv owner ⟨a,ha⟩,by simp [supportLabel]⟩

theorem groups_size (owner : Fin 8→α) (hq : Quota owner) :
    (groups owner hq).size=(supports owner).card := by simp [groups]

theorem group_mem_iff (owner : Fin 8→α) (hq : Quota owner)
    (j : Fin (supports owner).card) (i : Fin 8) :
    i.val∈((groups owner hq)[j.val]'(by simp [groups_size])).toList ↔
      owner i=supportLabel owner j := by
  let g := group owner hq ((supportEquiv owner).symm j)
  have he := g.exact_fiber
  have hm : i∈g.edges ↔ owner i=supportLabel owner j := by
    rw [←List.mem_toFinset,he,mem_fiber]
    rfl
  simp only [groups,Array.getElem_ofFn,List.toList_toArray]
  change i.val∈g.edges.map Fin.val ↔ owner i=supportLabel owner j
  constructor
  · intro hi
    obtain ⟨k,hk,hki⟩ := List.mem_map.mp hi
    have hki' : k=i := Fin.ext hki
    exact hm.mp (hki' ▸ hk)
  · intro hi
    exact List.mem_map.mpr ⟨i,hm.mpr hi,rfl⟩

theorem groups_shape (owner : Fin 8→α) (hq : Quota owner)
    (j : Fin (supports owner).card) :
    (∃ i : Fin 8,(groups owner hq)[j.val]'(by simp [groups_size])=#[i.val]) ∨
    (∃ i : Fin 8,(groups owner hq)[j.val]'(by simp [groups_size])=
      #[i.val,(i.val+1)%8]) := by
  let g := group owner hq ((supportEquiv owner).symm j)
  rcases g.shape with ⟨i,hi⟩ | ⟨i,hi⟩
  · exact Or.inl ⟨i,by simp [groups,g,hi]⟩
  · exact Or.inr ⟨i,by simp [groups,g,hi,next]⟩

/-- The unordered partition is independent of the chosen support order. -/
def natFiber (owner : Fin 8→α) (a : α) : Finset Nat :=
  (fiber owner a).image Fin.val

def natPartition (owner : Fin 8→α) : Finset (Finset Nat) :=
  (supports owner).image (natFiber owner)

def singlePartition : Finset (Finset Nat) :=
  (Finset.range 8).image (fun i => {i})

def doublePartition (i : Nat) : Finset (Finset Nat) :=
  insert {i,(i+1)%8}
    (((Finset.range 8).filter (fun j => j≠i ∧ j≠(i+1)%8)).image (fun j => {j}))

theorem mem_natFiber (owner : Fin 8→α) (a : α) (i : Fin 8) :
    i.val∈natFiber owner a ↔ owner i=a := by
  constructor
  · intro hi
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hi
    have he : j=i := Fin.ext hji
    simpa only [he] using (mem_fiber owner a j).mp hj
  · intro hi
    exact Finset.mem_image.mpr ⟨i,(mem_fiber owner a i).mpr hi,rfl⟩

theorem natFiber_subset (owner : Fin 8→α) (a : α) : natFiber owner a⊆Finset.range 8 := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_range.mpr j.isLt

theorem natFiber_nonempty (owner : Fin 8→α) {a : α} (ha : a∈supports owner) :
    (natFiber owner a).Nonempty := by
  obtain ⟨i,hi⟩ := fiber_nonempty owner ha
  exact ⟨i.val,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩

theorem natFiber_injective (owner : Fin 8→α) {a b : α} (ha : a∈supports owner)
    (he : natFiber owner a=natFiber owner b) : a=b := by
  obtain ⟨i,hi⟩ := fiber_nonempty owner ha
  have hia := (mem_fiber owner a i).mp hi
  have hib : owner i=b := by
    apply (mem_natFiber owner b i).mp
    rw [←he]
    exact (mem_natFiber owner a i).mpr hia
  exact hia.symm.trans hib

theorem singleton_fiber (owner : Fin 8→α) (hq : Quota owner) {a : α}
    (ha : a∈supports owner) (hn : a∉doubleSupports owner) :
    ∃ i : Fin 8,fiber owner a={i} := by
  rcases fiber_shape owner hq ha with hh | ⟨i,hi⟩
  · exact hh
  · exfalso
    apply hn
    apply Finset.mem_filter.mpr
    exact ⟨ha,by rw [hi]; simp [next_ne i]⟩

theorem singleton_fiber_at (owner : Fin 8→α) (hq : Quota owner) (i : Fin 8)
    (hn : owner i∉doubleSupports owner) : fiber owner (owner i)={i} := by
  obtain ⟨j,hj⟩ := singleton_fiber owner hq (owner_mem owner i) hn
  have hm : i∈fiber owner (owner i) := (mem_fiber owner _ i).mpr rfl
  rw [hj,Finset.mem_singleton] at hm
  simpa only [hm] using hj

theorem partition_single (owner : Fin 8→α) (hq : Quota owner)
    (hn : doubleSupports owner=∅) : natPartition owner=singlePartition := by
  ext s
  constructor
  · intro hs
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨i,hi⟩ := singleton_fiber owner hq ha (by simp [hn])
    refine Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,?_⟩
    simp only [natFiber,hi,Finset.image_singleton]
  · intro hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    let v : Fin 8 := ⟨i,Finset.mem_range.mp hi⟩
    refine Finset.mem_image.mpr ⟨owner v,owner_mem owner v,?_⟩
    rw [natFiber,singleton_fiber_at owner hq v (by simp [hn]),Finset.image_singleton]

theorem partition_double (owner : Fin 8→α) (hq : Quota owner) {a : α}
    (hd : doubleSupports owner={a}) (i : Fin 8)
    (hi : fiber owner a={i,next i}) :
    natPartition owner=doublePartition i.val := by
  have hia : owner i=a := (mem_fiber owner a i).mp (by rw [hi]; simp)
  have hna : owner (next i)=a := (mem_fiber owner a (next i)).mp (by rw [hi]; simp)
  have hpair : natFiber owner a={i.val,(i.val+1)%8} := by
    simp only [natFiber,hi,Finset.image_insert,Finset.image_singleton,next]
  ext s
  constructor
  · intro hs
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hs
    by_cases hba : b=a
    · simp [doublePartition,hba,hpair]
    · obtain ⟨j,hj⟩ := singleton_fiber owner hq hb (by simpa [hd] using hba)
      have hjb : owner j=b := (mem_fiber owner b j).mp (by rw [hj]; simp)
      have hji : j.val≠i.val := by
        intro he
        exact hba (hjb.symm.trans ((congrArg owner (Fin.ext he)).trans hia))
      have hjn : j.val≠(i.val+1)%8 := by
        intro he
        have he' : j=next i := Fin.ext he
        exact hba (hjb.symm.trans ((congrArg owner he').trans hna))
      apply Finset.mem_insert.mpr
      apply Or.inr
      refine Finset.mem_image.mpr
        ⟨j.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt,hji,hjn⟩,?_⟩
      simp only [natFiber,hj,Finset.image_singleton]
  · intro hs
    rcases Finset.mem_insert.mp hs with hs | hs
    · rw [hs,←hpair]
      exact Finset.mem_image.mpr ⟨a,by
        have haa : a∈doubleSupports owner := by rw [hd]; simp
        exact (Finset.mem_filter.mp haa).1,rfl⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
      have hjm := Finset.mem_filter.mp hj
      let v : Fin 8 := ⟨j,Finset.mem_range.mp hjm.1⟩
      have hva : owner v≠a := by
        intro hv
        have hm := (mem_fiber owner a v).mpr hv
        rw [hi] at hm
        simp only [Finset.mem_insert,Finset.mem_singleton] at hm
        rcases hm with he | he
        · exact hjm.2.1 (congrArg Fin.val he)
        · exact hjm.2.2 (congrArg Fin.val he)
      refine Finset.mem_image.mpr ⟨owner v,owner_mem owner v,?_⟩
      rw [natFiber,singleton_fiber_at owner hq v (by simpa [hd] using hva),
        Finset.image_singleton]

/-- At most one double leaves exactly the advertised single/double
partition. The witness includes the actual repeated original owner. -/
theorem partition_shape (owner : Fin 8→α) (hq : Quota owner)
    (hd : (doubleSupports owner).card≤1) :
    natPartition owner=singlePartition ∨
      ∃ i : Fin 8,natPartition owner=doublePartition i.val ∧ owner (next i)=owner i := by
  by_cases hnone : doubleSupports owner=∅
  · exact Or.inl (partition_single owner hq hnone)
  · have hc : (doubleSupports owner).card=1 := by
      have hn := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hnone)
      omega
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
    have ham : a∈doubleSupports owner := by rw [ha]; simp
    have hac := (Finset.mem_filter.mp ham).2
    obtain ⟨i,hi⟩ := (subset_shape (fiber owner a)
      (hq a (Finset.mem_filter.mp ham).1)).2 hac
    have hia : owner i=a := (mem_fiber owner a i).mp (by rw [hi]; simp)
    have hna : owner (next i)=a := (mem_fiber owner a (next i)).mp (by rw [hi]; simp)
    exact Or.inr ⟨i,partition_double owner hq ha i hi,hna.trans hia.symm⟩


end DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups
