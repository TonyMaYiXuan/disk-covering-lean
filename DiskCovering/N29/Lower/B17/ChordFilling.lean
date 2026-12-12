module

public import DiskCovering.N29.Lower.B17.CompoundExit
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryBalanced
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation
meta import DiskCovering.N29.Lower.B17.CompoundExit
meta import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Quadrilateral
open K11.Classification.SeventeenEleven.Ear (edge face)
open K11.Classification.SeventeenEleven (bound m w)
open DiskCovering.N29.Lower.Classification (DiagramLabels FaceSet Orientation UniqueFilling diskEdges labelBoundary labelIncidence toTriangle tripleEdges)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {K : DiagramLabels n}

def pair (e : Fin n×Fin n) : Finset (Fin n) := {e.1,e.2}

private theorem reorder_pair {x y u v : Fin n} (xy : x≠y) (same : pair (x,y)=pair (u,v)) :
    (x,y)=(u,v) ∨ (x,y)=(v,u) := by
  have a : x∈pair (u,v) := same ▸ (by simp [pair] : x∈pair (x,y))
  have b : y∈pair (u,v) := same ▸ (by simp [pair] : y∈pair (x,y))
  simp only [pair,Finset.mem_insert,Finset.mem_singleton] at a b
  rcases a with h|h <;> rcases b with t|t <;> simp_all

private theorem belongs (a : Orientation K) (f : ↥K.1) (e : Fin n×Fin n) :
    (e∈tripleEdges (a.val f) ∨ e.swap∈tripleEdges (a.val f)) ↔ e.1≠e.2 ∧ pair e⊆f.val := by
  let t := a.val f
  obtain ⟨v,ab,ac,bc⟩ := a.property.1 f
  have actual : (toTriangle t).Valid (⊤ : SimpleGraph (Fin n)) := ⟨ab,bc,ac.symm⟩
  obtain ⟨x,y⟩ := e
  have vertices : (toTriangle t).vertices=f.val := v
  simpa only [t,tripleEdges,Prod.swap_prod_mk,vertices,pair,Finset.insert_subset_iff,Finset.singleton_subset_iff] using
    Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_or_swap_iff (⊤ : SimpleGraph (Fin n)) (toTriangle t) actual x y

def slotPair {m : ℕ} [NeZero m] (j : Fin m) : Finset (Fin m) := {j,j+1}

private theorem slotPair4 : Function.Injective (slotPair (m:=4)) := by decide
private theorem slotPair6 : Function.Injective (slotPair (m:=6)) := by decide
private theorem slotPair7 : Function.Injective (slotPair (m:=7)) := by decide
private theorem next4 : ∀ j : Fin 4,j≠j+1 := by decide
private theorem next6 : ∀ j : Fin 6,j≠j+1 := by decide
private theorem next7 : ∀ j : Fin 7,j≠j+1 := by decide
private theorem rotate4 : ∀ j : Fin 4,finRotate 4 j=j+1 := by decide
private theorem rotate6 : ∀ j : Fin 6,finRotate 6 j=j+1 := by decide
private theorem rotate7 : ∀ j : Fin 7,finRotate 7 j=j+1 := by decide

private theorem threeSlots4 : ∀ i j k : Fin 4,
    i≠j → i≠k → j≠k → 4≤(slotPair i∪slotPair j∪slotPair k).card := by decide

private theorem threeSlots6 : ∀ i j k : Fin 6,
    i≠j → i≠k → j≠k → 4≤(slotPair i∪slotPair j∪slotPair k).card := by decide

private theorem threeSlots7 : ∀ i j k : Fin 7,
    i≠j → i≠k → j≠k → 4≤(slotPair i∪slotPair j∪slotPair k).card := by decide

variable {m : ℕ} [NeZero m]
def directed (p : Fin m↪Fin n) (j : Fin m) := (p j,p (j+1))
def side (p : Fin m↪Fin n) (j : Fin m) := (slotPair j).image p
theorem side_eq (p : Fin m↪Fin n) (j : Fin m) : side p j=pair (directed p j) := by simp [side,slotPair,pair,directed]
private theorem side_inj (p : Fin m↪Fin n) (hm : m=4 ∨ m=6 ∨ m=7) : Function.Injective (side p) := by
  apply (Finset.image_injective p.injective).comp
  rcases hm with rfl|rfl|rfl
  · exact slotPair4
  · exact slotPair6
  · exact slotPair7

private theorem next_ne (hm : m=4 ∨ m=6 ∨ m=7) : ∀ j : Fin m,j≠j+1 := by
  rcases hm with rfl|rfl|rfl
  · exact next4
  · exact next6
  · exact next7

private def atom {E : FaceSet n} (e : ↥E) : ↥E→ZMod 2 := fun k => if k=e then 1 else 0
private def vertex (i : Fin n) : Fin n→ZMod 2 := fun x => if x=i then 1 else 0

private theorem atom_boundary {E : FaceSet n} (e : ↥E) (u v : Fin n) (ne : u≠v) (he : e.val={u,v}) :
    (labelIncidence E).mulVecLin (atom e)=vertex u+vertex v := by
  funext x
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  have collapse : (∑ f : ↥E,labelIncidence E x f*atom e f)=labelIncidence E x e := by simp [atom]
  rw [collapse,labelIncidence,he]
  by_cases h : x=u
  · subst x;simp [vertex,ne]
  · by_cases t : x=v <;> simp [vertex,h,t,ne.symm]

/-- The F₂ filling of either simple physical cycle has odd incidence precisely
on its specified boundary. Each original triangle can carry at most two
of these sides, so a seven-side cycle selects at least four original faces. -/
theorem select (p : Fin m↪Fin n) (edge : ∀ j,side p j∈diskEdges K.1)
    (fill : UniqueFilling K.1 (diskEdges K.1)) (size : ∀ f∈K.1,f.card=3) (hm : m=4 ∨ m=6 ∨ m=7) :
    ∃ U : Finset ↥K.1,(m+1)/2≤U.card ∧ ∀ e : ↥(diskEdges K.1),
    (((U.filter (fun f => e.val⊆f.val)).card:ℕ):ZMod 2)=if ∃ j,side p j=e.val then 1 else 0 := by
  let E := diskEdges K.1
  let t := fun j : Fin m => (⟨side p j,edge j⟩:↥E)
  let z := ∑ j : Fin m,atom (t j)
  have boundary (j : Fin m) : (labelIncidence E).mulVecLin (atom (t j))=vertex (p j)+vertex (p (j+1)) := by
    apply atom_boundary _ _ _ (p.injective.ne (next_ne hm j))
    exact side_eq p j
  have cycle : (labelIncidence E).mulVecLin z=0 := by
    rw [show z=∑ j : Fin m,atom (t j) from rfl,map_sum]
    simp_rw [boundary];rw [Finset.sum_add_distrib]
    have perm : (∑ j : Fin m,vertex (p (j+1)))=∑ j : Fin m,vertex (p j) := by
      exact Equiv.sum_comp (Equiv.addRight (1:Fin m)) (fun j => vertex (p j))
    rw [perm];funext x;exact Geometry.UnitDiskVoronoi.VoronoiWalkChains.zmodTwo_add_self _
  obtain ⟨c,hc,_⟩ := fill z cycle
  let U := Finset.univ.filter (fun f : ↥K.1 => c f=1)
  have values (f : ↥K.1) : c f=0 ∨ c f=1 := (by decide : ∀ x : ZMod 2,x=0 ∨ x=1) (c f)
  have parity (e : ↥E) :
      (((U.filter (fun f => e.val⊆f.val)).card:ℕ):ZMod 2)=if ∃ j,side p j=e.val then 1 else 0 := by
    have w := congrFun hc e
    have lhs : (∑ f : ↥K.1,c f * labelBoundary E f.val e)=((U.filter (fun f => e.val⊆f.val)).card:ZMod 2) := by
      rw [show ((U.filter (fun f => e.val⊆f.val)).card:ZMod 2)=∑ _∈U.filter (fun f => e.val⊆f.val),(1:ZMod 2) by simp]
      simp only [U,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro f _
      rcases values f with h|h <;> by_cases hit : e.val⊆f.val <;> simp [h,labelBoundary,hit]
    change (∑ f : ↥K.1,c f • labelBoundary E f.val) e=z e at w
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at w
    rw [lhs] at w;rw [w]
    change (∑ j : Fin m,atom (t j)) e=_
    rw [Finset.sum_apply]
    by_cases hit : ∃ j,side p j=e.val
    · obtain ⟨k,inside⟩ := hit
      have atK : t k=e := Subtype.ext inside
      have inj : Function.Injective t := fun j k h => side_inj p hm (congrArg Subtype.val h)
      simp [atom,←atK,inj.eq_iff,show ∃ j,side p j=(t k).val from ⟨k,rfl⟩]
    · simp [atom,hit,show ∀ j,e≠t j from fun j h => hit ⟨j,congrArg Subtype.val h.symm⟩]
  have presents (j : Fin m) : ∃ f∈U,side p j⊆f.val := by
    have s := parity (t j)
    rw [ite_eq_left (show ∃ k,side p k=(t j).val from ⟨j,rfl⟩)] at s
    have count : 0<(U.filter (fun f => side p j⊆f.val)).card := by
      by_contra! no
      have zero := Nat.eq_zero_of_le_zero no
      change ((U.filter (fun f => side p j⊆f.val)).card:ZMod 2)=1 at s
      rw [zero] at s;norm_num at s
    obtain ⟨f,hf⟩ := Finset.card_pos.mp count
    exact ⟨f,(Finset.mem_filter.mp hf).1,(Finset.mem_filter.mp hf).2⟩
  let covered (f : ↥K.1) := Finset.univ.filter (fun j : Fin m => side p j⊆f.val)
  have bound (f : ↥K.1) : (covered f).card≤2 := by
    by_contra! more
    obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := Finset.two_lt_card.mp more
    have three : ∀ i j k : Fin m,i≠j → i≠k → j≠k → 4≤(slotPair i∪slotPair j∪slotPair k).card := by
      rcases hm with rfl|rfl|rfl
      · exact threeSlots4
      · exact threeSlots6
      · exact threeSlots7
    have ct := three i j k ij ik jk
    have sub := Finset.union_subset (Finset.union_subset (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
      (Finset.mem_filter.mp hk).2
    have count := Finset.card_le_card sub
    change (side p i∪side p j∪side p k).card≤f.val.card at count
    rw [side,side,side,←Finset.image_union,←Finset.image_union,Finset.card_image_of_injective _ p.injective,
      size _ f.property] at count
    omega
  have full : U.biUnion covered=Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion,Finset.mem_univ,iff_true]
    obtain ⟨f,hf,yes⟩ := presents j
    exact ⟨f,hf,Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩⟩
  have card : (U.biUnion covered).card≤∑ f∈U,(covered f).card := Finset.card_biUnion_le
  have cap := Finset.sum_le_sum (s:=U) (fun f _ => bound f)
  rw [full,Finset.card_univ,Fintype.card_fin] at card
  simp only [Finset.sum_const,smul_eq_mul] at cap
  change (∑ f∈U,(covered f).card)≤U.card*2 at cap
  exact ⟨U,by omega,parity⟩

private theorem balanced (a : Orientation K) (f : ↥K.1) : Balanced (tripleEdges (a.val f)) := by
  let t := a.val f
  obtain ⟨_,ab,ac,bc⟩ := a.property.1 f
  intro v
  change (outgoing ({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset _) v).card=
    (incoming ({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset _) v).card
  change t.1≠t.2.1 at ab
  change t.1≠t.2.2 at ac
  change t.2.1≠t.2.2 at bc
  by_cases h : t.1=v <;> by_cases j : t.2.1=v <;> by_cases k : t.2.2=v <;>
    simp_all [outgoing,incoming,Finset.filter_insert,Finset.filter_singleton,eq_comm]

/-- On an actual oriented triangle an edge and its reverse are distinct
and cannot both occur. A directed edge occurs on at most one selected
face. Consequently the mod-two boundary is the undirected support of
the integral boundary, with all common internal sides cancelled. -/
private theorem support (a : Orientation K) (U : Finset ↥K.1) (e : Fin n×Fin n) (ne : e.1≠e.2) :
    (e∈boundaryEdges U (fun f => tripleEdges (a.val f)) ∨
      e.swap∈boundaryEdges U (fun f => tripleEdges (a.val f))) ↔
    ((U.filter (fun f => pair e⊆f.val)).card:ZMod 2)=1 := by
  let T := fun f => tripleEdges (a.val f)
  let hits := fun x => U.filter (fun f => x∈T f)
  let all := allEdges U T
  have nonempty (x) : (hits x).Nonempty ↔ x∈all := by
    simp [hits,all,allEdges,Finset.Nonempty,Finset.mem_biUnion]
  have count (x) : (hits x).card=if x∈all then 1 else 0 := by
    have one : (hits x).card≤1 := Finset.card_le_one.mpr fun f hf g hg =>
      a.property.2.1 f g x (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2
    by_cases h : x∈all
    · rw [ite_eq_left h];have hh:=Finset.card_pos.mpr ((nonempty x).mpr h);omega
    · rw [ite_eq_right h];exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (fun z => h ((nonempty x).mp z)))
  have noBoth (f) : e∈T f → e.swap∉T f := by
    let t := a.val f
    obtain ⟨_,ab,ac,bc⟩ := a.property.1 f
    obtain ⟨x,y⟩ := e
    change (x,y)∈({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset _) →
      (y,x)∉({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset _)
    change t.1≠t.2.1 at ab
    change t.1≠t.2.2 at ac
    change t.2.1≠t.2.2 at bc
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq];grind
  have dis : Disjoint (hits e) (hits e.swap) := Finset.disjoint_left.mpr fun f h k =>
    noBoth f (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp k).2
  have eq : U.filter (fun f => pair e⊆f.val)=hits e∪hits e.swap := by
    ext f
    simp only [hits,Finset.mem_union,Finset.mem_filter]
    have v := belongs a f e
    dsimp only [T];tauto
  rw [eq,Finset.card_union_of_disjoint dis,count,count]
  simp only [boundaryEdges,Finset.mem_filter,Prod.swap_swap]
  change ((e∈all ∧ e.swap∉all) ∨ (e.swap∈all ∧ e∉all)) ↔ _
  by_cases f : e∈all <;> by_cases h : e.swap∈all <;> norm_num [f,h]
  decide

def Parity (p : Fin m↪Fin n) (U : Finset ↥K.1) : Prop :=
  ∀ e : ↥(diskEdges K.1),(((U.filter (fun f => e.val⊆f.val)).card:ℕ):ZMod 2)=
    if ∃ j,side p j=e.val then 1 else 0

/-- The restriction has the specified cyclic orientation. Only the first
directed boundary side is needed to fix its sign. -/
theorem oriented (a : Orientation K) (p : Fin m↪Fin n) (edge : ∀ j,side p j∈diskEdges K.1)
    (rim : directed p 0∈K.2) (fill : UniqueFilling K.1 (diskEdges K.1))
    (size : ∀ f∈K.1,f.card=3) (hm : m=4 ∨ m=6 ∨ m=7)
    (minimum : ℕ) (count : ∀ U : Finset ↥K.1,(m+1)/2≤U.card → Parity p U → minimum≤U.card) :
    ∃ U : Finset ↥K.1,minimum≤U.card ∧
    boundaryEdges U (fun f => tripleEdges (a.val f))=Finset.univ.image (directed p) := by
  obtain ⟨U,sz,parity⟩ := select p edge fill size hm
  let T := fun f => tripleEdges (a.val f)
  let B := boundaryEdges U T
  have sub : allEdges U T⊆allEdges Finset.univ T := fun x hx => by
    obtain ⟨f,_,m⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,m⟩
  have undo (x : Fin n×Fin n) (h : x∈B) : x.swap∉B := fun hs => (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hs).1
  have known (e : Fin n×Fin n) (h : e∈B) : ∃ j,e=directed p j ∨ e=(directed p j).swap := by
    obtain ⟨f,_,he⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
    obtain ⟨ne,mem⟩ := (belongs a f e).mp (Or.inl he)
    have two : (pair e).card=2 := by simp [pair,ne]
    have inside : pair e∈diskEdges K.1 := Finset.mem_biUnion.mpr ⟨f.val,f.property,Finset.mem_powersetCard.mpr ⟨mem,two⟩⟩
    have odd := (support a U e ne).mp (Or.inl h)
    have ck := parity ⟨pair e,inside⟩
    by_cases yes : ∃ j,side p j=pair e
    · obtain ⟨j,eq⟩ := yes
      refine ⟨j,?_⟩
      obtain ⟨x,y⟩ := e
      exact reorder_pair ne ((side_eq p j).symm.trans eq).symm
    · rw [ite_eq_right yes] at ck
      exact (zero_ne_one (ck.symm.trans odd)).elim
  have coverage (j : Fin m) : directed p j∈B ∨ (directed p j).swap∈B := by
    have nz : (directed p j).1≠(directed p j).2 := p.injective.ne (next_ne hm j)
    apply (support a U _ nz).mpr
    have v := parity ⟨side p j,edge j⟩
    rw [ite_eq_left (show ∃ k,side p k=(⟨side p j,edge j⟩:↥(diskEdges K.1)).val from ⟨j,rfl⟩)] at v
    simpa only [side_eq] using v
  have rot : ∀ j : Fin m,finRotate m j=j+1 := by
    rcases hm with rfl|rfl|rfl
    · exact rotate4
    · exact rotate6
    · exact rotate7
  have bal := boundaryEdges_balanced U T (fun f _ => balanced a f) (fun f _ g _ e => a.property.2.1 f g e)
  have consistent := coherent_cycle_orientation (by omega : 3≤m) p p.injective B bal (fun x y => undo (x,y))
    (by intro x y h;obtain ⟨j,e|e⟩ := known (x,y) h
        · exact ⟨j,Or.inl ⟨congrArg Prod.fst e,(rot j).symm ▸ congrArg Prod.snd e⟩⟩
        · exact ⟨j,Or.inr ⟨congrArg Prod.snd e,(rot j).symm ▸ congrArg Prod.fst e⟩⟩)
    (by intro j;rw [rot j];exact coverage j)
  have forward : ∀ j,directed p j∈B := by
    rcases consistent with h|h
    · intro j;simpa [rot,directed] using h j
    · have bad : (directed p 0).swap∈B := by simpa [rot,directed] using h 0
      have out := Finset.mem_filter.mp (a.property.2.2.symm ▸ rim)
      exact (out.2 (sub (Finset.mem_filter.mp bad).1)).elim
  refine ⟨U,count U sz parity,Finset.Subset.antisymm ?_ ?_⟩
  · intro e h
    obtain ⟨j,eq|eq⟩ := known e h
    · exact eq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    · exact (undo _ (forward j) (eq ▸ h)).elim
  · intro e h;obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h;exact forward j

/-- The signed area of an actual subset of original faces is
exactly the shoelace integral along the stated oriented sides. -/
theorem area (a : Orientation K) (d : Fin n→Point) (p : Fin m↪Fin n) (edge : ∀ j,side p j∈diskEdges K.1)
    (rim : directed p 0∈K.2) (fill : UniqueFilling K.1 (diskEdges K.1))
    (size : ∀ f∈K.1,f.card=3) (hm : m=4 ∨ m=6 ∨ m=7)
    (minimum : ℕ) (count : ∀ U : Finset ↥K.1,(m+1)/2≤U.card → Parity p U → minimum≤U.card) :
    ∃ S⊆K.1,minimum≤S.card ∧ (∑ f∈S,DiskCovering.N29.Lower.Classification.OriginalArea.area a d f)=
      ∑ j : Fin m,cross (DiskCovering.N29.Lower.Classification.OriginalArea.p d (p j)) (DiskCovering.N29.Lower.Classification.OriginalArea.p d (p (j+1)))/2 := by
  obtain ⟨U,sz,eq⟩ := oriented a p edge rim fill size hm minimum count
  let T := fun f => tripleEdges (a.val f)
  let w := fun e : Fin n×Fin n => cross (DiskCovering.N29.Lower.Classification.OriginalArea.p d e.1) (DiskCovering.N29.Lower.Classification.OriginalArea.p d e.2)/2
  have face (f : ↥K.1) : DiskCovering.N29.Lower.Classification.OriginalArea.area a d f.val=∑ e∈T f,w e := by
    let t := a.val f
    obtain ⟨_,ab,ac,bc⟩ := a.property.1 f
    have x : (t.1,t.2.1)≠(t.2.1,t.2.2) := fun h => ab (congrArg Prod.fst h)
    have y : (t.1,t.2.1)≠(t.2.2,t.1) := fun h => ac (congrArg Prod.fst h)
    have z : (t.2.1,t.2.2)≠(t.2.2,t.1) := fun h => bc (congrArg Prod.fst h)
    rw [DiskCovering.N29.Lower.Classification.OriginalArea.area,dite_eq_left f.property]
    change orient _ _ _/2=∑ e∈({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset _),w e
    simp [w,x,y,z,t,orient,cross,vsub];ring
  let S := U.image Subtype.val
  have ins : S⊆K.1 := by intro f h;obtain ⟨g,_,rfl⟩:=Finset.mem_image.mp h;exact g.property
  refine ⟨S,ins,by simpa only [S,Finset.card_image_of_injective _ Subtype.val_injective] using sz,?_⟩
  have inj (j k : Fin m) (h : directed p j=directed p k) : j=k := p.injective (congrArg Prod.fst h)
  change (∑ f∈U.image Subtype.val,DiskCovering.N29.Lower.Classification.OriginalArea.area a d f)=_
  rw [Finset.sum_image (fun f _ g _ eq => Subtype.ext eq),Finset.sum_congr rfl (fun f _ => face f)]
  rw [sum_faces_eq_boundary U T w (fun f _ g _ e => a.property.2.1 f g e)
    (fun e _ => by dsimp [w,cross];ring),eq,Finset.sum_image (fun j _ k _ h => inj j k h)]
  rfl

end
end DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Quadrilateral
