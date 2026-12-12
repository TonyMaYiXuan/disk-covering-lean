module

public import DiskCovering.N13.Lower.Classification.ActualTarget

@[expose] public section

namespace DiskCovering.N13.Lower.Classification.DualConnected
open Geometry.Basic (length)

open Root DiskCovering.N13.Lower.Classification.ActualChart DiskCovering.N13.Lower.Classification.ActualTarget Residual.Search.FacetSearch DiskCovering.N13.Lower.Energy.Metric

abbrev faces (t : Facets) := DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (DiskCovering.N13.Lower.Classification.ActualTarget.ids t)
def atVertex (i : Nat) (v : Fin 13) : Prop := v.val ∈ vertices (DiskCovering.N13.Lower.Classification.ActualTarget.decode i)

/-- Faces are adjacent in the dual only along two distinct common labels. -/
def shared (f g : Nat) : Prop :=
  ∃ v w : Fin 13, v ≠ w ∧ atVertex f v ∧ atVertex f w ∧ atVertex g v ∧ atVertex g w

def dualStep (t : Facets) (f g : Nat) : Prop := f ∈ t ∧ g ∈ t ∧ shared f g

theorem face_iff {b : Nat} {allow : Nat → Bool} {t : Facets} (H : Target b allow t)
    {f : Triple} : f ∈ faces t ↔ ∃ i ∈ t, DiskCovering.N13.Lower.Classification.ActualTarget.decode i = f := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_map.mp h
    have hit : i ∈ t := (of_decide_eq_true (List.mem_filter.mp hi).2)
    exact ⟨i,hit,he⟩
  · rintro ⟨i,hi,rfl⟩
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr (H.inRange i hi),
      decide_eq_true hi⟩,rfl⟩

private theorem nontrivial {i : Nat} (hi : i < 286) :
    ∃ v w : Fin 13, v ≠ w ∧ atVertex i v ∧ atVertex i w := by
  obtain ⟨v,w,hne,he⟩ := DiskCovering.N13.Lower.Classification.ActualTarget.edge_has_ends (⟨i,hi⟩ : Fin 286) 0
  have hfirst : (facetEdges i).getD 0 169 ∈ facetEdges i := by simp [facetEdges,List.getD]
  have hm := (DiskCovering.N13.Lower.Classification.ActualTarget.edge_dictionary (⟨i,hi⟩ : Fin 286) v w hne).mp (he.symm ▸ hfirst)
  exact ⟨v,w,hne,hm⟩

private theorem other_vertex {i : Nat} (hi : i < 286) (v : Fin 13) :
    ∃ w : Fin 13, v ≠ w ∧ atVertex i w := by
  obtain ⟨a,b,hne,ha,hb⟩ := nontrivial hi
  by_cases h : v = a
  · subst v
    exact ⟨b,hne,hb⟩
  · exact ⟨a,h,ha⟩

private def marked (t : Facets) (color : Nat → Prop) (v : Fin 13) : Prop :=
  ∃ f ∈ t, color f ∧ atVertex f v

private def markedEdge (t : Facets) (color : Nat → Prop) (v w : Fin 13) : Prop :=
  ∃ f ∈ t, color f ∧ atVertex f v ∧ atVertex f w

private theorem star_closure {b : Nat} {allow : Nat → Bool} {t : Facets} (H : Target b allow t)
    (S : DiskCovering.N13.Lower.Classification.ActualTarget.Topology t) (color : Nat → Prop)
    (step : ∀ f ∈ t, ∀ g ∈ t, shared f g → color f → color g)
    (v : Fin 13) (hv : marked t color v) (g : Nat) (hg : g ∈ t) (hgv : atVertex g v) :
    color g := by
  obtain ⟨f,hf,hcol,hfv⟩ := hv
  obtain ⟨a,hva,hfa⟩ := other_vertex (H.inRange f hf) v
  obtain ⟨c,hvc,hgc⟩ := other_vertex (H.inRange g hg) v
  have adjA : adjacent (faces t) v a :=
    ⟨hva,DiskCovering.N13.Lower.Classification.ActualTarget.decode f,(face_iff H).mpr ⟨f,hf,rfl⟩,hfv,hfa⟩
  have adjC : adjacent (faces t) v c :=
    ⟨hvc,DiskCovering.N13.Lower.Classification.ActualTarget.decode g,(face_iff H).mpr ⟨g,hg,rfl⟩,hgv,hgc⟩
  have reach := S.links v a c adjA adjC
  have linkStep {x y : Fin 13} (hx : markedEdge t color v x) (hxy : linkEdge (faces t) v x y) :
      markedEdge t color v y := by
    obtain ⟨f₁,h₁,hc₁,hv₁,hx₁⟩ := hx
    obtain ⟨_,hxv,_,tri,htri,hv₂,hx₂,hy₂⟩ := hxy
    obtain ⟨f₂,h₂,rfl⟩ := (face_iff H).mp htri
    have joined : shared f₁ f₂ := ⟨v,x,Ne.symm hxv,hv₁,hx₁,hv₂,hx₂⟩
    exact ⟨f₂,h₂,step f₁ h₁ f₂ h₂ joined hc₁,hv₂,hy₂⟩
  have propagate (w : Fin 13) (r : Relation.ReflTransGen (linkEdge (faces t) v) a w) :
      markedEdge t color v w := by
    induction r with
    | refl => exact ⟨f,hf,hcol,hfv,hfa⟩
    | tail _ last ih => exact linkStep ih last
  obtain ⟨f',hf',hc',hv',hw'⟩ := propagate c reach
  exact step f' hf' g hg ⟨v,c,hvc,hv',hw',hgv,hgc⟩ hc'

theorem connected {b : Nat} {allow : Nat → Bool} {t : Facets} (H : Target b allow t)
    (S : DiskCovering.N13.Lower.Classification.ActualTarget.Topology t) {f g : Nat} (hf : f ∈ t) (hg : g ∈ t) :
    Relation.ReflTransGen (dualStep t) f g := by
  let color := Relation.ReflTransGen (dualStep t) f
  have step (x : Nat) (hx : x ∈ t) (y : Nat) (hy : y ∈ t) (edge : shared x y)
      (hc : color x) : color y := hc.tail ⟨hx,hy,edge⟩
  obtain ⟨v,_,_,hv,_⟩ := nontrivial (H.inRange f hf)
  obtain ⟨w,_,_,hw,_⟩ := nontrivial (H.inRange g hg)
  have markStart : marked t color v := ⟨f,hf,Relation.ReflTransGen.refl,hv⟩
  have vertexStep {x y : Fin 13} (hx : marked t color x) (edge : adjacent (faces t) x y) :
      marked t color y := by
    obtain ⟨_,tri,htri,hx',hy'⟩ := edge
    obtain ⟨j,hj,rfl⟩ := (face_iff H).mp htri
    exact ⟨j,hj,star_closure H S color step x hx j hj hx',hy'⟩
  have propagate (u : Fin 13) (r : Relation.ReflTransGen (adjacent (faces t)) v u) :
      marked t color u := by
    induction r with
    | refl => exact markStart
    | tail _ last ih => exact vertexStep ih last
  exact star_closure H S color step w (propagate w (S.connected v w)) g hg hw

theorem crossing {b : Nat} {allow : Nat → Bool} {p t : Facets} (H : Target b allow t)
    (S : DiskCovering.N13.Lower.Classification.ActualTarget.Topology t) (hp : p ⊆ t) (ne : p.Nonempty) (lt : p.card < t.card) :
    ∃ a ∈ p, ∃ c ∈ t, c ∉ p ∧ shared a c := by
  obtain ⟨f,hf⟩ := ne
  obtain ⟨g,hg,hng⟩ := target_missing lt
  have reach := connected H S (hp hf) hg
  by_contra none
  have visit (u : Nat) (r : Relation.ReflTransGen (dualStep t) f u) : u ∈ p := by
    induction r with
    | refl => exact hf
    | tail _ last ih =>
      by_contra hn
      exact none ⟨_,ih,_,last.2.1,hn,last.2.2⟩
  exact hng (visit g reach)

theorem exists_deficit {b : Nat} {allow : Nat → Bool} {p t : Facets} (H : Target b allow t)
    (S : DiskCovering.N13.Lower.Classification.ActualTarget.Topology t) (hp : p ⊆ t) (ne : p.Nonempty) (lt : p.card < t.card) :
    ∃ e < 169, required b p e = true := by
  obtain ⟨f,hf,g,hg,hn,v,w,hne,hfv,hfw,hgv,hgw⟩ := crossing H S hp ne lt
  let e := edgeCode v.val w.val
  have ef : e ∈ facetEdges f :=
    (DiskCovering.N13.Lower.Classification.ActualTarget.edge_dictionary ⟨f,H.inRange f (hp hf)⟩ v w hne).mpr ⟨hfv,hfw⟩
  have eg : e ∈ facetEdges g :=
    (DiskCovering.N13.Lower.Classification.ActualTarget.edge_dictionary ⟨g,H.inRange g hg⟩ v w hne).mpr ⟨hgv,hgw⟩
  have pos : 0 < multiplicity p e := Finset.card_pos.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,ef⟩⟩
  have hl := target_extension_legal H hp hg hn
  unfold legal at hl
  have hgap := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hl).2 e eg
  have he : e < 169 := by
    dsimp [e,edgeCode]
    have hv := v.isLt
    have hw := w.isLt
    omega
  exact ⟨e,he,by simp [required,pos,hgap]⟩

open scoped BigOperators

def rimEdges (b : Nat) : Finset Nat :=
  ((List.range b).map fun i => edgeCode i ((i+1)%b)).toFinset

theorem mem_rimEdges (b e : Nat) : e ∈ rimEdges b ↔ boundaryEdge b e = true := by
  simp [rimEdges,boundaryEdge,List.any_eq_true,beq_iff_eq]

def usedEdges (p : Facets) : Finset Nat :=
  p.biUnion fun i => (facetEdges i).toFinset

theorem mem_usedEdges (p : Facets) (e : Nat) :
    e ∈ usedEdges p ↔ 0 < multiplicity p e := by
  simp [usedEdges,Residual.Search.FacetSearch.multiplicity,meeting,Finset.card_pos,Finset.Nonempty]

/-- Only a rim edge or an edge belonging to an already selected face can
be outstanding. This gives the same finite subset as filtering 0..168 and
avoids 169 repeated face-incidence scans at every nonterminal node. -/
def needed (b : Nat) (p : Facets) : Finset Nat :=
  let rim := rimEdges b
  (rim ∪ usedEdges p).filter fun e =>
    e < 169 ∧ multiplicity p e < (if e ∈ rim then 1 else 2)

theorem mem_needed {b e : Nat} {p : Facets} :
    e ∈ needed b p ↔ e < 169 ∧ required b p e = true := by
  simp only [needed,Finset.mem_filter,Finset.mem_union,mem_rimEdges,mem_usedEdges,
    required,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  unfold capacity
  tauto

def vertexList (i : Nat) : List Nat := vertices (DiskCovering.N13.Lower.Classification.ActualTarget.decode i)

def faceVertices : Array (List Nat) :=
  Array.ofFn fun i : Fin 286 => vertices (DiskCovering.N13.Lower.Classification.ActualTarget.decode i.val)

def indexedVertices (i : Nat) : List Nat :=
  if i < 286 then faceVertices.getD i [] else vertices (DiskCovering.N13.Lower.Classification.ActualTarget.decode i)

@[csimp] theorem vertexList_eq_indexedVertices : vertexList = indexedVertices := by
  funext i
  by_cases h : i < 286
  · simp [vertexList,indexedVertices,h,faceVertices,Array.getD]
  · simp [vertexList,indexedVertices,h]

def missingVertices (p : Facets) : Finset Nat :=
  Finset.range 13 \ p.biUnion (fun f => (vertexList f).toFinset)

private theorem card_list (xs : List Nat) : xs.toFinset.card ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.toFinset_cons,List.length_cons]
    by_cases h : a ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem h]
      omega
    · rw [Finset.card_insert_of_notMem h]
      omega

private theorem triple_budget (entries : Nat → List Nat) (hsize : ∀ i, (entries i).length = 3)
    (r : Facets) : (r.biUnion fun i => (entries i).toFinset).card ≤ 3*r.card := by
  calc
    _ ≤ ∑ i ∈ r, (entries i).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ r, 3 := Finset.sum_le_sum fun i _ => (card_list _).trans (hsize i).le
    _ = _ := by simp [Nat.mul_comm]

theorem needed_budget {b : Nat} {allow : Nat → Bool} {p t : Facets}
    (H : Target b allow t) (hp : p ⊆ t) :
    (needed b p).card ≤ 3*(t.card-p.card) := by
  have sub : needed b p ⊆ (t \ p).biUnion (fun i => (facetEdges i).toFinset) := by
    intro e he
    obtain ⟨f,hf,hn,hr⟩ := target_deficit_face H hp (mem_needed.mp he).2
    exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_sdiff.mpr ⟨hf,hn⟩,List.mem_toFinset.mpr hr⟩
  have bound := (Finset.card_le_card sub).trans (triple_budget facetEdges (fun _ => rfl) _)
  simpa only [Finset.card_sdiff_of_subset hp] using bound

theorem vertex_budget {b : Nat} {allow : Nat → Bool} {p t : Facets}
    (H : Target b allow t) (S : DiskCovering.N13.Lower.Classification.ActualTarget.Topology t) (hp : p ⊆ t) :
    (missingVertices p).card ≤ 3*(t.card-p.card) := by
  have sub : missingVertices p ⊆ (t \ p).biUnion (fun i => (vertexList i).toFinset) := by
    intro v hv
    obtain ⟨hbound,hmiss⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨tri,htri,htv⟩ := S.uses ⟨v,Finset.mem_range.mp hbound⟩
    obtain ⟨f,hf,rfl⟩ := (face_iff H).mp htri
    have hverts : v ∈ (vertexList f).toFinset := List.mem_toFinset.mpr htv
    have hn : f ∉ p := fun hm => hmiss (Finset.mem_biUnion.mpr ⟨f,hm,hverts⟩)
    exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_sdiff.mpr ⟨hf,hn⟩,hverts⟩
  have bound := (Finset.card_le_card sub).trans (triple_budget vertexList (fun _ => rfl) _)
  simpa only [Finset.card_sdiff_of_subset hp] using bound

def keep (b total : Nat) (p : Facets) : Bool :=
  let pending := needed b p
  let budget := 3*(total-p.card)
  decide (pending.card ≤ budget ∧ (missingVertices p).card ≤ budget ∧
    (p = ∅ ∨ total ≤ p.card ∨ pending.Nonempty))

theorem keep_target {b total : Nat} {allow : Nat → Bool} {t : Facets} (H : Target b allow t)
    (S : DiskCovering.N13.Lower.Classification.ActualTarget.Topology t) (ht : t.card = total) (p : Facets) (hp : p ⊆ t) :
    keep b total p = true := by
  unfold keep
  apply decide_eq_true_eq.mpr
  rw [← ht]
  refine ⟨needed_budget H hp,vertex_budget H S hp,?_⟩
  by_cases hz : p = ∅
  · exact Or.inl hz
  by_cases hc : t.card ≤ p.card
  · exact Or.inr (Or.inl hc)
  obtain ⟨e,he,hr⟩ := exists_deficit H S hp (Finset.nonempty_iff_ne_empty.mpr hz) (by omega)
  exact Or.inr (Or.inr ⟨e,mem_needed.mpr ⟨he,hr⟩⟩)

end DiskCovering.N13.Lower.Classification.DualConnected
