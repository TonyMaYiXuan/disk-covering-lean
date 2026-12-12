module

public import DiskCovering.N13.Lower.Combinatorics.Checker
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N13.Lower.Residual.Search.FacetSearch

abbrev Facets := Finset Nat

def edgeCode (u v : Nat) : Nat := 13 * min u v + max u v

def facetEdges (id : Nat) : List Nat :=
  let f := Combinatorics.Orbit.triples.getD id (13,13,13)
  [edgeCode f.1 f.2.1, edgeCode f.1 f.2.2, edgeCode f.2.1 f.2.2]

/-- The compiler uses the static edge dictionary on its domain. The fallback
also agrees for every out-of-range key. The logical view remains a literal
list of the three undirected edges. -/
def edgesAt (id : Nat) : List Nat :=
  let f := Combinatorics.Orbit.triples.getD id (13,13,13)
  [edgeCode f.1 f.2.1, edgeCode f.1 f.2.2, edgeCode f.2.1 f.2.2]

def faceEdgeTable : Array (List Nat) := Array.ofFn fun f : Fin 286 => edgesAt f.val

def indexedEdges (id : Nat) : List Nat :=
  if id < 286 then faceEdgeTable.getD id [] else edgesAt id

@[csimp] theorem facetEdges_eq_indexedEdges : facetEdges = indexedEdges := by
  funext id
  by_cases h : id < 286
  · simp [indexedEdges,h,faceEdgeTable,Array.getD,edgesAt,facetEdges]
  · simp [indexedEdges,h,edgesAt,facetEdges]

def boundaryEdge (b e : Nat) : Bool :=
  (List.range b).any fun v => edgeCode v ((v+1)%b) == e

def capacity (b e : Nat) : Nat := if boundaryEdge b e then 1 else 2

def meeting (p : Facets) (e : Nat) : Facets := p.filter (fun i => e ∈ facetEdges i)

def multiplicity (p : Facets) (e : Nat) : Nat := (meeting p e).card

def required (b : Nat) (p : Facets) (e : Nat) : Bool :=
  let n := multiplicity p e
  (boundaryEdge b e || decide (0 < n)) && decide (n < capacity b e)

def legal (b : Nat) (allow : Nat → Bool) (p : Facets) (i : Nat) : Bool :=
  allow i && decide (i ∉ p) &&
    (facetEdges i).all fun e => decide (multiplicity p e < capacity b e)

def incidentList (e : Nat) : List Nat :=
  (List.range 286).filter fun i => decide (e ∈ facetEdges i)

def incidentTable : Array (List Nat) :=
  Array.ofFn fun e : Fin 169 => incidentList e.val

def incident (e : Nat) : List Nat :=
  if e < 169 then incidentTable.getD e [] else incidentList e

theorem mem_incident {i e : Nat} : i ∈ incident e ↔ i < 286 ∧ e ∈ facetEdges i := by
  by_cases he : e < 169
  · simp [incident,he,incidentTable,Array.getD,incidentList]
  · simp [incident,he,incidentList]

def options (b : Nat) (allow : Nat → Bool) (p : Facets) (e : Nat) : List Nat :=
  (incident e).filter (legal b allow p)

def allOptions (b : Nat) (allow : Nat → Bool) (p : Facets) : List Nat :=
  (List.range 286).filter (legal b allow p)

/-- The default tie order is the sorted edge code. During proof the selected
edge is checked for an actual deficit, independently of the pivot policy. -/
def bestPivot (b : Nat) (allow : Nat → Bool) (p : Facets) : Option Nat :=
  let best : Option (Nat × Nat) := (List.range 169).foldl (fun best e =>
    if required b p e then
      let n := (options b allow p e).length
      match best with
      | none => some (e,n)
      | some (_,old) => if n < old then some (e,n) else best
    else best) none
  best.map Prod.fst

/-- Count the set bits of one edge's candidate mask. At most eleven of the
286 dictionary facets meet a given edge, since its last vertex is distinct
from its two endpoints. Saturating the count is also safe for pivot selection. -/
def fewBits : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, mask => if mask = 0 then 0 else 1 + fewBits k (mask &&& (mask-1))

def packedIncrements : Array Nat := faceEdgeTable.map fun es =>
  es.foldl (fun word e => word + (1 <<< (2*e))) 0

def maskOf (xs : List Nat) : Nat := xs.foldl (fun mask i => mask ||| (1 <<< i)) 0

structure EdgeRow where
  code : Nat
  limit : Nat
  mask : Nat

structure PivotTables where
  allowedMask : Nat
  incidence : List EdgeRow

/-- Materialize the fixed eligibility table, rim capacities, and incident face
masks once per family. The low and high bit of each packed edge count encode
0, 1, or 2 selected incident faces. -/
def pivotTables (b : Nat) (allow : Nat → Bool) : PivotTables :=
  let good := maskOf ((List.range 286).filter allow)
  let edges := (List.range 13).flatMap (fun i =>
    ((List.range 13).drop (i+1)).map fun j => edgeCode i j)
  ⟨good, edges.map fun e => ⟨e,capacity b e,(maskOf (incident e)) &&& good⟩⟩

/-- This pivot is an execution aid. The semantic child check re-tests any
returned edge, so the completeness proof has no premise about packed words. -/
def fastPivot (tbl : PivotTables) (p : Facets) : Option Nat := Id.run do
  let counts := p.sum fun f => packedIncrements.getD f 0
  let chosen := p.sum fun f => (1 <<< f)
  let allFaces := (1 <<< 286)-1
  let mut free := tbl.allowedMask &&& (allFaces ^^^ chosen)
  let mut deficient : Array EdgeRow := #[]
  for row in tbl.incidence do
    let n := (counts >>> (2*row.code)) &&& 3
    if row.limit ≤ n then
      free := free &&& (allFaces ^^^ row.mask)
    else if row.limit = 1 || n != 0 then
      deficient := deficient.push row
  let mut best := 287
  let mut edge : Option Nat := none
  for row in deficient do
    let candidates := fewBits 11 (free &&& row.mask)
    if candidates < best then
      best := candidates
      edge := some row.code
      if best = 0 then return edge
  return edge

def children (b : Nat) (allow : Nat → Bool) (pivot : Facets → Option Nat)
    (p : Facets) : List Nat :=
  match pivot p with
  | some e => if required b p e then options b allow p e else allOptions b allow p
  | none => allOptions b allow p

/-- Fuel is the number of faces still to add. A failed keep test dismisses
a subtree and must be justified for the particular physical target. -/
def check (b : Nat) (allow : Nat → Bool) (keep : Facets → Bool)
    (pivot : Facets → Option Nat) (leaf : Facets → Bool) : Nat → Facets → Bool
  | 0, p => if keep p then leaf p else true
  | fuel+1, p =>
    if keep p then
      (children b allow pivot p).all fun i => check b allow keep pivot leaf fuel (insert i p)
    else true

/-- Only the edge multiplicities of a disk and the actual face dictionary
are used. Connectedness, source enumeration, and orbit counts are unnecessary
for the branching argument. -/
structure Target (b : Nat) (allow : Nat → Bool) (t : Facets) : Prop where
  inRange : ∀ i ∈ t, i < 286
  allowed : ∀ i ∈ t, allow i = true
  fullEdge : ∀ e, boundaryEdge b e = true ∨ 0 < multiplicity t e →
    multiplicity t e = capacity b e

private theorem subset_meeting {p t : Facets} (h : p ⊆ t) (e : Nat) :
    meeting p e ⊆ meeting t e := by
  intro i hi
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h hm,he⟩

theorem target_extension_legal {b : Nat} {allow : Nat → Bool} {p t : Facets}
    (h : Target b allow t) (hp : p ⊆ t) {i : Nat} (hi : i ∈ t) (hn : i ∉ p) :
    legal b allow p i = true := by
  unfold legal
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨h.allowed i hi,hn⟩,List.all_eq_true.mpr ?_⟩
  intro e he
  have ht : i ∈ meeting t e := Finset.mem_filter.mpr ⟨hi,he⟩
  have hf : i ∉ meeting p e := fun hm => hn (Finset.mem_filter.mp hm).1
  have hsub : insert i (meeting p e) ⊆ meeting t e := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hmem
    · exact ht
    · exact subset_meeting hp e hmem
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hf] at hcard
  have hpos : 0 < multiplicity t e := Finset.card_pos.mpr ⟨i,ht⟩
  have bound := h.fullEdge e (Or.inr hpos)
  apply decide_eq_true_eq.mpr
  change (meeting t e).card = capacity b e at bound
  change (meeting p e).card < capacity b e
  omega

theorem target_deficit_face {b : Nat} {allow : Nat → Bool} {p t : Facets}
    (h : Target b allow t) (hp : p ⊆ t) {e : Nat} (hr : required b p e = true) :
    ∃ i ∈ t, i ∉ p ∧ e ∈ facetEdges i := by
  unfold required at hr
  obtain ⟨hor,hlt⟩ := Bool.and_eq_true_iff.mp hr
  have hlt' := of_decide_eq_true hlt
  have hfull : multiplicity t e = capacity b e := by
    apply h.fullEdge e
    rcases Bool.or_eq_true_iff.mp hor with hb | hm
    · exact Or.inl hb
    · exact Or.inr (lt_of_lt_of_le (of_decide_eq_true hm) (Finset.card_le_card (subset_meeting hp e)))
  have hnot : ¬meeting t e ⊆ meeting p e := by
    intro hs
    have bound := Finset.card_le_card hs
    change multiplicity t e ≤ multiplicity p e at bound
    omega
  by_contra hbad
  apply hnot
  intro i hi
  obtain ⟨hit,her⟩ := Finset.mem_filter.mp hi
  by_cases him : i ∈ p
  · exact Finset.mem_filter.mpr ⟨him,her⟩
  · exact False.elim (hbad ⟨i,hit,him,her⟩)

theorem target_missing {p t : Facets} (lt : p.card < t.card) : ∃ i ∈ t, i ∉ p := by
  by_contra h
  have hs : t ⊆ p := by
    intro i hi
    by_contra hn
    exact h ⟨i,hi,hn⟩
  exact (not_lt_of_ge (Finset.card_le_card hs)) lt

theorem target_child {b : Nat} {allow : Nat → Bool} {p t : Facets} (pivot : Facets → Option Nat)
    (h : Target b allow t) (hp : p ⊆ t) (lt : p.card < t.card) :
    ∃ i ∈ children b allow pivot p, i ∈ t ∧ i ∉ p := by
  have allChoice : ∃ i ∈ allOptions b allow p, i ∈ t ∧ i ∉ p := by
    obtain ⟨i,hi,hn⟩ := target_missing lt
    exact ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr (h.inRange i hi),
      target_extension_legal h hp hi hn⟩,hi,hn⟩
  unfold children
  cases he : pivot p with
  | none => exact allChoice
  | some e =>
    change ∃ i ∈ (if required b p e then options b allow p e else allOptions b allow p),
      i ∈ t ∧ i ∉ p
    by_cases hr : required b p e = true
    · simp only [hr, ite_true]
      obtain ⟨i,hi,hn,hf⟩ := target_deficit_face h hp hr
      exact ⟨i,List.mem_filter.mpr ⟨mem_incident.mpr ⟨h.inRange i hi,hf⟩,
        target_extension_legal h hp hi hn⟩,hi,hn⟩
    · simpa [hr] using allChoice

/-- Complete the exact branching search to any actual target extending the
prefix, independent of the edge chosen and of how the pivot was computed. -/
theorem check_complete {b : Nat} {allow : Nat → Bool} {keep leaf : Facets → Bool}
    {pivot : Facets → Option Nat} {t : Facets} (h : Target b allow t)
    (hk : ∀ p ⊆ t, keep p = true) (fuel : Nat) (p : Facets) (hp : p ⊆ t)
    (hsize : p.card+fuel = t.card) (hc : check b allow keep pivot leaf fuel p = true) :
    leaf t = true := by
  induction fuel generalizing p with
  | zero =>
    have hsame : p = t := Finset.eq_of_subset_of_card_le hp (by omega)
    subst p
    simpa only [check,hk t (fun _ hi => hi),ite_true] using hc
  | succ fuel ih =>
    have hlt : p.card < t.card := by omega
    obtain ⟨i,hi,hit,hfresh⟩ := target_child pivot h hp hlt
    simp only [check,hk p hp,ite_true] at hc
    apply ih (insert i p)
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hm
      · exact hit
      · exact hp hm
    · rw [Finset.card_insert_of_notMem hfresh]
      omega
    · exact List.all_eq_true.mp hc i hi

theorem checked_from_empty {b total : Nat} {allow : Nat → Bool} {keep leaf : Facets → Bool}
    {pivot : Facets → Option Nat} {t : Facets} (h : Target b allow t) (ht : t.card = total)
    (hk : ∀ p ⊆ t, keep p = true) (hc : check b allow keep pivot leaf total ∅ = true) :
    leaf t = true :=
  check_complete h hk total ∅ (Finset.empty_subset _) (by simpa using ht.symm) hc

end DiskCovering.N13.Lower.Residual.Search.FacetSearch
