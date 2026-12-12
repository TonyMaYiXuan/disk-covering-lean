module

public import DiskCovering.N13.Lower.Residual.Search.PresenceMasks

@[expose] public section

namespace DiskCovering.N13.Lower.Residual.Search.SearchPacking

open DiskCovering.N13.Lower.Residual.Search.FacetSearch DiskCovering.N13.Lower.Residual.Search.PresenceMasks

def pivotWords (tbl : PivotTables) (counts chosen : Nat) : Option Nat := Id.run do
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

structure Prefix where
  selected : Facets := ∅
  presence : Presence := {}
  counts : Nat := 0
  chosen : Nat := 0

def Prefix.push (p : Prefix) (f : Nat) : Prefix :=
  ⟨insert f p.selected, p.presence.add f, p.counts + packedIncrements.getD f 0,
    p.chosen + (1 <<< f)⟩

structure Valid (p : Prefix) : Prop where
  presence : Represents p.presence p.selected
  counts : p.counts = ∑ f ∈ p.selected, packedIncrements.getD f 0
  chosen : p.chosen = ∑ f ∈ p.selected, (1 <<< f)

theorem valid_empty : Valid {} :=
  ⟨represents_empty, rfl, rfl⟩

theorem valid_push {p : Prefix} (h : Valid p) {f : Nat} (hf : f ∉ p.selected) :
    Valid (p.push f) := by
  refine ⟨represents_add h.presence hf, ?_, ?_⟩
  · simp only [Prefix.push, h.counts, Finset.sum_insert hf, Nat.add_comm]
  · simp only [Prefix.push, h.chosen, Finset.sum_insert hf, Nat.add_comm]

theorem pivotWords_eq {p : Prefix} (h : Valid p) (tbl : PivotTables) :
    pivotWords tbl p.counts p.chosen = fastPivot tbl p.selected := by
  rw [h.counts, h.chosen]
  rfl

def blockedEdges (rim : Nat) (p : Presence) : Nat :=
  p.repeated ||| (p.seen &&& rim)

theorem blockedEdges_spec {word : Presence} {p : Facets} (rep : Represents word p)
    (b e : Nat) :
    (blockedEdges (rimMask b) word).testBit e = true ↔ capacity b e ≤ DiskCovering.N13.Lower.Residual.Search.FacetSearch.multiplicity p e := by
  simp only [blockedEdges, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
    rep.repeated, rep.seen, rimMask_spec, capacity]
  cases boundaryEdge b e <;> simp <;> omega

theorem disjointWords_iff (x y : Nat) :
    x &&& y = 0 ↔ ∀ e, y.testBit e = true → x.testBit e = false := by
  constructor
  · intro h e he
    have hb : (x &&& y).testBit e = false := by simp [h]
    simpa [he] using hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro e
    by_cases he : y.testBit e = true
    · simp [he, h e he]
    · simp [Bool.eq_false_iff.mpr he]

def legalFrom (allow : Nat → Bool) (p : Facets) (blocked f : Nat) : Bool :=
  allow f && decide (f ∉ p) && (blocked &&& edgeMask f == 0)

theorem legalFrom_eq {word : Presence} {p : Facets} (rep : Represents word p) (b : Nat)
    (allow : Nat → Bool) (f : Nat) :
    legalFrom allow p (blockedEdges (rimMask b) word) f = legal b allow p f := by
  apply Bool.eq_iff_iff.mpr
  unfold legalFrom legal
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    disjointWords_iff, edgeMask_spec]
  refine and_congr_right fun _ => forall_congr' fun e => imp_congr_right fun _ => ?_
  rw [Bool.eq_false_iff]
  exact not_congr (blockedEdges_spec rep b e) |>.trans not_le

def next (b rim : Nat) (allow : Nat → Bool) (tbl : PivotTables) (p : Prefix) : List Nat :=
  let candidates := match pivotWords tbl p.counts p.chosen with
    | some e =>
      if e < 169 then
        if (activePending rim p.presence).testBit e then incident e else List.range 286
      else if required b p.selected e then incident e else List.range 286
    | none => List.range 286
  candidates.filter (legalFrom allow p.selected (blockedEdges rim p.presence))

theorem next_eq {p : Prefix} (h : Valid p) (b : Nat) (allow : Nat → Bool) (tbl : PivotTables) :
    next b (rimMask b) allow tbl p = children b allow (fastPivot tbl) p.selected := by
  unfold next children
  rw [pivotWords_eq h]
  cases hp : fastPivot tbl p.selected with
  | none =>
    simp only [allOptions]
    exact List.filter_congr (fun f _ => legalFrom_eq h.presence b allow f)
  | some e =>
    have hrequired (bound : e < 169) :
        (activePending (rimMask b) p.presence).testBit e = required b p.selected e := by
      apply Bool.eq_iff_iff.mpr
      rw [activePending_spec h.presence, Classification.DualConnected.mem_needed]
      simp [bound]
    by_cases bound : e < 169
    · simp only [bound, ite_true, hrequired bound]
      cases required b p.selected e <;> simp [options, allOptions]
      all_goals exact List.filter_congr (fun f _ => legalFrom_eq h.presence b allow f)
    · simp only [bound, ite_false]
      cases required b p.selected e <;> simp [options, allOptions]
      all_goals exact List.filter_congr (fun f _ => legalFrom_eq h.presence b allow f)

theorem children_fresh {b : Nat} {allow : Nat → Bool} {pivot : Facets → Option Nat}
    {p : Facets} {f : Nat} (hf : f ∈ children b allow pivot p) : f ∉ p := by
  unfold children at hf
  have good : legal b allow p f = true := by
    split at hf
    · split at hf
      · exact (List.mem_filter.mp hf).2
      · exact (List.mem_filter.mp hf).2
    · exact (List.mem_filter.mp hf).2
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2

def walk (b rim total : Nat) (allow : Nat → Bool) (tbl : PivotTables) (leaf : Facets → Bool) :
    Nat → Prefix → Bool
  | 0, p => if keep rim total p.selected.card p.presence then leaf p.selected else true
  | fuel+1, p =>
    if keep rim total p.selected.card p.presence then
      (next b rim allow tbl p).all fun f => walk b rim total allow tbl leaf fuel (p.push f)
    else true

theorem walk_eq (b total : Nat) (allow : Nat → Bool) (tbl : PivotTables)
    (fastLeaf leaf : Facets → Bool)
    (leaf_eq : ∀ s, s.card = total → Classification.DualConnected.keep b total s = true → fastLeaf s = leaf s)
    (fuel : Nat) {p : Prefix} (h : Valid p) (size_eq : p.selected.card + fuel = total) :
    walk b (rimMask b) total allow tbl fastLeaf fuel p =
      check b allow (Classification.DualConnected.keep b total) (fastPivot tbl) leaf fuel p.selected := by
  induction fuel generalizing p with
  | zero =>
    simp only [walk, check, keep_eq h.presence]
    split
    · exact leaf_eq _ (by omega) ‹_›
    · rfl
  | succ fuel ih =>
    simp only [walk, check, keep_eq h.presence, next_eq h]
    split
    · apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      refine forall_congr' fun f => imp_congr_right fun hf => ?_
      have fresh := children_fresh hf
      have size_next : (p.push f).selected.card + fuel = total := by
        change (insert f p.selected).card + fuel = total
        rw [Finset.card_insert_of_notMem fresh]
        omega
      rw [ih (valid_push h fresh) size_next]
      rfl
    · rfl

end DiskCovering.N13.Lower.Residual.Search.SearchPacking
