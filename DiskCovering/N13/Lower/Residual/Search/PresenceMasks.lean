module

public import DiskCovering.N13.Lower.Classification.DualConnected

@[expose] public section

namespace DiskCovering.N13.Lower.Residual.Search.PresenceMasks
open Geometry.Basic (length)

open DiskCovering.N13.Lower.Residual.Search.FacetSearch Classification.DualConnected

def tailBits (word : Nat) : Nat := word ^^^ (2 ^ word.log2)

theorem tailBits_lt {word : Nat} (nonzero : word ≠ 0) : tailBits word < word := by
  apply lt_of_lt_of_le _ (Nat.ge_two_pow_of_testBit (Nat.testBit_log2 nonzero))
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · simp [tailBits, Nat.testBit_log2 nonzero]
  · have h₁ : word.testBit i = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (Nat.lt_log2_self : word < 2 ^ (word.log2 + 1))
        (Nat.pow_le_pow_right (by decide) hi))
    simp [tailBits, h₁, hi.ne]

def decreasingBits (word : Nat) : List Nat :=
  if _h : word = 0 then [] else word.log2 :: decreasingBits (tailBits word)
termination_by word
decreasing_by exact tailBits_lt _h

theorem mem_decreasingBits (word i : Nat) :
    i ∈ decreasingBits word ↔ word.testBit i = true := by
  rw [decreasingBits]
  by_cases h : word = 0
  · simp [h]
  · rw [dite_eq_right h, List.mem_cons, mem_decreasingBits (tailBits word)]
    by_cases hi : i = word.log2
    · simp [hi, Nat.testBit_log2 h]
    · simp [tailBits, hi, Ne.symm hi]
termination_by word
decreasing_by exact tailBits_lt h

theorem decreasingBits_nodup (word : Nat) : (decreasingBits word).Nodup := by
  rw [decreasingBits]
  by_cases h : word = 0
  · simp [h]
  · rw [dite_eq_right h, List.nodup_cons, mem_decreasingBits]
    refine ⟨?_, decreasingBits_nodup (tailBits word)⟩
    simp [tailBits, Nat.testBit_log2 h]
termination_by word
decreasing_by exact tailBits_lt h

def mask (indices : List Nat) : Nat :=
  indices.foldr (fun i word => (2 ^ i) ||| word) 0

theorem testBit_mask (indices : List Nat) (i : Nat) :
    (mask indices).testBit i = true ↔ i ∈ indices := by
  induction indices with
  | nil => simp [mask]
  | cons a xs ih =>
    change ((2^a) ||| mask xs).testBit i = true ↔ i ∈ a :: xs
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def edgeMasks : Array Nat :=
  Array.ofFn fun f : Fin 286 => mask (facetEdges f.val)

def vertexMasks : Array Nat :=
  Array.ofFn fun f : Fin 286 => mask (vertexList f.val)

def edgeMask (f : Nat) : Nat :=
  if f < 286 then edgeMasks.getD f 0 else mask (facetEdges f)

def vertexMask (f : Nat) : Nat :=
  if f < 286 then vertexMasks.getD f 0 else mask (vertexList f)

theorem edgeMask_spec (f e : Nat) : (edgeMask f).testBit e = true ↔ e ∈ facetEdges f := by
  by_cases hf : f < 286 <;> simp [edgeMask, hf, edgeMasks, Array.getD, testBit_mask]

theorem vertexMask_spec (f v : Nat) : (vertexMask f).testBit v = true ↔ v ∈ vertexList f := by
  by_cases hf : f < 286 <;> simp [vertexMask, hf, vertexMasks, Array.getD, testBit_mask]

def rimMask (b : Nat) : Nat := mask ((List.range b).map fun i => edgeCode i ((i+1)%b))

theorem rimMask_spec (b e : Nat) : (rimMask b).testBit e = true ↔ boundaryEdge b e = true := by
  simpa only [rimMask, testBit_mask, rimEdges, List.mem_toFinset] using mem_rimEdges b e

structure Presence where
  seen : Nat := 0
  repeated : Nat := 0
  vertices : Nat := 0

def Presence.add (p : Presence) (f : Nat) : Presence :=
  let edges := edgeMask f
  ⟨p.seen ||| edges, p.repeated ||| (p.seen &&& edges), p.vertices ||| vertexMask f⟩

structure Represents (word : Presence) (p : Facets) : Prop where
  seen : ∀ e, word.seen.testBit e = true ↔ 0 < multiplicity p e
  repeated : ∀ e, word.repeated.testBit e = true ↔ 1 < multiplicity p e
  vertices : ∀ v, word.vertices.testBit v = true ↔ v ∈ p.biUnion (fun f => (vertexList f).toFinset)

theorem represents_empty : Represents {} ∅ := by
  constructor <;> simp [DiskCovering.N13.Lower.Residual.Search.FacetSearch.multiplicity, meeting]

theorem multiplicity_insert {p : Facets} {f : Nat} (fresh : f ∉ p) (e : Nat) :
    multiplicity (insert f p) e = multiplicity p e + if e ∈ facetEdges f then 1 else 0 := by
  by_cases incident : e ∈ facetEdges f
  · have notMeeting : f ∉ meeting p e := fun h => fresh (Finset.mem_filter.mp h).1
    rw [DiskCovering.N13.Lower.Residual.Search.FacetSearch.multiplicity, meeting, Finset.filter_insert, ite_eq_left incident, ite_eq_left incident]
    exact Finset.card_insert_of_notMem notMeeting
  · simp [DiskCovering.N13.Lower.Residual.Search.FacetSearch.multiplicity, meeting, Finset.filter_insert, incident]

theorem represents_add {word : Presence} {p : Facets} (rep : Represents word p)
    {f : Nat} (fresh : f ∉ p) : Represents (word.add f) (insert f p) := by
  constructor
  · intro e
    simp only [Presence.add, Nat.testBit_or, Bool.or_eq_true, rep.seen,
      edgeMask_spec, multiplicity_insert fresh]
    split <;> simp_all
  · intro e
    simp only [Presence.add, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
      Bool.and_eq_true, rep.repeated, rep.seen, edgeMask_spec, multiplicity_insert fresh]
    split <;> simp_all
    exact fun h => Nat.lt_trans (by decide) h
  · intro v
    simp only [Presence.add, Nat.testBit_or, Bool.or_eq_true, rep.vertices, vertexMask_spec,
      Finset.biUnion_insert, Finset.mem_union, List.mem_toFinset]
    exact or_comm

def pendingMask (rim : Nat) (p : Presence) : Nat :=
  let edgeUniverse := 2 ^ 169 - 1
  (edgeUniverse ^^^ p.seen) &&& rim |||
    (p.seen &&& (edgeUniverse ^^^ p.repeated) &&& (edgeUniverse ^^^ rim))

/-- Read back the packed finite set of deficient boundary or interior edges. -/
def activePending (rim : Nat) (p : Presence) : Nat :=
  pendingMask rim p &&& (2 ^ 169 - 1)

theorem activePending_spec {word : Presence} {p : Facets} (rep : Represents word p) (b e : Nat) :
    (activePending (rimMask b) word).testBit e = true ↔ e ∈ needed b p := by
  rw [mem_needed]
  by_cases bound : e < 169
  · have seen : word.seen.testBit e = decide (0 < DiskCovering.N13.Lower.Residual.Search.FacetSearch.multiplicity p e) :=
      Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact rep.seen e)
    have repeated : word.repeated.testBit e = decide (1 < DiskCovering.N13.Lower.Residual.Search.FacetSearch.multiplicity p e) :=
      Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact rep.repeated e)
    have atRim : (rimMask b).testBit e = boundaryEdge b e :=
      Bool.eq_iff_iff.mpr (rimMask_spec b e)
    simp only [activePending, pendingMask, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one, bound, decide_true, Bool.and_true, Bool.true_xor,
      seen, repeated, atRim, true_and]
    unfold required capacity
    cases boundaryEdge b e <;> simp
  · simp only [activePending, Nat.testBit_and, Nat.testBit_two_pow_sub_one, bound, decide_false,
      Bool.and_false, Bool.false_eq_true, false_and]

def missingMask (p : Presence) : Nat :=
  (2 ^ 13 - 1) &&& ((2 ^ 13 - 1) ^^^ p.vertices)

theorem missingMask_spec {word : Presence} {p : Facets} (rep : Represents word p) (v : Nat) :
    (missingMask word).testBit v = true ↔ v ∈ missingVertices p := by
  have bits : word.vertices.testBit v =
      decide (v ∈ p.biUnion fun f => (vertexList f).toFinset) :=
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact rep.vertices v)
  simp only [missingMask, missingVertices, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, Finset.mem_sdiff, Finset.mem_range, bits]
  by_cases bound : v < 13
  · simp [bound]
  · simp [bound]

theorem length_eq_card {mask : Nat} {s : Finset Nat}
    (spec : ∀ i, mask.testBit i = true ↔ i ∈ s) :
    (decreasingBits mask).length = s.card := by
  rw [← List.toFinset_card_of_nodup (decreasingBits_nodup mask)]
  congr 1
  ext i
  simpa only [List.mem_toFinset, mem_decreasingBits] using spec i

def keep (rim total size : Nat) (word : Presence) : Bool :=
  let pending := activePending rim word
  let budget := 3 * (total-size)
  (decreasingBits pending).length ≤ budget &&
    (decreasingBits (missingMask word)).length ≤ budget &&
    (size == 0 || decide (total ≤ size) || pending != 0)

theorem keep_eq {word : Presence} {p : Facets} (rep : Represents word p) (b total : Nat) :
    keep (rimMask b) total p.card word = Classification.DualConnected.keep b total p := by
  unfold keep Classification.DualConnected.keep
  dsimp only
  rw [length_eq_card (activePending_spec rep b), length_eq_card (missingMask_spec rep)]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    Finset.card_eq_zero, ne_eq, bne_iff_ne]
  have pending : activePending (rimMask b) word ≠ 0 ↔ (needed b p).Nonempty := by
    constructor
    · intro ne
      exact ⟨_, (activePending_spec rep b _).mp (Nat.testBit_log2 ne)⟩
    · rintro ⟨e, he⟩ hzero
      simpa only [hzero, Nat.zero_testBit, Bool.false_eq_true] using (activePending_spec rep b e).mpr he
  change _ ∧ (_ ∨ activePending (rimMask b) word ≠ 0) ↔ _
  rw [pending]
  tauto

end DiskCovering.N13.Lower.Residual.Search.PresenceMasks
