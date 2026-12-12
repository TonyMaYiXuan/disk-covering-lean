module

public import DiskCovering.N29.Lower.B16.K10.HighData
public import DiskCovering.N29.Lower.Classification.CensusBits
meta import DiskCovering.N29.Lower.B16.K10.HighData
meta import DiskCovering.N29.Lower.Classification.CensusBits

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Packed
open Geometry.Basic (length)

open DiskCovering.N29.Lower.Classification.CensusBits

set_option maxHeartbeats 100000
set_option maxRecDepth 4096

abbrev EdgeIndex := Fin 63

def edgeAt (i : EdgeIndex) : Face := two[i.val]?.getD ∅

private theorem edgeOrder : (List.finRange 63).map edgeAt = two := by native_decide

attribute [local irreducible] two pool

private theorem edgeAt_mem (i : EdgeIndex) : edgeAt i ∈ two :=
  edgeOrder ▸ List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

private theorem edgeAt_exists {e : Face} (h : e ∈ two) : ∃ i : EdgeIndex, edgeAt i = e := by
  rw [← edgeOrder] at h
  obtain ⟨i,_,eq⟩ := List.mem_map.mp h
  exact ⟨i,eq⟩

private theorem edgeTwo : ∀ i : EdgeIndex, (edgeAt i).card = 2 := by native_decide

private theorem pool_has_edges :
    pool.all (fun f => decide (f.powersetCard 2 ⊆ two.toFinset)) = true := by native_decide

private theorem pool_edge {f e : Face} (hf : f ∈ pool) (he : e ∈ f.powersetCard 2) : e ∈ two :=
  List.mem_toFinset.mp (of_decide_eq_true (List.all_eq_true.mp pool_has_edges f hf) he)

def indices (E : Complex) : EdgeIndex → Bool := fun i => decide (edgeAt i ∈ E)
def exceeds (s : Complex) : EdgeIndex → Bool := fun i => decide (quota (edgeAt i) ≤ atEdge s (edgeAt i))
def seen (s : Complex) := pack (indices (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s))
def spent (s : Complex) := pack (exceeds s)
def shape (f : Face) := pack (indices (f.powersetCard 2))
def boundaryBits := pack (indices DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.boundary)

private theorem incidence (s : Complex) (i : EdgeIndex) :
    edgeAt i ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s ↔ 0 < atEdge s (edgeAt i) := by
  rw [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton,Finset.mem_biUnion,atEdge,Finset.card_pos]
  change (∃ f∈s,edgeAt i∈f.powersetCard 2) ↔ ∃ f,f ∈ s.filter (fun t => edgeAt i ⊆ t)
  simp only [Finset.mem_powersetCard,edgeTwo,and_true,Finset.mem_filter]

private theorem edgeCount_insert (s : Complex) (f e : Face) (fresh : f ∉ s) :
    atEdge (insert f s) e = atEdge s e + if e ⊆ f then 1 else 0 := by
  unfold atEdge
  rw [Finset.filter_insert]
  by_cases sub : e ⊆ f
  · have missing : f ∉ s.filter (fun t => e ⊆ t) := fun h => fresh (Finset.mem_filter.mp h).1
    rw [ite_eq_left sub, Finset.card_insert_of_notMem missing, ite_eq_left sub]
  · rw [ite_eq_right sub, ite_eq_right sub, Nat.add_zero]

theorem advance_skeleton (s : Complex) (f : Face) :
    f.powersetCard 2 ∪ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s = DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton (insert f s) := by
  simp only [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton, Finset.biUnion_insert]

theorem advance_seen (s : Complex) (f : Face) :
    seen s ||| shape f = seen (insert f s) := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold seen shape
  simp only [Nat.testBit_or, bit_pack]
  by_cases bound : j < 63
  · simp only [dite_eq_left bound, indices]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    simp only [←advance_skeleton, Finset.mem_union, or_comm]
  · simp only [dite_eq_right bound, Bool.false_or]

private theorem advanceLogic (k : Nat) (rim edge : Prop) [Decidable rim] [Decidable edge] :
    ((if rim then 1 else 2) ≤ k ∨ (edge ∧ (0 < k ∨ rim))) ↔
      (if rim then 1 else 2) ≤ k+(if edge then 1 else 0) := by
  by_cases r : rim <;> by_cases e : edge <;> simp [r,e]; omega

theorem advance_spent (s : Complex) (f : Face) (fresh : f ∉ s) :
    spent s ||| (shape f &&& (seen s ||| boundaryBits)) = spent (insert f s) := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold spent shape seen boundaryBits
  simp only [Nat.testBit_and, Nat.testBit_or, bit_pack]
  by_cases bound : j < 63
  · simp only [dite_eq_left bound, indices, exceeds]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rw [incidence, Finset.mem_powersetCard, edgeCount_insert _ _ _ fresh]
    simp only [edgeTwo, and_true, quota]
    exact advanceLogic _ _ _
  · simp only [dite_eq_right bound, Bool.false_and, Bool.false_or]

abbrev FaceMask := Face × Nat
def encoded (f : Face) : FaceMask := (f,shape f)
def poolShapes := pool.map encoded

def canUse (s : Complex) (filled : Nat) (p : FaceMask) : Bool :=
  decide (p.2 &&& filled = 0) && decide (p.1 ∉ s)

def isForced (s : Complex) (visible : Nat) (p : FaceMask) : Bool :=
  decide (p.2 &&& visible = p.2) && decide (p.1 ∉ s)

private theorem canUse_eq (s : Complex) {f : Face} (hf : f ∈ pool) :
    canUse s (spent s) (encoded f) = available s f := by
  apply Bool.eq_iff_iff.mpr
  unfold available
  simp only [canUse, Bool.and_eq_true, decide_eq_true_eq, encoded, shape, spent, disjoint_iff]
  have atEdges : (∀ i : EdgeIndex, indices (f.powersetCard 2) i = true → exceeds s i = false) ↔
      ∀ e ∈ f.powersetCard 2, atEdge s e < quota e := by
    simp only [indices, exceeds, decide_eq_true_eq, decide_eq_false_iff_not, not_le]
    exact ⟨fun h e he => by
        obtain ⟨i,eq⟩ := edgeAt_exists (pool_edge hf he)
        rw [←eq] at he ⊢
        exact h i he,
      fun h i => h (edgeAt i)⟩
  exact (and_congr atEdges (Iff.of_eq decide_eq_true_eq)).trans and_comm

private theorem isForced_eq (s : Complex) {f : Face} (hf : f ∈ pool) :
    isForced s (seen s) (encoded f) = join s f := by
  apply Bool.eq_iff_iff.mpr
  simp only [isForced, join, Bool.and_eq_true, decide_eq_true_eq, encoded, shape, seen, subset_iff, indices]
  have atEdges : (∀ i : EdgeIndex, edgeAt i ∈ f.powersetCard 2 → edgeAt i ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s) ↔
      f.powersetCard 2 ⊆ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s := by
    exact ⟨fun e a ha => by
        obtain ⟨i,eq⟩ := edgeAt_exists (pool_edge hf ha)
        rw [←eq] at ha ⊢
        exact e i ha,
      fun h _ hi => h hi⟩
  exact (and_congr atEdges (Iff.of_eq decide_eq_true_eq)).trans and_comm

private theorem filter_encoded (p : FaceMask → Bool) (q : Face → Bool)
    (eq : ∀ f ∈ pool, p (encoded f) = q f) :
    poolShapes.filter p = (pool.filter q).map encoded := by
  unfold poolShapes
  rw [List.filter_map]
  exact congrArg (List.map encoded) (List.filter_congr eq)

def availableMasks (s : Complex) (filled : Nat) := poolShapes.filter (canUse s filled)
def forcedMasks (s : Complex) (visible : Nat) := poolShapes.filter (isForced s visible)

private theorem availableMasks_eq (s : Complex) :
    availableMasks s (spent s) = (choices s).map encoded :=
  filter_encoded _ _ (fun _ hf => canUse_eq s hf)

theorem forcedMasks_eq (s : Complex) :
    forcedMasks s (seen s) = (forced s).map encoded :=
  filter_encoded _ _ (fun _ hf => isForced_eq s hf)

def debts (visible filled : Nat) : List EdgeIndex :=
  (List.finRange 63).filter fun i =>
    (boundaryBits.testBit i.val || visible.testBit i.val) && !filled.testBit i.val

def isDebt (s : Complex) (e : Face) : Bool :=
  decide ((e ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.boundary ∨ e ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s) ∧ atEdge s e < quota e)

private theorem debts_eq_filter (s : Complex) :
    debts (seen s) (spent s) = (List.finRange 63).filter (fun i => isDebt s (edgeAt i)) := by
  unfold debts
  congr 1
  funext i
  simp only [boundaryBits, seen, spent, bit_pack_fin, isDebt, indices, exceeds]
  apply Bool.eq_iff_iff.mpr
  simp [Bool.or_eq_true, Bool.and_eq_true, not_le]

def smallest (options : List FaceMask) (rows : List (List FaceMask)) :=
  rows.foldl (fun best row => if row.length < best.length then row else best) options

private theorem smallest_map (options : List Face) (rows : List (List Face)) :
    smallest (options.map encoded) (rows.map (List.map encoded)) =
      (minimumBranch options rows).map encoded := by
  induction rows generalizing options with
  | nil => rfl
  | cons row more ih =>
    simp only [smallest, minimumBranch, List.map_cons, List.foldl_cons, List.length_map]
    split <;> exact ih _

def adjacent : Vector (List FaceMask) 63 :=
  Vector.ofFn fun i : EdgeIndex => poolShapes.filter (fun f => f.2.testBit i.val)

private theorem adjacent_available (s : Complex) (filled : Nat) (i : EdgeIndex) :
    (adjacent.get i).filter (canUse s filled) =
      (availableMasks s filled).filter (fun f => f.2.testBit i.val) := by
  simp only [adjacent, availableMasks, Vector.get, Vector.ofFn, Array.getElem_ofFn, List.filter_filter]
  congr 1
  funext f
  exact Bool.and_comm _ _

def branching (s : Complex) (visible filled : Nat) (forcing : List FaceMask) : List FaceMask :=
  match forcing.head? with
  | some f => if canUse s filled f then [f] else []
  | none =>
    let options := availableMasks s filled
    smallest options ((debts visible filled).map fun i => (adjacent.get i).filter (canUse s filled))

def branchingFast (s : Complex) (visible filled : Nat) (forcing : List FaceMask) :
    List FaceMask :=
  match forcing.head? with
  | some f => if canUse s filled f then [f] else []
  | none =>
    let row := fun i => (adjacent.get i).filter (canUse s filled)
    match debts visible filled with
    | [] => availableMasks s filled
    | edge::rest =>
      let first := row edge
      shortest row first first.length rest

private theorem branchingFast_eq (s : Complex) (visible filled : Nat) (forcing : List FaceMask) :
    branchingFast s visible filled forcing = branching s visible filled forcing := by
  unfold branchingFast branching
  cases forcing.head? with
  | some f => rfl
  | none =>
    cases shape : debts visible filled with
    | nil => rfl
    | cons edge rest =>
      unfold smallest
      apply shortest_of_head
      rw [adjacent_available]
      exact List.filter_sublist


private theorem branching_eq (s : Complex) :
    branching s (seen s) (spent s) (forcedMasks s (seen s)) = (branches s).map encoded := by
  unfold branching branches
  rw [forcedMasks_eq, List.head?_map]
  unfold selectBranch
  cases first : (forced s).head? with
  | some f =>
    have fromForced : f ∈ forced s := List.mem_of_mem_head? (first ▸ rfl)
    have hf : f ∈ pool := (List.mem_filter.mp fromForced).1
    simp only [Option.map_some, canUse_eq s hf]
    have avail : f ∈ choices s ↔ available s f = true := by simp [choices, hf]
    by_cases h : available s f = true
    · simp only [h, avail, ite_true, List.map_cons, List.map_nil]
    · simp only [Bool.eq_false_iff.mpr h, avail, Bool.false_eq_true, ite_false, List.map_nil]
  | none =>
    simp only [Option.map_none, adjacent_available, availableMasks_eq, debts_eq_filter]
    rw [← smallest_map]
    apply congrArg (smallest _)
    unfold shortfalls
    change _ = ((two.filter (isDebt s)).map
      (fun e => (choices s).filter (fun f => decide (e ⊆ f)))).map (List.map encoded)
    rw [← edgeOrder, List.filter_map]
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro i _
    rw [List.filter_map]
    apply congrArg (List.map encoded)
    apply List.filter_congr
    intro f _
    change (shape f).testBit i.val = decide (edgeAt i ⊆ f)
    rw [shape, bit_pack_fin]
    apply Bool.eq_iff_iff.mpr
    simp only [indices, decide_eq_true_eq, Finset.mem_powersetCard, edgeTwo, and_true]

theorem branchingFast_closed (s : Complex) :
    branchingFast s (seen s) (spent s) (forcedMasks s (seen s)) = (branches s).map encoded :=
  (branchingFast_eq _ _ _ _).trans (branching_eq s)

def checkPacked (s skeleton : Complex) (visible filled : Nat) : ℕ → Bool
  | 0 => !decide (required s) || located s
  | k+1 =>
    let forcing := forcedMasks s visible
    !decide (skeleton.card ≤ 26 ∧ s.card+(forcing.map Prod.fst).toFinset.card ≤ 14) ||
      (branchingFast s visible filled forcing).all (fun (f,bits) =>
        checkPacked (insert f s) (f.powersetCard 2 ∪ skeleton) (visible ||| bits) (filled ||| (bits &&& (visible ||| boundaryBits))) k)

section FastEngine
set_option maxHeartbeats 400000

def edgeBit (i : EdgeIndex) : UInt64 := (1 : UInt64) <<< i.val.toUInt64

structure EncFace where
  id : Nat
  face : Face
  bits : UInt64
  i0 : EdgeIndex
  i1 : EdgeIndex
  i2 : EdgeIndex
  e0 : UInt64
  e1 : UInt64
  e2 : UInt64
deriving DecidableEq

def mkEncFace (p : Face × Nat) : EncFace :=
  let sh := shape p.1
  let es := (List.finRange 63).filter fun i => sh.testBit i.val
  let i0 := es.getD 0 ⟨0, by omega⟩
  let i1 := es.getD 1 ⟨0, by omega⟩
  let i2 := es.getD 2 ⟨0, by omega⟩
  ⟨p.2, p.1, UInt64.ofNat sh, i0, i1, i2, edgeBit i0, edgeBit i1, edgeBit i2⟩

def poolEnc : Array EncFace := (pool.zipIdx.map mkEncFace).toArray

def adjEnc : Vector (Array EncFace) 63 :=
  Vector.ofFn fun i : EdgeIndex => poolEnc.filter fun ef => (ef.bits &&& edgeBit i) != 0

def boundaryU64 : UInt64 := UInt64.ofNat boundaryBits

private theorem enc_specs :
    pool.Nodup ∧
    poolEnc.toList.map (fun ef => (ef.face, ef.bits.toNat)) = poolShapes ∧
    (∀ i : EdgeIndex, (adjEnc.get i).toList.map (fun ef => (ef.face, ef.bits.toNat)) = adjacent.get i) ∧
    boundaryU64.toNat = boundaryBits ∧
    (∀ i j : EdgeIndex, edgeAt i = edgeAt j → i = j) ∧
    (∀ i : EdgeIndex, (edgeBit i).toNat = 2 ^ i.val) ∧
    (∀ i : EdgeIndex, ∀ ef ∈ (adjEnc.get i).toList, ef ∈ poolEnc.toList) ∧
    (∀ ef ∈ poolEnc.toList,
      ef.id < pool.length ∧ pool[ef.id]? = some ef.face ∧ ef.bits.toNat = shape ef.face ∧
      ef.face.powersetCard 2 = {edgeAt ef.i0, edgeAt ef.i1, edgeAt ef.i2} ∧
      ef.i0 ≠ ef.i1 ∧ ef.i0 ≠ ef.i2 ∧ ef.i1 ≠ ef.i2 ∧
      ef.e0 = edgeBit ef.i0 ∧ ef.e1 = edgeBit ef.i1 ∧ ef.e2 = edgeBit ef.i2) ∧
    (∀ i : EdgeIndex, (adjEnc.get i).size ≤ 151) := by native_decide

private theorem pool_nodup : pool.Nodup := enc_specs.1
private theorem poolEnc_map :
    poolEnc.toList.map (fun ef => (ef.face, ef.bits.toNat)) = poolShapes := enc_specs.2.1
private theorem adjEnc_map : ∀ i : EdgeIndex,
    (adjEnc.get i).toList.map (fun ef => (ef.face, ef.bits.toNat)) = adjacent.get i := enc_specs.2.2.1
private theorem boundaryU64_toNat : boundaryU64.toNat = boundaryBits := enc_specs.2.2.2.1
private theorem edgeAt_inj : ∀ i j : EdgeIndex, edgeAt i = edgeAt j → i = j := enc_specs.2.2.2.2.1
private theorem edgeBit_toNat : ∀ i : EdgeIndex, (edgeBit i).toNat = 2 ^ i.val := enc_specs.2.2.2.2.2.1
private theorem adjEnc_sub : ∀ i : EdgeIndex,
    ∀ ef ∈ (adjEnc.get i).toList, ef ∈ poolEnc.toList := enc_specs.2.2.2.2.2.2.1
private theorem poolEnc_wf :
    ∀ ef ∈ poolEnc.toList,
      ef.id < pool.length ∧ pool[ef.id]? = some ef.face ∧ ef.bits.toNat = shape ef.face ∧
      ef.face.powersetCard 2 = {edgeAt ef.i0, edgeAt ef.i1, edgeAt ef.i2} ∧
      ef.i0 ≠ ef.i1 ∧ ef.i0 ≠ ef.i2 ∧ ef.i1 ≠ ef.i2 ∧
      ef.e0 = edgeBit ef.i0 ∧ ef.e1 = edgeBit ef.i1 ∧ ef.e2 = edgeBit ef.i2 := enc_specs.2.2.2.2.2.2.2.1
private theorem adj_len_le : ∀ i : EdgeIndex, (adjEnc.get i).size ≤ 151 := enc_specs.2.2.2.2.2.2.2.2

attribute [local irreducible] poolEnc adjEnc boundaryU64 poolShapes adjacent edgeBit edgeAt

private theorem pack63_lt (p : Fin 63 → Bool) : pack p < UInt64.size := by
  have h63 : pack p < 2 ^ 63 := by
    by_contra hge
    push Not at hge
    have hne : pack p ≠ 0 := by omega
    have hk : 63 ≤ Nat.log 2 (pack p) := Nat.le_log_of_pow_le (by omega) hge
    have htb : (pack p).testBit (Nat.log 2 (pack p)) = false := by
      rw [bit_pack, dite_eq_right (by omega)]
    have htrue : (pack p).testBit (Nat.log 2 (pack p)) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have h1 : 2 ^ Nat.log 2 (pack p) ≤ pack p := Nat.pow_log_le_self 2 hne
      have h2 : pack p < 2 ^ (Nat.log 2 (pack p) + 1) := Nat.lt_pow_succ_log_self (by omega) _
      rw [Nat.pow_succ] at h2
      have hpos : 0 < 2 ^ Nat.log 2 (pack p) := Nat.pow_pos (by omega)
      have hle : 1 ≤ pack p / 2 ^ Nat.log 2 (pack p) := Nat.div_pos h1 hpos
      have hlt : pack p / 2 ^ Nat.log 2 (pack p) < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hdiv : pack p / 2 ^ Nat.log 2 (pack p) = 1 := by omega
      simp [hdiv]
    exact Bool.false_ne_true (htb.symm.trans htrue)
  exact lt_trans h63 (by decide)

def seenU64 (s : Complex) : UInt64 := UInt64.ofNat (seen s)
def spentU64 (s : Complex) : UInt64 := UInt64.ofNat (spent s)

private theorem seenU64_toNat (s : Complex) : (seenU64 s).toNat = seen s := by
  unfold seenU64; exact Nat.mod_eq_of_lt (pack63_lt _)

private theorem spentU64_toNat (s : Complex) : (spentU64 s).toNat = spent s := by
  unfold spentU64; exact Nat.mod_eq_of_lt (pack63_lt _)

private theorem advance_seenU64 (s : Complex) {ef : EncFace} (hef : ef ∈ poolEnc.toList) :
    seenU64 s ||| ef.bits = seenU64 (insert ef.face s) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, seenU64_toNat, seenU64_toNat, (poolEnc_wf ef hef).2.2.1, advance_seen]

private theorem advance_spentU64 (s : Complex) {ef : EncFace} (hef : ef ∈ poolEnc.toList)
    (fresh : ef.face ∉ s) :
    spentU64 s ||| (ef.bits &&& (seenU64 s ||| boundaryU64)) = spentU64 (insert ef.face s) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_or, spentU64_toNat, spentU64_toNat,
    seenU64_toNat, boundaryU64_toNat, (poolEnc_wf ef hef).2.2.1, advance_spent s ef.face fresh]

def usedMask (s : Complex) : Nat :=
  pack (n := pool.length) fun i => decide (pool[i.val] ∈ s)

private theorem usedMask_testBit (s : Complex) {ef : EncFace} (hef : ef ∈ poolEnc.toList) :
    (usedMask s).testBit ef.id = decide (ef.face ∈ s) := by
  obtain ⟨hlt, hget, _⟩ := poolEnc_wf ef hef
  unfold usedMask
  rw [bit_pack, dite_eq_left hlt]
  have hface : pool[ef.id] = ef.face := by
    rw [List.getElem?_eq_getElem hlt] at hget
    exact Option.some.inj hget
  rw [hface]

private theorem advance_usedMask (s : Complex) {ef : EncFace} (hef : ef ∈ poolEnc.toList) :
    usedMask s ||| (1 <<< ef.id) = usedMask (insert ef.face s) := by
  obtain ⟨hlt, hget, _⟩ := poolEnc_wf ef hef
  have hface : pool[ef.id] = ef.face := by
    rw [List.getElem?_eq_getElem hlt] at hget
    exact Option.some.inj hget
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  unfold usedMask
  rw [bit_pack, bit_pack]
  by_cases hj : j < pool.length
  · simp only [dite_eq_left hj]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
    constructor
    · rintro (hmem | heq)
      · exact Or.inr hmem
      · subst heq; exact Or.inl hface
    · rintro (heq | hmem)
      · right
        have hnodup := List.nodup_iff_injective_getElem.mp pool_nodup
        have hfin : (⟨ef.id, hlt⟩ : Fin pool.length) = ⟨j, hj⟩ := hnodup (by simpa [hface] using heq.symm)
        exact congrArg Fin.val hfin
      · exact Or.inl hmem
  · simp only [dite_eq_right hj, Bool.false_or]
    exact decide_eq_false (by omega)

private theorem u64_and_edgeBit_eq_zero_iff (s : Complex) (i : EdgeIndex) :
    (seenU64 s &&& edgeBit i) = 0 ↔ edgeAt i ∉ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_zero, seenU64_toNat, edgeBit_toNat]
  have hbit : (seen s).testBit i.val = decide (edgeAt i ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s) := by
    unfold seen; rw [bit_pack_fin]; rfl
  constructor
  · intro h hmem
    have h1 : (seen s).testBit i.val = true := by rw [hbit]; exact decide_eq_true hmem
    have h0 := congrArg (fun n => n.testBit i.val) h
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, Nat.zero_testBit, Bool.and_true] at h0
    exact Bool.false_ne_true (h0.symm.trans h1)
  · intro hnot
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hij : i.val = j
    · subst hij; rw [hbit, decide_eq_false hnot, Bool.false_and]
    · simp [hij]

def newEdges (vis : UInt64) (ef : EncFace) : Nat :=
  (if (vis &&& ef.e0) == 0 then 1 else 0) +
  (if (vis &&& ef.e1) == 0 then 1 else 0) +
  (if (vis &&& ef.e2) == 0 then 1 else 0)

private theorem advance_skelCard (s : Complex) {ef : EncFace} (hef : ef ∈ poolEnc.toList) :
    (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s).card + newEdges (seenU64 s) ef = (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton (insert ef.face s)).card := by
  obtain ⟨_, _, _, hpow, h01, h02, h12, he0, he1, he2⟩ := poolEnc_wf ef hef
  have hn01 : edgeAt ef.i0 ≠ edgeAt ef.i1 := fun h => h01 (edgeAt_inj _ _ h)
  have hn02 : edgeAt ef.i0 ≠ edgeAt ef.i2 := fun h => h02 (edgeAt_inj _ _ h)
  have hn12 : edgeAt ef.i1 ≠ edgeAt ef.i2 := fun h => h12 (edgeAt_inj _ _ h)
  rw [← advance_skeleton, hpow]
  set E := DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s
  have hunion : ({edgeAt ef.i0, edgeAt ef.i1, edgeAt ef.i2} : Complex) ∪ E =
      insert (edgeAt ef.i0) (insert (edgeAt ef.i1) (insert (edgeAt ef.i2) E)) := by
    ext x; simp
  rw [hunion]
  have hstep (a : Face) (A : Complex) :
      (insert a A).card = A.card + if a ∉ A then 1 else 0 := by
    by_cases ha : a ∈ A
    · rw [Finset.insert_eq_of_mem ha, ite_eq_right (not_not.mpr ha), Nat.add_zero]
    · rw [Finset.card_insert_of_notMem ha, ite_eq_left ha]
  rw [hstep, hstep, hstep]
  have hm0 : edgeAt ef.i0 ∉ insert (edgeAt ef.i1) (insert (edgeAt ef.i2) E) ↔ edgeAt ef.i0 ∉ E := by
    simp [hn01, hn02]
  have hm1 : edgeAt ef.i1 ∉ insert (edgeAt ef.i2) E ↔ edgeAt ef.i1 ∉ E := by
    simp [hn12]
  simp only [hm0, hm1, newEdges, he0, he1, he2, beq_iff_eq, u64_and_edgeBit_eq_zero_iff]
  dsimp only [E]
  omega

def canUseFast (used : Nat) (fill : UInt64) (ef : EncFace) : Bool :=
  (ef.bits &&& fill) == 0 && !used.testBit ef.id

def isForcedFast (used : Nat) (vis : UInt64) (ef : EncFace) : Bool :=
  (ef.bits &&& vis) == ef.bits && !used.testBit ef.id

private theorem canUseFast_eq (s : Complex) {ef : EncFace} (hef : ef ∈ poolEnc.toList) :
    canUseFast (usedMask s) (spentU64 s) ef = canUse s (spent s) (ef.face, ef.bits.toNat) := by
  unfold canUseFast canUse
  rw [usedMask_testBit s hef]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_zero, spentU64_toNat]

private theorem isForcedFast_eq (s : Complex) {ef : EncFace} (hef : ef ∈ poolEnc.toList) :
    isForcedFast (usedMask s) (seenU64 s) ef = isForced s (seen s) (ef.face, ef.bits.toNat) := by
  unfold isForcedFast isForced
  rw [usedMask_testBit s hef]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    ← UInt64.toNat_inj, UInt64.toNat_and, seenU64_toNat]

def scanForcedAux (poolArr : Array EncFace) (used : Nat) (vis : UInt64) :
    Nat → Nat → Option EncFace → Nat × Option EncFace
  | 0, cnt, head => (cnt, head)
  | n + 1, cnt, head =>
    let idx := poolArr.size - (n + 1)
    if h : idx < poolArr.size then
      let ef := poolArr[idx]
      if isForcedFast used vis ef then
        scanForcedAux poolArr used vis n (cnt + 1) (if head.isNone then some ef else head)
      else
        scanForcedAux poolArr used vis n cnt head
    else (cnt, head)

def scanForced (poolArr : Array EncFace) (used : Nat) (vis : UInt64) : Nat × Option EncFace :=
  scanForcedAux poolArr used vis poolArr.size 0 none

private theorem scanForcedAux_eq (poolArr : Array EncFace) (used : Nat) (vis : UInt64)
    (n : Nat) (hn : n ≤ poolArr.size) (cnt : Nat) (head : Option EncFace) :
    let rem := (poolArr.toList.drop (poolArr.size - n)).filter (isForcedFast used vis)
    scanForcedAux poolArr used vis n cnt head = (cnt + rem.length, head <|> rem.head?) := by
  induction n generalizing cnt head with
  | zero =>
    have hdrop0 : poolArr.toList.drop poolArr.size = [] := by
      rw [show poolArr.size = poolArr.toList.length from rfl, List.drop_length]
    simp only [scanForcedAux, Nat.sub_zero, hdrop0, List.filter_nil, List.length_nil, Nat.add_zero,
      List.head?_nil]
    cases head <;> rfl
  | succ n ih =>
    have hlt : poolArr.size - (n + 1) < poolArr.size := by omega
    have hdrop : poolArr.toList.drop (poolArr.size - (n + 1)) =
        poolArr[poolArr.size - (n + 1)] :: poolArr.toList.drop (poolArr.size - n) := by
      have hlen : poolArr.size - (n + 1) < poolArr.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hlen]
      have heq : poolArr.size - (n + 1) + 1 = poolArr.size - n := by omega
      simp [heq]
    simp only [scanForcedAux, dite_eq_left hlt]
    have hih := ih (by omega)
    dsimp only at hih ⊢
    rw [hdrop, List.filter_cons]
    cases hf : isForcedFast used vis poolArr[poolArr.size - (n + 1)] with
    | false =>
      simpa using hih cnt head
    | true =>
      simp only [ite_true, List.length_cons, List.head?_cons]
      rw [hih]
      cases head with
      | none =>
        simp only [Option.isNone_none, ite_true]
        refine Prod.ext (by omega) rfl
      | some a =>
        simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
        refine Prod.ext (by omega) rfl

private theorem scanForced_spec (poolArr : Array EncFace)
    (hmapPool : poolArr.toList.map (fun ef => (ef.face, ef.bits.toNat)) = poolShapes)
    (hsubPool : ∀ ef ∈ poolArr.toList, ef ∈ poolEnc.toList) (s : Complex) :
    let res := scanForced poolArr (usedMask s) (seenU64 s)
    res.1 = ((forcedMasks s (seen s)).map Prod.fst).toFinset.card ∧
    res.2.map (fun ef => (ef.face, ef.bits.toNat)) = (forcedMasks s (seen s)).head? ∧
    ∀ ef, res.2 = some ef → ef ∈ poolEnc.toList := by
  have haux := scanForcedAux_eq poolArr (usedMask s) (seenU64 s) poolArr.size le_rfl 0 none
  simp only [Nat.sub_self, List.drop_zero, Nat.zero_add] at haux
  change scanForcedAux poolArr (usedMask s) (seenU64 s) poolArr.size 0 none =
    ((poolArr.toList.filter (isForcedFast (usedMask s) (seenU64 s))).length,
     (poolArr.toList.filter (isForcedFast (usedMask s) (seenU64 s))).head?) at haux
  have hmap : (poolArr.toList.filter (isForcedFast (usedMask s) (seenU64 s))).map
      (fun ef => (ef.face, ef.bits.toNat)) = forcedMasks s (seen s) := by
    unfold forcedMasks
    rw [← hmapPool, List.filter_map]
    congr 1
    apply List.filter_congr
    intro ef hef
    exact isForcedFast_eq s (hsubPool ef hef)
  have hlen : (poolArr.toList.filter (isForcedFast (usedMask s) (seenU64 s))).length =
      ((forcedMasks s (seen s)).map Prod.fst).toFinset.card := by
    have hnodup : ((forcedMasks s (seen s)).map Prod.fst).Nodup := by
      rw [forcedMasks_eq]
      have hf : ((forced s).map encoded).map Prod.fst = forced s := by
        simp [List.map_map, Function.comp_def, encoded]
      rw [hf]
      exact pool_nodup.filter _
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, ← hmap, List.length_map]
  have hhead : ((poolArr.toList.filter (isForcedFast (usedMask s) (seenU64 s))).head?).map
      (fun ef => (ef.face, ef.bits.toNat)) = (forcedMasks s (seen s)).head? := by
    rw [← hmap, List.head?_map]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [scanForced]; rw [haux]; exact hlen
  · dsimp only [scanForced]; rw [haux]; exact hhead
  · intro ef hef
    dsimp only [scanForced] at hef
    rw [haux] at hef
    exact hsubPool ef (List.mem_filter.mp (List.mem_of_mem_head? hef)).1

def countCanUseAux (arr : Array EncFace) (used : Nat) (fill : UInt64) (limit : Nat) :
    Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    if limit ≤ acc then acc
    else
      let idx := arr.size - (n + 1)
      if h : idx < arr.size then
        let acc' := if canUseFast used fill arr[idx] then acc + 1 else acc
        countCanUseAux arr used fill limit n acc'
      else acc

def countCanUse (arr : Array EncFace) (used : Nat) (fill : UInt64) (limit : Nat) : Nat :=
  countCanUseAux arr used fill limit arr.size 0

private theorem countCanUseAux_eq (arr : Array EncFace) (used : Nat) (fill : UInt64) (limit : Nat)
    (n : Nat) (hn : n ≤ arr.size) (acc : Nat) :
    countCanUseAux arr used fill limit n acc =
      if limit ≤ acc then acc
      else min limit (acc + ((arr.toList.drop (arr.size - n)).filter (canUseFast used fill)).length) := by
  induction n generalizing acc with
  | zero =>
    have hdrop0 : arr.toList.drop arr.size = [] := by
      rw [show arr.size = arr.toList.length from rfl, List.drop_length]
    simp only [countCanUseAux, Nat.sub_zero, hdrop0, List.filter_nil, List.length_nil, Nat.add_zero]
    split_ifs with h
    · rfl
    · omega
  | succ n ih =>
    simp only [countCanUseAux]
    by_cases hlim : limit ≤ acc
    · simp only [ite_eq_left hlim]
    · simp only [ite_eq_right hlim]
      have hlt : arr.size - (n + 1) < arr.size := by omega
      simp only [dite_eq_left hlt]
      have hdrop : arr.toList.drop (arr.size - (n + 1)) =
          arr[arr.size - (n + 1)] :: arr.toList.drop (arr.size - n) := by
        have hlen : arr.size - (n + 1) < arr.toList.length := by simpa using hlt
        rw [List.drop_eq_getElem_cons hlen]
        have heq : arr.size - (n + 1) + 1 = arr.size - n := by omega
        simp [heq]
      rw [hdrop, List.filter_cons, ih (by omega)]
      cases canUseFast used fill arr[arr.size - (n + 1)]
      · simp only [Bool.false_eq_true, ite_false, ite_eq_right hlim]
      · simp only [ite_true, List.length_cons]
        split_ifs <;> omega

private theorem countCanUse_eq (arr : Array EncFace) (used : Nat) (fill : UInt64) (limit : Nat) :
    countCanUse arr used fill limit = min limit (arr.toList.filter (canUseFast used fill)).length := by
  unfold countCanUse
  rw [countCanUseAux_eq arr used fill limit arr.size le_rfl 0]
  simp only [Nat.sub_self, List.drop_zero, Nat.zero_add]
  split_ifs with h
  · omega
  · rfl

private theorem adj_filter_len (adjVec : Vector (Array EncFace) 63)
    (hadjMap : ∀ i : EdgeIndex, (adjVec.get i).toList.map (fun ef => (ef.face, ef.bits.toNat)) = adjacent.get i)
    (hadjSub : ∀ i : EdgeIndex, ∀ ef ∈ (adjVec.get i).toList, ef ∈ poolEnc.toList)
    (s : Complex) (i : EdgeIndex) :
    ((adjVec.get i).toList.filter (canUseFast (usedMask s) (spentU64 s))).length =
      ((adjacent.get i).filter (canUse s (spent s))).length := by
  rw [← hadjMap i, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro ef hef
  exact canUseFast_eq s (hadjSub i ef hef)

def debtMaskU64 (bnd vis fill : UInt64) : UInt64 :=
  ((bnd ||| vis) ||| fill) ^^^ fill

private theorem debtMask_bit (bnd : UInt64) (hbnd : bnd.toNat = boundaryBits) (s : Complex) (i : EdgeIndex) :
    (((debtMaskU64 bnd (seenU64 s) (spentU64 s)) &&& edgeBit i) != 0) =
      ((boundaryBits.testBit i.val || (seen s).testBit i.val) && !(spent s).testBit i.val) := by
  have htoNat : (debtMaskU64 bnd (seenU64 s) (spentU64 s)).toNat =
      ((boundaryBits ||| seen s) ||| spent s) ^^^ spent s := by
    unfold debtMaskU64
    rw [UInt64.toNat_xor, UInt64.toNat_or, UInt64.toNat_or, hbnd, seenU64_toNat,
      spentU64_toNat]
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_zero, htoNat, edgeBit_toNat]
  have hbit : (((boundaryBits ||| seen s) ||| spent s) ^^^ spent s).testBit i.val =
      ((boundaryBits.testBit i.val || (seen s).testBit i.val) && !(spent s).testBit i.val) := by
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or]
    cases boundaryBits.testBit i.val <;> cases (seen s).testBit i.val <;> cases (spent s).testBit i.val <;> rfl
  constructor
  · intro hne
    by_contra hf
    have hfalse : (((boundaryBits ||| seen s) ||| spent s) ^^^ spent s).testBit i.val = false := by
      rw [hbit]; exact Bool.eq_false_iff.mpr hf
    apply hne
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hij : i.val = j
    · subst hij; simp [hfalse]
    · simp [hij]
  · intro ht h0
    have hzero := congrArg (fun n => n.testBit i.val) h0
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, Nat.zero_testBit, Bool.and_true, hbit] at hzero
    exact Bool.false_ne_true (hzero.symm.trans ht)

def findBestDebtAux (adjVec : Vector (Array EncFace) 63) (used : Nat) (fill dm : UInt64) :
    List EdgeIndex → Option (Nat × EdgeIndex) → Option (Nat × EdgeIndex)
  | [], best => best
  | i :: is, best =>
    match best with
    | some (0, e) => some (0, e)
    | _ =>
      if (dm &&& edgeBit i) != 0 then
        let lim := match best with | none => 152 | some (len, _) => len
        let c := countCanUse (adjVec.get i) used fill lim
        let best' := match best with
          | none => some (c, i)
          | some (len, _) => if c < len then some (c, i) else best
        findBestDebtAux adjVec used fill dm is best'
      else
        findBestDebtAux adjVec used fill dm is best

def findBestDebt (adjVec : Vector (Array EncFace) 63) (bnd : UInt64)
    (used : Nat) (vis fill : UInt64) : Option (Nat × EdgeIndex) :=
  findBestDebtAux adjVec used fill (debtMaskU64 bnd vis fill) (List.finRange 63) none

private theorem findBestDebtAux_eq (adjVec : Vector (Array EncFace) 63)
    (hadjMap : ∀ i : EdgeIndex, (adjVec.get i).toList.map (fun ef => (ef.face, ef.bits.toNat)) = adjacent.get i)
    (hadjSub : ∀ i : EdgeIndex, ∀ ef ∈ (adjVec.get i).toList, ef ∈ poolEnc.toList)
    (hadjLen : ∀ i : EdgeIndex, (adjVec.get i).size ≤ 151)
    (bnd : UInt64) (s : Complex) (is : List EdgeIndex) (best : Option (Nat × EdgeIndex))
    (hbest : ∀ len e, best = some (len, e) →
      len = ((adjacent.get e).filter (canUse s (spent s))).length) :
    let dm := debtMaskU64 bnd (seenU64 s) (spentU64 s)
    let row := fun i : EdgeIndex => (adjacent.get i).filter (canUse s (spent s))
    let rem := is.filter fun i => (dm &&& edgeBit i) != 0
    match findBestDebtAux adjVec (usedMask s) (spentU64 s) dm is best with
    | none => best = none ∧ rem = []
    | some (len, e) =>
      len = (row e).length ∧
      match best with
      | none =>
        match rem with
        | [] => False
        | r :: rs => row e = shortest row (row r) (row r).length rs
      | some (_, e0) =>
        row e = shortest row (row e0) (row e0).length rem := by
  induction is generalizing best with
  | nil =>
    dsimp only [findBestDebtAux, List.filter_nil]
    cases best with
    | none => exact ⟨rfl, rfl⟩
    | some p =>
      obtain ⟨len, e⟩ := p
      exact ⟨hbest len e rfl, rfl⟩
  | cons i is ih =>
    dsimp only [findBestDebtAux]
    rw [List.filter_cons]
    cases best with
    | none =>
      cases hdm : (debtMaskU64 bnd (seenU64 s) (spentU64 s) &&& edgeBit i) != 0 with
      | true =>
        simp only [ite_true]
        have hc : countCanUse (adjVec.get i) (usedMask s) (spentU64 s) 152 =
            ((adjacent.get i).filter (canUse s (spent s))).length := by
          rw [countCanUse_eq, adj_filter_len adjVec hadjMap hadjSub]
          have hle : ((adjVec.get i).toList.filter (canUseFast (usedMask s) (spentU64 s))).length ≤ 151 := by
            exact (List.length_filter_le _ _).trans (by simpa using hadjLen i)
          rw [adj_filter_len adjVec hadjMap hadjSub] at hle
          omega
        rw [hc]
        have hih := ih (some (((adjacent.get i).filter (canUse s (spent s))).length, i))
          (fun _ _ h => by cases h; rfl)
        dsimp only at hih ⊢
        cases hf : findBestDebtAux adjVec (usedMask s) (spentU64 s) (debtMaskU64 bnd (seenU64 s) (spentU64 s)) is
            (some (((adjacent.get i).filter (canUse s (spent s))).length, i)) with
        | none => rw [hf] at hih; exact absurd hih.1 (by simp)
        | some q => rw [hf] at hih; exact hih
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hih := ih none (fun _ _ h => by cases h)
        dsimp only at hih ⊢
        cases hf : findBestDebtAux adjVec (usedMask s) (spentU64 s) (debtMaskU64 bnd (seenU64 s) (spentU64 s)) is none with
        | none => rw [hf] at hih; exact ⟨trivial, hih.2⟩
        | some q => rw [hf] at hih; exact hih
    | some p =>
      obtain ⟨len, e0⟩ := p
      have hlen0 : len = ((adjacent.get e0).filter (canUse s (spent s))).length := hbest len e0 rfl
      cases len with
      | zero =>
        refine ⟨hlen0, ?_⟩
        cases hdm : (debtMaskU64 bnd (seenU64 s) (spentU64 s) &&& edgeBit i) != 0 <;>
          simp only [ite_true, Bool.false_eq_true, ite_false]
        · cases hrem : is.filter (fun i => (debtMaskU64 bnd (seenU64 s) (spentU64 s) &&& edgeBit i) != 0) with
          | nil => rfl
          | cons r rs => simp [shortest, ← hlen0]
        · simp [shortest, ← hlen0]
      | succ len' =>
        cases hdm : (debtMaskU64 bnd (seenU64 s) (spentU64 s) &&& edgeBit i) != 0 with
        | true =>
          simp only [ite_true]
          have hrowi : countCanUse (adjVec.get i) (usedMask s) (spentU64 s) (len' + 1) =
              min (len' + 1) ((adjacent.get i).filter (canUse s (spent s))).length := by
            rw [countCanUse_eq, adj_filter_len adjVec hadjMap hadjSub]
          by_cases hlt : ((adjacent.get i).filter (canUse s (spent s))).length < len' + 1
          · have hc : countCanUse (adjVec.get i) (usedMask s) (spentU64 s) (len' + 1) =
                ((adjacent.get i).filter (canUse s (spent s))).length := by rw [hrowi]; omega
            simp only [hc, ite_eq_left hlt]
            have hih := ih (some (((adjacent.get i).filter (canUse s (spent s))).length, i))
              (fun _ _ h => by cases h; rfl)
            dsimp only at hih ⊢
            cases hf : findBestDebtAux adjVec (usedMask s) (spentU64 s) (debtMaskU64 bnd (seenU64 s) (spentU64 s)) is
                (some (((adjacent.get i).filter (canUse s (spent s))).length, i)) with
            | none => rw [hf] at hih; exact absurd hih.1 (by simp)
            | some q =>
              rw [hf] at hih
              refine ⟨hih.1, ?_⟩
              rw [shortest, ← hlen0, ite_eq_right (Nat.succ_ne_zero len'), ite_eq_left hlt]
              exact hih.2
          · have hc : ¬ countCanUse (adjVec.get i) (usedMask s) (spentU64 s) (len' + 1) < len' + 1 := by
              rw [hrowi]; omega
            simp only [ite_eq_right hc]
            have hih := ih (some (len' + 1, e0)) (fun _ _ h => by cases h; exact hlen0)
            dsimp only at hih ⊢
            cases hf : findBestDebtAux adjVec (usedMask s) (spentU64 s) (debtMaskU64 bnd (seenU64 s) (spentU64 s)) is
                (some (len' + 1, e0)) with
            | none => rw [hf] at hih; exact absurd hih.1 (by simp)
            | some q =>
              rw [hf] at hih
              refine ⟨hih.1, ?_⟩
              rw [shortest, ← hlen0, ite_eq_right (Nat.succ_ne_zero len'), ite_eq_right hlt, hlen0]
              exact hih.2
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          exact ih (some (len' + 1, e0)) (fun _ _ h => by cases h; exact hlen0)

private theorem findBestDebt_spec (adjVec : Vector (Array EncFace) 63)
    (hadjMap : ∀ i : EdgeIndex, (adjVec.get i).toList.map (fun ef => (ef.face, ef.bits.toNat)) = adjacent.get i)
    (hadjSub : ∀ i : EdgeIndex, ∀ ef ∈ (adjVec.get i).toList, ef ∈ poolEnc.toList)
    (hadjLen : ∀ i : EdgeIndex, (adjVec.get i).size ≤ 151)
    (bnd : UInt64) (hbnd : bnd.toNat = boundaryBits) (s : Complex) :
    match findBestDebt adjVec bnd (usedMask s) (seenU64 s) (spentU64 s) with
    | none => debts (seen s) (spent s) = []
    | some (len, e) =>
      len = ((adjacent.get e).filter (canUse s (spent s))).length ∧
      match debts (seen s) (spent s) with
      | [] => False
      | r :: rs =>
        let row := fun i : EdgeIndex => (adjacent.get i).filter (canUse s (spent s))
        row e = shortest row (row r) (row r).length rs := by
  have hdebts : debts (seen s) (spent s) =
      (List.finRange 63).filter fun i =>
        (debtMaskU64 bnd (seenU64 s) (spentU64 s) &&& edgeBit i) != 0 := by
    unfold debts
    apply List.filter_congr
    intro i _
    exact (debtMask_bit bnd hbnd s i).symm
  have hbd := findBestDebtAux_eq adjVec hadjMap hadjSub hadjLen bnd s (List.finRange 63) none
    (fun _ _ h => by cases h)
  dsimp only at hbd
  unfold findBestDebt
  rw [hdebts]
  cases hres : findBestDebtAux adjVec (usedMask s) (spentU64 s)
      (debtMaskU64 bnd (seenU64 s) (spentU64 s)) (List.finRange 63) none with
  | none => rw [hres] at hbd; exact hbd.2
  | some p => rw [hres] at hbd; exact hbd

def allCanUseAux (arr : Array EncFace) (used : Nat) (fill : UInt64) (f : EncFace → Bool) :
    Nat → Bool
  | 0 => true
  | n + 1 =>
    let idx := arr.size - (n + 1)
    if h : idx < arr.size then
      let ef := arr[idx]
      (if canUseFast used fill ef then f ef else true) && allCanUseAux arr used fill f n
    else true

def allCanUse (arr : Array EncFace) (used : Nat) (fill : UInt64) (f : EncFace → Bool) : Bool :=
  allCanUseAux arr used fill f arr.size

private theorem allCanUseAux_eq (arr : Array EncFace) (used : Nat) (fill : UInt64)
    (f : EncFace → Bool) (n : Nat) (hn : n ≤ arr.size) :
    allCanUseAux arr used fill f n =
      ((arr.toList.drop (arr.size - n)).filter (canUseFast used fill)).all f := by
  induction n with
  | zero =>
    have hdrop0 : arr.toList.drop arr.size = [] := by
      rw [show arr.size = arr.toList.length from rfl, List.drop_length]
    simp [allCanUseAux, hdrop0]
  | succ n ih =>
    have hlt : arr.size - (n + 1) < arr.size := by omega
    have hdrop : arr.toList.drop (arr.size - (n + 1)) =
        arr[arr.size - (n + 1)] :: arr.toList.drop (arr.size - n) := by
      have hlen : arr.size - (n + 1) < arr.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hlen]
      have heq : arr.size - (n + 1) + 1 = arr.size - n := by omega
      simp [heq]
    simp only [allCanUseAux, dite_eq_left hlt, hdrop, List.filter_cons, ih (by omega)]
    cases canUseFast used fill arr[arr.size - (n + 1)] <;> simp

private theorem allCanUse_eq (arr : Array EncFace) (used : Nat) (fill : UInt64) (f : EncFace → Bool) :
    allCanUse arr used fill f = (arr.toList.filter (canUseFast used fill)).all f := by
  unfold allCanUse
  simpa using allCanUseAux_eq arr used fill f arr.size le_rfl

private theorem required_imp_fastLeaf (bnd : UInt64) (hbnd : bnd.toNat = boundaryBits)
    (s : Complex) (hreq : required s) :
    (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s).card = 26 ∧
    (seenU64 s &&& bnd) = bnd ∧
    (seenU64 s &&& spentU64 s) = seenU64 s := by
  refine ⟨hreq.2.2.1, ?_, ?_⟩
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, seenU64_toNat, hbnd]
    rw [Nat.and_comm]
    exact (subset_iff (indices DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.boundary) (indices (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s))).mpr
      fun i hi => decide_eq_true (hreq.2.2.2.1 (of_decide_eq_true hi))
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, seenU64_toNat, spentU64_toNat]
    exact (subset_iff (indices (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s)) (exceeds s)).mpr
      fun i hi => decide_eq_true (hreq.2.2.2.2.1 (edgeAt i) (of_decide_eq_true hi)).ge

def checkFast (poolArr : Array EncFace) (adjVec : Vector (Array EncFace) 63) (bnd : UInt64)
    (base : Complex) (added : List Face) (used : Nat) (sCard skelCard : Nat)
    (vis fill : UInt64) : ℕ → Bool
  | 0 =>
    if skelCard != 26 || (vis &&& bnd) != bnd || (vis &&& fill) != vis then true
    else
      let s := added.foldl (fun acc f => insert f acc) base
      !decide (required s) || located s
  | k + 1 =>
    if 26 < skelCard then true
    else
      let (fc, head) := scanForced poolArr used vis
      if 14 < sCard + fc then true
      else
        let step := fun ef : EncFace =>
          checkFast poolArr adjVec bnd base (ef.face :: added) (used ||| (1 <<< ef.id)) (sCard + 1)
            (skelCard + newEdges vis ef) (vis ||| ef.bits)
            (fill ||| (ef.bits &&& (vis ||| bnd))) k
        match head with
        | some ef => if (ef.bits &&& fill) == 0 then step ef else true
        | none =>
          match findBestDebt adjVec bnd used vis fill with
          | none => allCanUse poolArr used fill step
          | some (0, _) => true
          | some (_, e) => allCanUse (adjVec.get e) used fill step

private theorem foldl_insert_cons (base : Complex) (f : Face) (added : List Face) :
    (f :: added).foldl (fun acc g => insert g acc) base =
      insert f (added.foldl (fun acc g => insert g acc) base) := by
  induction added generalizing base with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [Finset.insert_comm g f base]
    exact ih (insert g base)

private theorem list_all_congr {α : Type _} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem step_all_eq (arr : Array EncFace) (lst : List FaceMask)
    (hmap : arr.toList.map (fun ef => (ef.face, ef.bits.toNat)) = lst)
    (hsub : ∀ ef ∈ arr.toList, ef ∈ poolEnc.toList)
    (s : Complex) (fFast : EncFace → Bool) (fPacked : FaceMask → Bool)
    (hf : ∀ ef ∈ arr.toList, ef.face ∉ s → fFast ef = fPacked (ef.face, ef.bits.toNat)) :
    allCanUse arr (usedMask s) (spentU64 s) fFast =
      (lst.filter (canUse s (spent s))).all fPacked := by
  rw [allCanUse_eq, ← hmap, List.filter_map, List.all_map]
  have hfilt : arr.toList.filter (canUseFast (usedMask s) (spentU64 s)) =
      arr.toList.filter (canUse s (spent s) ∘ fun ef => (ef.face, ef.bits.toNat)) := by
    apply List.filter_congr
    intro ef hef
    exact canUseFast_eq s (hsub ef hef)
  rw [← hfilt]
  apply list_all_congr
  intro ef hef
  have hefArr : ef ∈ arr.toList := (List.mem_filter.mp hef).1
  have hefPool := hsub ef hefArr
  have hcan := (List.mem_filter.mp hef).2
  have hfresh : ef.face ∉ s := by
    unfold canUseFast at hcan
    have hnot := (Bool.and_eq_true_iff.mp hcan).2
    rw [usedMask_testBit s hefPool, Bool.not_eq_true', decide_eq_false_iff_not] at hnot
    exact hnot
  exact hf ef hefArr hfresh

attribute [local irreducible] DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.triples DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.boundary seen spent boundaryBits shape
  scanForced findBestDebt allCanUse usedMask seenU64 spentU64 newEdges debtMaskU64

private theorem checkFast_succ_eq (poolArr : Array EncFace) (adjVec : Vector (Array EncFace) 63) (bnd : UInt64)
    (hmapPool : poolArr.toList.map (fun ef => (ef.face, ef.bits.toNat)) = poolShapes)
    (hsubPool : ∀ ef ∈ poolArr.toList, ef ∈ poolEnc.toList)
    (hadjMap : ∀ i : EdgeIndex, (adjVec.get i).toList.map (fun ef => (ef.face, ef.bits.toNat)) = adjacent.get i)
    (hadjSub : ∀ i : EdgeIndex, ∀ ef ∈ (adjVec.get i).toList, ef ∈ poolEnc.toList)
    (hadjLen : ∀ i : EdgeIndex, (adjVec.get i).size ≤ 151)
    (hbnd : bnd.toNat = boundaryBits)
    (s : Complex) (fastStep : EncFace → Bool) (packedStep : FaceMask → Bool)
    (hstep_eq : ∀ ef ∈ poolEnc.toList, ef.face ∉ s → fastStep ef = packedStep (ef.face, ef.bits.toNat)) :
    (if 26 < (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s).card then true
     else
       let (fc, head) := scanForced poolArr (usedMask s) (seenU64 s)
       if 14 < s.card + fc then true
       else
         match head with
         | some ef => if (ef.bits &&& spentU64 s) == 0 then fastStep ef else true
         | none =>
           match findBestDebt adjVec bnd (usedMask s) (seenU64 s) (spentU64 s) with
           | none => allCanUse poolArr (usedMask s) (spentU64 s) fastStep
           | some (0, _) => true
           | some (_, e) => allCanUse (adjVec.get e) (usedMask s) (spentU64 s) fastStep) =
      (!decide ((DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s).card ≤ 26 ∧
          s.card + ((forcedMasks s (seen s)).map Prod.fst).toFinset.card ≤ 14) ||
        (branchingFast s (seen s) (spent s) (forcedMasks s (seen s))).all packedStep) := by
  dsimp only
  set res := scanForced poolArr (usedMask s) (seenU64 s)
  obtain ⟨hfc, hhead, hmemHead⟩ := scanForced_spec poolArr hmapPool hsubPool s
  change res.1 = _ at hfc
  change res.2.map _ = _ at hhead
  change ∀ ef, res.2 = some ef → _ at hmemHead
  by_cases hskel : 26 < (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s).card
  · rw [ite_eq_left hskel]
    have hbad : ¬ ((DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s).card ≤ 26 ∧
        s.card + ((forcedMasks s (seen s)).map Prod.fst).toFinset.card ≤ 14) := by omega
    simp only [decide_eq_false hbad, Bool.not_false, Bool.true_or]
  · rw [ite_eq_right hskel]
    by_cases hcard : 14 < s.card + res.1
    · rw [ite_eq_left hcard]
      have hbad : ¬ ((DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s).card ≤ 26 ∧
          s.card + ((forcedMasks s (seen s)).map Prod.fst).toFinset.card ≤ 14) := by omega
      simp only [decide_eq_false hbad, Bool.not_false, Bool.true_or]
    · rw [ite_eq_right hcard]
      have hgood : (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s).card ≤ 26 ∧
          s.card + ((forcedMasks s (seen s)).map Prod.fst).toFinset.card ≤ 14 := by omega
      simp only [decide_eq_true hgood, Bool.not_true, Bool.false_or]
      cases h2 : res.2 with
      | some ef =>
        have hef : ef ∈ poolEnc.toList := hmemHead ef h2
        have hfhead : (forcedMasks s (seen s)).head? = some (ef.face, ef.bits.toNat) := by
          rw [← hhead, h2]; rfl
        have hmemForced : (ef.face, ef.bits.toNat) ∈ forcedMasks s (seen s) :=
          List.mem_of_mem_head? hfhead
        have hfresh : ef.face ∉ s := by
          have hf := (List.mem_filter.mp hmemForced).2
          exact of_decide_eq_true (Bool.and_eq_true_iff.mp hf).2
        unfold branchingFast
        rw [hfhead]
        dsimp only
        have hcan : canUse s (spent s) (ef.face, ef.bits.toNat) = ((ef.bits &&& spentU64 s) == 0) := by
          rw [← canUseFast_eq s hef]
          unfold canUseFast
          rw [usedMask_testBit s hef, decide_eq_false hfresh, Bool.not_false, Bool.and_true]
        rw [hcan]
        cases hc : (ef.bits &&& spentU64 s) == 0 with
        | false => simp only [Bool.false_eq_true, ite_false, List.all_nil]
        | true =>
          simp only [ite_true, List.all_cons, List.all_nil, Bool.and_true]
          exact hstep_eq ef hef hfresh
      | none =>
        have hfhead : (forcedMasks s (seen s)).head? = none := by rw [← hhead, h2]; rfl
        unfold branchingFast
        rw [hfhead]
        dsimp only
        have hbd := findBestDebt_spec adjVec hadjMap hadjSub hadjLen bnd hbnd s
        cases hres : findBestDebt adjVec bnd (usedMask s) (seenU64 s) (spentU64 s) with
        | none =>
          rw [hres] at hbd
          rw [hbd]
          change allCanUse poolArr (usedMask s) (spentU64 s) fastStep =
            (availableMasks s (spent s)).all packedStep
          exact step_all_eq poolArr poolShapes hmapPool hsubPool s fastStep packedStep
            (fun ef hef => hstep_eq ef (hsubPool ef hef))
        | some p =>
          obtain ⟨len, e⟩ := p
          rw [hres] at hbd
          cases hrem : debts (seen s) (spent s) with
          | nil => rw [hrem] at hbd; exact False.elim hbd.2
          | cons r rs =>
            rw [hrem] at hbd
            have hshort := hbd.2
            dsimp only at hshort ⊢
            rw [← hshort]
            cases len with
            | zero =>
              have hnil : (adjacent.get e).filter (canUse s (spent s)) = [] :=
                List.length_eq_zero_iff.mp hbd.1.symm
              rw [hnil]; rfl
            | succ len' =>
              change allCanUse (adjVec.get e) (usedMask s) (spentU64 s) fastStep =
                ((adjacent.get e).filter (canUse s (spent s))).all packedStep
              exact step_all_eq (adjVec.get e) (adjacent.get e) (hadjMap e) (hadjSub e)
                s fastStep packedStep (fun ef hef => hstep_eq ef (hadjSub e ef hef))

theorem checkFast_eq_checkPacked (poolArr : Array EncFace) (adjVec : Vector (Array EncFace) 63) (bnd : UInt64)
    (hmapPool : poolArr.toList.map (fun ef => (ef.face, ef.bits.toNat)) = poolShapes)
    (hsubPool : ∀ ef ∈ poolArr.toList, ef ∈ poolEnc.toList)
    (hadjMap : ∀ i : EdgeIndex, (adjVec.get i).toList.map (fun ef => (ef.face, ef.bits.toNat)) = adjacent.get i)
    (hadjSub : ∀ i : EdgeIndex, ∀ ef ∈ (adjVec.get i).toList, ef ∈ poolEnc.toList)
    (hadjLen : ∀ i : EdgeIndex, (adjVec.get i).size ≤ 151)
    (hbnd : bnd.toNat = boundaryBits)
    (base : Complex) (added : List Face) (k : ℕ) :
    let s := added.foldl (fun acc f => insert f acc) base
    checkFast poolArr adjVec bnd base added (usedMask s) s.card (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s).card (seenU64 s) (spentU64 s) k =
      checkPacked s (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s) (seen s) (spent s) k := by
  induction k generalizing added with
  | zero =>
    dsimp only [checkFast, checkPacked]
    set s := added.foldl (fun acc f => insert f acc) base
    by_cases hfail : ((DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s).card != 26 || (seenU64 s &&& bnd) != bnd ||
        (seenU64 s &&& spentU64 s) != seenU64 s) = true
    · rw [ite_eq_left hfail]
      have hnreq : ¬ required s := by
        intro hreq
        obtain ⟨h1, h2, h3⟩ := required_imp_fastLeaf bnd hbnd s hreq
        simp only [h1, h2, h3, bne_self_eq_false, Bool.or_self, Bool.false_eq_true] at hfail
      simp only [decide_eq_false hnreq, Bool.not_false, Bool.true_or]
    · rw [ite_eq_right hfail]
  | succ k ih =>
    dsimp only [checkFast, checkPacked]
    set s := added.foldl (fun acc f => insert f acc) base
    refine checkFast_succ_eq poolArr adjVec bnd hmapPool hsubPool hadjMap hadjSub hadjLen hbnd s _ _ ?_
    intro ef hef hfresh
    have hs' : (ef.face :: added).foldl (fun acc g => insert g acc) base = insert ef.face s :=
      foldl_insert_cons base ef.face added
    have hsp : spentU64 s ||| (ef.bits &&& (seenU64 s ||| bnd)) = spentU64 (insert ef.face s) := by
      rw [UInt64.toNat_inj.mp (hbnd.trans boundaryU64_toNat.symm)]
      exact advance_spentU64 s hef hfresh
    have hih := ih (ef.face :: added)
    dsimp only at hih
    rw [hs', Finset.card_insert_of_notMem hfresh, ← advance_skelCard s hef,
      ← advance_usedMask s hef, ← advance_seenU64 s hef, ← hsp] at hih
    rw [hih, advance_skeleton, (poolEnc_wf ef hef).2.2.1, advance_seen, advance_spent s ef.face hfresh]

end FastEngine

end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Packed
