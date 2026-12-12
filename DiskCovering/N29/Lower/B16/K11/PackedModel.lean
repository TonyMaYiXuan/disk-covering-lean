module

public import DiskCovering.N29.Lower.B16.K11.AnchorWindowKernel
public import DiskCovering.Exact.Certificate.FastBitset64
meta import DiskCovering.N29.Lower.B16.K11.AnchorWindowKernel
meta import DiskCovering.Exact.Certificate.FastBitset64

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Packed
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (two)
open Geometry.Basic (length)

open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open DiskCovering.Exact.Certificate.FastBitset64

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

abbrev EdgeIndex := Fin 67
abbrev FaceIndex := Fin 176
abbrev PoseIndex := Fin 44
abbrev TemplateIndex := Fin 2574

def edgeAt (i : EdgeIndex) : Face := two[i.val]?.getD ∅
def faceAt (i : FaceIndex) : Face := pool[i.val]?.getD ∅

theorem edgeOrder : (List.finRange 67).map edgeAt = two := by native_decide
theorem faceOrder : (List.finRange 176).map faceAt = pool := by native_decide
theorem pool_nodup : pool.Nodup := by native_decide
theorem two_nodup : two.Nodup := by native_decide
theorem edgeTwo : ∀ i : EdgeIndex, (edgeAt i).card = 2 := by native_decide
theorem pool_has_edges :
    let twoSet := two.toFinset
    pool.all (fun f => decide (f.powersetCard 2 ⊆ twoSet)) = true := by native_decide

structure F64 where
  idx : FaceIndex
  word : Nat
  bit : UInt64
  notBit : UInt64
  edges0 : UInt64
  edges1 : UInt64
  e0 : EdgeIndex
  e1 : EdgeIndex
  e2 : EdgeIndex
  e0hi : Bool
  e1hi : Bool
  e2hi : Bool
  e0b : UInt64
  e1b : UInt64
  e2b : UInt64
  d11 : Nat
  d12 : Nat

def edgeMask2 (f : Face) : UInt64 × UInt64 :=
  (List.finRange 67).foldl (fun (m0, m1) e =>
    if decide (edgeAt e ⊆ f) then
      if e.val < 64 then (m0 ||| ((1 : UInt64) <<< e.val.toUInt64), m1)
      else (m0, m1 ||| ((1 : UInt64) <<< (e.val - 64).toUInt64))
    else (m0, m1)) (0, 0)

def edgeList (f : Face) : List EdgeIndex :=
  (List.finRange 67).filter fun j => decide (edgeAt j ∈ f.powersetCard 2)

def mkF64 (i : FaceIndex) : F64 :=
  let f := faceAt i
  let es := edgeList f
  let e0 := es[0]?.getD ⟨0, by decide⟩
  let e1 := es[1]?.getD ⟨0, by decide⟩
  let e2 := es[2]?.getD ⟨0, by decide⟩
  let b : UInt64 := (1 : UInt64) <<< (i.val % 64).toUInt64
  let (em0, em1) := edgeMask2 f
  { idx := i
    word := i.val / 64
    bit := b
    notBit := ~~~ b
    edges0 := em0
    edges1 := em1
    e0 := e0
    e1 := e1
    e2 := e2
    e0hi := decide (64 ≤ e0.val)
    e1hi := decide (64 ≤ e1.val)
    e2hi := decide (64 ≤ e2.val)
    e0b := (1 : UInt64) <<< (e0.val % 64).toUInt64
    e1b := (1 : UInt64) <<< (e1.val % 64).toUInt64
    e2b := (1 : UInt64) <<< (e2.val % 64).toUInt64
    d11 := if (⟨11, by decide⟩ : Site) ∈ f then 1 else 0
    d12 := if (⟨12, by decide⟩ : Site) ∈ f then 1 else 0 }

def pool64 : Vector F64 176 := Vector.ofFn mkF64

def adj64 : Vector (List F64) 67 :=
  Vector.ofFn fun e : EdgeIndex =>
    let hi := decide (64 ≤ e.val)
    let b : UInt64 := (1 : UInt64) <<< (e.val % 64).toUInt64
    (List.finRange 176).filterMap fun i =>
      let p := pool64.get i
      if (((if hi then p.edges1 else p.edges0) &&& b) != 0) then some p else none

def adjM0 : Vector UInt64 67 := Vector.ofFn fun e : EdgeIndex =>
  (adj64.get e).foldl (fun m p => if p.word == 0 then m ||| p.bit else m) 0
def adjM1 : Vector UInt64 67 := Vector.ofFn fun e : EdgeIndex =>
  (adj64.get e).foldl (fun m p => if p.word == 1 then m ||| p.bit else m) 0
def adjM2 : Vector UInt64 67 := Vector.ofFn fun e : EdgeIndex =>
  (adj64.get e).foldl (fun m p => if p.word == 2 then m ||| p.bit else m) 0

def notAdjM0 : Vector UInt64 67 := Vector.ofFn fun e => ~~~ (adjM0.get e)
def notAdjM1 : Vector UInt64 67 := Vector.ofFn fun e => ~~~ (adjM1.get e)
def notAdjM2 : Vector UInt64 67 := Vector.ofFn fun e => ~~~ (adjM2.get e)

def bnd0 : UInt64 :=
  (List.finRange 64).foldl (fun m e =>
    if decide (edgeAt ⟨e.val, by omega⟩ ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary) then
      m ||| ((1 : UInt64) <<< e.val.toUInt64)
    else m) 0

def traceEdgeList (i : Fin 11) : List Nat → List Face
  | [] => []
  | k :: ks => ({shellSite i, shellSite (slot i k)} : Face) :: traceEdgeList (slot i k) ks

def cutMask64 (i : Fin 11) (ks : List Nat) : UInt64 :=
  let es := traceEdgeList i ks
  (List.finRange 64).foldl (fun m e =>
    if decide (edgeAt ⟨e.val, by omega⟩ ∈ es) then
      m ||| ((1 : UInt64) <<< e.val.toUInt64)
    else m) 0

def rawCutMasks : List UInt64 :=
  (List.finRange 11).flatMap fun i => cuts.map fun ks => cutMask64 i ks

def uniqueCutMasks : List UInt64 := rawCutMasks.eraseDups

def cutsByEdge : Vector (List UInt64) 67 :=
  Vector.ofFn fun e : EdgeIndex =>
    if e.val < 64 then
      let b : UInt64 := (1 : UInt64) <<< e.val.toUInt64
      uniqueCutMasks.filter fun m => (m &&& b) != 0
    else []

def pow2Table : Vector Nat 286 := Vector.ofFn fun r : Fin 286 => 2 ^ (285 - r.val)

def fastRankMap : Array Nat :=
  let triplesBits : List Nat :=
    (List.finRange 13).flatMap fun a =>
      (List.finRange 13).flatMap fun b =>
        if a < b then
          ((List.finRange 13).filter fun c => decide (b < c)).map fun c =>
            (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val)
        else []
  triplesBits.zipIdx.foldl (fun a row => a.setIfInBounds row.1 row.2) (Array.replicate 8192 286)

def faceTriples : Vector (Site × Site × Site) 176 :=
  Vector.ofFn fun i : FaceIndex =>
    let f := faceAt i
    let vs := (List.finRange 13).filter fun v => decide (v ∈ f)
    (vs[0]?.getD ⟨0, by decide⟩, vs[1]?.getD ⟨0, by decide⟩, vs[2]?.getD ⟨0, by decide⟩)

def poseRanks : Vector (Vector Nat 176) 44 :=
  Vector.ofFn fun p : PoseIndex =>
    let ip := inv (pos p)
    Vector.ofFn fun i : FaceIndex =>
      let (a, b, c) := faceTriples.get i
      let a' := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.permute ip a
      let b' := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.permute ip b
      let c' := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.permute ip c
      fastRankMap[(1 <<< a'.val) ||| (1 <<< b'.val) ||| (1 <<< c'.val)]?.getD 286

def posePows : Vector (Vector Nat 176) 44 :=
  Vector.ofFn fun p : PoseIndex =>
    Vector.ofFn fun i : FaceIndex =>
      let r := (poseRanks.get p).get i
      if h : r < 286 then pow2Table.get ⟨r, h⟩ else 0

def fastKeys : Array Nat :=
  DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.codes.map fun w =>
    (List.range 13).foldl (fun acc i =>
      let r := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.numberAt w i
      acc + (if h : r < 286 then pow2Table.get ⟨r, h⟩ else 0)) 0

def fastSeek (target : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | n + 1, lo, hi =>
    if lo ≥ hi then none else
      let j := (lo + hi) / 2
      let m := fastKeys[j]?.getD 0
      if m == target then some j
      else if target < m then fastSeek target n (j + 1) hi
      else fastSeek target n lo j

-- Precomputed table specifications (verified once here by native_decide)

theorem bnd0_spec :
    ∀ e : Fin 64, bit64 bnd0 e.val = decide (edgeAt ⟨e.val, by omega⟩ ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary) := by
  native_decide

theorem bnd_all_low :
    ∀ e : EdgeIndex, 64 ≤ e.val → edgeAt e ∉ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary := by
  native_decide

theorem pool64_fields :
    ∀ i : FaceIndex,
      (pool64.get i).idx = i ∧
      (pool64.get i).word = i.val / 64 ∧
      (pool64.get i).bit = (1 : UInt64) <<< (i.val % 64).toUInt64 ∧
      (pool64.get i).notBit = ~~~ ((1 : UInt64) <<< (i.val % 64).toUInt64) ∧
      (pool64.get i).e0hi = decide (64 ≤ (pool64.get i).e0.val) ∧
      (pool64.get i).e1hi = decide (64 ≤ (pool64.get i).e1.val) ∧
      (pool64.get i).e2hi = decide (64 ≤ (pool64.get i).e2.val) ∧
      (pool64.get i).e0b = (1 : UInt64) <<< ((pool64.get i).e0.val % 64).toUInt64 ∧
      (pool64.get i).e1b = (1 : UInt64) <<< ((pool64.get i).e1.val % 64).toUInt64 ∧
      (pool64.get i).e2b = (1 : UInt64) <<< ((pool64.get i).e2.val % 64).toUInt64 := by
  native_decide

theorem f64_edges_spec :
    ∀ (i : FaceIndex) (e : EdgeIndex),
      bit2 (pool64.get i).edges0 (pool64.get i).edges1 e.val = decide (edgeAt e ⊆ faceAt i) := by
  native_decide

theorem f64_edges1_hi :
    ∀ (i : FaceIndex) (k : Fin 64), 3 ≤ k.val → bit64 (pool64.get i).edges1 k.val = false := by
  native_decide

theorem adjM_spec :
    ∀ (e : EdgeIndex) (i : FaceIndex),
      bit3 (adjM0.get e) (adjM1.get e) (adjM2.get e) i.val = decide (edgeAt e ⊆ faceAt i) := by
  native_decide

theorem mask_notAdj :
    ∀ (e : EdgeIndex) (i : FaceIndex),
      bit3 (notAdjM0.get e) (notAdjM1.get e) (notAdjM2.get e) i.val = !decide (edgeAt e ⊆ faceAt i) := by
  native_decide

theorem adj64_mem_spec :
    ∀ (e : EdgeIndex) (i : FaceIndex),
      ((adj64.get e).any fun p => decide (p.idx = i)) = decide (edgeAt e ⊆ faceAt i) := by
  native_decide

private theorem vector_get_ofFn {n : Nat} {α : Type*} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  exact Vector.getElem_ofFn i.isLt

theorem adj64_all_pool (e : EdgeIndex) :
    ∀ q ∈ adj64.get e, q = pool64.get q.idx := by
  intro q hq
  simp only [adj64, vector_get_ofFn, List.mem_filterMap] at hq
  obtain ⟨i, _, hi⟩ := hq
  by_cases hcond : (((if decide (64 ≤ e.val) then (pool64.get i).edges1 else (pool64.get i).edges0) &&&
      (1 : UInt64) <<< (e.val % 64).toUInt64) != 0) = true
  · simp only [hcond, ↓reduceIte, Option.some.injEq] at hi
    subst hi
    exact (congrArg pool64.get (pool64_fields i).1).symm
  · simp only [hcond, ↓reduceIte, reduceCtorEq] at hi

theorem entries_three_edges :
    (List.finRange 176).all (fun i =>
      let p := pool64.get i
      let f := faceAt i
      decide (f.powersetCard 2 = {edgeAt p.e0, edgeAt p.e1, edgeAt p.e2} ∧
        edgeAt p.e0 ≠ edgeAt p.e1 ∧ edgeAt p.e0 ≠ edgeAt p.e2 ∧ edgeAt p.e1 ≠ edgeAt p.e2)) = true := by
  native_decide

theorem f64_deg_spec :
    ∀ i : FaceIndex,
      (pool64.get i).d11 = (if (⟨11, by decide⟩ : Site) ∈ faceAt i then 1 else 0) ∧
      (pool64.get i).d12 = (if (⟨12, by decide⟩ : Site) ∈ faceAt i then 1 else 0) := by
  native_decide

theorem cutMask_spec :
    (List.finRange 11).all (fun i =>
      cuts.all (fun ks =>
        let m := cutMask64 i ks
        let es := traceEdgeList i ks
        (List.finRange 64).all fun e =>
          bit64 m e.val == decide (edgeAt ⟨e.val, by omega⟩ ∈ es))) = true := by
  native_decide

theorem traceEdgeList_in_low :
    (List.finRange 11).all (fun i =>
      cuts.all (fun ks =>
        (traceEdgeList i ks).all fun e =>
          (List.finRange 64).any fun k => decide (edgeAt ⟨k.val, by omega⟩ = e))) = true := by
  native_decide

theorem cutsByEdge_mem (e : EdgeIndex) (m : UInt64) (hm : m ∈ cutsByEdge.get e) :
    ∃ (i : Fin 11), ∃ ks ∈ cuts, cutMask64 i ks = m := by
  simp only [cutsByEdge, vector_get_ofFn] at hm
  by_cases he : e.val < 64
  · simp only [he, ↓reduceIte, List.mem_filter] at hm
    have hraw : m ∈ rawCutMasks := List.mem_eraseDups.mp hm.1
    unfold rawCutMasks at hraw
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hraw
    obtain ⟨ks, hks, heq⟩ := List.mem_map.mp hi
    exact ⟨i, ks, hks, heq⟩
  · simp [he] at hm

theorem cutsByEdge_complete (i : Fin 11) {ks : List Nat} (hks : ks ∈ cuts) (k : Fin 64)
    (hb : bit64 (cutMask64 i ks) k.val = true) :
    cutMask64 i ks ∈ cutsByEdge.get ⟨k.val, by omega⟩ := by
  simp only [cutsByEdge, vector_get_ofFn, k.isLt, ↓reduceIte, List.mem_filter]
  refine ⟨?_, ?_⟩
  · apply List.mem_eraseDups.mpr
    unfold rawCutMasks
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨ks, hks, rfl⟩⟩
  · have hne : ((cutMask64 i ks &&& ((1 : UInt64) <<< k.val.toUInt64)) != 0) = bit64 (cutMask64 i ks) k.val := by
      cases hbit : bit64 (cutMask64 i ks) k.val with
      | false =>
        have hz : cutMask64 i ks &&& ((1 : UInt64) <<< k.val.toUInt64) = 0 := by
          rw [ui64_disjoint_iff]
          intro j hj; rw [bit64_one_shiftLeft k.isLt j.isLt]
          by_cases he : k.val = j.val
          · rw [← he] at hj; rw [hbit] at hj; contradiction
          · simp [he]
        simp [hz]
      | true =>
        have hnz : cutMask64 i ks &&& ((1 : UInt64) <<< k.val.toUInt64) ≠ 0 := by
          intro hz
          have := (ui64_eq_zero_iff _).mp hz k
          rw [bit64_and _ _ k.isLt, bit64_one_shiftLeft k.isLt k.isLt, hbit] at this; simp at this
        simp [bne, hnz]
    rw [hne, hb]

theorem triples_len_nodup :
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.triples.length = 286 ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.triples.Nodup := by native_decide

theorem codes_size_eq : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.codes.size = 2574 := by native_decide

theorem codes_valid :
    (List.finRange 2574).all (fun j =>
      let w := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.codes[j.val]?.getD 0
      let rs := (List.range 13).map fun i => DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.numberAt w i
      decide (rs.Nodup) && rs.all fun r => decide (r < 286)) = true := by
  native_decide

theorem fastKeys_size_eq : fastKeys.size = 2574 := by native_decide

theorem fastKeys_eq_keys :
    ∀ j : TemplateIndex, fastKeys[j.val]?.getD 0 = keys[j.val]?.getD 0 := by
  native_decide

theorem fastKeys_formula :
    ∀ j : TemplateIndex,
      fastKeys[j.val]?.getD 0 =
        (List.range 13).foldl (fun acc i => acc + 2 ^ (285 - DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.numberAt (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.codes[j.val]?.getD 0) i)) 0 := by
  native_decide

theorem pose_table_spec :
    ∀ (p : PoseIndex) (i : FaceIndex),
      let r := (poseRanks.get p).get i
      r < 286 ∧
      (posePows.get p).get i = 2 ^ (285 - r) ∧
      (tables.get p)[bitFace (faceAt i)]?.getD 0 = (posePows.get p).get i ∧
      (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.triples[r]?.getD ∅).map (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.embedding (pos p)) = faceAt i := by
  native_decide

attribute [local irreducible] two pool pool64 adj64 adjM0 adjM1 adjM2 notAdjM0 notAdjM1 notAdjM2
  bnd0 cutsByEdge uniqueCutMasks rawCutMasks pow2Table fastRankMap faceTriples poseRanks posePows
  fastKeys keys tables DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.codes DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.triples

-- Index & incidence helpers

theorem edgeAt_exists {e : Face} (h : e ∈ two) : ∃ i : EdgeIndex, edgeAt i = e := by
  rw [← edgeOrder] at h
  obtain ⟨i, _, eq⟩ := List.mem_map.mp h
  exact ⟨i, eq⟩

theorem edgeAt_inj {i j : EdgeIndex} (h : edgeAt i = edgeAt j) : i = j := by
  have nd : ((List.finRange 67).map edgeAt).Nodup := edgeOrder.symm ▸ two_nodup
  exact (List.nodup_map_iff_inj_on (List.nodup_finRange 67)).mp nd
    i (List.mem_finRange _) j (List.mem_finRange _) h

theorem faceAt_mem (i : FaceIndex) : faceAt i ∈ pool :=
  faceOrder ▸ List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩

theorem faceAt_inj {i j : FaceIndex} (h : faceAt i = faceAt j) : i = j := by
  have nd : ((List.finRange 176).map faceAt).Nodup := faceOrder.symm ▸ pool_nodup
  exact (List.nodup_map_iff_inj_on (List.nodup_finRange 176)).mp nd
    i (List.mem_finRange _) j (List.mem_finRange _) h

theorem pool_edge {f e : Face} (hf : f ∈ pool) (he : e ∈ f.powersetCard 2) : e ∈ two :=
  List.mem_toFinset.mp (of_decide_eq_true (List.all_eq_true.mp pool_has_edges f hf) he)

-- Pure functional helpers for 3-word UInt64 masks

@[inline] def isBit3 (w0 w1 w2 : UInt64) (p : F64) : Bool :=
  let w := if p.word == 0 then w0 else if p.word == 1 then w1 else w2
  (w &&& p.bit) != 0

@[inline] def setBit3 (w0 w1 w2 : UInt64) (p : F64) : UInt64 × UInt64 × UInt64 :=
  if p.word == 0 then (w0 ||| p.bit, w1, w2)
  else if p.word == 1 then (w0, w1 ||| p.bit, w2)
  else (w0, w1, w2 ||| p.bit)

@[inline] def clrBit3 (w0 w1 w2 : UInt64) (p : F64) : UInt64 × UInt64 × UInt64 :=
  if p.word == 0 then (w0 &&& p.notBit, w1, w2)
  else if p.word == 1 then (w0, w1 &&& p.notBit, w2)
  else (w0, w1, w2 &&& p.notBit)

theorem and_shift_bne_zero (w : UInt64) {k : Nat} (hk : k < 64) :
    ((w &&& ((1 : UInt64) <<< k.toUInt64)) != 0) = bit64 w k := by
  cases hb : bit64 w k with
  | false =>
    have hz : w &&& ((1 : UInt64) <<< k.toUInt64) = 0 := by
      rw [ui64_disjoint_iff]
      intro j hj; rw [bit64_one_shiftLeft hk j.isLt]
      by_cases he : k = j.val
      · rw [← he] at hj; rw [hb] at hj; contradiction
      · simp [he]
    simp [hz]
  | true =>
    have hne : w &&& ((1 : UInt64) <<< k.toUInt64) ≠ 0 := by
      intro hz
      have := (ui64_eq_zero_iff _).mp hz ⟨k, hk⟩
      rw [bit64_and _ _ hk, bit64_one_shiftLeft hk hk, hb] at this; simp at this
    simp [bne, hne]

theorem isBit3_eq (w0 w1 w2 : UInt64) (i : FaceIndex) :
    isBit3 w0 w1 w2 (pool64.get i) = bit3 w0 w1 w2 i.val := by
  obtain ⟨_, hword, hbit, _, _, _, _, _, _, _⟩ := pool64_fields i
  unfold isBit3 bit3
  rw [hword, hbit]
  by_cases h0 : i.val < 64
  · have hw : i.val / 64 = 0 := by omega
    have hm : i.val % 64 = i.val := Nat.mod_eq_of_lt h0
    simp only [h0, hw, hm, beq_self_eq_true, ↓reduceIte]
    exact and_shift_bne_zero w0 h0
  · by_cases h1 : i.val < 128
    · have hw : i.val / 64 = 1 := by omega
      have hm : i.val % 64 = i.val - 64 := by omega
      have hlt : i.val - 64 < 64 := by omega
      simp only [h0, h1, hw, hm, show (1 == 0) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte]
      exact and_shift_bne_zero w1 hlt
    · have hw : i.val / 64 = 2 := by omega
      have hm : i.val % 64 = i.val - 128 := by omega
      have hlt : i.val - 128 < 64 := by omega
      simp only [h0, h1, hw, hm, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      exact and_shift_bne_zero w2 hlt

theorem bit3_setBit3 (w0 w1 w2 : UInt64) (j i : FaceIndex) :
    let r := setBit3 w0 w1 w2 (pool64.get j)
    bit3 r.1 r.2.1 r.2.2 i.val = (bit3 w0 w1 w2 i.val || decide (i = j)) := by
  obtain ⟨_, hword, hbit, _, _, _, _, _, _, _⟩ := pool64_fields j
  dsimp only
  unfold setBit3 bit3
  rw [hword, hbit]
  by_cases hj0 : j.val < 64
  · have hw : j.val / 64 = 0 := by omega
    have hm : j.val % 64 = j.val := Nat.mod_eq_of_lt hj0
    simp only [hw, hm, beq_self_eq_true, ↓reduceIte]
    by_cases hi0 : i.val < 64
    · simp only [hi0, ↓reduceIte, bit64_or _ _ hi0, bit64_one_shiftLeft hj0 hi0]
      congr 1; apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff, eq_comm]
    · have hne : i ≠ j := fun h => hi0 (h ▸ hj0)
      by_cases hi1 : i.val < 128 <;> simp [hi0, hi1, hne]
  · by_cases hj1 : j.val < 128
    · have hw : j.val / 64 = 1 := by omega
      have hm : j.val % 64 = j.val - 64 := by omega
      have hjlt : j.val - 64 < 64 := by omega
      simp only [hw, hm, show (1 == 0) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hi0 : i.val < 64
      · have hne : i ≠ j := fun h => hj0 (h ▸ hi0)
        simp [hi0, hne]
      · by_cases hi1 : i.val < 128
        · have hilt : i.val - 64 < 64 := by omega
          simp only [hi0, hi1, ↓reduceIte, bit64_or _ _ hilt, bit64_one_shiftLeft hjlt hilt]
          congr 1; apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]; omega
        · have hne : i ≠ j := fun h => hi1 (h ▸ hj1)
          simp [hi0, hi1, hne]
    · have hw : j.val / 64 = 2 := by omega
      have hm : j.val % 64 = j.val - 128 := by omega
      have hjlt : j.val - 128 < 64 := by omega
      simp only [hw, hm, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hi0 : i.val < 64
      · have hne : i ≠ j := fun h => hj0 (h ▸ hi0)
        simp [hi0, hne]
      · by_cases hi1 : i.val < 128
        · have hne : i ≠ j := fun h => hj1 (h ▸ hi1)
          simp [hi0, hi1, hne]
        · have hilt : i.val - 128 < 64 := by omega
          simp only [hi0, hi1, ↓reduceIte, bit64_or _ _ hilt, bit64_one_shiftLeft hjlt hilt]
          congr 1; apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]; omega

theorem bit3_clrBit3 (w0 w1 w2 : UInt64) (j i : FaceIndex) :
    let r := clrBit3 w0 w1 w2 (pool64.get j)
    bit3 r.1 r.2.1 r.2.2 i.val = (bit3 w0 w1 w2 i.val && decide (i ≠ j)) := by
  obtain ⟨_, hword, _, hnot, _, _, _, _, _, _⟩ := pool64_fields j
  dsimp only
  unfold clrBit3 bit3
  rw [hword, hnot]
  by_cases hj0 : j.val < 64
  · have hw : j.val / 64 = 0 := by omega
    have hm : j.val % 64 = j.val := Nat.mod_eq_of_lt hj0
    simp only [hw, hm, beq_self_eq_true, ↓reduceIte]
    by_cases hi0 : i.val < 64
    · simp only [hi0, ↓reduceIte, bit64_and _ _ hi0, bit64_complement _ hi0,
        bit64_one_shiftLeft hj0 hi0]
      congr 1; apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, ne_eq, Fin.ext_iff]
      exact ne_comm
    · have hne : i ≠ j := fun h => hi0 (h ▸ hj0)
      by_cases hi1 : i.val < 128 <;> simp [hi0, hi1, hne]
  · by_cases hj1 : j.val < 128
    · have hw : j.val / 64 = 1 := by omega
      have hm : j.val % 64 = j.val - 64 := by omega
      have hjlt : j.val - 64 < 64 := by omega
      simp only [hw, hm, show (1 == 0) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hi0 : i.val < 64
      · have hne : i ≠ j := fun h => hj0 (h ▸ hi0)
        simp [hi0, hne]
      · by_cases hi1 : i.val < 128
        · have hilt : i.val - 64 < 64 := by omega
          simp only [hi0, hi1, ↓reduceIte, bit64_and _ _ hilt, bit64_complement _ hilt,
            bit64_one_shiftLeft hjlt hilt]
          congr 1; apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]; omega
        · have hne : i ≠ j := fun h => hi1 (h ▸ hj1)
          simp [hi0, hi1, hne]
    · have hw : j.val / 64 = 2 := by omega
      have hm : j.val % 64 = j.val - 128 := by omega
      have hjlt : j.val - 128 < 64 := by omega
      simp only [hw, hm, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hi0 : i.val < 64
      · have hne : i ≠ j := fun h => hj0 (h ▸ hi0)
        simp [hi0, hne]
      · by_cases hi1 : i.val < 128
        · have hne : i ≠ j := fun h => hj1 (h ▸ hi1)
          simp [hi0, hi1, hne]
        · have hilt : i.val - 128 < 64 := by omega
          simp only [hi0, hi1, ↓reduceIte, bit64_and _ _ hilt, bit64_complement _ hilt,
            bit64_one_shiftLeft hjlt hilt]
          congr 1; apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]; omega

theorem setBit3_hi (w0 w1 w2 : UInt64) (j : FaceIndex)
    (hhi : ∀ k : Fin 64, 176 ≤ 128 + k.val → bit64 w2 k.val = false) :
    ∀ k : Fin 64, 176 ≤ 128 + k.val → bit64 (setBit3 w0 w1 w2 (pool64.get j)).2.2 k.val = false := by
  intro k hk
  obtain ⟨_, hword, hbit, _, _, _, _, _, _, _⟩ := pool64_fields j
  unfold setBit3
  rw [hword, hbit]
  by_cases hw0 : j.val / 64 = 0
  · simp [hw0, hhi k hk]
  · by_cases hw1 : j.val / 64 = 1
    · simp [hw1, hhi k hk]
    · have hjlt : j.val % 64 < 64 := Nat.mod_lt _ (by decide)
      have hne : j.val % 64 ≠ k.val := by have := j.isLt; omega
      simp only [hw0, hw1, beq_iff_eq, ↓reduceIte, bit64_or _ _ k.isLt, hhi k hk, Bool.false_or,
        bit64_one_shiftLeft hjlt k.isLt, decide_eq_false hne]

theorem clrBit3_hi (w0 w1 w2 : UInt64) (j : FaceIndex)
    (hhi : ∀ k : Fin 64, 176 ≤ 128 + k.val → bit64 w2 k.val = false) :
    ∀ k : Fin 64, 176 ≤ 128 + k.val → bit64 (clrBit3 w0 w1 w2 (pool64.get j)).2.2 k.val = false := by
  intro k hk
  obtain ⟨_, hword, _, _, _, _, _, _, _, _⟩ := pool64_fields j
  unfold clrBit3
  rw [hword]
  by_cases hw0 : j.val / 64 = 0
  · simp [hw0, hhi k hk]
  · by_cases hw1 : j.val / 64 = 1
    · simp [hw1, hhi k hk]
    · simp [hw0, hw1, bit64_and _ _ k.isLt, hhi k hk]

theorem bit3_and (x0 x1 x2 y0 y1 y2 : UInt64) (i : FaceIndex) :
    bit3 (x0 &&& y0) (x1 &&& y1) (x2 &&& y2) i.val =
      (bit3 x0 x1 x2 i.val && bit3 y0 y1 y2 i.val) := by
  unfold bit3
  by_cases h0 : i.val < 64
  · simp only [h0, ↓reduceIte, bit64_and _ _ h0]
  · by_cases h1 : i.val < 128
    · simp only [h0, h1, ↓reduceIte, bit64_and _ _ (show i.val - 64 < 64 by omega)]
    · simp only [h0, h1, ↓reduceIte, bit64_and _ _ (show i.val - 128 < 64 by omega)]

theorem bit2_or (x0 x1 y0 y1 : UInt64) {e : Nat} (he : e < 128) :
    bit2 (x0 ||| y0) (x1 ||| y1) e = (bit2 x0 x1 e || bit2 y0 y1 e) := by
  unfold bit2
  by_cases h0 : e < 64
  · simp only [h0, ↓reduceIte, bit64_or _ _ h0]
  · simp only [h0, ↓reduceIte, bit64_or _ _ (show e - 64 < 64 by omega)]

theorem bit2_and (x0 x1 y0 y1 : UInt64) {e : Nat} (he : e < 128) :
    bit2 (x0 &&& y0) (x1 &&& y1) e = (bit2 x0 x1 e && bit2 y0 y1 e) := by
  unfold bit2
  by_cases h0 : e < 64
  · simp only [h0, ↓reduceIte, bit64_and _ _ h0]
  · simp only [h0, ↓reduceIte, bit64_and _ _ (show e - 64 < 64 by omega)]

-- Cut mask soundness bridge

private theorem edgeTrace_iff_mem (es : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex) (i : Fin 11) (ks : List Nat) :
    edgeTrace es i ks = true ↔ ∀ e ∈ traceEdgeList i ks, e ∈ es := by
  induction ks generalizing i with
  | nil => simp [edgeTrace, traceEdgeList]
  | cons k ks ih =>
    simp only [edgeTrace, traceEdgeList, Bool.and_eq_true, decide_eq_true_eq,
      List.mem_cons, forall_eq_or_imp, ih]

theorem edgeTrace_iff_cutMask {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} {vis0 : UInt64}
    (hVis0 : ∀ k : Fin 64, bit64 vis0 k.val = decide (edgeAt ⟨k.val, by omega⟩ ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s))
    (i : Fin 11) {ks : List Nat} (hks : ks ∈ cuts) :
    edgeTrace (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) i ks = true ↔ (cutMask64 i ks &&& vis0 = cutMask64 i ks) := by
  rw [edgeTrace_iff_mem, ui64_subset_iff]
  have hcm : ∀ k : Fin 64, bit64 (cutMask64 i ks) k.val =
      decide (edgeAt ⟨k.val, by omega⟩ ∈ traceEdgeList i ks) := by
    intro k
    have h1 := List.all_eq_true.mp cutMask_spec i (List.mem_finRange _)
    have h2 := List.all_eq_true.mp h1 ks hks
    have h3 := List.all_eq_true.mp h2 k (List.mem_finRange _)
    exact eq_of_beq h3
  have hlow : ∀ e ∈ traceEdgeList i ks, ∃ k : Fin 64, edgeAt ⟨k.val, by omega⟩ = e := by
    intro e he
    have h1 := List.all_eq_true.mp traceEdgeList_in_low i (List.mem_finRange _)
    have h2 := List.all_eq_true.mp h1 ks hks
    have h3 := List.all_eq_true.mp h2 e he
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h3
    exact ⟨k, of_decide_eq_true hk⟩
  constructor
  · intro hall k hbk
    rw [hcm k, decide_eq_true_eq] at hbk
    rw [hVis0 k, decide_eq_true_eq]
    exact hall _ hbk
  · intro hsub e he
    obtain ⟨k, rfl⟩ := hlow e he
    have hbk : bit64 (cutMask64 i ks) k.val = true := by rw [hcm k]; exact decide_eq_true he
    have hv := hsub k hbk
    rw [hVis0 k, decide_eq_true_eq] at hv
    exact hv

-- Fast leaf verification via min-rank filtering + binary-expansion theorem

def leafBestPair (idxs : List FaceIndex) : Nat × Nat :=
  (List.finRange 44).foldl (fun (bestMin, bestKey) p =>
    let rArr := poseRanks.get p
    let mn := idxs.foldl (fun m i => min m (rArr.get i)) 286
    if mn ≤ bestMin then
      let pArr := posePows.get p
      let key := idxs.foldl (fun acc i => acc + pArr.get i) 0
      if bestKey < key then (mn, key) else (bestMin, bestKey)
    else (bestMin, bestKey)) (286, 0)

def checkSeekRes : Option Nat → Bool
  | none => false
  | some j => decide (j < 2574)

def leafCheck (idxs : List FaceIndex) : Bool :=
  checkSeekRes (fastSeek (leafBestPair idxs).2 13 0 2574)

private theorem fastSeek_eq_seek (target n lo hi : Nat) (hhi : hi ≤ 2574) :
    fastSeek target n lo hi = seek target n lo hi := by
  induction n generalizing lo hi with
  | zero => rfl
  | succ k ih =>
    unfold fastSeek seek
    by_cases hge : lo ≥ hi
    · simp [hge]
    · simp only [hge, ↓reduceIte]
      have hmid : (lo + hi) / 2 < 2574 := by omega
      have hkey : fastKeys[(lo + hi) / 2]?.getD 0 = keys[(lo + hi) / 2]?.getD 0 :=
        fastKeys_eq_keys ⟨(lo + hi) / 2, hmid⟩
      rw [hkey]
      by_cases heq : keys[(lo + hi) / 2]?.getD 0 = target
      · simp [heq]
      · have hbeq : (keys[(lo + hi) / 2]?.getD 0 == target) = false := by simp [heq]
        simp only [hbeq, heq, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : target < keys[(lo + hi) / 2]?.getD 0
        · simp only [hlt, ↓reduceIte]
          exact ih ((lo + hi) / 2 + 1) hi hhi
        · simp only [hlt, ↓reduceIte]
          exact ih lo ((lo + hi) / 2) (by omega)

private theorem fastSeek_sound (target n lo hi j : Nat) (hhi : hi ≤ 2574)
    (h : fastSeek target n lo hi = some j) :
    j < 2574 ∧ fastKeys[j]?.getD 0 = target := by
  induction n generalizing lo hi with
  | zero => simp [fastSeek] at h
  | succ k ih =>
    unfold fastSeek at h
    by_cases hge : lo ≥ hi
    · simp [hge] at h
    · simp only [hge, ↓reduceIte] at h
      have hmid : (lo + hi) / 2 < 2574 := by omega
      by_cases heq : fastKeys[(lo + hi) / 2]?.getD 0 = target
      · simp only [heq, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨hmid, heq⟩
      · have hbeq : (fastKeys[(lo + hi) / 2]?.getD 0 == target) = false := by simp [heq]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlt : target < fastKeys[(lo + hi) / 2]?.getD 0
        · simp only [hlt, ↓reduceIte] at h
          exact ih _ _ hhi h
        · simp only [hlt, ↓reduceIte] at h
          exact ih _ _ (by omega) h

private theorem foldl_add_eq_sum {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (g : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + g x) init = init + ∑ x ∈ l.toFinset, g x := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha, htn⟩ := List.nodup_cons.mp hnd
    rw [List.foldl_cons, ih htn, List.toFinset_cons, Finset.sum_insert (by simpa using ha)]
    omega

private theorem foldl_min_spec (l : List FaceIndex) (g : FaceIndex → Nat) (init : Nat) :
    l.foldl (fun m i => min m (g i)) init ≤ init ∧
    (∀ i ∈ l, l.foldl (fun m i => min m (g i)) init ≤ g i) ∧
    (l.foldl (fun m i => min m (g i)) init = init ∨
      ∃ i ∈ l, l.foldl (fun m i => min m (g i)) init = g i) := by
  induction l generalizing init with
  | nil => exact ⟨le_refl _, fun _ h => by simp at h, Or.inl rfl⟩
  | cons a t ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (min init (g a))
    refine ⟨h1.trans (Nat.min_le_left _ _), ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | ht
      · exact h1.trans (Nat.min_le_right _ _)
      · exact h2 i ht
    · rcases h3 with hmin | ⟨i, hi, heq⟩
      · by_cases hle : init ≤ g a
        · exact Or.inl (hmin.trans (Nat.min_eq_left hle))
        · exact Or.inr ⟨a, by simp, hmin.trans (Nat.min_eq_right (Nat.le_of_not_ge hle))⟩
      · exact Or.inr ⟨i, List.mem_cons_of_mem _ hi, heq⟩

private theorem fingerprint_eq_foldl {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} {idxs : List FaceIndex}
    (hnd : idxs.Nodup) (hset : (idxs.map faceAt).toFinset = s) (p : PoseIndex) :
    idxs.foldl (fun acc i => acc + (posePows.get p).get i) 0 = fingerprint s (tables.get p) := by
  rw [foldl_add_eq_sum idxs hnd _ 0, Nat.zero_add]
  have himg : idxs.toFinset.image faceAt = s := by
    rw [← hset]; ext x; simp
  rw [← himg, fingerprint, Finset.sum_image (fun a _ b _ h => faceAt_inj h)]
  apply Finset.sum_congr rfl
  intro i _
  exact (pose_table_spec p i).2.2.1.symm

private theorem poseRank_inj (p : PoseIndex) {i j : FaceIndex}
    (h : (poseRanks.get p).get i = (poseRanks.get p).get j) : i = j := by
  have hi := (pose_table_spec p i).2.2.2
  have hj := (pose_table_spec p j).2.2.2
  rw [h] at hi
  exact faceAt_inj (hi.symm.trans hj)

private theorem leafBestPair_eq {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} {idxs : List FaceIndex}
    (hnd : idxs.Nodup) (hset : (idxs.map faceAt).toFinset = s) :
    (leafBestPair idxs).2 = (canonical s).1 := by
  suffices h : ∀ (ps : List PoseIndex) (bm bk : Nat) (bp : PoseIndex),
      (bk = 0 → bm = 286) →
      (0 < bk → bm < 286 ∧ 2 ^ (285 - bm) ≤ bk) →
      (ps.foldl (fun (bestMin, bestKey) p =>
        let rArr := poseRanks.get p
        let mn := idxs.foldl (fun m i => min m (rArr.get i)) 286
        if mn ≤ bestMin then
          let pArr := posePows.get p
          let key := idxs.foldl (fun acc i => acc + pArr.get i) 0
          if bestKey < key then (mn, key) else (bestMin, bestKey)
        else (bestMin, bestKey)) (bm, bk)).2 =
      (ps.foldl (fun pair p =>
        let key := fingerprint s (tables.get p)
        if pair.1 < key then (key, p) else pair) (bk, bp)).1 by
    exact h (List.finRange 44) 286 0 0 (fun _ => rfl) (fun h0 => by omega)
  intro ps
  induction ps with
  | nil => intro _ _ _ _ _; rfl
  | cons p rest ih =>
    intro bm bk bp hz hpos
    simp only [List.foldl_cons]
    have hkey : idxs.foldl (fun acc i => acc + (posePows.get p).get i) 0 =
        fingerprint s (tables.get p) := fingerprint_eq_foldl hnd hset p
    set mn := idxs.foldl (fun m i => min m ((poseRanks.get p).get i)) 286 with hmn_def
    obtain ⟨hmn_le, hmn_all, hmn_ex⟩ := foldl_min_spec idxs (fun i => (poseRanks.get p).get i) 286
    rw [← hmn_def] at hmn_le hmn_all hmn_ex
    by_cases hle : mn ≤ bm
    · rw [ite_eq_left hle, hkey]
      by_cases hlt : bk < fingerprint s (tables.get p)
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        apply ih mn (fingerprint s (tables.get p)) p
        · intro h0; omega
        · intro h0
          rcases hmn_ex with heq | ⟨i₀, hi₀, heq⟩
          · exfalso
            cases idxs with
            | nil => rw [← hkey] at h0; simp at h0
            | cons a _ =>
              have ha := hmn_all a (by simp)
              have hr := (pose_table_spec p a).1
              omega
          · have hr := (pose_table_spec p i₀).1
            refine ⟨by omega, ?_⟩
            rw [← hkey, foldl_add_eq_sum idxs hnd _ 0, Nat.zero_add]
            have hmem : i₀ ∈ idxs.toFinset := List.mem_toFinset.mpr hi₀
            have hpow : (posePows.get p).get i₀ = 2 ^ (285 - mn) := by
              rw [heq]; exact (pose_table_spec p i₀).2.1
            rw [← hpow]
            exact Finset.single_le_sum (f := fun i => (posePows.get p).get i)
              (fun _ _ => Nat.zero_le _) hmem
      · rw [ite_eq_right hlt, ite_eq_right hlt]
        exact ih bm bk bp hz hpos
    · rw [ite_eq_right hle]
      have hbk_pos : 0 < bk := by
        by_contra h0
        have : bk = 0 := by omega
        have := hz this
        omega
      obtain ⟨hbm_lt, hpow_le⟩ := hpos hbk_pos
      have hfp_lt : fingerprint s (tables.get p) < 2 ^ (285 - bm) := by
        rw [← hkey, foldl_add_eq_sum idxs hnd _ 0, Nat.zero_add]
        let S : Finset Nat := idxs.toFinset.image (fun i => 285 - (poseRanks.get p).get i)
        have hsum : (∑ i ∈ idxs.toFinset, (posePows.get p).get i) = ∑ k ∈ S, 2 ^ k := by
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro i _
            exact (pose_table_spec p i).2.1
          · intro a _ b _ heq
            dsimp only at heq
            have ha := (pose_table_spec p a).1
            have hb := (pose_table_spec p b).1
            exact poseRank_inj p (by omega)
        rw [hsum]
        apply sum_pow2_lt S
        intro k hk
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
        have hmi := hmn_all i (List.mem_toFinset.mp hi)
        have hri := (pose_table_spec p i).1
        omega
      have hnot : ¬(bk < fingerprint s (tables.get p)) := by omega
      rw [ite_eq_right hnot]
      exact ih bm bk bp hz hpos

set_option exponentiation.threshold 512 in
private theorem template_moved_of_fingerprint {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} {idxs : List FaceIndex}
    (hnd : idxs.Nodup) (hset : (idxs.map faceAt).toFinset = s)
    (p : PoseIndex) (j : TemplateIndex)
    (hfp : fingerprint s (tables.get p) = fastKeys[j.val]?.getD 0) :
    (template j.val).image (fun f : Face => f.map (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.embedding (pos p))) = s := by
  let w := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.codes[j.val]?.getD 0
  have hvalid := List.all_eq_true.mp codes_valid j (List.mem_finRange _)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
  obtain ⟨hnd_rs, hlt_rs⟩ := hvalid
  have hrank_lt (k : Nat) (hk : k ∈ List.range 13) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.numberAt w k < 286 :=
    hlt_rs (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.numberAt w k) (List.mem_map.mpr ⟨k, hk, rfl⟩)
  have hrank_inj : Set.InjOn (fun k => DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.numberAt w k) (List.range 13).toFinset := by
    intro a ha b hb heq
    exact (List.nodup_map_iff_inj_on List.nodup_range).mp hnd_rs
      a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) heq
  let S_s : Finset Nat := idxs.toFinset.image (fun i => 285 - (poseRanks.get p).get i)
  let S_t : Finset Nat := (List.range 13).toFinset.image (fun k => 285 - DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.numberAt w k)
  have hsum_s : fingerprint s (tables.get p) = ∑ m ∈ S_s, 2 ^ m := by
    rw [← fingerprint_eq_foldl hnd hset p, foldl_add_eq_sum idxs hnd _ 0, Nat.zero_add]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i _; exact (pose_table_spec p i).2.1
    · intro a _ b _ heq
      dsimp only at heq
      have ha := (pose_table_spec p a).1
      have hb := (pose_table_spec p b).1
      exact poseRank_inj p (by omega)
  have hsum_t : fastKeys[j.val]?.getD 0 = ∑ m ∈ S_t, 2 ^ m := by
    rw [fastKeys_formula j, foldl_add_eq_sum (List.range 13) List.nodup_range _ 0, Nat.zero_add]
    rw [Finset.sum_image]
    intro a ha b hb heq
    dsimp only at heq
    have ha_lt := hrank_lt a (List.mem_toFinset.mp ha)
    have hb_lt := hrank_lt b (List.mem_toFinset.mp hb)
    exact hrank_inj ha hb (show DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.numberAt w a = DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.numberAt w b by omega)
  have hS_eq : S_s = S_t := by
    ext m
    have htb := congrArg (fun x => x.testBit m) (hsum_s.symm.trans (hfp.trans hsum_t))
    rw [testBit_sum_pow2, testBit_sum_pow2] at htb
    exact decide_eq_decide.mp htb
  ext f
  simp only [template, DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.unpack, Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨g, ⟨k, hk, rfl⟩, rfl⟩
    have hkr : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.numberAt w k < 286 := hrank_lt k hk
    have hmem_t : 285 - DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.numberAt w k ∈ S_t :=
      Finset.mem_image.mpr ⟨k, List.mem_toFinset.mpr hk, rfl⟩
    rw [← hS_eq] at hmem_t
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem_t
    have hri := (pose_table_spec p i).1
    have hrank_eq : (poseRanks.get p).get i = DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.numberAt w k := by omega
    have hmap := (pose_table_spec p i).2.2.2
    rw [hrank_eq] at hmap
    rw [hmap, ← hset, List.mem_toFinset]
    exact List.mem_map.mpr ⟨i, List.mem_toFinset.mp hi, rfl⟩
  · intro hf
    rw [← hset, List.mem_toFinset] at hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    have hri := (pose_table_spec p i).1
    have hmem_s : 285 - (poseRanks.get p).get i ∈ S_s :=
      Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr hi, rfl⟩
    rw [hS_eq] at hmem_s
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hmem_s
    have hkr := hrank_lt k (List.mem_toFinset.mp hk)
    have hrank_eq : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.numberAt w k = (poseRanks.get p).get i := by omega
    refine ⟨DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.triples[DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.numberAt w k]?.getD ∅, ⟨k, List.mem_toFinset.mp hk, rfl⟩, ?_⟩
    rw [hrank_eq]
    exact (pose_table_spec p i).2.2.2

private theorem canonical_fst_eq (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex) :
    (canonical s).1 = fingerprint s (tables.get (canonical s).2) ∨ (canonical s).1 = 0 := by
  suffices h : ∀ (ps : List PoseIndex) (acc : Nat × PoseIndex),
      (acc.1 = fingerprint s (tables.get acc.2) ∨ acc.1 = 0) →
      let r := ps.foldl (fun pair i =>
        let key := fingerprint s (tables.get i)
        if pair.1 < key then (key, i) else pair) acc
      r.1 = fingerprint s (tables.get r.2) ∨ r.1 = 0 by
    exact h (List.finRange 44) (0, 0) (Or.inr rfl)
  intro ps
  induction ps with
  | nil => intro acc hacc; exact hacc
  | cons p rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    by_cases hlt : acc.1 < fingerprint s (tables.get p)
    · rw [ite_eq_left hlt]
      exact ih _ (Or.inl rfl)
    · rw [ite_eq_right hlt]
      exact ih _ hacc

attribute [local irreducible] fastSeek seek

private theorem leafCheck_sound_aux (n : Nat) {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} {idxs : List FaceIndex}
    (hnd : idxs.Nodup) (hset : (idxs.map faceAt).toFinset = s) (hne : idxs ≠ [])
    (hok : checkSeekRes (fastSeek (leafBestPair idxs).2 n 0 2574) = true) :
    verifyCandidate s (let pick := canonical s; (seek pick.1 n 0 2574).map (fun j => (j, pos pick.2))) = true := by
  rw [leafBestPair_eq hnd hset] at hok
  dsimp only
  cases hfind : fastSeek (canonical s).1 n 0 2574 with
  | none => rw [hfind] at hok; simp [checkSeekRes] at hok
  | some j =>
    rw [hfind] at hok
    have hj : j < 2574 := of_decide_eq_true hok
    have hseek_eq : seek (canonical s).1 n 0 2574 = some j := by
      rw [← fastSeek_eq_seek _ _ _ _ (le_refl _), hfind]
    have hcode := (fastSeek_sound (canonical s).1 n 0 2574 j (le_refl _) hfind).2
    have hpos : 0 < (canonical s).1 := by
      cases idxs with
      | nil => contradiction
      | cons a rest =>
        have hfp0 : 0 < fingerprint s (tables.get 0) := by
          rw [← fingerprint_eq_foldl hnd hset 0, foldl_add_eq_sum (a :: rest) hnd _ 0, Nat.zero_add]
          have hmem : a ∈ (a :: rest).toFinset := by simp
          have hpow := (pose_table_spec 0 a).2.1
          have hge := Finset.single_le_sum (f := fun i => (posePows.get 0).get i)
            (fun _ _ => Nat.zero_le _) hmem
          rw [hpow] at hge
          exact lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hge
        have hge0 : ∀ (ps : List PoseIndex) (acc : Nat × PoseIndex), acc.1 ≤
            (ps.foldl (fun pair i =>
              if pair.1 < fingerprint s (tables.get i) then (fingerprint s (tables.get i), i) else pair) acc).1 := by
          intro ps
          induction ps with
          | nil => intro acc; exact le_refl _
          | cons q qs ih =>
            intro acc; simp only [List.foldl_cons]
            by_cases hlt : acc.1 < fingerprint s (tables.get q)
            · rw [ite_eq_left hlt]; exact (Nat.le_of_lt hlt).trans (ih (fingerprint s (tables.get q), q))
            · rw [ite_eq_right hlt]; exact ih acc
        unfold canonical
        have hhead : List.finRange 44 = 0 :: (List.finRange 44).tail := by decide
        dsimp only
        rw [hhead, List.foldl_cons, ite_eq_left hfp0]
        exact lt_of_lt_of_le hfp0 (hge0 (List.finRange 44).tail (fingerprint s (tables.get 0), 0))
    have hfp_eq : fingerprint s (tables.get (canonical s).2) = fastKeys[j]?.getD 0 := by
      rcases canonical_fst_eq s with h1 | h0
      · exact h1.symm.trans hcode.symm
      · omega
    have hpos_eq := template_moved_of_fingerprint hnd hset (canonical s).2 ⟨j, hj⟩ hfp_eq
    simp only [hseek_eq, Option.map_some, verifyCandidate, hj, hpos_eq, and_self, decide_true]

theorem leafCheck_sound {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} {idxs : List FaceIndex}
    (hnd : idxs.Nodup) (hset : (idxs.map faceAt).toFinset = s) (hne : idxs ≠ [])
    (hok : leafCheck idxs = true) : located s = true :=
  leafCheck_sound_aux 13 hnd hset hne hok

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Packed
