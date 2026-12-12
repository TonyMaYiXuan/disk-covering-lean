module

public import DiskCovering.N29.Lower.B16.K10.HighData
public import DiskCovering.Exact.Certificate.FastBitset64
public import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.B16.K10.HighData
meta import DiskCovering.Exact.Certificate.FastBitset64
meta import DiskCovering.N29.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.RootThreePacked
open Geometry.Basic (length)

open DiskCovering.Exact.Certificate.FastBitset64

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

abbrev EdgeIndex := Fin 63
abbrev FaceIndex := Fin 151

def edgeAt (i : EdgeIndex) : Face := two[i.val]?.getD ∅
def faceAt (i : FaceIndex) : Face := pool[i.val]?.getD ∅

private theorem edgeOrder : (List.finRange 63).map edgeAt = two := by native_decide
private theorem faceOrder : (List.finRange 151).map faceAt = pool := by native_decide
private theorem pool_nodup : pool.Nodup := by native_decide
private theorem edgeTwo : ∀ i : EdgeIndex, (edgeAt i).card = 2 := by native_decide
private theorem pool_has_edges :
    let twoSet := two.toFinset
    pool.all (fun f => decide (f.powersetCard 2 ⊆ twoSet)) = true := by native_decide

structure F64 where
  idx : FaceIndex
  word : Nat
  bit : UInt64
  notBit : UInt64
  edges : UInt64
  e0 : EdgeIndex
  e1 : EdgeIndex
  e2 : EdgeIndex
  e0b : UInt64
  e1b : UInt64
  e2b : UInt64
  d10 : Nat
  d11 : Nat
  d12 : Nat

def edgeMask64 (f : Face) : UInt64 :=
  (List.finRange 63).foldl (fun m e =>
    if decide (edgeAt e ⊆ f) then m ||| ((1 : UInt64) <<< e.val.toUInt64) else m) 0

def edgeList (f : Face) : List EdgeIndex :=
  (List.finRange 63).filter fun j => decide (edgeAt j ∈ f.powersetCard 2)

def mkF64 (i : FaceIndex) : F64 :=
  let f := faceAt i
  let es := edgeList f
  let e0 := es[0]?.getD ⟨0, by decide⟩
  let e1 := es[1]?.getD ⟨0, by decide⟩
  let e2 := es[2]?.getD ⟨0, by decide⟩
  let b : UInt64 := (1 : UInt64) <<< (i.val % 64).toUInt64
  { idx := i
    word := i.val / 64
    bit := b
    notBit := ~~~ b
    edges := edgeMask64 f
    e0 := e0
    e1 := e1
    e2 := e2
    e0b := (1 : UInt64) <<< e0.val.toUInt64
    e1b := (1 : UInt64) <<< e1.val.toUInt64
    e2b := (1 : UInt64) <<< e2.val.toUInt64
    d10 := if (⟨10, by decide⟩ : Site) ∈ f then 1 else 0
    d11 := if (⟨11, by decide⟩ : Site) ∈ f then 1 else 0
    d12 := if (⟨12, by decide⟩ : Site) ∈ f then 1 else 0 }

def pool64 : Vector F64 151 := Vector.ofFn mkF64

def adj64 : Vector (List F64) 63 :=
  Vector.ofFn fun e : EdgeIndex =>
    let b : UInt64 := (1 : UInt64) <<< e.val.toUInt64
    (List.finRange 151).filterMap fun i =>
      let p := pool64.get i
      if (p.edges &&& b) != 0 then some p else none

def adjM0 : Vector UInt64 63 := Vector.ofFn fun e : EdgeIndex =>
  (adj64.get e).foldl (fun m p => if p.word == 0 then m ||| p.bit else m) 0
def adjM1 : Vector UInt64 63 := Vector.ofFn fun e : EdgeIndex =>
  (adj64.get e).foldl (fun m p => if p.word == 1 then m ||| p.bit else m) 0
def adjM2 : Vector UInt64 63 := Vector.ofFn fun e : EdgeIndex =>
  (adj64.get e).foldl (fun m p => if p.word == 2 then m ||| p.bit else m) 0

def notAdjM0 : Vector UInt64 63 := Vector.ofFn fun e => ~~~ (adjM0.get e)
def notAdjM1 : Vector UInt64 63 := Vector.ofFn fun e => ~~~ (adjM1.get e)
def notAdjM2 : Vector UInt64 63 := Vector.ofFn fun e => ~~~ (adjM2.get e)

def bnd64 : UInt64 :=
  (List.finRange 63).foldl (fun m e =>
    if decide (edgeAt e ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.boundary) then m ||| ((1 : UInt64) <<< e.val.toUInt64) else m) 0

def poseRanks : Vector (Vector Nat 151) 120 :=
  Vector.ofFn fun p : Pose =>
    Vector.ofFn fun i : FaceIndex =>
      let pow := (tables.get p)[mask (faceAt i)]?.getD 0
      if pow == 0 then 286 else 285 - pow.log2

def posePows : Vector (Vector Nat 151) 120 :=
  Vector.ofFn fun p : Pose =>
    Vector.ofFn fun i : FaceIndex =>
      (tables.get p)[mask (faceAt i)]?.getD 0

private theorem bnd64_spec :
    ∀ e : EdgeIndex, bit64 bnd64 e.val = decide (edgeAt e ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.boundary) := by native_decide

private theorem bnd64_hi : bit64 bnd64 63 = false := by native_decide

private theorem pool64_fields :
    ∀ i : FaceIndex,
      (pool64.get i).idx = i ∧
      (pool64.get i).word = i.val / 64 ∧
      (pool64.get i).bit = (1 : UInt64) <<< (i.val % 64).toUInt64 ∧
      (pool64.get i).notBit = ~~~ ((1 : UInt64) <<< (i.val % 64).toUInt64) ∧
      (pool64.get i).e0b = (1 : UInt64) <<< (pool64.get i).e0.val.toUInt64 ∧
      (pool64.get i).e1b = (1 : UInt64) <<< (pool64.get i).e1.val.toUInt64 ∧
      (pool64.get i).e2b = (1 : UInt64) <<< (pool64.get i).e2.val.toUInt64 := by
  native_decide

private theorem f64_edges_spec :
    ∀ (i : FaceIndex) (e : EdgeIndex),
      bit64 (pool64.get i).edges e.val = decide (edgeAt e ⊆ faceAt i) := by native_decide

private theorem f64_edges_hi : ∀ i : FaceIndex, bit64 (pool64.get i).edges 63 = false := by native_decide

private theorem adjM_spec :
    ∀ (e : EdgeIndex) (i : FaceIndex),
      bit3 (adjM0.get e) (adjM1.get e) (adjM2.get e) i.val = decide (edgeAt e ⊆ faceAt i) := by
  native_decide

private theorem mask_notAdj :
    ∀ (e : EdgeIndex) (i : FaceIndex),
      bit3 (notAdjM0.get e) (notAdjM1.get e) (notAdjM2.get e) i.val = !decide (edgeAt e ⊆ faceAt i) := by
  native_decide

private theorem adj64_mem_spec :
    ∀ (e : EdgeIndex) (i : FaceIndex),
      ((adj64.get e).any fun p => decide (p.idx = i)) = decide (edgeAt e ⊆ faceAt i) := by
  native_decide

private theorem vector_get_ofFn {n : Nat} {α : Type*} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  exact Vector.getElem_ofFn i.isLt

private theorem adj64_all_pool (e : EdgeIndex) :
    ∀ q ∈ adj64.get e, q = pool64.get q.idx := by
  intro q hq
  have hdef : adj64.get e = (List.finRange 151).filterMap fun i =>
      if ((pool64.get i).edges &&& ((1 : UInt64) <<< e.val.toUInt64)) != 0 then some (pool64.get i) else none := by
    simp only [adj64, vector_get_ofFn]
  rw [hdef, List.mem_filterMap] at hq
  obtain ⟨i, _, hi⟩ := hq
  cases hc : (((pool64.get i).edges &&& ((1 : UInt64) <<< e.val.toUInt64)) != 0)
  · rw [hc] at hi; cases hi
  · rw [hc] at hi; cases hi
    have hidx := (pool64_fields i).1
    conv_rhs => rw [hidx]

private theorem entries_three_edges :
    (List.finRange 151).all (fun i =>
      let p := pool64.get i
      let f := faceAt i
      decide (f.powersetCard 2 = {edgeAt p.e0, edgeAt p.e1, edgeAt p.e2} ∧
        edgeAt p.e0 ≠ edgeAt p.e1 ∧ edgeAt p.e0 ≠ edgeAt p.e2 ∧ edgeAt p.e1 ≠ edgeAt p.e2)) = true := by
  native_decide

private theorem f64_deg_spec :
    ∀ i : FaceIndex,
      (pool64.get i).d10 = (if (⟨10, by decide⟩ : Site) ∈ faceAt i then 1 else 0) ∧
      (pool64.get i).d11 = (if (⟨11, by decide⟩ : Site) ∈ faceAt i then 1 else 0) ∧
      (pool64.get i).d12 = (if (⟨12, by decide⟩ : Site) ∈ faceAt i then 1 else 0) := by
  native_decide

private theorem triples_len_nodup :
    DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.triples.length = 286 ∧ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.triples.Nodup := by native_decide

private theorem codes_bound :
    ∀ z : Id, (codes[z.val]?.getD 0).toNat >>> 286 = 0 := by native_decide

private theorem pose_table_spec :
    ∀ (p : Pose) (i : FaceIndex),
      let r := (poseRanks.get p).get i
      r < 286 ∧
      (posePows.get p).get i = 2 ^ (285 - r) ∧
      (tables.get p)[mask (faceAt i)]?.getD 0 = (posePows.get p).get i ∧
      (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.triples[r]?.getD ∅).map (embedding p) = faceAt i := by
  native_decide

attribute [local irreducible] two pool pool64 adj64 adjM0 adjM1 adjM2 notAdjM0 notAdjM1 notAdjM2
  bnd64 poseRanks posePows

private theorem edgeAt_exists {e : Face} (h : e ∈ two) : ∃ i : EdgeIndex, edgeAt i = e := by
  rw [← edgeOrder] at h
  obtain ⟨i, _, eq⟩ := List.mem_map.mp h
  exact ⟨i, eq⟩

private theorem faceAt_mem (i : FaceIndex) : faceAt i ∈ pool :=
  faceOrder ▸ List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩

private theorem faceAt_inj {i j : FaceIndex} (h : faceAt i = faceAt j) : i = j := by
  have nd : ((List.finRange 151).map faceAt).Nodup := faceOrder.symm ▸ pool_nodup
  exact (List.nodup_map_iff_inj_on (List.nodup_finRange 151)).mp nd
    i (List.mem_finRange _) j (List.mem_finRange _) h

private theorem pool_edge {f e : Face} (hf : f ∈ pool) (he : e ∈ f.powersetCard 2) : e ∈ two :=
  List.mem_toFinset.mp (of_decide_eq_true (List.all_eq_true.mp pool_has_edges f hf) he)

private theorem incidence (s : Complex) (i : EdgeIndex) :
    edgeAt i ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s ↔ 0 < atEdge s (edgeAt i) := by
  rw [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton, Finset.mem_biUnion, atEdge, Finset.card_pos]
  change (∃ f ∈ s, edgeAt i ∈ f.powersetCard 2) ↔ ∃ f, f ∈ s.filter (fun t => edgeAt i ⊆ t)
  simp only [Finset.mem_powersetCard, edgeTwo, and_true, Finset.mem_filter]

private theorem edgeCount_insert (s : Complex) (f e : Face) (fresh : f ∉ s) :
    atEdge (insert f s) e = atEdge s e + if e ⊆ f then 1 else 0 := by
  unfold atEdge
  rw [Finset.filter_insert]
  by_cases sub : e ⊆ f
  · have missing : f ∉ s.filter (fun t => e ⊆ t) := fun h => fresh (Finset.mem_filter.mp h).1
    rw [ite_eq_left sub, Finset.card_insert_of_notMem missing, ite_eq_left sub]
  · rw [ite_eq_right sub, ite_eq_right sub, Nat.add_zero]

private theorem atVertex_insert (s : Complex) (f : Face) (v : Site) (fresh : f ∉ s) :
    atVertex (insert f s) v = atVertex s v + if v ∈ f then 1 else 0 := by
  unfold atVertex
  rw [Finset.filter_insert]
  by_cases hv : v ∈ f
  · have missing : f ∉ s.filter (fun t => v ∈ t) := fun h => fresh (Finset.mem_filter.mp h).1
    rw [ite_eq_left hv, Finset.card_insert_of_notMem missing, ite_eq_left hv]
  · rw [ite_eq_right hv, ite_eq_right hv, Nat.add_zero]

private theorem advance_skeleton (s : Complex) (f : Face) :
    f.powersetCard 2 ∪ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s = DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton (insert f s) := by
  simp only [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton, Finset.biUnion_insert]

private theorem card_insert3 {α : Type*} [DecidableEq α] (S : Finset α) {a b c : α}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ({a, b, c} ∪ S).card = S.card +
      (if a ∈ S then 0 else 1) + (if b ∈ S then 0 else 1) + (if c ∈ S then 0 else 1) := by
  have eq : ({a, b, c} ∪ S : Finset α) = insert a (insert b (insert c S)) := by ext x; simp
  rw [eq]
  by_cases hc : c ∈ S <;> by_cases hb : b ∈ S <;> by_cases ha : a ∈ S <;>
    simp [hc, hb, ha, ab, ac, bc, Finset.insert_eq_of_mem, Finset.card_insert_of_notMem]

private theorem advanceLogic (k : Nat) (rim edge : Prop) [Decidable rim] [Decidable edge] :
    ((if rim then 1 else 2) ≤ k ∨ (edge ∧ (0 < k ∨ rim))) ↔
      (if rim then 1 else 2) ≤ k + (if edge then 1 else 0) := by
  by_cases r : rim <;> by_cases e : edge <;> simp [r, e]; omega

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

private theorem and_shift_bne_zero (w : UInt64) {k : Nat} (hk : k < 64) :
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

private theorem isBit3_eq (w0 w1 w2 : UInt64) (i : FaceIndex) :
    isBit3 w0 w1 w2 (pool64.get i) = bit3 w0 w1 w2 i.val := by
  obtain ⟨_, hword, hbit, _, _, _, _⟩ := pool64_fields i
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
      simp only [h0, h1, hw, hm, show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact and_shift_bne_zero w1 hlt
    · have hw : i.val / 64 = 2 := by omega
      have hm : i.val % 64 = i.val - 128 := by omega
      have hlt : i.val - 128 < 64 := by omega
      simp only [h0, h1, hw, hm, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact and_shift_bne_zero w2 hlt

private theorem bit3_setBit3 (w0 w1 w2 : UInt64) (j i : FaceIndex) :
    let r := setBit3 w0 w1 w2 (pool64.get j)
    bit3 r.1 r.2.1 r.2.2 i.val = (bit3 w0 w1 w2 i.val || decide (i = j)) := by
  obtain ⟨_, hword, hbit, _, _, _, _⟩ := pool64_fields j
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
      simp only [hw, hm, show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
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
      simp only [hw, hm, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      by_cases hi0 : i.val < 64
      · have hne : i ≠ j := fun h => hj0 (h ▸ hi0)
        simp [hi0, hne]
      · by_cases hi1 : i.val < 128
        · have hne : i ≠ j := fun h => hj1 (h ▸ hi1)
          simp [hi0, hi1, hne]
        · have hilt : i.val - 128 < 64 := by omega
          simp only [hi0, hi1, ↓reduceIte, bit64_or _ _ hilt, bit64_one_shiftLeft hjlt hilt]
          congr 1; apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]; omega

private theorem bit3_clrBit3 (w0 w1 w2 : UInt64) (j i : FaceIndex) :
    let r := clrBit3 w0 w1 w2 (pool64.get j)
    bit3 r.1 r.2.1 r.2.2 i.val = (bit3 w0 w1 w2 i.val && decide (i ≠ j)) := by
  obtain ⟨_, hword, _, hnot, _, _, _⟩ := pool64_fields j
  dsimp only
  unfold clrBit3 bit3
  rw [hword, hnot]
  by_cases hj0 : j.val < 64
  · have hw : j.val / 64 = 0 := by omega
    have hm : j.val % 64 = j.val := Nat.mod_eq_of_lt hj0
    simp only [hw, hm, beq_self_eq_true, ↓reduceIte]
    by_cases hi0 : i.val < 64
    · simp only [hi0, ↓reduceIte, bit64_and _ _ hi0, bit64_complement _ hi0, bit64_one_shiftLeft hj0 hi0]
      congr 1; apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]; omega
    · have hne : i ≠ j := fun h => hi0 (h ▸ hj0)
      by_cases hi1 : i.val < 128 <;> simp [hi0, hi1, hne]
  · by_cases hj1 : j.val < 128
    · have hw : j.val / 64 = 1 := by omega
      have hm : j.val % 64 = j.val - 64 := by omega
      have hjlt : j.val - 64 < 64 := by omega
      simp only [hw, hm, show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hi0 : i.val < 64
      · have hne : i ≠ j := fun h => hj0 (h ▸ hi0)
        simp [hi0, hne]
      · by_cases hi1 : i.val < 128
        · have hilt : i.val - 64 < 64 := by omega
          simp only [hi0, hi1, ↓reduceIte, bit64_and _ _ hilt, bit64_complement _ hilt, bit64_one_shiftLeft hjlt hilt]
          congr 1; apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]; omega
        · have hne : i ≠ j := fun h => hi1 (h ▸ hj1)
          simp [hi0, hi1, hne]
    · have hw : j.val / 64 = 2 := by omega
      have hm : j.val % 64 = j.val - 128 := by omega
      have hjlt : j.val - 128 < 64 := by omega
      simp only [hw, hm, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      by_cases hi0 : i.val < 64
      · have hne : i ≠ j := fun h => hj0 (h ▸ hi0)
        simp [hi0, hne]
      · by_cases hi1 : i.val < 128
        · have hne : i ≠ j := fun h => hj1 (h ▸ hi1)
          simp [hi0, hi1, hne]
        · have hilt : i.val - 128 < 64 := by omega
          simp only [hi0, hi1, ↓reduceIte, bit64_and _ _ hilt, bit64_complement _ hilt, bit64_one_shiftLeft hjlt hilt]
          congr 1; apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]; omega

private theorem setBit3_hi (w0 w1 w2 : UInt64) (j : FaceIndex)
    (hhi : ∀ k : Fin 64, 151 ≤ 128 + k.val → bit64 w2 k.val = false) :
    ∀ k : Fin 64, 151 ≤ 128 + k.val → bit64 (setBit3 w0 w1 w2 (pool64.get j)).2.2 k.val = false := by
  intro k hk
  obtain ⟨_, hword, hbit, _, _, _, _⟩ := pool64_fields j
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

private theorem clrBit3_hi (w0 w1 w2 : UInt64) (j : FaceIndex)
    (hhi : ∀ k : Fin 64, 151 ≤ 128 + k.val → bit64 w2 k.val = false) :
    ∀ k : Fin 64, 151 ≤ 128 + k.val → bit64 (clrBit3 w0 w1 w2 (pool64.get j)).2.2 k.val = false := by
  intro k hk
  obtain ⟨_, hword, _, _, _, _, _⟩ := pool64_fields j
  unfold clrBit3
  rw [hword]
  by_cases hw0 : j.val / 64 = 0
  · simp [hw0, hhi k hk]
  · by_cases hw1 : j.val / 64 = 1
    · simp [hw1, hhi k hk]
    · simp [hw0, hw1, bit64_and _ _ k.isLt, hhi k hk]

-- Fast leaf verification via min-rank filtering + binary-expansion theorem
def leafBestPair (idxs : List FaceIndex) : Nat × Nat :=
  (List.finRange 120).foldl (fun (bestMin, bestKey) p =>
    let rArr := poseRanks.get p
    let mn := idxs.foldl (fun m i => min m (rArr.get i)) 286
    if mn ≤ bestMin then
      let pArr := posePows.get p
      let key := idxs.foldl (fun acc i => acc + pArr.get i) 0
      if bestKey < key then (mn, key) else (bestMin, bestKey)
    else (bestMin, bestKey)) (286, 0)

def leafCheck (idxs : List FaceIndex) : Bool :=
  match findCode (leafBestPair idxs).2 0 3213 13 with
  | none => false
  | some z => decide (z < 3213)

private theorem findCode_sound (key lo hi k z : Nat) (h : findCode key lo hi k = some z) :
    (codes[z]?.getD 0).toNat = key := by
  induction k generalizing lo hi with
  | zero => simp [findCode] at h
  | succ k ih =>
    unfold findCode at h
    split at h
    · contradiction
    · dsimp only at h
      split at h
      · rename_i heq
        cases h; exact heq
      · split at h
        · exact ih _ _ h
        · exact ih _ _ h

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

private theorem fingerprint_eq_foldl {s : Complex} {idxs : List FaceIndex}
    (hnd : idxs.Nodup) (hset : (idxs.map faceAt).toFinset = s) (p : Pose) :
    idxs.foldl (fun acc i => acc + (posePows.get p).get i) 0 = fingerprint s (tables.get p) := by
  rw [foldl_add_eq_sum idxs hnd _ 0, Nat.zero_add]
  have himg : idxs.toFinset.image faceAt = s := by
    rw [← hset]; ext x; simp
  rw [← himg, fingerprint, Finset.sum_image (fun a _ b _ h => faceAt_inj h)]
  apply Finset.sum_congr rfl
  intro i _
  exact (pose_table_spec p i).2.2.1.symm

private theorem poseRank_inj (p : Pose) {i j : FaceIndex}
    (h : (poseRanks.get p).get i = (poseRanks.get p).get j) : i = j := by
  have hi := (pose_table_spec p i).2.2.2
  have hj := (pose_table_spec p j).2.2.2
  rw [h] at hi
  exact faceAt_inj (hi.symm.trans hj)

private theorem leafBestPair_eq {s : Complex} {idxs : List FaceIndex}
    (hnd : idxs.Nodup) (hset : (idxs.map faceAt).toFinset = s) :
    (leafBestPair idxs).2 = (canon s).1 := by
  suffices h : ∀ (ps : List Pose) (bm bk : Nat) (bp : Pose),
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
      (ps.foldl (fun best p =>
        let key := fingerprint s (tables.get p)
        if best.1 < key then (key, p) else best) (bk, bp)).1 by
    exact h (List.finRange 120) 286 0 0 (fun _ => rfl) (fun h0 => by omega)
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
            exact Finset.single_le_sum (f := fun i => (posePows.get p).get i) (fun _ _ => Nat.zero_le _) hmem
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
        have hri := (pose_table_spec p i).1
        have hmi := hmn_all i (List.mem_toFinset.mp hi)
        omega
      have hnot : ¬(bk < fingerprint s (tables.get p)) := by omega
      rw [ite_eq_right hnot]
      exact ih bm bk bp hz hpos

set_option exponentiation.threshold 512 in
private theorem positioned_of_fingerprint {s : Complex} {idxs : List FaceIndex}
    (hnd : idxs.Nodup) (hset : (idxs.map faceAt).toFinset = s)
    (p : Pose) (z : Id) (hfp : fingerprint s (tables.get p) = (codes[z.val]?.getD 0).toNat) :
    positioned z p = s := by
  set code := (codes[z.val]?.getD 0).toNat
  let S : Finset Nat := idxs.toFinset.image (fun i => 285 - (poseRanks.get p).get i)
  have hS : code = ∑ k ∈ S, 2 ^ k := by
    rw [← hfp, ← fingerprint_eq_foldl hnd hset p, foldl_add_eq_sum idxs hnd _ 0, Nat.zero_add]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i _; exact (pose_table_spec p i).2.1
    · intro a _ b _ heq
      dsimp only at heq
      have ha := (pose_table_spec p a).1
      have hb := (pose_table_spec p b).1
      exact poseRank_inj p (by omega)
  have hbit (r : Nat) (hr : r < 286) :
      code.testBit (285 - r) = decide (∃ i ∈ idxs, (poseRanks.get p).get i = r) := by
    rw [hS, testBit_sum_pow2]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, S, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨i, hi, heq⟩
      have hri := (pose_table_spec p i).1
      exact ⟨i, hi, by omega⟩
    · rintro ⟨i, hi, heq⟩
      exact ⟨i, hi, by omega⟩
  ext f
  simp only [positioned, source, Finset.mem_image, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨g, ⟨⟨g', r⟩, ⟨hget, htb⟩, rfl⟩, rfl⟩
    have hr : r < 286 := by
      have := (List.getElem?_eq_some_iff.mp hget).1
      have := triples_len_nodup.1
      omega
    have htb' : code.testBit (285 - r) = true := htb
    rw [hbit r hr, decide_eq_true_eq] at htb'
    obtain ⟨i, hi, hri⟩ := htb'
    have hmap := (pose_table_spec p i).2.2.2
    rw [hri, hget] at hmap
    dsimp only [Option.getD] at hmap
    rw [hmap, ← hset, List.mem_toFinset]
    exact List.mem_map.mpr ⟨i, hi, rfl⟩
  · intro hf
    rw [← hset, List.mem_toFinset] at hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    let r := (poseRanks.get p).get i
    have hr : r < 286 := (pose_table_spec p i).1
    have hlen : r < DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.triples.length := by rw [triples_len_nodup.1]; exact hr
    let g := DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.triples[r]'hlen
    have hget : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.triples[r]? = some g := List.getElem?_eq_getElem hlen
    have hmap : g.map (embedding p) = faceAt i := by
      have := (pose_table_spec p i).2.2.2
      rw [show (poseRanks.get p).get i = r from rfl, hget] at this
      exact this
    have htb : code.testBit (285 - r) = true := by
      rw [hbit r hr, decide_eq_true_eq]
      exact ⟨i, hi, rfl⟩
    exact ⟨g, ⟨(g, r), ⟨hget, htb⟩, rfl⟩, hmap⟩

private theorem canon_fst_eq (s : Complex) :
    (canon s).1 = fingerprint s (tables.get (canon s).2) ∨ (canon s).1 = 0 := by
  suffices h : ∀ (ps : List Pose) (acc : Nat × Pose),
      (acc.1 = fingerprint s (tables.get acc.2) ∨ acc.1 = 0) →
      let r := ps.foldl (fun best p =>
        let key := fingerprint s (tables.get p)
        if best.1 < key then (key, p) else best) acc
      r.1 = fingerprint s (tables.get r.2) ∨ r.1 = 0 by
    exact h (List.finRange 120) (0, 0) (Or.inr rfl)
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

private theorem leafCheck_sound {s : Complex} {idxs : List FaceIndex}
    (hnd : idxs.Nodup) (hset : (idxs.map faceAt).toFinset = s) (hne : idxs ≠ [])
    (hok : leafCheck idxs = true) : located s = true := by
  unfold leafCheck at hok
  rw [leafBestPair_eq hnd hset] at hok
  unfold located
  cases hfind : findCode (canon s).1 0 3213 13 with
  | none => rw [hfind] at hok; simp at hok
  | some z =>
    rw [hfind] at hok
    have hz : z < 3213 := of_decide_eq_true hok
    have hcode := findCode_sound (canon s).1 0 3213 13 z hfind
    have hpos : 0 < (canon s).1 := by
      cases idxs with
      | nil => contradiction
      | cons a rest =>
        have hfp0 : 0 < fingerprint s (tables.get 0) := by
          rw [← fingerprint_eq_foldl hnd hset 0, foldl_add_eq_sum (a :: rest) hnd _ 0, Nat.zero_add]
          have hmem : a ∈ (a :: rest).toFinset := by simp
          have hpow := (pose_table_spec 0 a).2.1
          have hge := Finset.single_le_sum (f := fun i => (posePows.get 0).get i) (fun _ _ => Nat.zero_le _) hmem
          rw [hpow] at hge
          exact lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hge
        let stepFn : Nat × Pose → Pose → Nat × Pose := fun best p =>
          let key := fingerprint s (tables.get p)
          if best.1 < key then (key, p) else best
        have hge0 : ∀ (ps : List Pose) (acc : Nat × Pose), acc.1 ≤ (ps.foldl stepFn acc).1 := by
          intro ps
          induction ps with
          | nil => intro acc; exact le_refl _
          | cons q qs ih =>
            intro acc
            rw [List.foldl_cons]
            change acc.1 ≤ (qs.foldl stepFn (if acc.1 < fingerprint s (tables.get q) then (fingerprint s (tables.get q), q) else acc)).1
            by_cases hlt : acc.1 < fingerprint s (tables.get q)
            · rw [ite_eq_left hlt]; exact (Nat.le_of_lt hlt).trans (ih (fingerprint s (tables.get q), q))
            · rw [ite_eq_right hlt]; exact ih acc
        unfold canon
        have hhead : List.finRange 120 = 0 :: (List.finRange 120).tail := by decide
        change 0 < ((List.finRange 120).foldl stepFn (0, 0)).1
        rw [hhead, List.foldl_cons]
        change 0 < ((List.finRange 120).tail.foldl stepFn (if 0 < fingerprint s (tables.get 0) then (fingerprint s (tables.get 0), 0) else (0, 0))).1
        rw [ite_eq_left hfp0]
        exact lt_of_lt_of_le hfp0 (hge0 (List.finRange 120).tail (fingerprint s (tables.get 0), 0))
    have hfp_eq : fingerprint s (tables.get (canon s).2) = (codes[z]?.getD 0).toNat := by
      rcases canon_fst_eq s with h1 | h0
      · exact h1.symm.trans hcode.symm
      · omega
    have hpos_eq := positioned_of_fingerprint hnd hset (canon s).2 ⟨z, hz⟩ hfp_eq
    change (match findCode (canon s).1 0 3213 13 with
      | none => false
      | some z => if h : z < 3213 then decide (positioned ⟨z, h⟩ (canon s).2 = s) else false) = true
    rw [hfind]
    simp only [hz, ↓reduceDIte, hpos_eq, decide_true]

-- State transition and search engine (pure functional)
@[inline] def maskEdgeAvail (e : EdgeIndex) (a0 a1 a2 : UInt64) : UInt64 × UInt64 × UInt64 :=
  (a0 &&& notAdjM0.get e, a1 &&& notAdjM1.get e, a2 &&& notAdjM2.get e)

def markForcedEdge (e : EdgeIndex) (nu0 nu1 nu2 nvis : UInt64)
    (f0 f1 f2 : UInt64) : UInt64 × UInt64 × UInt64 :=
  (adj64.get e).foldl (fun (x0, x1, x2) q =>
    if (q.edges &&& nvis) == q.edges && !isBit3 nu0 nu1 nu2 q then
      setBit3 x0 x1 x2 q
    else (x0, x1, x2)) (f0, f1, f2)

@[inline] def stepState (u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil : UInt64) (p : F64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Nat :=
  let (nu0, nu1, nu2) := setBit3 u0 u1 u2 p
  let (a0', a1', a2') := clrBit3 a0 a1 a2 p
  let (f0', f1', f2') := clrBit3 f0 f1 f2 p
  let nvis := vis ||| p.edges
  let newFil := p.edges &&& (vis ||| bnd64)
  let nfil := fil ||| newFil
  let (a0', a1', a2') := if (newFil &&& p.e0b) != 0 then maskEdgeAvail p.e0 a0' a1' a2' else (a0', a1', a2')
  let (a0', a1', a2') := if (newFil &&& p.e1b) != 0 then maskEdgeAvail p.e1 a0' a1' a2' else (a0', a1', a2')
  let (a0', a1', a2') := if (newFil &&& p.e2b) != 0 then maskEdgeAvail p.e2 a0' a1' a2' else (a0', a1', a2')
  let add0 := (vis &&& p.e0b) == 0
  let add1 := (vis &&& p.e1b) == 0
  let add2 := (vis &&& p.e2b) == 0
  let (f0', f1', f2') := if add0 then markForcedEdge p.e0 nu0 nu1 nu2 nvis f0' f1' f2' else (f0', f1', f2')
  let (f0', f1', f2') := if add1 then markForcedEdge p.e1 nu0 nu1 nu2 nvis f0' f1' f2' else (f0', f1', f2')
  let (f0', f1', f2') := if add2 then markForcedEdge p.e2 nu0 nu1 nu2 nvis f0' f1' f2' else (f0', f1', f2')
  let addE := (if add0 then 1 else 0) + (if add1 then 1 else 0) + (if add2 then 1 else 0)
  (nu0, nu1, nu2, a0', a1', a2', f0', f1', f2', nvis, nfil, addE)

@[inline] def edgeDegree (a0 a1 a2 : UInt64) (e : EdgeIndex) : Nat :=
  pop64 (a0 &&& adjM0.get e) + pop64 (a1 &&& adjM1.get e) + pop64 (a2 &&& adjM2.get e)

@[inline] def edgeDegreeNat (a0 a1 a2 : UInt64) (e : Nat) : Nat :=
  if h : e < 63 then edgeDegree a0 a1 a2 ⟨e, h⟩ else 1000

def bestDebtEdge (dm a0 a1 a2 : UInt64) : Nat × Nat :=
  foldBits64 dm (fun (bestLen, bestEdge) e =>
    let cnt := edgeDegreeNat a0 a1 a2 e
    if cnt < bestLen then (cnt, e) else (bestLen, bestEdge)) (1000, 63)

@[inline] def allMask3 (c0 c1 c2 : UInt64) (P : FaceIndex → Bool) : Bool :=
  allBits64 c0 (fun i => if h : i < 151 then P ⟨i, h⟩ else true) &&
  allBits64 c1 (fun i => if h : 64 + i < 151 then P ⟨64 + i, h⟩ else true) &&
  allBits64 c2 (fun i => if h : 128 + i < 151 then P ⟨128 + i, h⟩ else true)

def dfsFast (idxs : List FaceIndex) (u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil : UInt64)
    (sCard skelCard d10 d11 d12 : Nat) : Nat → Bool
  | 0 =>
    if skelCard != 26 || (bnd64 &&& vis) != bnd64 || (vis &&& fil) != vis ||
       (f0 ||| f1 ||| f2) != 0 ||
       d10 < 4 || d10 > 9 || d11 < 4 || d11 > 9 || d12 < 4 || d12 > 9 then true
    else leafCheck idxs
  | k + 1 =>
    if skelCard > 26 then true
    else if (f0 ||| f1 ||| f2) != 0 then
      if sCard + pop64 f0 + pop64 f1 + pop64 f2 > 14 then true
      else
        let fi := if f0 != 0 then ctz64 f0 else if f1 != 0 then 64 + ctz64 f1 else 128 + ctz64 f2
        if h : fi < 151 then
          let p := pool64.get ⟨fi, h⟩
          if !isBit3 a0 a1 a2 p then true
          else
            let (nu0, nu1, nu2, na0, na1, na2, nf0, nf1, nf2, nvis, nfil, addE) :=
              stepState u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil p
            dfsFast (p.idx :: idxs) nu0 nu1 nu2 na0 na1 na2 nf0 nf1 nf2 nvis nfil
              (sCard + 1) (skelCard + addE) (d10 + p.d10) (d11 + p.d11) (d12 + p.d12) k
        else true
    else
      let dm := (bnd64 ||| vis) &&& (~~~ fil)
      let (bestLen, bestEdge) := bestDebtEdge dm a0 a1 a2
      if bestLen == 0 then true
      else
        let (c0, c1, c2) :=
          if h : bestEdge < 63 then
            (a0 &&& adjM0.get ⟨bestEdge, h⟩, a1 &&& adjM1.get ⟨bestEdge, h⟩, a2 &&& adjM2.get ⟨bestEdge, h⟩)
          else (a0, a1, a2)
        allMask3 c0 c1 c2 fun fi =>
          let p := pool64.get fi
          let (nu0, nu1, nu2, na0, na1, na2, nf0, nf1, nf2, nvis, nfil, addE) :=
            stepState u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil p
          dfsFast (p.idx :: idxs) nu0 nu1 nu2 na0 na1 na2 nf0 nf1 nf2 nvis nfil
            (sCard + 1) (skelCard + addE) (d10 + p.d10) (d11 + p.d11) (d12 + p.d12) k

structure StateOk (s : Complex) (idxs : List FaceIndex)
    (u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil : UInt64)
    (sCard skelCard d10 d11 d12 : Nat) : Prop where
  nodup : idxs.Nodup
  faces : (idxs.map faceAt).toFinset = s
  hUsed : ∀ i : FaceIndex, bit3 u0 u1 u2 i.val = decide (faceAt i ∈ s)
  hAvail : ∀ i : FaceIndex, bit3 a0 a1 a2 i.val = available s (faceAt i)
  hAvailHi : ∀ j : Fin 64, 151 ≤ 128 + j.val → bit64 a2 j.val = false
  hForced : ∀ i : FaceIndex, bit3 f0 f1 f2 i.val = join s (faceAt i)
  hForcedHi : ∀ j : Fin 64, 151 ≤ 128 + j.val → bit64 f2 j.val = false
  hVis : ∀ e : EdgeIndex, bit64 vis e.val = decide (edgeAt e ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s)
  hVisHi : bit64 vis 63 = false
  hFil : ∀ e : EdgeIndex, bit64 fil e.val = decide (quota (edgeAt e) ≤ atEdge s (edgeAt e))
  hFilHi : bit64 fil 63 = false
  hCard : sCard = s.card
  hSkel : skelCard = (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s).card
  hD10 : d10 = atVertex s ⟨10, by decide⟩
  hD11 : d11 = atVertex s ⟨11, by decide⟩
  hD12 : d12 = atVertex s ⟨12, by decide⟩

private theorem bit3_and (x0 x1 x2 y0 y1 y2 : UInt64) (i : FaceIndex) :
    bit3 (x0 &&& y0) (x1 &&& y1) (x2 &&& y2) i.val =
      (bit3 x0 x1 x2 i.val && bit3 y0 y1 y2 i.val) := by
  unfold bit3
  by_cases h0 : i.val < 64
  · simp only [h0, ↓reduceIte, bit64_and _ _ h0]
  · by_cases h1 : i.val < 128
    · simp only [h0, h1, ↓reduceIte, bit64_and _ _ (show i.val - 64 < 64 by omega)]
    · simp only [h0, h1, ↓reduceIte, bit64_and _ _ (show i.val - 128 < 64 by omega)]

private theorem pool64_edges_bit_e0 (j : FaceIndex) (w : UInt64) :
    ((w &&& (pool64.get j).e0b) == 0) = !bit64 w (pool64.get j).e0.val := by
  rw [(pool64_fields j).2.2.2.2.1]
  have h := and_shift_bne_zero w (lt_trans (pool64.get j).e0.isLt (by decide))
  simp only [bne] at h
  rw [← h, Bool.not_not]

private theorem pool64_edges_bit_e1 (j : FaceIndex) (w : UInt64) :
    ((w &&& (pool64.get j).e1b) == 0) = !bit64 w (pool64.get j).e1.val := by
  rw [(pool64_fields j).2.2.2.2.2.1]
  have h := and_shift_bne_zero w (lt_trans (pool64.get j).e1.isLt (by decide))
  simp only [bne] at h
  rw [← h, Bool.not_not]

private theorem pool64_edges_bit_e2 (j : FaceIndex) (w : UInt64) :
    ((w &&& (pool64.get j).e2b) == 0) = !bit64 w (pool64.get j).e2.val := by
  rw [(pool64_fields j).2.2.2.2.2.2]
  have h := and_shift_bne_zero w (lt_trans (pool64.get j).e2.isLt (by decide))
  simp only [bne] at h
  rw [← h, Bool.not_not]

private theorem markForcedEdge_spec (e : EdgeIndex) (nu0 nu1 nu2 nvis f0 f1 f2 : UInt64)
    (hfhi : ∀ k : Fin 64, 151 ≤ 128 + k.val → bit64 f2 k.val = false) :
    let r := markForcedEdge e nu0 nu1 nu2 nvis f0 f1 f2
    (∀ i : FaceIndex, bit3 r.1 r.2.1 r.2.2 i.val =
      (bit3 f0 f1 f2 i.val ||
        (decide (edgeAt e ⊆ faceAt i) &&
         decide ((pool64.get i).edges &&& nvis = (pool64.get i).edges) &&
         !bit3 nu0 nu1 nu2 i.val))) ∧
    (∀ k : Fin 64, 151 ≤ 128 + k.val → bit64 r.2.2 k.val = false) := by
  suffices h : ∀ (qs : List F64) (x0 x1 x2 : UInt64),
      (∀ q ∈ qs, q = pool64.get q.idx) →
      (∀ k : Fin 64, 151 ≤ 128 + k.val → bit64 x2 k.val = false) →
      let r := qs.foldl (fun (y0, y1, y2) q =>
        if (q.edges &&& nvis) == q.edges && !isBit3 nu0 nu1 nu2 q then
          setBit3 y0 y1 y2 q
        else (y0, y1, y2)) (x0, x1, x2)
      (∀ i : FaceIndex, bit3 r.1 r.2.1 r.2.2 i.val =
        (bit3 x0 x1 x2 i.val ||
          ((qs.any fun q => decide (q.idx = i)) &&
           decide ((pool64.get i).edges &&& nvis = (pool64.get i).edges) &&
           !bit3 nu0 nu1 nu2 i.val))) ∧
      (∀ k : Fin 64, 151 ≤ 128 + k.val → bit64 r.2.2 k.val = false) by
    have := h (adj64.get e) f0 f1 f2 (adj64_all_pool e) hfhi
    simpa only [markForcedEdge, adj64_mem_spec] using this
  intro qs
  induction qs with
  | nil =>
    intro x0 x1 x2 _ hhi
    exact ⟨fun i => by simp, hhi⟩
  | cons q rest ih =>
    intro x0 x1 x2 hq hhi
    have hq0 : q = pool64.get q.idx := hq q (by simp)
    have hrest : ∀ q' ∈ rest, q' = pool64.get q'.idx := fun q' h' => hq q' (List.mem_cons_of_mem _ h')
    dsimp only
    rw [List.foldl_cons]
    have hcond : (((q.edges &&& nvis) == q.edges) && !isBit3 nu0 nu1 nu2 q) =
        (decide ((pool64.get q.idx).edges &&& nvis = (pool64.get q.idx).edges) && !bit3 nu0 nu1 nu2 q.idx.val) := by
      have hqe : q.edges = (pool64.get q.idx).edges := congrArg F64.edges hq0
      have hqb : isBit3 nu0 nu1 nu2 q = bit3 nu0 nu1 nu2 q.idx.val := by
        conv_lhs => rw [hq0]
        exact isBit3_eq nu0 nu1 nu2 q.idx
      rw [hqe, hqb]
      rfl
    dsimp only
    rw [hcond]
    by_cases hok : (decide ((pool64.get q.idx).edges &&& nvis = (pool64.get q.idx).edges) && !bit3 nu0 nu1 nu2 q.idx.val) = true
    · rw [ite_eq_left hok]
      let nxt := setBit3 x0 x1 x2 q
      have hnxt_eq : nxt = setBit3 x0 x1 x2 (pool64.get q.idx) := congrArg (setBit3 x0 x1 x2) hq0
      have hset_hi : ∀ k : Fin 64, 151 ≤ 128 + k.val → bit64 nxt.2.2 k.val = false := by
        rw [hnxt_eq]; exact setBit3_hi x0 x1 x2 q.idx hhi
      obtain ⟨h1, h2⟩ := ih nxt.1 nxt.2.1 nxt.2.2 hrest hset_hi
      refine ⟨fun i => ?_, h2⟩
      rw [h1 i]
      have hb := bit3_setBit3 x0 x1 x2 q.idx i
      dsimp only at hb
      have hnxt : bit3 nxt.1 nxt.2.1 nxt.2.2 i.val = (bit3 x0 x1 x2 i.val || decide (i = q.idx)) := by
        rw [hnxt_eq]; exact hb
      rw [hnxt]
      by_cases heq : q.idx = i
      · subst heq
        simp only [List.any_cons, decide_true, Bool.true_or, Bool.true_and, Bool.or_true]
        simp only [Bool.and_eq_true] at hok
        simp [hok.1, hok.2]
      · have hne : i ≠ q.idx := Ne.symm heq
        simp [heq, hne]
    · rw [ite_eq_right hok]
      obtain ⟨h1, h2⟩ := ih x0 x1 x2 hrest hhi
      refine ⟨fun i => ?_, h2⟩
      rw [h1 i]
      by_cases heq : q.idx = i
      · subst heq
        have hfalse : (decide ((pool64.get q.idx).edges &&& nvis = (pool64.get q.idx).edges) &&
            !bit3 nu0 nu1 nu2 q.idx.val) = false := Bool.eq_false_iff.mpr hok
        simp [Bool.and_assoc, hfalse]
      · simp [heq]

private theorem stepState_ok {s : Complex} {idxs : List FaceIndex}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil : UInt64} {sCard skelCard d10 d11 d12 : Nat}
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil sCard skelCard d10 d11 d12)
    (j : FaceIndex) (hav : available s (faceAt j) = true) :
    let p := pool64.get j
    let (nu0, nu1, nu2, na0, na1, na2, nf0, nf1, nf2, nvis, nfil, addE) :=
      stepState u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil p
    StateOk (insert (faceAt j) s) (p.idx :: idxs) nu0 nu1 nu2 na0 na1 na2 nf0 nf1 nf2 nvis nfil
      (sCard + 1) (skelCard + addE) (d10 + p.d10) (d11 + p.d11) (d12 + p.d12) := by
  have hfresh : faceAt j ∉ s := (of_decide_eq_true hav).1
  have hnotmem : j ∉ idxs := by
    intro hmem
    have : faceAt j ∈ s := by rw [← H.faces, List.mem_toFinset]; exact List.mem_map.mpr ⟨j, hmem, rfl⟩
    exact hfresh this
  have h3e := of_decide_eq_true (List.all_eq_true.mp entries_three_edges j (List.mem_finRange _))
  obtain ⟨hpow3, h01, h02, h12⟩ := h3e
  set p := pool64.get j
  have hpidx : p.idx = j := (pool64_fields j).1
  have hVisNew : ∀ e : EdgeIndex, bit64 (vis ||| p.edges) e.val =
      decide (edgeAt e ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton (insert (faceAt j) s)) := by
    intro e
    have he64 : e.val < 64 := lt_trans e.isLt (by decide)
    rw [bit64_or _ _ he64, H.hVis e, f64_edges_spec j e]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, ← advance_skeleton, Finset.mem_union,
      Finset.mem_powersetCard, edgeTwo, and_true, or_comm]
  have hVisHiNew : bit64 (vis ||| p.edges) 63 = false := by
    rw [bit64_or _ _ (by decide), H.hVisHi, f64_edges_hi j]; rfl
  have hNewFil : ∀ e : EdgeIndex, bit64 (p.edges &&& (vis ||| bnd64)) e.val =
      decide (edgeAt e ⊆ faceAt j ∧ (edgeAt e ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s ∨ edgeAt e ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.boundary)) := by
    intro e
    have he64 : e.val < 64 := lt_trans e.isLt (by decide)
    rw [bit64_and _ _ he64, bit64_or _ _ he64, f64_edges_spec j e, H.hVis e, bnd64_spec e]
    apply Bool.eq_iff_iff.mpr; simp
  have hFilNew : ∀ e : EdgeIndex, bit64 (fil ||| (p.edges &&& (vis ||| bnd64))) e.val =
      decide (quota (edgeAt e) ≤ atEdge (insert (faceAt j) s) (edgeAt e)) := by
    intro e
    have he64 : e.val < 64 := lt_trans e.isLt (by decide)
    rw [bit64_or _ _ he64, H.hFil e, hNewFil e]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, incidence, edgeCount_insert _ _ _ hfresh]
    simp only [quota]
    exact advanceLogic (atEdge s (edgeAt e)) (edgeAt e ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.boundary) (edgeAt e ⊆ faceAt j)
  have hFilHiNew : bit64 (fil ||| (p.edges &&& (vis ||| bnd64))) 63 = false := by
    rw [bit64_or _ _ (by decide), bit64_and _ _ (by decide), H.hFilHi, f64_edges_hi j]; rfl
  let nu := setBit3 u0 u1 u2 p
  have hUsedNew : ∀ i : FaceIndex, bit3 nu.1 nu.2.1 nu.2.2 i.val =
      decide (faceAt i ∈ insert (faceAt j) s) := by
    intro i
    have hb := bit3_setBit3 u0 u1 u2 j i
    dsimp only at hb
    rw [show nu = setBit3 u0 u1 u2 (pool64.get j) from rfl, hb, H.hUsed i]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
    exact ⟨fun h => h.elim Or.inr (fun e => Or.inl (congrArg faceAt e)),
           fun h => h.elim (fun e => Or.inr (faceAt_inj e)) Or.inl⟩
  -- Availability update
  let a_0 := clrBit3 a0 a1 a2 p
  let nf := p.edges &&& (vis ||| bnd64)
  let a_1 := if (nf &&& p.e0b) != 0 then maskEdgeAvail p.e0 a_0.1 a_0.2.1 a_0.2.2 else a_0
  let a_2 := if (nf &&& p.e1b) != 0 then maskEdgeAvail p.e1 a_1.1 a_1.2.1 a_1.2.2 else a_1
  let a_3 := if (nf &&& p.e2b) != 0 then maskEdgeAvail p.e2 a_2.1 a_2.2.1 a_2.2.2 else a_2
  have hStepAvail (x : UInt64 × UInt64 × UInt64) (ek : EdgeIndex) (cond : Bool) (i : FaceIndex) :
      let y := if cond then maskEdgeAvail ek x.1 x.2.1 x.2.2 else x
      bit3 y.1 y.2.1 y.2.2 i.val = (bit3 x.1 x.2.1 x.2.2 i.val && (!cond || !decide (edgeAt ek ⊆ faceAt i))) := by
    cases cond with
    | false => simp
    | true => simp only [↓reduceIte, maskEdgeAvail, bit3_and, mask_notAdj, Bool.not_true, Bool.false_or]
  have hCond0 : ((nf &&& p.e0b) != 0) = bit64 nf p.e0.val := by
    change ((nf &&& (pool64.get j).e0b) != 0) = bit64 nf (pool64.get j).e0.val
    simp only [bne, pool64_edges_bit_e0 j nf, Bool.not_not]
  have hCond1 : ((nf &&& p.e1b) != 0) = bit64 nf p.e1.val := by
    change ((nf &&& (pool64.get j).e1b) != 0) = bit64 nf (pool64.get j).e1.val
    simp only [bne, pool64_edges_bit_e1 j nf, Bool.not_not]
  have hCond2 : ((nf &&& p.e2b) != 0) = bit64 nf p.e2.val := by
    change ((nf &&& (pool64.get j).e2b) != 0) = bit64 nf (pool64.get j).e2.val
    simp only [bne, pool64_edges_bit_e2 j nf, Bool.not_not]
  have hAvailNew : ∀ i : FaceIndex, bit3 a_3.1 a_3.2.1 a_3.2.2 i.val = available (insert (faceAt j) s) (faceAt i) := by
    intro i
    have h2 := hStepAvail a_2 p.e2 ((nf &&& p.e2b) != 0) i
    have h1 := hStepAvail a_1 p.e1 ((nf &&& p.e1b) != 0) i
    have h0 := hStepAvail a_0 p.e0 ((nf &&& p.e0b) != 0) i
    have hc := bit3_clrBit3 a0 a1 a2 j i
    dsimp only at h2 h1 h0 hc
    change bit3 a_3.1 a_3.2.1 a_3.2.2 i.val = _
    rw [show a_3 = _ from rfl, h2, h1, h0, show a_0 = clrBit3 a0 a1 a2 (pool64.get j) from rfl, hc,
        H.hAvail i, hCond0, hCond1, hCond2]
    apply Bool.eq_iff_iff.mpr
    simp only [available, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨⟨⟨⟨⟨hnmem, hall⟩, hne⟩, hc0⟩, hc1⟩, hc2⟩
      refine ⟨⟨fun eq => hne (faceAt_inj eq), hnmem⟩, ?_⟩
      intro e he
      rw [edgeCount_insert _ _ _ hfresh]
      by_cases hej : e ⊆ faceAt j
      · have hepow : e ∈ (faceAt j).powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨hej, (Finset.mem_powersetCard.mp he).2⟩
        rw [hpow3] at hepow
        have hlt := hall e he
        have notNew (ek : EdgeIndex) (hek : e = edgeAt ek)
            (hck : bit64 nf ek.val = false ∨ ¬edgeAt ek ⊆ faceAt i) :
            atEdge s e + 1 < quota e := by
          subst hek
          have hsub : edgeAt ek ⊆ faceAt i := (Finset.mem_powersetCard.mp he).1
          have hbf : bit64 nf ek.val = false := hck.elim id (fun hn => (hn hsub).elim)
          rw [hNewFil ek, decide_eq_false_iff_not] at hbf
          have hnb : edgeAt ek ∉ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s ∧ edgeAt ek ∉ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.boundary := by
            push Not at hbf; exact hbf hej
          have hzero : atEdge s (edgeAt ek) = 0 := by
            have := mt (incidence s ek).mpr hnb.1; omega
          simp [quota, hnb.2, hzero]
        rw [ite_eq_left hej]
        rcases Finset.mem_insert.mp hepow with h | h
        · exact notNew p.e0 h hc0
        · rcases Finset.mem_insert.mp h with h | h
          · exact notNew p.e1 h hc1
          · exact notNew p.e2 (Finset.mem_singleton.mp h) hc2
      · rw [ite_eq_right hej, Nat.add_zero]
        exact hall e he
    · rintro ⟨⟨hne, hnmem⟩, hall⟩
      have hallOld : ∀ e ∈ (faceAt i).powersetCard 2, atEdge s e < quota e := fun e he => by
        have := hall e he
        rw [edgeCount_insert _ _ _ hfresh] at this
        omega
      have chkEdge (ek : EdgeIndex) (hekj : edgeAt ek ⊆ faceAt j) :
          bit64 nf ek.val = false ∨ ¬edgeAt ek ⊆ faceAt i := by
        by_cases hsub : edgeAt ek ⊆ faceAt i
        · left
          have hepow : edgeAt ek ∈ (faceAt i).powersetCard 2 :=
            Finset.mem_powersetCard.mpr ⟨hsub, edgeTwo ek⟩
          have hlt := hall (edgeAt ek) hepow
          rw [edgeCount_insert _ _ _ hfresh, ite_eq_left hekj] at hlt
          rw [hNewFil ek, decide_eq_false_iff_not]
          rintro ⟨_, hsk | hbnd⟩
          · have hpos := (incidence s ek).mp hsk
            have : quota (edgeAt ek) ≤ 2 := by unfold quota; split <;> omega
            omega
          · simp [quota, hbnd] at hlt
        · exact Or.inr hsub
      have h0j : edgeAt p.e0 ⊆ faceAt j :=
        (Finset.mem_powersetCard.mp (by rw [hpow3]; simp : edgeAt p.e0 ∈ (faceAt j).powersetCard 2)).1
      have h1j : edgeAt p.e1 ⊆ faceAt j :=
        (Finset.mem_powersetCard.mp (by rw [hpow3]; simp : edgeAt p.e1 ∈ (faceAt j).powersetCard 2)).1
      have h2j : edgeAt p.e2 ⊆ faceAt j :=
        (Finset.mem_powersetCard.mp (by rw [hpow3]; simp : edgeAt p.e2 ∈ (faceAt j).powersetCard 2)).1
      exact ⟨⟨⟨⟨⟨hnmem, hallOld⟩, fun eq => hne (congrArg faceAt eq)⟩,
               chkEdge p.e0 h0j⟩, chkEdge p.e1 h1j⟩, chkEdge p.e2 h2j⟩
  have hAvailHiNew : ∀ k : Fin 64, 151 ≤ 128 + k.val → bit64 a_3.2.2 k.val = false := by
    intro k hk
    have hclr : bit64 a_0.2.2 k.val = false := clrBit3_hi a0 a1 a2 j H.hAvailHi k hk
    have hmask (x : UInt64 × UInt64 × UInt64) (hx : bit64 x.2.2 k.val = false) (cond : Bool) (e : EdgeIndex) :
        bit64 (if cond then maskEdgeAvail e x.1 x.2.1 x.2.2 else x).2.2 k.val = false := by
      cases cond <;> simp [maskEdgeAvail, bit64_and _ _ k.isLt, hx]
    exact hmask a_2 (hmask a_1 (hmask a_0 hclr _ p.e0) _ p.e1) _ p.e2
  -- Forced faces update
  let f_0 := clrBit3 f0 f1 f2 p
  let nvis := vis ||| p.edges
  let add0 := (vis &&& p.e0b) == 0
  let add1 := (vis &&& p.e1b) == 0
  let add2 := (vis &&& p.e2b) == 0
  let f_1 := if add0 then markForcedEdge p.e0 nu.1 nu.2.1 nu.2.2 nvis f_0.1 f_0.2.1 f_0.2.2 else f_0
  let f_2 := if add1 then markForcedEdge p.e1 nu.1 nu.2.1 nu.2.2 nvis f_1.1 f_1.2.1 f_1.2.2 else f_1
  let f_3 := if add2 then markForcedEdge p.e2 nu.1 nu.2.1 nu.2.2 nvis f_2.1 f_2.2.1 f_2.2.2 else f_2
  have hfHi0 : ∀ k : Fin 64, 151 ≤ 128 + k.val → bit64 f_0.2.2 k.val = false :=
    clrBit3_hi f0 f1 f2 j H.hForcedHi
  have hfStep (x : UInt64 × UInt64 × UInt64) (hxh : ∀ k : Fin 64, 151 ≤ 128 + k.val → bit64 x.2.2 k.val = false)
      (cond : Bool) (ek : EdgeIndex) :
      let y := if cond then markForcedEdge ek nu.1 nu.2.1 nu.2.2 nvis x.1 x.2.1 x.2.2 else x
      (∀ i : FaceIndex, bit3 y.1 y.2.1 y.2.2 i.val =
        (bit3 x.1 x.2.1 x.2.2 i.val ||
          (cond && decide (edgeAt ek ⊆ faceAt i) &&
           decide ((pool64.get i).edges &&& nvis = (pool64.get i).edges) &&
           !bit3 nu.1 nu.2.1 nu.2.2 i.val))) ∧
      (∀ k : Fin 64, 151 ≤ 128 + k.val → bit64 y.2.2 k.val = false) := by
    cases cond with
    | false => exact ⟨fun i => by simp, hxh⟩
    | true => simpa using markForcedEdge_spec ek nu.1 nu.2.1 nu.2.2 nvis x.1 x.2.1 x.2.2 hxh
  obtain ⟨hf1, hfHi1⟩ := hfStep f_0 hfHi0 add0 p.e0
  obtain ⟨hf2, hfHi2⟩ := hfStep f_1 hfHi1 add1 p.e1
  obtain ⟨hf3, hfHi3⟩ := hfStep f_2 hfHi2 add2 p.e2
  have hSubNvis (i : FaceIndex) :
      decide ((pool64.get i).edges &&& nvis = (pool64.get i).edges) =
        decide ((faceAt i).powersetCard 2 ⊆ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton (insert (faceAt j) s)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, ui64_subset_iff]
    constructor
    · intro hsub e he
      obtain ⟨ei, rfl⟩ := edgeAt_exists (pool_edge (faceAt_mem i) he)
      have he64 : ei.val < 64 := lt_trans ei.isLt (by decide)
      have h1 : bit64 (pool64.get i).edges ei.val = true := by
        rw [f64_edges_spec i ei, decide_eq_true_eq]
        exact (Finset.mem_powersetCard.mp he).1
      have h2 := hsub ⟨ei.val, he64⟩ h1
      rw [hVisNew ei, decide_eq_true_eq] at h2
      exact h2
    · intro hsub k hk
      by_cases hk63 : k.val < 63
      · let ei : EdgeIndex := ⟨k.val, hk63⟩
        have h1 : edgeAt ei ⊆ faceAt i := of_decide_eq_true (f64_edges_spec i ei ▸ hk)
        have hmem : edgeAt ei ∈ (faceAt i).powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨h1, edgeTwo ei⟩
        have h2 := hsub hmem
        exact (hVisNew ei).trans (decide_eq_true h2)
      · have hk63eq : k.val = 63 := by omega
        have hk' : bit64 (pool64.get i).edges 63 = true := hk63eq ▸ hk
        rw [f64_edges_hi i] at hk'; cases hk'
  have hForcedNew : ∀ i : FaceIndex, bit3 f_3.1 f_3.2.1 f_3.2.2 i.val = join (insert (faceAt j) s) (faceAt i) := by
    intro i
    rw [show f_3 = _ from rfl, hf3 i, hf2 i, hf1 i]
    have hclr := bit3_clrBit3 f0 f1 f2 j i
    dsimp only at hclr
    rw [show f_0 = clrBit3 f0 f1 f2 (pool64.get j) from rfl, hclr, H.hForced i, hSubNvis i, hUsedNew i]
    have ha0 : add0 = !decide (edgeAt p.e0 ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s) := by
      change ((vis &&& (pool64.get j).e0b) == 0) = !decide (edgeAt (pool64.get j).e0 ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s)
      rw [pool64_edges_bit_e0, H.hVis]
    have ha1 : add1 = !decide (edgeAt p.e1 ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s) := by
      change ((vis &&& (pool64.get j).e1b) == 0) = !decide (edgeAt (pool64.get j).e1 ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s)
      rw [pool64_edges_bit_e1, H.hVis]
    have ha2 : add2 = !decide (edgeAt p.e2 ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s) := by
      change ((vis &&& (pool64.get j).e2b) == 0) = !decide (edgeAt (pool64.get j).e2 ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s)
      rw [pool64_edges_bit_e2, H.hVis]
    rw [ha0, ha1, ha2]
    apply Bool.eq_iff_iff.mpr
    simp only [join, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, Finset.mem_insert, not_or]
    constructor
    · rintro ((((⟨⟨hnot, hsub⟩, hne⟩ | ⟨⟨⟨_, _⟩, hsub⟩, hnot⟩) | ⟨⟨⟨_, _⟩, hsub⟩, hnot⟩) | ⟨⟨⟨_, _⟩, hsub⟩, hnot⟩))
      · refine ⟨⟨fun eq => hne (faceAt_inj eq), hnot⟩, hsub.trans ?_⟩
        rw [← advance_skeleton]; exact Finset.subset_union_right
      · exact ⟨hnot, hsub⟩
      · exact ⟨hnot, hsub⟩
      · exact ⟨hnot, hsub⟩
    · rintro ⟨⟨hne, hnot⟩, hsub⟩
      by_cases hold : (faceAt i).powersetCard 2 ⊆ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hnot, hold⟩, fun eq => hne (congrArg faceAt eq)⟩))
      · rw [Finset.not_subset] at hold
        obtain ⟨e, he, henots⟩ := hold
        have hein := hsub he
        rw [← advance_skeleton, Finset.mem_union, hpow3] at hein
        have hej : e ∈ ({edgeAt p.e0, edgeAt p.e1, edgeAt p.e2} : Finset Face) :=
          hein.resolve_right henots
        have hsubi : e ⊆ faceAt i := (Finset.mem_powersetCard.mp he).1
        rcases Finset.mem_insert.mp hej with rfl | h
        · exact Or.inl (Or.inl (Or.inr ⟨⟨⟨henots, hsubi⟩, hsub⟩, ⟨hne, hnot⟩⟩))
        · rcases Finset.mem_insert.mp h with rfl | h
          · exact Or.inl (Or.inr ⟨⟨⟨henots, hsubi⟩, hsub⟩, ⟨hne, hnot⟩⟩)
          · rw [Finset.mem_singleton.mp h] at henots hsubi
            exact Or.inr ⟨⟨⟨henots, hsubi⟩, hsub⟩, ⟨hne, hnot⟩⟩
  have hSkelNew : skelCard + ((if add0 then 1 else 0) + (if add1 then 1 else 0) + (if add2 then 1 else 0)) =
      (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton (insert (faceAt j) s)).card := by
    rw [H.hSkel, ← advance_skeleton, hpow3, card_insert3 (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s) h01 h02 h12]
    have ha0 : add0 = !decide (edgeAt p.e0 ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s) := by
      change ((vis &&& (pool64.get j).e0b) == 0) = !decide (edgeAt (pool64.get j).e0 ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s)
      rw [pool64_edges_bit_e0, H.hVis]
    have ha1 : add1 = !decide (edgeAt p.e1 ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s) := by
      change ((vis &&& (pool64.get j).e1b) == 0) = !decide (edgeAt (pool64.get j).e1 ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s)
      rw [pool64_edges_bit_e1, H.hVis]
    have ha2 : add2 = !decide (edgeAt p.e2 ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s) := by
      change ((vis &&& (pool64.get j).e2b) == 0) = !decide (edgeAt (pool64.get j).e2 ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s)
      rw [pool64_edges_bit_e2, H.hVis]
    rw [ha0, ha1, ha2]
    by_cases h0 : edgeAt p.e0 ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s <;>
    by_cases h1 : edgeAt p.e1 ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s <;>
    by_cases h2 : edgeAt p.e2 ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s <;>
    simp [h0, h1, h2]
  have hdeg := f64_deg_spec j
  exact
    { nodup := List.nodup_cons.mpr ⟨by simpa [hpidx] using hnotmem, H.nodup⟩
      faces := by simp [hpidx, List.toFinset_cons, H.faces]
      hUsed := hUsedNew
      hAvail := hAvailNew
      hAvailHi := hAvailHiNew
      hForced := hForcedNew
      hForcedHi := hfHi3
      hVis := hVisNew
      hVisHi := hVisHiNew
      hFil := hFilNew
      hFilHi := hFilHiNew
      hCard := by rw [H.hCard, Finset.card_insert_of_notMem hfresh]
      hSkel := hSkelNew
      hD10 := by rw [H.hD10, atVertex_insert _ _ _ hfresh, hdeg.1]
      hD11 := by rw [H.hD11, atVertex_insert _ _ _ hfresh, hdeg.2.1]
      hD12 := by rw [H.hD12, atVertex_insert _ _ _ hfresh, hdeg.2.2] }

-- Counting bridges: popcount of 3-word mask = List.filter length over Fin 151
private theorem pop3_eq (w0 w1 w2 : UInt64)
    (hhi : ∀ j : Fin 64, 151 ≤ 128 + j.val → bit64 w2 j.val = false)
    (P : FaceIndex → Bool) (hP : ∀ i : FaceIndex, bit3 w0 w1 w2 i.val = P i) :
    pop64 w0 + pop64 w1 + pop64 w2 = ((List.finRange 151).filter P).length := by
  rw [pop64_eq, pop64_eq, pop64_eq]
  have hsplit : List.finRange 151 =
      (List.finRange 64).map (fun i => ⟨i.val, by omega⟩) ++
      (List.finRange 64).map (fun i => ⟨64 + i.val, by omega⟩) ++
      ((List.finRange 64).filter fun i => decide (128 + i.val < 151)).map
        (fun i => ⟨(128 + i.val) % 151, Nat.mod_lt _ (by decide)⟩) := by
    native_decide
  rw [hsplit, List.filter_append, List.filter_append, List.length_append, List.length_append]
  congr 1
  · congr 1
    · rw [List.filter_map, List.length_map]
      congr 1; apply List.filter_congr; intro i _
      have := hP ⟨i.val, by omega⟩
      unfold bit3 at this
      simp only [i.isLt, ↓reduceIte] at this
      exact this
    · rw [List.filter_map, List.length_map]
      congr 1; apply List.filter_congr; intro i _
      have := hP ⟨64 + i.val, by omega⟩
      unfold bit3 at this
      have h1 : ¬ (64 + i.val < 64) := by omega
      have h2 : 64 + i.val < 128 := by omega
      have h3 : 64 + i.val - 64 = i.val := by omega
      simp only [h1, h2, h3, ↓reduceIte] at this
      exact this
  · rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1; apply List.filter_congr; intro i _
    by_cases hlt : 128 + i.val < 151
    · have hmod : (128 + i.val) % 151 = 128 + i.val := Nat.mod_eq_of_lt hlt
      have := hP ⟨128 + i.val, hlt⟩
      unfold bit3 at this
      have h1 : ¬ (128 + i.val < 64) := by omega
      have h2 : ¬ (128 + i.val < 128) := by omega
      have h3 : 128 + i.val - 128 = i.val := by omega
      simp only [h1, h2, h3, ↓reduceIte] at this
      simp only [decide_eq_true hlt, Bool.and_true]
      simpa [hmod] using this
    · simp [decide_eq_false hlt, hhi i (by omega)]

private theorem forced_card_eq {s : Complex} {idxs : List FaceIndex}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil : UInt64} {sCard skelCard d10 d11 d12 : Nat}
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil sCard skelCard d10 d11 d12) :
    pop64 f0 + pop64 f1 + pop64 f2 = (forced s).toFinset.card := by
  have hnd : (forced s).Nodup := pool_nodup.filter _
  rw [List.toFinset_card_of_nodup hnd, pop3_eq f0 f1 f2 H.hForcedHi (fun i => join s (faceAt i)) H.hForced]
  unfold forced
  rw [← faceOrder, List.filter_map, List.length_map]
  rfl

private theorem edgeDegree_eq {s : Complex} {idxs : List FaceIndex}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil : UInt64} {sCard skelCard d10 d11 d12 : Nat}
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil sCard skelCard d10 d11 d12)
    (e : EdgeIndex) :
    edgeDegree a0 a1 a2 e = ((choices s).filter fun f => decide (edgeAt e ⊆ f)).length := by
  unfold edgeDegree
  have hhi : ∀ j : Fin 64, 151 ≤ 128 + j.val → bit64 (a2 &&& adjM2.get e) j.val = false := by
    intro j hj; rw [bit64_and _ _ j.isLt, H.hAvailHi j hj]; rfl
  rw [pop3_eq _ _ _ hhi (fun i => available s (faceAt i) && decide (edgeAt e ⊆ faceAt i))
    (fun i => by rw [bit3_and, H.hAvail i, adjM_spec e i])]
  unfold choices
  rw [← faceOrder, List.filter_map, List.filter_map, List.filter_filter, List.length_map]
  congr 1; apply List.filter_congr; intro i _; exact Bool.and_comm _ _

private theorem allMask3_iff (c0 c1 c2 : UInt64) (P : FaceIndex → Bool) :
    allMask3 c0 c1 c2 P = true ↔ ∀ i : FaceIndex, bit3 c0 c1 c2 i.val = true → P i = true := by
  unfold allMask3
  simp only [Bool.and_eq_true, allBits64_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ i hi
    unfold bit3 at hi
    by_cases lt0 : i.val < 64
    · simp only [lt0, ↓reduceIte] at hi
      have := h0 ⟨i.val, lt0⟩ hi
      simpa [i.isLt] using this
    · by_cases lt1 : i.val < 128
      · simp only [lt0, lt1, ↓reduceIte] at hi
        have := h1 ⟨i.val - 64, by omega⟩ hi
        have heq : 64 + (i.val - 64) = i.val := by omega
        simpa [heq, i.isLt] using this
      · simp only [lt0, lt1, ↓reduceIte] at hi
        have := h2 ⟨i.val - 128, by omega⟩ hi
        have heq : 128 + (i.val - 128) = i.val := by omega
        simpa [heq, i.isLt] using this
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro k hk
      by_cases hlt : k.val < 151
      · simp only [hlt, ↓reduceDIte]
        exact h ⟨k.val, hlt⟩ (by unfold bit3; simp [k.isLt, hk])
      · simp [hlt]
    · intro k hk
      by_cases hlt : 64 + k.val < 151
      · simp only [hlt, ↓reduceDIte]
        exact h ⟨64 + k.val, hlt⟩ (by
          unfold bit3
          have h1 : ¬ (64 + k.val < 64) := by omega
          have h2 : 64 + k.val < 128 := by omega
          have h3 : 64 + k.val - 64 = k.val := by omega
          simp [h1, h2, h3, hk])
      · simp [hlt]
    · intro k hk
      by_cases hlt : 128 + k.val < 151
      · simp only [hlt, ↓reduceDIte]
        exact h ⟨128 + k.val, hlt⟩ (by
          unfold bit3
          have h1 : ¬ (128 + k.val < 64) := by omega
          have h2 : ¬ (128 + k.val < 128) := by omega
          have h3 : 128 + k.val - 128 = k.val := by omega
          simp [h1, h2, h3, hk])
      · simp [hlt]

private theorem bestDebtEdge_spec {s : Complex} {idxs : List FaceIndex}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil : UInt64} {sCard skelCard d10 d11 d12 : Nat}
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil sCard skelCard d10 d11 d12) :
    let dm := (bnd64 ||| vis) &&& (~~~ fil)
    let r := bestDebtEdge dm a0 a1 a2
    (r.1 = 0 → minimumBranch (choices s) ((shortfalls s).map fun e => (choices s).filter fun f => decide (e ⊆ f)) = []) ∧
    (∀ h : r.2 < 63,
      minimumBranch (choices s) ((shortfalls s).map fun e => (choices s).filter fun f => decide (e ⊆ f)) =
        (choices s).filter fun f => decide (edgeAt ⟨r.2, h⟩ ⊆ f)) ∧
    (¬ r.2 < 63 → shortfalls s = []) := by
  set dm := (bnd64 ||| vis) &&& (~~~ fil)
  have hdm (e : EdgeIndex) : bit64 dm e.val =
      decide ((edgeAt e ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.boundary ∨ edgeAt e ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s) ∧
        atEdge s (edgeAt e) < quota (edgeAt e)) := by
    have he64 : e.val < 64 := lt_trans e.isLt (by decide)
    simp only [dm, bit64_and _ _ he64, bit64_or _ _ he64, bit64_complement _ he64,
      bnd64_spec e, H.hVis e, H.hFil e]
    apply Bool.eq_iff_iff.mpr; simp [not_le]
  have hdm63 : bit64 dm 63 = false := by
    have h63 : 63 < 64 := by decide
    simp [dm, bit64_and _ _ h63, bit64_or _ _ h63, bnd64_hi, H.hVisHi]
  set es := (List.finRange 64).filter fun i => bit64 dm i.val with hes_def
  have hshort : shortfalls s = es.map fun i => if h : i.val < 63 then edgeAt ⟨i.val, h⟩ else ∅ := by
    unfold shortfalls
    rw [← edgeOrder, List.filter_map]
    have h64 : List.finRange 64 = (List.finRange 63).map (fun e => ⟨e.val, by omega⟩) ++ [⟨63, by decide⟩] := by
      decide
    rw [hes_def, h64, List.filter_append, List.map_append]
    have htail : List.filter (fun i : Fin 64 => bit64 dm i.val) [⟨63, by decide⟩] = [] := by
      simp [hdm63]
    rw [htail, List.map_nil, List.append_nil, List.filter_map, List.map_map]
    have hfun : ((fun i : Fin 64 => if h : i.val < 63 then edgeAt ⟨i.val, h⟩ else ∅) ∘
        (fun e : EdgeIndex => (⟨e.val, by omega⟩ : Fin 64))) = edgeAt := by
      funext e; simp [e.isLt]
    rw [hfun]
    congr 1
    apply List.filter_congr; intro e _; exact (hdm e).symm
  have hlen_lt : (choices s).length < 1000 := by
    have h1 : (choices s).length ≤ pool.length := List.length_filter_le _ _
    have h2 : pool.length = 151 := by rw [← faceOrder, List.length_map, List.length_finRange]
    omega
  let stepFn : Nat × Nat → Nat → Nat × Nat := fun (bestLen, bestEdge) e =>
    let cnt := edgeDegreeNat a0 a1 a2 e
    if cnt < bestLen then (cnt, e) else (bestLen, bestEdge)
  have hfold : ∀ (l : List (Fin 64)) (hl : ∀ x ∈ l, x.val < 63) (bl be : Nat) (acc : List Face),
      (bl = 1000 ∧ be = 63 ∧ acc = choices s ∨
        ∃ h : be < 63, acc = (choices s).filter (fun f => decide (edgeAt ⟨be, h⟩ ⊆ f)) ∧ bl = acc.length ∧ bl ≤ (choices s).length) →
      let res := (l.map Fin.val).foldl stepFn (bl, be)
      let mb := minimumBranch acc (l.map fun i =>
        (choices s).filter fun f => decide ((if h : i.val < 63 then edgeAt ⟨i.val, h⟩ else ∅) ⊆ f))
      (res.1 = 0 → mb = []) ∧
      (∀ h : res.2 < 63, mb = (choices s).filter fun f => decide (edgeAt ⟨res.2, h⟩ ⊆ f)) ∧
      (¬ res.2 < 63 → l = [] ∧ mb = acc) ∧
      (be < 63 → res.2 < 63) := by
    intro l
    induction l with
    | nil =>
      intro _ bl be acc hinv
      simp only [List.map_nil, List.foldl_nil, minimumBranch]
      rcases hinv with ⟨rfl, rfl, rfl⟩ | ⟨hbe, rfl, rfl, _⟩
      · exact ⟨fun h => by omega, fun h => by omega, fun _ => ⟨trivial, trivial⟩, fun h => by omega⟩
      · exact ⟨fun h => List.eq_nil_of_length_eq_zero h, fun _ => rfl, fun hn => (hn hbe).elim, fun _ => hbe⟩
    | cons x xs ih =>
      intro hl bl be acc hinv
      have hx : x.val < 63 := hl x (by simp)
      have hxs : ∀ y ∈ xs, y.val < 63 := fun y hy => hl y (List.mem_cons_of_mem _ hy)
      dsimp only
      simp only [List.map_cons, List.foldl_cons, minimumBranch, hx, ↓reduceDIte]
      have hdeg : edgeDegreeNat a0 a1 a2 x.val = ((choices s).filter fun f => decide (edgeAt ⟨x.val, hx⟩ ⊆ f)).length := by
        unfold edgeDegreeNat; simp only [hx, ↓reduceDIte]; exact edgeDegree_eq H ⟨x.val, hx⟩
      set row := (choices s).filter fun f => decide (edgeAt ⟨x.val, hx⟩ ⊆ f)
      have hrow_le : row.length ≤ (choices s).length := List.length_filter_le _ _
      have hst : stepFn (bl, be) x.val = if row.length < bl then (row.length, x.val) else (bl, be) := by
        simp only [stepFn, hdeg]
      rcases hinv with ⟨rfl, rfl, rfl⟩ | ⟨hbe, rfl, rfl, hacc_le⟩
      · have hlt : row.length < 1000 := lt_of_le_of_lt hrow_le hlen_lt
        have hst' : stepFn (1000, 63) x.val = (row.length, x.val) := by rw [hst, ite_eq_left hlt]
        have hlt_or : row.length < (choices s).length ∨ row.length = (choices s).length := by omega
        rcases hlt_or with hstrict | heq
        · simp only [hst', ite_eq_left hstrict]
          obtain ⟨a, b, _, d⟩ := ih hxs row.length x.val row (Or.inr ⟨hx, rfl, rfl, hrow_le⟩)
          exact ⟨a, b, fun hn => (hn (d hx)).elim, fun _ => d hx⟩
        · have hsub : row = choices s :=
            List.Sublist.eq_of_length (List.filter_sublist) heq
          have hite : (if row.length < (choices s).length then row else choices s) = row := by
            rw [ite_eq_right (by omega)]; exact hsub.symm
          simp only [hst', hite]
          obtain ⟨a, b, _, d⟩ := ih hxs row.length x.val row (Or.inr ⟨hx, rfl, rfl, hrow_le⟩)
          exact ⟨a, b, fun hn => (hn (d hx)).elim, fun _ => d hx⟩
      · by_cases hlt : row.length < ((choices s).filter fun f => decide (edgeAt ⟨be, hbe⟩ ⊆ f)).length
        · have hst' : stepFn (((choices s).filter fun f => decide (edgeAt ⟨be, hbe⟩ ⊆ f)).length, be) x.val = (row.length, x.val) := by
            rw [hst, ite_eq_left hlt]
          simp only [hst', ite_eq_left hlt]
          obtain ⟨a, b, _, d⟩ := ih hxs row.length x.val row (Or.inr ⟨hx, rfl, rfl, hrow_le⟩)
          exact ⟨a, b, fun hn => (hn (d hx)).elim, fun _ => d hx⟩
        · have hst' : stepFn (((choices s).filter fun f => decide (edgeAt ⟨be, hbe⟩ ⊆ f)).length, be) x.val =
              (((choices s).filter fun f => decide (edgeAt ⟨be, hbe⟩ ⊆ f)).length, be) := by
            rw [hst, ite_eq_right hlt]
          simp only [hst', ite_eq_right hlt]
          obtain ⟨a, b, _, d⟩ := ih hxs _ be _ (Or.inr ⟨hbe, rfl, rfl, hacc_le⟩)
          exact ⟨a, b, fun hn => (hn (d hbe)).elim, fun _ => d hbe⟩
  have hes : ∀ x ∈ es, x.val < 63 := by
    intro x hx
    have hbit := (List.mem_filter.mp hx).2
    by_contra hge
    have hx63 : x.val = 63 := by omega
    rw [hx63, hdm63] at hbit; contradiction
  have hbe_eq : bestDebtEdge dm a0 a1 a2 = (es.map Fin.val).foldl stepFn (1000, 63) := by
    unfold bestDebtEdge
    exact foldBits64_eq dm stepFn (1000, 63)
  obtain ⟨h0, hlt, hge, _⟩ := hfold es hes 1000 63 (choices s) (Or.inl ⟨rfl, rfl, rfl⟩)
  rw [← hbe_eq] at h0 hlt hge
  have hmap_eq : (shortfalls s).map (fun e => (choices s).filter fun f => decide (e ⊆ f)) =
      es.map (fun i => (choices s).filter fun f => decide ((if h : i.val < 63 then edgeAt ⟨i.val, h⟩ else ∅) ⊆ f)) := by
    rw [hshort, List.map_map]; rfl
  rw [← hmap_eq] at h0 hlt hge
  exact ⟨h0, hlt, fun hnot => by rw [hshort, (hge hnot).1]; rfl⟩

-- Main soundness induction
private theorem dfsFast_sound {s : Complex} {idxs : List FaceIndex}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil : UInt64} {sCard skelCard d10 d11 d12 : Nat}
    (n : Nat)
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil sCard skelCard d10 d11 d12)
    (hok : dfsFast idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil sCard skelCard d10 d11 d12 n = true) :
    search s n = true := by
  induction n generalizing s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil sCard skelCard d10 d11 d12 with
  | zero =>
    unfold dfsFast at hok
    unfold search
    by_cases hreq : required s
    · obtain ⟨hcard, _, hskel, hbnd, hedge, hflag, hdeep⟩ := hreq
      have hsc : (skelCard != 26) = false := by rw [H.hSkel, hskel]; rfl
      have hbv : ((bnd64 &&& vis) != bnd64) = false := by
        have hsub : bnd64 &&& vis = bnd64 := by
          rw [ui64_subset_iff]
          intro k hk
          by_cases hk63 : k.val < 63
          · let e : EdgeIndex := ⟨k.val, hk63⟩
            have hb : edgeAt e ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.boundary := of_decide_eq_true ((bnd64_spec e).symm.trans hk)
            exact (H.hVis e).trans (decide_eq_true (hbnd hb))
          · have hk63eq : k.val = 63 := by omega
            rw [hk63eq, bnd64_hi] at hk; contradiction
        simp [hsub]
      have hvf : ((vis &&& fil) != vis) = false := by
        have hsub : vis &&& fil = vis := by
          rw [ui64_subset_iff]
          intro k hk
          by_cases hk63 : k.val < 63
          · let e : EdgeIndex := ⟨k.val, hk63⟩
            have hv : edgeAt e ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s := of_decide_eq_true ((H.hVis e).symm.trans hk)
            exact (H.hFil e).trans (decide_eq_true (le_of_eq (hedge _ hv).symm))
          · have hk63eq : k.val = 63 := by omega
            rw [hk63eq, H.hVisHi] at hk; contradiction
        simp [hsub]
      have hfzero : ((f0 ||| f1 ||| f2) != 0) = false := by
        have h0 : f0 ||| f1 ||| f2 = 0 := by
          rw [ui64_eq_zero_iff]
          intro k
          rw [bit64_or _ _ k.isLt, bit64_or _ _ k.isLt]
          have noJoin (i : FaceIndex) : join s (faceAt i) = false := by
            rw [join, decide_eq_false_iff_not]
            rintro ⟨hnmem, hsub⟩
            have hf3 : (faceAt i).card = 3 := by
              have hmem := (Finset.mem_filter.mp (pool_mem (faceAt i) |>.mp (faceAt_mem i))).1
              rw [all_triples] at hmem
              exact (Finset.mem_powersetCard.mp hmem).2
            obtain ⟨a, b, c, ab, ac, bc, heq⟩ := Finset.card_eq_three.mp hf3
            have getEdge {x y : Site} (hx : x ∈ faceAt i) (hy : y ∈ faceAt i) (ne : x ≠ y) :
                ({x, y} : Face) ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s :=
              hsub (Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩, by simp [ne]⟩)
            have hin : ({a, b, c} : Face) ∈ s :=
              hflag a b c
                (getEdge (heq ▸ by simp) (heq ▸ by simp) ab)
                (getEdge (heq ▸ by simp) (heq ▸ by simp) bc)
                (getEdge (heq ▸ by simp) (heq ▸ by simp) ac.symm)
            exact hnmem (heq ▸ hin)
          have hbit0 : bit64 f0 k.val = false := by
            have := H.hForced ⟨k.val, by omega⟩
            unfold bit3 at this
            rw [ite_eq_left k.isLt, noJoin] at this; exact this
          have hbit1 : bit64 f1 k.val = false := by
            have := H.hForced ⟨64 + k.val, by omega⟩
            unfold bit3 at this
            have h1 : ¬ (64 + k.val < 64) := by omega
            have h2 : 64 + k.val < 128 := by omega
            have h3 : 64 + k.val - 64 = k.val := by omega
            rw [ite_eq_right h1, ite_eq_left h2, h3, noJoin] at this; exact this
          have hbit2 : bit64 f2 k.val = false := by
            by_cases hlt : 128 + k.val < 151
            · have := H.hForced ⟨128 + k.val, hlt⟩
              unfold bit3 at this
              have h1 : ¬ (128 + k.val < 64) := by omega
              have h2 : ¬ (128 + k.val < 128) := by omega
              have h3 : 128 + k.val - 128 = k.val := by omega
              rw [ite_eq_right h1, ite_eq_right h2, h3, noJoin] at this; exact this
            · exact H.hForcedHi k (by omega)
          simp [hbit0, hbit1, hbit2]
        simp [h0]
      have hd10 := hdeep ⟨10, by decide⟩ (by decide)
      have hd11 := hdeep ⟨11, by decide⟩ (by decide)
      have hd12 := hdeep ⟨12, by decide⟩ (by decide)
      have hd_false : (decide (d10 < 4) || decide (d10 > 9) || decide (d11 < 4) || decide (d11 > 9) ||
          decide (d12 < 4) || decide (d12 > 9)) = false := by
        rw [H.hD10, H.hD11, H.hD12]
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hsc, hbv, hvf, hfzero, Bool.false_or, hd_false, Bool.false_eq_true, ↓reduceIte] at hok
      have hne : idxs ≠ [] := by
        intro hnil; subst hnil
        have : s = ∅ := by rw [← H.faces]; rfl
        rw [this] at hcard; simp at hcard
      have hloc := leafCheck_sound H.nodup H.faces hne hok
      simp [hloc]
    · simp [hreq]
  | succ k ih =>
    unfold dfsFast at hok
    unfold search fits
    by_cases hskel : (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s).card ≤ 26
    · have hgt : ¬ (skelCard > 26) := by rw [H.hSkel]; omega
      simp only [hgt, ↓reduceIte] at hok
      by_cases hfne : (f0 ||| f1 ||| f2) != 0
      · simp only [hfne, ↓reduceIte] at hok
        have hfc := forced_card_eq H
        by_cases hcard : s.card + (forced s).toFinset.card ≤ 14
        · have hgt2 : ¬ (sCard + pop64 f0 + pop64 f1 + pop64 f2 > 14) := by rw [H.hCard]; omega
          simp only [hgt2, ↓reduceIte] at hok
          set fi := if f0 != 0 then ctz64 f0 else if f1 != 0 then 64 + ctz64 f1 else 128 + ctz64 f2
          have hfi_spec : ∃ hlt : fi < 151,
              join s (faceAt ⟨fi, hlt⟩) = true ∧
              ∀ j : FaceIndex, j.val < fi → join s (faceAt j) = false := by
            by_cases h0 : f0 ≠ 0
            · have hne0 : (f0 != 0) = true := by simp [bne, h0]
              have hfi : fi = ctz64 f0 := by simp [fi, hne0]
              obtain ⟨hlt64, hbit, hmin⟩ := ctz64_spec f0 h0
              have hlt151 : fi < 151 := by omega
              refine ⟨hlt151, ?_, ?_⟩
              · have := H.hForced ⟨fi, hlt151⟩
                unfold bit3 at this
                dsimp only at this
                rw [ite_eq_left (by omega)] at this
                rw [← this, hfi]; exact hbit
              · intro j hj
                have := H.hForced j
                unfold bit3 at this
                rw [ite_eq_left (by omega)] at this
                rw [← this]; exact hmin j.val (by omega)
            · push Not at h0
              have hne0 : (f0 != 0) = false := by simp [h0]
              by_cases h1 : f1 ≠ 0
              · have hne1 : (f1 != 0) = true := by simp [bne, h1]
                have hfi : fi = 64 + ctz64 f1 := by simp [fi, hne0, hne1]
                obtain ⟨hlt64, hbit, hmin⟩ := ctz64_spec f1 h1
                have hlt151 : fi < 151 := by omega
                refine ⟨hlt151, ?_, ?_⟩
                · have := H.hForced ⟨fi, hlt151⟩
                  unfold bit3 at this
                  dsimp only at this
                  have ha : ¬ (fi < 64) := by omega
                  have hb : fi < 128 := by omega
                  have hc : fi - 64 = ctz64 f1 := by omega
                  rw [ite_eq_right ha, ite_eq_left hb, hc] at this
                  rw [← this]; exact hbit
                · intro j hj
                  have := H.hForced j
                  unfold bit3 at this
                  by_cases hj0 : j.val < 64
                  · rw [ite_eq_left hj0, h0, bit64_zero _ hj0] at this; exact this.symm
                  · have hj1 : j.val < 128 := by omega
                    rw [ite_eq_right hj0, ite_eq_left hj1] at this
                    rw [← this]; exact hmin (j.val - 64) (by omega)
              · push Not at h1
                have hne1 : (f1 != 0) = false := by simp [h1]
                have h2 : f2 ≠ 0 := by intro h2z; simp [h0, h1, h2z] at hfne
                have hfi : fi = 128 + ctz64 f2 := by simp [fi, hne0, hne1]
                obtain ⟨hlt64, hbit, hmin⟩ := ctz64_spec f2 h2
                have hlt151 : fi < 151 := by
                  by_contra hge
                  have := H.hForcedHi ⟨ctz64 f2, hlt64⟩ (by dsimp only; omega)
                  rw [hbit] at this; contradiction
                refine ⟨hlt151, ?_, ?_⟩
                · have := H.hForced ⟨fi, hlt151⟩
                  unfold bit3 at this
                  dsimp only at this
                  have ha : ¬ (fi < 64) := by omega
                  have hb : ¬ (fi < 128) := by omega
                  have hc : fi - 128 = ctz64 f2 := by omega
                  rw [ite_eq_right ha, ite_eq_right hb, hc] at this
                  rw [← this]; exact hbit
                · intro j hj
                  have := H.hForced j
                  unfold bit3 at this
                  by_cases hj0 : j.val < 64
                  · rw [ite_eq_left hj0, h0, bit64_zero _ hj0] at this; exact this.symm
                  · by_cases hj1 : j.val < 128
                    · have hsub : j.val - 64 < 64 := by omega
                      rw [ite_eq_right hj0, ite_eq_left hj1, h1, bit64_zero _ hsub] at this; exact this.symm
                    · rw [ite_eq_right hj0, ite_eq_right hj1] at this
                      rw [← this]; exact hmin (j.val - 128) (by omega)
          obtain ⟨hlt, hjoin, hmin⟩ := hfi_spec
          have hhead : (forced s).head? = some (faceAt ⟨fi, hlt⟩) := by
            unfold forced
            rw [← faceOrder, List.filter_map, List.head?_map]
            have htake : List.finRange 151 = (List.finRange 151).take fi ++ ⟨fi, hlt⟩ :: (List.finRange 151).drop (fi + 1) := by
              have hltlen : fi < (List.finRange 151).length := by simp [hlt]
              have hget : (List.finRange 151)[fi]'hltlen = ⟨fi, hlt⟩ := by simp
              conv_lhs => rw [← List.take_append_drop fi (List.finRange 151)]
              congr 1
              rw [← List.cons_getElem_drop_succ (h := hltlen), hget]
            have hfind : ((List.finRange 151).filter fun i => join s (faceAt i)).head? = some ⟨fi, hlt⟩ := by
              rw [htake, List.filter_append, List.filter_cons, hjoin]
              have hpre : ((List.finRange 151).take fi).filter (fun i => join s (faceAt i)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro b hb
                have hltb : b.val < fi := by
                  obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hb
                  rw [List.getElem_take] at heq
                  simp only [List.getElem_finRange] at heq
                  rw [List.length_take, List.length_finRange] at hidx
                  have hval : idx = b.val := congrArg Fin.val heq
                  omega
                simp [hmin b hltb]
              rw [hpre, List.nil_append]; rfl
            change Option.map faceAt ((List.finRange 151).filter fun i => join s (faceAt i)).head? = _
            rw [hfind]; rfl
          simp only [hskel, hcard, and_self, decide_true, Bool.not_true, Bool.false_or]
          unfold branches selectBranch
          rw [hhead]
          dsimp only
          have hav_eq : isBit3 a0 a1 a2 (pool64.get ⟨fi, hlt⟩) = available s (faceAt ⟨fi, hlt⟩) := by
            rw [isBit3_eq, H.hAvail]
          have hmem_ch : faceAt ⟨fi, hlt⟩ ∈ choices s ↔ available s (faceAt ⟨fi, hlt⟩) = true := by
            simp [choices, faceAt_mem]
          simp only [hlt, ↓reduceDIte, hav_eq] at hok
          by_cases hav : available s (faceAt ⟨fi, hlt⟩) = true
          · rw [ite_eq_left (hmem_ch.mpr hav), List.all_cons, List.all_nil, Bool.and_true]
            simp only [hav, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
            exact ih (stepState_ok H ⟨fi, hlt⟩ hav) hok
          · rw [ite_eq_right (fun h => hav (hmem_ch.mp h))]; rfl
        · simp [hcard]
      · -- No forced faces!
        have hfzero : f0 = 0 ∧ f1 = 0 ∧ f2 = 0 := by
          have h0eq : f0 ||| f1 ||| f2 = 0 := by
            by_contra hne
            have : ((f0 ||| f1 ||| f2) != 0) = true := by simp [bne, hne]
            exact hfne this
          have h1 := (ui64_eq_zero_iff _).mp h0eq
          refine ⟨(ui64_eq_zero_iff _).mpr fun i => ?_, (ui64_eq_zero_iff _).mpr fun i => ?_,
                  (ui64_eq_zero_iff _).mpr fun i => ?_⟩ <;>
            (have hi := h1 i; rw [bit64_or _ _ i.isLt, bit64_or _ _ i.isLt] at hi; simp at hi; simp [hi])
        have hforced_nil : forced s = [] := by
          unfold forced
          rw [← faceOrder, List.filter_map, List.map_eq_nil_iff, List.filter_eq_nil_iff]
          intro i _
          have := H.hForced i
          unfold bit3 at this
          by_cases h0 : i.val < 64
          · rw [ite_eq_left h0, hfzero.1, bit64_zero _ h0] at this; simp [← this]
          · by_cases h1 : i.val < 128
            · rw [ite_eq_right h0, ite_eq_left h1, hfzero.2.1, bit64_zero _ (by omega)] at this; simp [← this]
            · rw [ite_eq_right h0, ite_eq_right h1, hfzero.2.2, bit64_zero _ (by omega)] at this; simp [← this]
        by_cases hcard : s.card + (forced s).toFinset.card ≤ 14
        · simp only [hskel, hcard, and_self, decide_true, Bool.not_true, Bool.false_or]
          simp only [hfne, Bool.false_eq_true, ↓reduceIte] at hok
          unfold branches selectBranch
          rw [hforced_nil, List.head?_nil]
          dsimp only
          obtain ⟨hzero, hmb_eq, hsh_nil⟩ := bestDebtEdge_spec H
          set dm := (bnd64 ||| vis) &&& (~~~ fil)
          set be := bestDebtEdge dm a0 a1 a2
          by_cases hbl : be.1 = 0
          · rw [hzero hbl]; rfl
          · have hbl_b : (be.1 == 0) = false := by simp [hbl]
            simp only [hbl_b, Bool.false_eq_true, ↓reduceIte] at hok
            by_cases hlt : be.2 < 63
            · rw [hmb_eq hlt]
              simp only [hlt, ↓reduceDIte] at hok
              rw [allMask3_iff] at hok
              rw [List.all_eq_true]
              intro f hf
              obtain ⟨hch, hsub⟩ := List.mem_filter.mp hf
              obtain ⟨hpool, hav⟩ := List.mem_filter.mp hch
              rw [← faceOrder] at hpool
              obtain ⟨fi, _, rfl⟩ := List.mem_map.mp hpool
              have hbit : bit3 (a0 &&& adjM0.get ⟨be.2, hlt⟩) (a1 &&& adjM1.get ⟨be.2, hlt⟩)
                  (a2 &&& adjM2.get ⟨be.2, hlt⟩) fi.val = true := by
                rw [bit3_and, H.hAvail fi, adjM_spec ⟨be.2, hlt⟩ fi, hav, hsub]; rfl
              exact ih (stepState_ok H fi hav) (hok fi hbit)
            · rw [hsh_nil hlt, List.map_nil, minimumBranch, List.foldl_nil]
              simp only [hlt, ↓reduceDIte] at hok
              rw [allMask3_iff] at hok
              rw [List.all_eq_true]
              intro f hf
              obtain ⟨hpool, hav⟩ := List.mem_filter.mp hf
              rw [← faceOrder] at hpool
              obtain ⟨fi, _, rfl⟩ := List.mem_map.mp hpool
              exact ih (stepState_ok H fi hav) (hok fi ((H.hAvail fi).trans hav))
        · simp [hcard]
    · simp [hskel]

-- Initializer for any concrete `s : Complex` with `s ⊆ pool`
def initState (s : Complex) :
    List FaceIndex × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let idxs := (List.finRange 151).filter fun i => decide (faceAt i ∈ s)
  let (u0, u1, u2) := idxs.foldl (fun (x0, x1, x2) i => setBit3 x0 x1 x2 (pool64.get i)) (0, 0, 0)
  let (a0, a1, a2) := ((List.finRange 151).filter fun i => available s (faceAt i)).foldl
    (fun (x0, x1, x2) i => setBit3 x0 x1 x2 (pool64.get i)) (0, 0, 0)
  let (f0, f1, f2) := ((List.finRange 151).filter fun i => join s (faceAt i)).foldl
    (fun (x0, x1, x2) i => setBit3 x0 x1 x2 (pool64.get i)) (0, 0, 0)
  let vis := (List.finRange 63).foldl (fun m e =>
    if decide (edgeAt e ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s) then m ||| ((1 : UInt64) <<< e.val.toUInt64) else m) 0
  let fil := (List.finRange 63).foldl (fun m e =>
    if decide (quota (edgeAt e) ≤ atEdge s (edgeAt e)) then m ||| ((1 : UInt64) <<< e.val.toUInt64) else m) 0
  (idxs, u0, u1, u2, a0, a1, a2, f0, f1, f2, vis, fil)

private theorem fold_setBit3_spec (P : FaceIndex → Bool) :
    let r := ((List.finRange 151).filter P).foldl
      (fun (x0, x1, x2) i => setBit3 x0 x1 x2 (pool64.get i)) (0, 0, 0)
    (∀ i : FaceIndex, bit3 r.1 r.2.1 r.2.2 i.val = P i) ∧
    (∀ k : Fin 64, 151 ≤ 128 + k.val → bit64 r.2.2 k.val = false) := by
  suffices h : ∀ (l : List FaceIndex) (x : UInt64 × UInt64 × UInt64),
      (∀ k : Fin 64, 151 ≤ 128 + k.val → bit64 x.2.2 k.val = false) →
      let r := l.foldl (fun (y0, y1, y2) j => setBit3 y0 y1 y2 (pool64.get j)) x
      (∀ i : FaceIndex, bit3 r.1 r.2.1 r.2.2 i.val = (bit3 x.1 x.2.1 x.2.2 i.val || decide (i ∈ l))) ∧
      (∀ k : Fin 64, 151 ≤ 128 + k.val → bit64 r.2.2 k.val = false) by
    obtain ⟨h1, h2⟩ := h ((List.finRange 151).filter P) (0, 0, 0) (fun k _ => bit64_zero k.val k.isLt)
    refine ⟨fun i => ?_, h2⟩
    have hi := h1 i
    have hz : bit3 0 0 0 i.val = false := by
      unfold bit3
      by_cases h0 : i.val < 64
      · simp [h0, bit64_zero _ h0]
      · by_cases h1 : i.val < 128
        · simp [h0, h1, bit64_zero _ (show i.val - 64 < 64 by omega)]
        · simp [h0, h1, bit64_zero _ (show i.val - 128 < 64 by omega)]
    rw [hz, Bool.false_or] at hi
    simpa [List.mem_filter] using hi
  intro l
  induction l with
  | nil => intro x hhi; exact ⟨fun i => by simp, hhi⟩
  | cons j js ih =>
    intro x hhi
    dsimp only
    rw [List.foldl_cons]
    let nxt := setBit3 x.1 x.2.1 x.2.2 (pool64.get j)
    have hhi' : ∀ k : Fin 64, 151 ≤ 128 + k.val → bit64 nxt.2.2 k.val = false :=
      setBit3_hi x.1 x.2.1 x.2.2 j hhi
    obtain ⟨h1, h2⟩ := ih nxt hhi'
    refine ⟨fun i => ?_, h2⟩
    rw [h1 i]
    have hb := bit3_setBit3 x.1 x.2.1 x.2.2 j i
    dsimp only at hb
    rw [show nxt = setBit3 x.1 x.2.1 x.2.2 (pool64.get j) from rfl, hb, Bool.or_assoc]
    congr 1; apply Bool.eq_iff_iff.mpr; simp

private theorem fold_edge64_spec (P : EdgeIndex → Bool) :
    let m := (List.finRange 63).foldl (fun acc e =>
      if P e then acc ||| ((1 : UInt64) <<< e.val.toUInt64) else acc) 0
    (∀ e : EdgeIndex, bit64 m e.val = P e) ∧ bit64 m 63 = false := by
  suffices h : ∀ (l : List EdgeIndex) (acc : UInt64),
      let r := l.foldl (fun a e => if P e then a ||| ((1 : UInt64) <<< e.val.toUInt64) else a) acc
      (∀ e : EdgeIndex, bit64 r e.val = (bit64 acc e.val || (decide (e ∈ l) && P e))) ∧
      bit64 r 63 = bit64 acc 63 by
    obtain ⟨h1, h2⟩ := h (List.finRange 63) 0
    exact ⟨fun e => by simpa [bit64_zero _ (lt_trans e.isLt (by decide))] using h1 e,
           by simpa [bit64_zero _ (by decide : 63 < 64)] using h2⟩
  intro l
  induction l with
  | nil => intro acc; exact ⟨fun e => by simp, rfl⟩
  | cons e es ih =>
    intro acc
    simp only [List.foldl_cons]
    have he64 : e.val < 64 := lt_trans e.isLt (by decide)
    cases hp : P e with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih acc
      refine ⟨fun x => ?_, h2⟩
      rw [h1 x]
      by_cases hx : x = e
      · subst hx; simp [hp]
      · simp [hx]
    | true =>
      simp only [↓reduceIte]
      obtain ⟨h1, h2⟩ := ih (acc ||| ((1 : UInt64) <<< e.val.toUInt64))
      refine ⟨fun x => ?_, ?_⟩
      · rw [h1 x, bit64_or _ _ (lt_trans x.isLt (by decide)),
            bit64_one_shiftLeft he64 (lt_trans x.isLt (by decide)), Bool.or_assoc]
        congr 1; by_cases hx : x = e
        · subst hx; simp [hp]
        · have hne : e.val ≠ x.val := fun eq => hx (Fin.ext eq.symm)
          simp [hx, hne]
      · rw [h2, bit64_or _ _ (by decide), bit64_one_shiftLeft he64 (by decide)]
        have hne : e.val ≠ 63 := by omega
        simp [hne]

private def swarByte (b : Nat) : Nat :=
  let x1 := b - ((b >>> 1) &&& 0x55)
  let x2 := (x1 &&& 0x33) + ((x1 >>> 2) &&& 0x33)
  (x2 + (x2 >>> 4)) &&& 0x0f

private theorem swarByte_ok : ∀ b : Fin 256,
    swarByte b.val = pop8[b.val]! := by native_decide

private theorem swar_step1_props : ∀ b : Fin 256,
    ((b.val >>> 1) &&& 0x55) ≤ b.val ∧
    (b.val - ((b.val >>> 1) &&& 0x55)) < 256 := by native_decide

private theorem swar_step2_props : ∀ b : Fin 256,
    let x1 := b.val - ((b.val >>> 1) &&& 0x55)
    let x2 := (x1 &&& 0x33) + ((x1 >>> 2) &&& 0x33)
    x2 ≤ 0x44 ∧ x2 % 16 ≤ 4 ∧ x2 / 16 ≤ 4 := by native_decide

private theorem swar_pop8_le : ∀ b : Fin 256, pop8[b.val]! ≤ 8 := by native_decide

private def ofBytes (f : Nat → Nat) : Nat :=
  f 0 + 256 * (f 1 + 256 * (f 2 + 256 * (f 3 +
    256 * (f 4 + 256 * (f 5 + 256 * (f 6 + 256 * f 7))))))

private theorem ofBytes_congr (f g : Nat → Nat) (h : ∀ i < 8, f i = g i) :
    ofBytes f = ofBytes g := by
  simp only [ofBytes, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

private theorem ofBytes_le (f g : Nat → Nat) (h : ∀ i < 8, f i ≤ g i) :
    ofBytes f ≤ ofBytes g := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  simp only [ofBytes]; omega

private theorem ofBytes_add (f g : Nat → Nat) :
    ofBytes f + ofBytes g = ofBytes (fun i => f i + g i) := by
  simp only [ofBytes]; omega

private theorem ofBytes_sub (f g : Nat → Nat) (h : ∀ i < 8, g i ≤ f i) :
    ofBytes f - ofBytes g = ofBytes (fun i => f i - g i) := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  simp only [ofBytes]; omega

private theorem ofBytes_lt (f : Nat → Nat) (h : ∀ i < 8, f i < 256) :
    ofBytes f < 2 ^ 64 := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  simp only [ofBytes]; omega

private theorem u64_byte_eq (x : UInt64) :
    x.toNat = ofBytes (fun i => byteAt x i) := by
  have hlt : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hbyte (i : Nat) (_hi : i < 8) : byteAt x i = (x.toNat / 2 ^ (8 * i)) % 256 := by
    unfold byteAt
    have hsh : i * 8 < 64 := by omega
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight,
        show (i * 8).toUInt64.toNat = i * 8 from Nat.mod_eq_of_lt (lt_trans hsh (by decide)),
        Nat.mod_eq_of_lt hsh, Nat.shiftRight_eq_div_pow, show (255 : UInt64).toNat = 255 from rfl,
        show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        show 8 * i = i * 8 from Nat.mul_comm 8 i]
  unfold ofBytes; dsimp only
  rw [hbyte 0 (by decide), hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
      hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]
  omega

private theorem testBit_add_mul_pow (m a b j : Nat) (ha : a < 2 ^ m) :
    (a + 2 ^ m * b).testBit j = if j < m then a.testBit j else b.testBit (j - m) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hj : j < m
  · simp only [hj, ↓reduceIte]
    have hdecomp : a + 2 ^ m * b = a + 2 ^ j * (2 * (2 ^ (m - 1 - j) * b)) := by
      have h1 : 2 ^ m = 2 ^ j * (2 * 2 ^ (m - 1 - j)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      rw [h1]; simp only [Nat.mul_assoc]
    rw [hdecomp, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
        Nat.and_comm 1, Nat.and_one_is_mod, Nat.add_mul_mod_self_left,
        ← Nat.and_one_is_mod, Nat.and_comm]
  · simp only [hj, ↓reduceIte]
    have hpow : 2 ^ j = 2 ^ m * 2 ^ (j - m) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem testBit_add_mul_256 (a b j : Nat) (ha : a < 256) :
    (a + 256 * b).testBit j = if j < 8 then a.testBit j else b.testBit (j - 8) :=
  testBit_add_mul_pow 8 a b j ha

private theorem testBit_ofBytes (f : Nat → Nat) (hf : ∀ i < 8, f i < 256) (j : Nat) (hj : j < 64) :
    (ofBytes f).testBit j = (f (j / 8)).testBit (j % 8) := by
  unfold ofBytes
  have hb (a b k : Nat) (ha : a < 256) (hk : ¬ k < 8) : (a + 256 * b).testBit k = b.testBit (k - 8) := by
    rw [testBit_add_mul_256 a b k ha, ite_eq_right hk]
  by_cases c0 : j < 8
  · rw [testBit_add_mul_256 _ _ _ (hf 0 (by decide)), ite_eq_left c0, Nat.div_eq_of_lt c0, Nat.mod_eq_of_lt c0]
  rw [hb _ _ j (hf 0 (by decide)) c0]
  by_cases c1 : j < 16
  · rw [testBit_add_mul_256 _ _ _ (hf 1 (by decide)), ite_eq_left (by omega),
        show j / 8 = 1 by omega, show j % 8 = j - 8 by omega]
  rw [hb _ _ (j - 8) (hf 1 (by decide)) (by omega)]
  by_cases c2 : j < 24
  · rw [testBit_add_mul_256 _ _ _ (hf 2 (by decide)), ite_eq_left (by omega),
        show j / 8 = 2 by omega, show j % 8 = j - 8 - 8 by omega]
  rw [hb _ _ (j - 8 - 8) (hf 2 (by decide)) (by omega)]
  by_cases c3 : j < 32
  · rw [testBit_add_mul_256 _ _ _ (hf 3 (by decide)), ite_eq_left (by omega),
        show j / 8 = 3 by omega, show j % 8 = j - 8 - 8 - 8 by omega]
  rw [hb _ _ (j - 8 - 8 - 8) (hf 3 (by decide)) (by omega)]
  by_cases c4 : j < 40
  · rw [testBit_add_mul_256 _ _ _ (hf 4 (by decide)), ite_eq_left (by omega),
        show j / 8 = 4 by omega, show j % 8 = j - 8 - 8 - 8 - 8 by omega]
  rw [hb _ _ (j - 8 - 8 - 8 - 8) (hf 4 (by decide)) (by omega)]
  by_cases c5 : j < 48
  · rw [testBit_add_mul_256 _ _ _ (hf 5 (by decide)), ite_eq_left (by omega),
        show j / 8 = 5 by omega, show j % 8 = j - 8 - 8 - 8 - 8 - 8 by omega]
  rw [hb _ _ (j - 8 - 8 - 8 - 8 - 8) (hf 5 (by decide)) (by omega)]
  by_cases c6 : j < 56
  · rw [testBit_add_mul_256 _ _ _ (hf 6 (by decide)), ite_eq_left (by omega),
        show j / 8 = 6 by omega, show j % 8 = j - 8 - 8 - 8 - 8 - 8 - 8 by omega]
  · rw [hb _ _ (j - 8 - 8 - 8 - 8 - 8 - 8) (hf 6 (by decide)) (by omega),
        show j / 8 = 7 by omega, show j % 8 = j - 8 - 8 - 8 - 8 - 8 - 8 - 8 by omega]

private theorem ofBytes_and (f g : Nat → Nat) (hf : ∀ i < 8, f i < 256) (hg : ∀ i < 8, g i < 256) :
    ofBytes f &&& ofBytes g = ofBytes (fun i => f i &&& g i) := by
  have hand : ∀ i < 8, (f i &&& g i) < 256 := fun i hi => lt_of_le_of_lt Nat.and_le_left (hf i hi)
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 64
  · rw [Nat.testBit_and, testBit_ofBytes _ hf j hj, testBit_ofBytes _ hg j hj,
        testBit_ofBytes _ hand j hj, Nat.testBit_and]
  · have h1 : ofBytes f &&& ofBytes g < 2 ^ 64 := lt_of_le_of_lt Nat.and_le_left (ofBytes_lt _ hf)
    have h2 : ofBytes (fun i => f i &&& g i) < 2 ^ 64 := ofBytes_lt _ hand
    have hpow : 2 ^ 64 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h1 hpow),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h2 hpow)]

private theorem ofBytes_mask_shift_1 (f : Nat → Nat) (hf : ∀ i < 8, f i < 256) :
    ((ofBytes f >>> 1) &&& 0x5555555555555555) = ofBytes (fun i => (f i >>> 1) &&& 0x55) := by
  have hm : (0x5555555555555555 : Nat) = ofBytes (fun _ => 0x55) := rfl
  have hf' : ∀ i < 8, (f i >>> 1) &&& 0x55 < 256 := fun i _ => lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [hm]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 64
  · rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_ofBytes _ (fun _ _ => by decide) j hj,
        testBit_ofBytes _ hf' j hj, Nat.testBit_and]
    by_cases h7 : j % 8 = 7
    · have h55 : (0x55 : Nat).testBit 7 = false := by decide
      rw [h7, h55, Bool.and_false, Bool.and_false]
    · have hjl : j + 1 < 64 := by omega
      have hdiv : (j + 1) / 8 = j / 8 := by omega
      have hmod : (j + 1) % 8 = j % 8 + 1 := by omega
      rw [Nat.add_comm 1 j, testBit_ofBytes _ hf (j + 1) hjl, hdiv, hmod, Nat.testBit_shiftRight,
          Nat.add_comm 1 (j % 8)]
  · have h1 : (ofBytes f >>> 1) &&& ofBytes (fun _ => 0x55) < 2 ^ 64 :=
      lt_of_le_of_lt Nat.and_le_right (ofBytes_lt _ fun _ _ => by decide)
    have h2 : ofBytes (fun i => (f i >>> 1) &&& 0x55) < 2 ^ 64 := ofBytes_lt _ hf'
    have hpow : 2 ^ 64 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h1 hpow),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h2 hpow)]

private theorem ofBytes_mask_shift_2 (f : Nat → Nat) (hf : ∀ i < 8, f i < 256) :
    ((ofBytes f >>> 2) &&& 0x3333333333333333) = ofBytes (fun i => (f i >>> 2) &&& 0x33) := by
  have hm : (0x3333333333333333 : Nat) = ofBytes (fun _ => 0x33) := rfl
  have hf' : ∀ i < 8, (f i >>> 2) &&& 0x33 < 256 := fun i _ => lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [hm]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 64
  · rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_ofBytes _ (fun _ _ => by decide) j hj,
        testBit_ofBytes _ hf' j hj, Nat.testBit_and]
    by_cases h6 : j % 8 ≥ 6
    · have h33 : ∀ k : Fin 8, k.val ≥ 6 → (0x33 : Nat).testBit k.val = false := by decide
      rw [h33 ⟨j % 8, Nat.mod_lt _ (by decide)⟩ h6, Bool.and_false, Bool.and_false]
    · have hjl : j + 2 < 64 := by omega
      have hdiv : (j + 2) / 8 = j / 8 := by omega
      have hmod : (j + 2) % 8 = j % 8 + 2 := by omega
      rw [Nat.add_comm 2 j, testBit_ofBytes _ hf (j + 2) hjl, hdiv, hmod, Nat.testBit_shiftRight,
          Nat.add_comm 2 (j % 8)]
  · have h1 : (ofBytes f >>> 2) &&& ofBytes (fun _ => 0x33) < 2 ^ 64 :=
      lt_of_le_of_lt Nat.and_le_right (ofBytes_lt _ fun _ _ => by decide)
    have h2 : ofBytes (fun i => (f i >>> 2) &&& 0x33) < 2 ^ 64 := ofBytes_lt _ hf'
    have hpow : 2 ^ 64 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h1 hpow),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h2 hpow)]

private theorem ofBytes_step3 (f : Nat → Nat) (hf : ∀ i < 8, f i ≤ 0x44 ∧ f i % 16 ≤ 4 ∧ f i / 16 ≤ 4) :
    ((ofBytes f + (ofBytes f >>> 4)) &&& 0x0f0f0f0f0f0f0f0f) =
      ofBytes (fun i => (f i + (f i >>> 4)) &&& 0x0f) := by
  let g (i : Nat) := f i / 16 + 16 * ((if i < 7 then f (i + 1) else 0) % 16)
  have hf256 : ∀ i < 8, f i < 256 := fun i hi => by have := (hf i hi).1; omega
  have hg256 : ∀ i < 8, g i < 256 := fun i hi => by
    have h1 := (hf i hi).2.2
    by_cases h7 : i < 7
    · have h2 := (hf (i + 1) (by omega)).2.1
      simp only [g, h7, ↓reduceIte]; omega
    · simp only [g, h7, ↓reduceIte]; omega
  have hsh : ofBytes f >>> 4 = ofBytes g := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 64
    · rw [Nat.testBit_shiftRight, testBit_ofBytes _ hg256 j hj, Nat.add_comm 4 j]
      by_cases hj4 : j + 4 < 64
      · rw [testBit_ofBytes _ hf256 (j + 4) hj4]
        have hlt16 : f (j / 8) / 16 < 16 := by have := (hf (j / 8) (by omega)).2.2; omega
        rw [show g (j / 8) = f (j / 8) / 16 + 2 ^ 4 * ((if j / 8 < 7 then f (j / 8 + 1) else 0) % 16) from rfl,
            testBit_add_mul_pow 4 _ _ (j % 8) hlt16]
        by_cases hm : j % 8 < 4
        · have hd : (j + 4) / 8 = j / 8 := by omega
          have hmod : (j + 4) % 8 = j % 8 + 4 := by omega
          rw [hd, hmod, ite_eq_left hm, show (16 : Nat) = 2 ^ 4 from rfl]
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
              show 2 ^ 4 * 2 ^ (j % 8) = 2 ^ (j % 8 + 4) by rw [← Nat.pow_add]; congr 1; omega]
        · have hd : (j + 4) / 8 = j / 8 + 1 := by omega
          have hmod : (j + 4) % 8 = j % 8 - 4 := by omega
          have hlt7 : j / 8 < 7 := by omega
          rw [hd, hmod, ite_eq_right hm, ite_eq_left hlt7]
          have hlt4 : j % 8 - 4 < 4 := by omega
          rw [show f (j / 8 + 1) % 16 = f (j / 8 + 1) &&& (2 ^ 4 - 1) from
                (Nat.and_two_pow_sub_one_eq_mod _ 4).symm,
              Nat.testBit_and, show (2 ^ 4 - 1 : Nat) = 15 from rfl,
              show (15 : Nat).testBit (j % 8 - 4) = true by
                have : ∀ k : Fin 4, (15 : Nat).testBit k.val = true := by decide
                exact this ⟨j % 8 - 4, hlt4⟩, Bool.and_true]
      · have hzero : ofBytes f < 2 ^ (j + 4) := by
          have h1 := ofBytes_lt f hf256
          have h2 : 2 ^ 64 ≤ 2 ^ (j + 4) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [Nat.testBit_eq_false_of_lt hzero]
        have hd : j / 8 = 7 := by omega
        have hm : j % 8 ≥ 4 := by omega
        simp only [g, hd, show ¬ (7 < 7) by omega, ↓reduceIte, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
        have hlt16 : f 7 / 16 < 2 ^ (j % 8) := by
          have hle := (hf 7 (by decide)).2.2
          have hp : 2 ^ 4 ≤ 2 ^ (j % 8) := Nat.pow_le_pow_right (by decide) hm
          omega
        exact (Nat.testBit_eq_false_of_lt hlt16).symm
    · have h1 : ofBytes f >>> 4 < 2 ^ 64 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact lt_of_le_of_lt (Nat.div_le_self _ _) (ofBytes_lt _ hf256)
      have h2 : ofBytes g < 2 ^ 64 := ofBytes_lt _ hg256
      have hpow : 2 ^ 64 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h1 hpow),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h2 hpow)]
  have hsum256 : ∀ i < 8, f i + g i < 256 := fun i hi => by
    have h1 := (hf i hi).1
    have h2 := (hf i hi).2.2
    by_cases h7 : i < 7
    · have h3 := (hf (i + 1) (by omega)).2.1
      simp only [g, h7, ↓reduceIte]; omega
    · simp only [g, h7, ↓reduceIte]; omega
  have hm : (0x0f0f0f0f0f0f0f0f : Nat) = ofBytes (fun _ => 0x0f) := rfl
  rw [hsh, ofBytes_add, hm, ofBytes_and _ _ hsum256 (fun _ _ => by decide)]
  apply ofBytes_congr
  intro i _
  have hmul : (f i + g i) % 16 = (f i + f i / 16) % 16 := by simp only [g]; omega
  rw [show (0x0f : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod, hmul, Nat.shiftRight_eq_div_pow]

private theorem swar_mul_hi (h : Nat → Nat) (hh : ∀ i < 8, h i ≤ 8) :
    ((ofBytes h * (0x0101010101010101 : Nat)) % 2 ^ 64) / 2 ^ 56 =
      h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 := by
  have h0 := hh 0 (by decide); have h1 := hh 1 (by decide)
  have h2 := hh 2 (by decide); have h3 := hh 3 (by decide)
  have h4 := hh 4 (by decide); have h5 := hh 5 (by decide)
  have h6 := hh 6 (by decide); have h7 := hh 7 (by decide)
  unfold ofBytes
  set p0 := h 0
  set p1 := h 0 + h 1
  set p2 := h 0 + h 1 + h 2
  set p3 := h 0 + h 1 + h 2 + h 3
  set p4 := h 0 + h 1 + h 2 + h 3 + h 4
  set p5 := h 0 + h 1 + h 2 + h 3 + h 4 + h 5
  set p6 := h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6
  set p7 := h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7
  set lo := p0 + 256 * (p1 + 256 * (p2 + 256 * (p3 + 256 * (p4 + 256 * (p5 + 256 * p6)))))
  set hi := (h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7) +
    256 * ((h 2 + h 3 + h 4 + h 5 + h 6 + h 7) +
    256 * ((h 3 + h 4 + h 5 + h 6 + h 7) +
    256 * ((h 4 + h 5 + h 6 + h 7) +
    256 * ((h 5 + h 6 + h 7) +
    256 * ((h 6 + h 7) + 256 * h 7)))))
  have hexp : (h 0 + 256 * (h 1 + 256 * (h 2 + 256 * (h 3 +
      256 * (h 4 + 256 * (h 5 + 256 * (h 6 + 256 * h 7))))))) * 0x0101010101010101 =
      lo + 2 ^ 56 * p7 + 2 ^ 64 * hi := by
    simp only [lo, hi, p0, p1, p2, p3, p4, p5, p6, p7]; omega
  have hlo : lo < 2 ^ 56 := by
    simp only [lo, p0, p1, p2, p3, p4, p5, p6]; omega
  rw [hexp, show lo + 2 ^ 56 * p7 + 2 ^ 64 * hi = (lo + 2 ^ 56 * p7) + 2 ^ 64 * hi by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : lo + 2 ^ 56 * p7 < 2 ^ 64),
      Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 56), Nat.div_eq_of_lt hlo, Nat.zero_add]

private theorem pop64_swar_eq (w : UInt64) :
    _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.pop64 w = pop64 w := by
  unfold _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.pop64
  set b := fun i => byteAt w i
  have hb256 : ∀ i < 8, b i < 256 := fun i _ => byteAt_lt w i
  have hs1p : ∀ i < 8, ((b i >>> 1) &&& 0x55) ≤ b i ∧ b i - ((b i >>> 1) &&& 0x55) < 256 :=
    fun i hi => swar_step1_props ⟨b i, hb256 i hi⟩
  let x1f := fun i => b i - ((b i >>> 1) &&& 0x55)
  have hx1_lt : ∀ i < 8, x1f i < 256 := fun i hi => (hs1p i hi).2
  have hx1_nat : (w - ((w >>> 1) &&& (0x5555555555555555 : UInt64))).toNat = ofBytes x1f := by
    have hshift : ((w >>> 1) &&& (0x5555555555555555 : UInt64)).toNat =
        ofBytes (fun i => (b i >>> 1) &&& 0x55) := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, show (1 : UInt64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by decide : 1 < 64),
          show (0x5555555555555555 : UInt64).toNat = 0x5555555555555555 from rfl,
          u64_byte_eq w, ofBytes_mask_shift_1 b hb256]
    have hsub_le : ((w >>> 1) &&& (0x5555555555555555 : UInt64)).toNat ≤ w.toNat := by
      rw [hshift, u64_byte_eq w]
      exact ofBytes_le _ _ fun i hi => (hs1p i hi).1
    rw [UInt64.toNat_sub_of_le _ _ hsub_le, hshift, u64_byte_eq w]
    exact ofBytes_sub _ _ fun i hi => (hs1p i hi).1
  let x2f := fun i => (x1f i &&& 0x33) + ((x1f i >>> 2) &&& 0x33)
  have hx2p : ∀ i < 8, x2f i ≤ 0x44 ∧ x2f i % 16 ≤ 4 ∧ x2f i / 16 ≤ 4 :=
    fun i hi => swar_step2_props ⟨b i, hb256 i hi⟩
  have hx2_lt : ∀ i < 8, x2f i < 256 := fun i hi => by have := (hx2p i hi).1; omega
  set x1 : UInt64 := w - ((w >>> 1) &&& (0x5555555555555555 : UInt64))
  have hx2_nat : ((x1 &&& (0x3333333333333333 : UInt64)) +
      ((x1 >>> 2) &&& (0x3333333333333333 : UInt64))).toNat = ofBytes x2f := by
    have ha : (x1 &&& (0x3333333333333333 : UInt64)).toNat = ofBytes (fun i => x1f i &&& 0x33) := by
      rw [UInt64.toNat_and, hx1_nat, show (0x3333333333333333 : UInt64).toNat = ofBytes (fun _ => 0x33) from rfl]
      exact ofBytes_and _ _ hx1_lt (fun _ _ => by decide)
    have hb2 : ((x1 >>> 2) &&& (0x3333333333333333 : UInt64)).toNat =
        ofBytes (fun i => (x1f i >>> 2) &&& 0x33) := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, show (2 : UInt64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by decide : 2 < 64), hx1_nat,
          show (0x3333333333333333 : UInt64).toNat = 0x3333333333333333 from rfl]
      exact ofBytes_mask_shift_2 x1f hx1_lt
    rw [UInt64.toNat_add, ha, hb2, ofBytes_add]
    exact Nat.mod_eq_of_lt (ofBytes_lt _ hx2_lt)
  set x2 : UInt64 := (x1 &&& (0x3333333333333333 : UInt64)) + ((x1 >>> 2) &&& (0x3333333333333333 : UInt64))
  let x3f := fun i => (x2f i + (x2f i >>> 4)) &&& 0x0f
  have hx3_eq : ∀ i < 8, x3f i = pop8[b i]! := fun i hi => swarByte_ok ⟨b i, hb256 i hi⟩
  have hx3_le : ∀ i < 8, x3f i ≤ 8 := fun i hi => by rw [hx3_eq i hi]; exact swar_pop8_le ⟨b i, hb256 i hi⟩
  have hx3_nat : ((x2 + (x2 >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)).toNat = ofBytes x3f := by
    have hsh4 : (x2 >>> 4).toNat = ofBytes x2f >>> 4 := by
      rw [UInt64.toNat_shiftRight, show (4 : UInt64).toNat = 4 from rfl,
          Nat.mod_eq_of_lt (by decide : 4 < 64), hx2_nat]
    have hadd_lt : (x2.toNat + (x2 >>> 4).toNat) < 2 ^ 64 := by
      rw [hx2_nat, hsh4]
      have ht : x2f 7 ≤ 0x44 := (hx2p 7 (by decide)).1
      have h0 := hx2_lt 0 (by decide); have h1' := hx2_lt 1 (by decide)
      have h2' := hx2_lt 2 (by decide); have h3 := hx2_lt 3 (by decide)
      have h4 := hx2_lt 4 (by decide); have h5 := hx2_lt 5 (by decide)
      have h6 := hx2_lt 6 (by decide)
      have hlt64 : ofBytes x2f < 0x45 * 2 ^ 56 := by simp only [ofBytes]; omega
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [UInt64.toNat_and, UInt64.toNat_add, Nat.mod_eq_of_lt hadd_lt, hx2_nat, hsh4,
        show (0x0f0f0f0f0f0f0f0f : UInt64).toNat = 0x0f0f0f0f0f0f0f0f from rfl]
    exact ofBytes_step3 x2f hx2p
  set x3 : UInt64 := (x2 + (x2 >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  dsimp only
  change ((x3 * (0x0101010101010101 : UInt64)) >>> 56).toNat = pop64 w
  rw [UInt64.toNat_shiftRight, UInt64.toNat_mul, show (56 : UInt64).toNat = 56 from rfl,
      Nat.mod_eq_of_lt (by decide : 56 < 64), Nat.shiftRight_eq_div_pow,
      hx3_nat, show (0x0101010101010101 : UInt64).toNat = 0x0101010101010101 from rfl,
      swar_mul_hi x3f hx3_le,
      hx3_eq 0 (by decide), hx3_eq 1 (by decide), hx3_eq 2 (by decide), hx3_eq 3 (by decide),
      hx3_eq 4 (by decide), hx3_eq 5 (by decide), hx3_eq 6 (by decide), hx3_eq 7 (by decide)]
  unfold pop64
  by_cases hw : w = 0
  · subst hw
    dsimp only [b]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hpop0 : pop8[0]! = 0 := by decide
    have hbeq : ∀ i : Nat, byteAt (0 : UInt64) i = 0 := fun i => by unfold byteAt; simp
    simp only [hbeq, hpop0]
  · have hbeq : (w == 0) = false := by
      cases h : (w == 0) with | false => rfl | true => exact (hw (eq_of_beq h)).elim
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem testBit_zero_eq (x : Nat) : x.testBit 0 = decide (x % 2 = 1) := by
  have h1 : (1 : Nat) &&& x = x % 2 := Nat.and_comm 1 x ▸ Nat.and_one_is_mod x
  change ((1 &&& (x >>> 0)) != 0) = decide (x % 2 = 1)
  rw [Nat.shiftRight_zero, h1]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> rfl

private theorem testBit_succ_eq (x c : Nat) : x.testBit (c + 1) = (x / 2).testBit c := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow,
    show 2 ^ (c + 1) = 2 * 2 ^ c by rw [Nat.pow_succ'], ← Nat.div_div_eq_div_mul]

private theorem add_eq_pow_sub_one_and_eq_zero (M A B : Nat) (h : A + B = 2 ^ M - 1) :
    A &&& B = 0 := by
  induction M generalizing A B with
  | zero =>
    have ha : A = 0 := by omega
    subst ha; rw [Nat.zero_and]
  | succ m ih =>
    have hp : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have : 1 ≤ 2 ^ m := Nat.pow_pos (by decide)
      rw [Nat.pow_succ']; omega
    have hdiv : A / 2 + B / 2 = 2 ^ m - 1 := by omega
    apply Nat.eq_of_testBit_eq
    intro j
    cases j with
    | zero =>
      rw [Nat.testBit_and, testBit_zero_eq, testBit_zero_eq, Nat.zero_testBit]
      rcases Nat.mod_two_eq_zero_or_one A with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one B with hb | hb
      · simp only [ha, hb]; omega
      · simp only [ha, hb]; decide
      · simp only [ha, hb]; decide
      · simp only [ha, hb]; omega
    | succ k =>
      have hk := congrArg (fun z => z.testBit k) (ih (A / 2) (B / 2) hdiv)
      rw [Nat.testBit_and, Nat.zero_testBit] at hk
      rw [Nat.testBit_and, Nat.zero_testBit, testBit_succ_eq, testBit_succ_eq, hk]

private theorem testBit_mul_two_pow (k m j : Nat) :
    (2 ^ k * m).testBit j = if j < k then false else m.testBit (j - k) := by
  have h1 : 2 ^ k * m = 0 + 2 ^ k * m := by omega
  rw [h1, testBit_add_mul_pow k 0 m j (Nat.pow_pos (by decide))]
  by_cases hj : j < k
  · simp [hj]
  · simp [hj]

private theorem decomp_at_ctz (w : UInt64) (hw : w ≠ 0) :
    let k := ctz64 w
    k < 64 ∧ ∃ q, w.toNat = 2 ^ k * (2 * q + 1) ∧ 2 ^ k * (2 * q + 1) < 2 ^ 64 := by
  obtain ⟨hk, hbit, hmin⟩ := ctz64_spec w hw
  set k := ctz64 w
  have heq : w.toNat = 2 ^ k * (w.toNat / 2 ^ k) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_mul_two_pow]
    by_cases hj : j < k
    · rw [ite_eq_left hj, ← bit64_eq_testBit _ (lt_trans hj hk)]
      exact hmin j hj
    · rw [ite_eq_right hj]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        ← Nat.pow_add, show k + (j - k) = j by omega]
  have htb0 : (w.toNat / 2 ^ k).testBit 0 = true := by
    have ht : w.toNat.testBit k = true := (bit64_eq_testBit w hk).symm.trans hbit
    unfold Nat.testBit at ht ⊢
    rw [Nat.shiftRight_zero, ← Nat.shiftRight_eq_div_pow]
    exact ht
  rw [testBit_zero_eq, decide_eq_true_eq] at htb0
  set q := (w.toNat / 2 ^ k) / 2
  have hm_eq : w.toNat / 2 ^ k = 2 * q + 1 := by omega
  have hfin : w.toNat = 2 ^ k * (2 * q + 1) := by rw [← hm_eq, ← heq]
  have hlt := w.toBitVec.isLt
  exact ⟨hk, q, hfin, hfin ▸ hlt⟩

private theorem ctz64_swar_eq (w : UInt64) :
    _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.ctz64 w = ctz64 w := by
  unfold _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.ctz64
  by_cases hw : w = 0
  · subst hw
    have hzero : ctz64 0 = 64 := by decide
    simp only [beq_self_eq_true, ↓reduceIte]
    exact hzero.symm
  · obtain ⟨hk, q, hdecomp, hlt⟩ := decomp_at_ctz w hw
    set k := ctz64 w
    have hbeq : (w == 0) = false := by
      cases h : (w == 0) with | false => rfl | true => exact (hw (eq_of_beq h)).elim
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [pop64_swar_eq]
    have h0w : (0 - w).toNat = 2 ^ 64 - w.toNat := by
      have hpos : 0 < w.toNat := by
        rw [hdecomp]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
      have hwlt := w.toBitVec.isLt
      rw [UInt64.sub_def]
      change ((0 : BitVec 64) - w.toBitVec).toNat = 2 ^ 64 - w.toNat
      rw [BitVec.toNat_sub]
      change (2 ^ 64 - w.toNat + 0) % 2 ^ 64 = 2 ^ 64 - w.toNat
      rw [Nat.add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    have h264 : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hneg_decomp : (0 - w).toNat = 2 ^ k * (2 ^ (64 - k) - (2 * q + 1)) := by
      rw [h0w, hdecomp, h264, Nat.mul_sub]
    have heven : 2 ^ (64 - k) = 2 * 2 ^ (63 - k) := by
      rw [show 64 - k = 1 + (63 - k) by omega, Nat.pow_add, Nat.pow_one]
    have hlt_m : 2 * q + 1 < 2 ^ (64 - k) := by
      have : 2 ^ k * (2 * q + 1) < 2 ^ k * 2 ^ (64 - k) := by rw [← h264]; exact hlt
      exact Nat.lt_of_mul_lt_mul_left this
    set r := (2 ^ (64 - k) - (2 * q + 1)) / 2
    have hr_eq : 2 ^ (64 - k) - (2 * q + 1) = 2 * r + 1 := by omega
    have hsum : q + r = 2 ^ (63 - k) - 1 := by omega
    have hand_qr : q &&& r = 0 := add_eq_pow_sub_one_and_eq_zero (63 - k) q r hsum
    have hand_low : (2 * q + 1) &&& (2 * r + 1) = 1 := by
      apply Nat.eq_of_testBit_eq; intro j
      cases j with
      | zero =>
        rw [Nat.testBit_and, testBit_zero_eq, testBit_zero_eq, show (1 : Nat).testBit 0 = true by decide]
        simp
      | succ t =>
        have hk0 := congrArg (fun z => z.testBit t) hand_qr
        rw [Nat.testBit_and, Nat.zero_testBit] at hk0
        have h1t : (1 : Nat).testBit (t + 1) = false := by
          have hp : 1 < 2 ^ (t + 1) := by
            have := Nat.pow_pos (by decide : 0 < 2) (n := t)
            rw [Nat.pow_succ']; omega
          exact Nat.testBit_eq_false_of_lt hp
        rw [Nat.testBit_and, h1t, testBit_succ_eq, testBit_succ_eq,
            show (2 * q + 1) / 2 = q by omega, show (2 * r + 1) / 2 = r by omega, hk0]
    have hand_w : (w &&& (0 - w)).toNat = 2 ^ k := by
      rw [UInt64.toNat_and, hdecomp, hneg_decomp, hr_eq]
      have hmul_and : (2 ^ k * (2 * q + 1)) &&& (2 ^ k * (2 * r + 1)) = 2 ^ k * ((2 * q + 1) &&& (2 * r + 1)) := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_and, testBit_mul_two_pow, testBit_mul_two_pow, testBit_mul_two_pow]
        by_cases hj : j < k <;> simp [hj, Nat.testBit_and]
      rw [hmul_and, hand_low, Nat.mul_one]
    have hsub1 : ((w &&& (0 - w)) - 1).toNat = 2 ^ k - 1 := by
      have h1le : (1 : UInt64).toNat ≤ (w &&& (0 - w)).toNat := by
        rw [hand_w]; exact Nat.pow_pos (by decide)
      rw [UInt64.toNat_sub_of_le _ _ h1le, hand_w]; rfl
    rw [pop64_eq]
    have hflt : (List.finRange 64).filter (fun i => bit64 ((w &&& (0 - w)) - 1) i.val) =
        (List.finRange 64).filter (fun i => decide (i.val < k)) := by
      apply List.filter_congr
      intro i _
      rw [bit64_eq_testBit _ i.isLt, hsub1]
      clear hdecomp hlt h0w hneg_decomp heven hlt_m hr_eq hsum hand_qr hand_low hand_w hsub1
      have hk1 : ∀ a b : Nat, b < a → (2 ^ a - 1).testBit b = true := by
        intro a b hb
        induction a generalizing b with
        | zero => omega
        | succ m ihm =>
          have hpow : 2 ^ (m + 1) - 1 = 1 + 2 * (2 ^ m - 1) := by
            have := Nat.pow_pos (by decide : 0 < 2) (n := m)
            rw [Nat.pow_succ']; omega
          cases b with
          | zero => rw [hpow, testBit_zero_eq]; simp
          | succ c =>
            rw [hpow, testBit_succ_eq, show (1 + 2 * (2 ^ m - 1)) / 2 = 2 ^ m - 1 by omega]
            exact ihm c (by omega)
      by_cases hik : i.val < k
      · simp [hik, hk1 k i.val hik]
      · simp [hik]
    rw [hflt]
    have hlen : ∀ (m : Nat), m < 64 → ((List.finRange 64).filter fun i : Fin 64 => decide (i.val < m)).length = m := by
      decide
    exact hlen k hk

private theorem bit64_clear_lowest (w : UInt64) (hw : w ≠ 0) (i : Fin 64) :
    bit64 (w &&& (w - 1)) i.val = (decide (i.val ≠ ctz64 w) && bit64 w i.val) := by
  obtain ⟨hk, q, hdecomp, _⟩ := decomp_at_ctz w hw
  set k := ctz64 w
  have h1le : (1 : UInt64).toNat ≤ w.toNat := by
    rw [hdecomp]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have hw1 : (w - 1).toNat = (2 ^ k - 1) + 2 ^ k * (2 * q) := by
    rw [UInt64.toNat_sub_of_le _ _ h1le, hdecomp]
    change 2 ^ k * (2 * q + 1) - 1 = 2 ^ k - 1 + 2 ^ k * (2 * q)
    have hp := Nat.pow_pos (by decide : 0 < 2) (n := k)
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [bit64_and _ _ i.isLt, bit64_eq_testBit _ i.isLt, bit64_eq_testBit _ i.isLt, hw1, hdecomp,
      testBit_add_mul_pow k _ _ i.val (by have := Nat.pow_pos (by decide : 0 < 2) (n := k); omega),
      testBit_mul_two_pow]
  by_cases hlt : i.val < k
  · simp [hlt, show i.val ≠ k by omega]
  · by_cases heq : i.val = k
    · rw [heq]
      simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, ne_eq, not_true_eq_false, decide_false,
        Bool.false_and]
      have h2q : (2 * q).testBit 0 = false := by rw [testBit_zero_eq]; simp
      rw [h2q, Bool.and_false]
    · have hgt : 1 ≤ i.val - k := by omega
      have hsub : (2 * q).testBit (i.val - k) = (2 * q + 1).testBit (i.val - k) := by
        rw [show i.val - k = (i.val - k - 1) + 1 by omega, testBit_succ_eq, testBit_succ_eq,
            show (2 * q) / 2 = q by omega, show (2 * q + 1) / 2 = q by omega]
      simp [hlt, heq, hsub]

private theorem setBits_clear_lowest (w : UInt64) (hw : w ≠ 0) :
    (List.finRange 64).filter (fun i => bit64 w i.val) =
      ⟨ctz64 w, (ctz64_spec w hw).1⟩ ::
        (List.finRange 64).filter (fun i => bit64 (w &&& (w - 1)) i.val) := by
  obtain ⟨hk, hbit, hmin⟩ := ctz64_spec w hw
  set k := ctz64 w
  have hsplit : List.finRange 64 =
      (List.finRange 64).take k ++ ⟨k, hk⟩ :: (List.finRange 64).drop (k + 1) := by
    have hidx : k < (List.finRange 64).length := by simp [hk]
    have h1 := List.take_append_drop k (List.finRange 64)
    have h2 : (List.finRange 64).drop k = (List.finRange 64)[k]'hidx :: (List.finRange 64).drop (k + 1) :=
      List.drop_eq_getElem_cons hidx
    rw [h2] at h1
    simpa [List.getElem_finRange] using h1.symm
  have htake0 : ∀ x ∈ (List.finRange 64).take k, bit64 w x.val = false := by
    intro x hx
    have hxlt : x.val < k := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hlen : i < k := by rw [List.length_take, List.length_finRange] at hi; omega
      simp [List.getElem_take, List.getElem_finRange, hlen]
    exact hmin x.val hxlt
  have htake1 : ∀ x ∈ (List.finRange 64).take k, bit64 (w &&& (w - 1)) x.val = false := by
    intro x hx
    rw [bit64_clear_lowest w hw x, htake0 x hx, Bool.and_false]
  have hf0 : ((List.finRange 64).take k).filter (fun i => bit64 w i.val) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by simp [htake0 x hx]
  have hf1 : ((List.finRange 64).take k).filter (fun i => bit64 (w &&& (w - 1)) i.val) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by simp [htake1 x hx]
  have hdrop : ((List.finRange 64).drop (k + 1)).filter (fun i => bit64 w i.val) =
      ((List.finRange 64).drop (k + 1)).filter (fun i => bit64 (w &&& (w - 1)) i.val) := by
    apply List.filter_congr
    intro x hx
    have hxgt : k < x.val := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]; omega
    rw [bit64_clear_lowest w hw x, show decide (x.val ≠ k) = true by simp [Nat.ne_of_gt hxgt],
        Bool.true_and]
  have hself : bit64 (w &&& (w - 1)) (⟨k, hk⟩ : Fin 64).val = false := by
    rw [bit64_clear_lowest w hw ⟨k, hk⟩]; simp [k]
  conv_lhs => rw [hsplit, List.filter_append, List.filter_cons, hf0, List.nil_append, ite_eq_left hbit, hdrop]
  conv_rhs =>
    rw [hsplit, List.filter_append, List.filter_cons, hf1, List.nil_append,
        ite_eq_right (by simp [hself])]

private theorem allBits64_swar_eq (w : UInt64) (P : Nat → Bool) :
    _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.allBits64 w P = allBits64 w P := by
  suffices h : ∀ (m : Nat) (x : UInt64),
      ((List.finRange 64).filter fun i => bit64 x i.val).length ≤ m →
      (_root_.DiskCovering.N29.Lower.NativeKernel.Bitset.allBits64Aux m x P = true ↔
        ∀ i : Fin 64, bit64 x i.val = true → P i.val = true) by
    apply Bool.eq_iff_iff.mpr
    rw [_root_.DiskCovering.N29.Lower.NativeKernel.Bitset.allBits64, allBits64_iff]
    exact h 64 w (by
      have := List.length_filter_le (fun i : Fin 64 => bit64 w i.val) (List.finRange 64)
      simpa using this)
  intro m
  induction m with
  | zero =>
    intro x hlen
    have hnil : (List.finRange 64).filter (fun i => bit64 x i.val) = [] :=
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    simp only [_root_.DiskCovering.N29.Lower.NativeKernel.Bitset.allBits64Aux, true_iff]
    intro i hi
    have hmem : i ∈ (List.finRange 64).filter (fun j => bit64 x j.val) :=
      List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩
    rw [hnil] at hmem; cases hmem
  | succ k ih =>
    intro x hlen
    unfold _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.allBits64Aux
    by_cases hx : x = 0
    · subst hx
      simp only [beq_self_eq_true, ↓reduceIte, true_iff]
      intro i hi; rw [bit64_zero i.val i.isLt] at hi; contradiction
    · have hbeq : (x == 0) = false := by
        cases h : (x == 0) with | false => rfl | true => exact (hx (eq_of_beq h)).elim
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
      have hsplit := setBits_clear_lowest x hx
      have hlen' : ((List.finRange 64).filter fun i => bit64 (x &&& (x - 1)) i.val).length ≤ k := by
        rw [hsplit, List.length_cons] at hlen; omega
      rw [ctz64_swar_eq, ih _ hlen']
      constructor
      · rintro ⟨hp, hall⟩ i hi
        by_cases heq : i.val = ctz64 x
        · rw [heq]; exact hp
        · exact hall i (by rw [bit64_clear_lowest x hx i]; simp [heq, hi])
      · intro h
        refine ⟨h ⟨ctz64 x, (ctz64_spec x hx).1⟩ (ctz64_spec x hx).2.1, fun i hi => ?_⟩
        rw [bit64_clear_lowest x hx i, Bool.and_eq_true] at hi
        exact h i hi.2

private theorem foldBits64_swar_eq {α : Type} (w : UInt64) (f : α → Nat → α) (acc : α) :
    _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.foldBits64 w f acc = foldBits64 w f acc := by
  rw [foldBits64_eq]
  suffices h : ∀ (m : Nat) (x : UInt64) (a : α),
      ((List.finRange 64).filter fun i => bit64 x i.val).length ≤ m →
      _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.foldBits64Aux m x f a =
        (((List.finRange 64).filter fun i => bit64 x i.val).map Fin.val).foldl f a by
    exact h 64 w acc (by
      have := List.length_filter_le (fun i : Fin 64 => bit64 w i.val) (List.finRange 64)
      simpa using this)
  intro m
  induction m with
  | zero =>
    intro x a hlen
    have hnil : (List.finRange 64).filter (fun i => bit64 x i.val) = [] :=
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    simp [_root_.DiskCovering.N29.Lower.NativeKernel.Bitset.foldBits64Aux, hnil]
  | succ k ih =>
    intro x a hlen
    unfold _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.foldBits64Aux
    by_cases hx : x = 0
    · subst hx
      have hf0 : (List.finRange 64).filter (fun i => bit64 0 i.val) = [] :=
        List.filter_eq_nil_iff.mpr fun i _ => by simp [bit64_zero i.val i.isLt]
      simp [hf0]
    · have hbeq : (x == 0) = false := by
        cases h : (x == 0) with | false => rfl | true => exact (hx (eq_of_beq h)).elim
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hsplit := setBits_clear_lowest x hx
      have hlen' : ((List.finRange 64).filter fun i => bit64 (x &&& (x - 1)) i.val).length ≤ k := by
        rw [hsplit, List.length_cons] at hlen; omega
      rw [ctz64_swar_eq, ih _ _ hlen', hsplit, List.map_cons, List.foldl_cons]

def revCodes : Array Nat := (codes.map Int.toNat).reverse

def toK10Face (p : F64) : _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.K10Face :=
  { idx := p.idx.val
    word := p.word
    bit := p.bit
    notBit := p.notBit
    edges := p.edges
    e0 := p.e0.val
    e1 := p.e1.val
    e2 := p.e2.val
    e0b := p.e0b
    e1b := p.e1b
    e2b := p.e2b
    d10 := p.d10
    d11 := p.d11
    d12 := p.d12 }

def k10Tables : _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.K10Tables :=
  { pool := pool64.toArray.map toK10Face
    adj := Array.ofFn fun e : EdgeIndex => ((adj64.get e).map toK10Face).toArray
    adjM0 := adjM0.toArray
    adjM1 := adjM1.toArray
    adjM2 := adjM2.toArray
    notAdjM0 := notAdjM0.toArray
    notAdjM1 := notAdjM1.toArray
    notAdjM2 := notAdjM2.toArray
    bnd64 := bnd64
    poseRanks := poseRanks.toArray.map (·.toArray)
    posePows := posePows.toArray.map (·.toArray)
    codes := revCodes }

private theorem codes_strict_desc :
    ∀ i : Fin 3212, (codes[i.val + 1]?.getD 0).toNat < (codes[i.val]?.getD 0).toNat := by
  native_decide

private theorem revCodes_at :
    ∀ z : Id, revCodes.getD z.val 0 = (codes[3212 - z.val]?.getD 0).toNat := by
  native_decide

private theorem k10Tables_pool_get (i : FaceIndex) :
    k10Tables.pool.getD i.val default = toK10Face (pool64.get i) := by
  have hi : i.val < (pool64.toArray.map toK10Face).size := by simp
  change (pool64.toArray.map toK10Face).getD i.val default = toK10Face (pool64.get i)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Array.getElem_map,
      Vector.getElem_toArray (by simp)]
  rfl

private theorem k10Tables_adj_get (e : EdgeIndex) :
    k10Tables.adj.getD e.val #[] = ((adj64.get e).map toK10Face).toArray := by
  have he : e.val < (Array.ofFn fun x : EdgeIndex => ((adj64.get x).map toK10Face).toArray).size := by
    simp
  change (Array.ofFn fun x : EdgeIndex => ((adj64.get x).map toK10Face).toArray).getD e.val #[] = _
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem he, Array.getElem_ofFn]
  rfl

private theorem k10Tables_adjM0 (e : EdgeIndex) : k10Tables.adjM0.getD e.val 0 = adjM0.get e := by
  change adjM0.toArray.getD e.val 0 = adjM0.get e
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp), Vector.getElem_toArray (by simp)]
  rfl

private theorem k10Tables_adjM1 (e : EdgeIndex) : k10Tables.adjM1.getD e.val 0 = adjM1.get e := by
  change adjM1.toArray.getD e.val 0 = adjM1.get e
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp), Vector.getElem_toArray (by simp)]
  rfl

private theorem k10Tables_adjM2 (e : EdgeIndex) : k10Tables.adjM2.getD e.val 0 = adjM2.get e := by
  change adjM2.toArray.getD e.val 0 = adjM2.get e
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp), Vector.getElem_toArray (by simp)]
  rfl

private theorem k10Tables_notAdjM0 (e : EdgeIndex) :
    k10Tables.notAdjM0.getD e.val 0 = notAdjM0.get e := by
  change notAdjM0.toArray.getD e.val 0 = notAdjM0.get e
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp), Vector.getElem_toArray (by simp)]
  rfl

private theorem k10Tables_notAdjM1 (e : EdgeIndex) :
    k10Tables.notAdjM1.getD e.val 0 = notAdjM1.get e := by
  change notAdjM1.toArray.getD e.val 0 = notAdjM1.get e
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp), Vector.getElem_toArray (by simp)]
  rfl

private theorem k10Tables_notAdjM2 (e : EdgeIndex) :
    k10Tables.notAdjM2.getD e.val 0 = notAdjM2.get e := by
  change notAdjM2.toArray.getD e.val 0 = notAdjM2.get e
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp), Vector.getElem_toArray (by simp)]
  rfl

private theorem k10Tables_poseRanks_get (p : Pose) (i : FaceIndex) :
    (k10Tables.poseRanks.getD p.val #[]).getD i.val 286 = (poseRanks.get p).get i := by
  have hp : (poseRanks.toArray.map (·.toArray)).getD p.val #[] = (poseRanks.get p).toArray := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp), Array.getElem_map,
        Vector.getElem_toArray (by simp)]
    rfl
  change ((poseRanks.toArray.map (·.toArray)).getD p.val #[]).getD i.val 286 = (poseRanks.get p).get i
  rw [hp, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp), Vector.getElem_toArray (by simp)]
  rfl

private theorem k10Tables_posePows_get (p : Pose) (i : FaceIndex) :
    (k10Tables.posePows.getD p.val #[]).getD i.val 0 = (posePows.get p).get i := by
  have hp : (posePows.toArray.map (·.toArray)).getD p.val #[] = (posePows.get p).toArray := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp), Array.getElem_map,
        Vector.getElem_toArray (by simp)]
    rfl
  change ((posePows.toArray.map (·.toArray)).getD p.val #[]).getD i.val 0 = (posePows.get p).get i
  rw [hp, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp), Vector.getElem_toArray (by simp)]
  rfl

private theorem k10MaskEdgeAvail_eq (e : EdgeIndex) (a0 a1 a2 : UInt64) :
    _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10MaskEdgeAvail k10Tables e.val a0 a1 a2 =
      maskEdgeAvail e a0 a1 a2 := by
  unfold _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10MaskEdgeAvail maskEdgeAvail
  rw [k10Tables_notAdjM0, k10Tables_notAdjM1, k10Tables_notAdjM2]

private theorem k10MarkForced_eq (e : EdgeIndex) (nu0 nu1 nu2 nvis f0 f1 f2 : UInt64) :
    _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10MarkForced k10Tables e.val nu0 nu1 nu2 nvis f0 f1 f2 =
      markForcedEdge e nu0 nu1 nu2 nvis f0 f1 f2 := by
  unfold _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10MarkForced markForcedEdge
  rw [k10Tables_adj_get, ← Array.foldl_toList, List.toList_toArray, List.foldl_map]
  rfl

private theorem k10SetBit3_eq (w0 w1 w2 : UInt64) (p : F64) :
    _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10SetBit3 w0 w1 w2 (toK10Face p) =
      setBit3 w0 w1 w2 p := rfl

private theorem k10ClrBit3_eq (w0 w1 w2 : UInt64) (p : F64) :
    _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10ClrBit3 w0 w1 w2 (toK10Face p) =
      clrBit3 w0 w1 w2 p := rfl

private theorem k10StepState_eq (u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil : UInt64) (p : F64) :
    _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10StepState
        k10Tables u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil (toK10Face p) =
      stepState u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil p := by
  unfold _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10StepState stepState
  rw [k10SetBit3_eq, k10ClrBit3_eq, k10ClrBit3_eq, show k10Tables.bnd64 = bnd64 from rfl,
      show (toK10Face p).edges = p.edges from rfl,
      show (toK10Face p).e0 = p.e0.val from rfl,
      show (toK10Face p).e1 = p.e1.val from rfl,
      show (toK10Face p).e2 = p.e2.val from rfl,
      show (toK10Face p).e0b = p.e0b from rfl,
      show (toK10Face p).e1b = p.e1b from rfl,
      show (toK10Face p).e2b = p.e2b from rfl]
  simp only [k10MaskEdgeAvail_eq, k10MarkForced_eq]

private theorem k10EdgeDegreeNat_eq (a0 a1 a2 : UInt64) (e : Nat) :
    _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10EdgeDegreeNat k10Tables a0 a1 a2 e =
      edgeDegreeNat a0 a1 a2 e := by
  unfold _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10EdgeDegreeNat edgeDegreeNat
  by_cases he : e < 63
  · simp only [he, ↓reduceIte, ↓reduceDIte, edgeDegree]
    rw [pop64_swar_eq, pop64_swar_eq, pop64_swar_eq,
        k10Tables_adjM0 ⟨e, he⟩, k10Tables_adjM1 ⟨e, he⟩, k10Tables_adjM2 ⟨e, he⟩]
  · simp [he]

private theorem k10BestDebt_eq (dm a0 a1 a2 : UInt64) :
    _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10BestDebt k10Tables dm a0 a1 a2 =
      bestDebtEdge dm a0 a1 a2 := by
  unfold _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10BestDebt bestDebtEdge
  rw [foldBits64_swar_eq]
  simp only [k10EdgeDegreeNat_eq]

private theorem k10LeafBestAux_eq (idxs : List FaceIndex) :
    ∀ (p k : Nat) (acc : Nat × Nat), p + k = 120 →
      _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10LeafBestAux k10Tables (idxs.map Fin.val) p acc k =
        ((List.finRange 120).drop p).foldl (fun (bestMin, bestKey) q =>
          let rArr := poseRanks.get q
          let mn := idxs.foldl (fun m i => min m (rArr.get i)) 286
          if mn ≤ bestMin then
            let pArr := posePows.get q
            let key := idxs.foldl (fun acc i => acc + pArr.get i) 0
            if bestKey < key then (mn, key) else (bestMin, bestKey)
          else (bestMin, bestKey)) acc := by
  intro p k
  induction k generalizing p with
  | zero =>
    intro acc hp
    have hdrop : (List.finRange 120).drop p = [] := List.drop_eq_nil_iff.mpr (by simp; omega)
    simp [_root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10LeafBestAux, hdrop]
  | succ m ih =>
    intro acc hp
    rcases acc with ⟨bestMin, bestKey⟩
    have hlt : p < (List.finRange 120).length := by simp; omega
    have hdrop : (List.finRange 120).drop p = ⟨p, by omega⟩ :: (List.finRange 120).drop (p + 1) := by
      have h := List.drop_eq_getElem_cons hlt
      simpa [List.getElem_finRange] using h
    rw [hdrop, List.foldl_cons]
    unfold _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10LeafBestAux
    dsimp only
    rw [ih (p + 1) _ (by omega)]
    congr 1
    have hmn : (idxs.map Fin.val).foldl (fun m i => min m ((k10Tables.poseRanks.getD p #[]).getD i 286)) 286 =
        idxs.foldl (fun m i => min m ((poseRanks.get ⟨p, by omega⟩).get i)) 286 := by
      rw [List.foldl_map]
      apply congrArg (fun f => List.foldl f 286 idxs)
      funext a i
      rw [k10Tables_poseRanks_get ⟨p, by omega⟩ i]
    have hkey : (idxs.map Fin.val).foldl (fun s i => s + (k10Tables.posePows.getD p #[]).getD i 0) 0 =
        idxs.foldl (fun acc i => acc + (posePows.get ⟨p, by omega⟩).get i) 0 := by
      rw [List.foldl_map]
      apply congrArg (fun f => List.foldl f 0 idxs)
      funext a i
      rw [k10Tables_posePows_get ⟨p, by omega⟩ i]
    rw [hmn, hkey]

private theorem k10FindCode_sound (key lo hi k z : Nat)
    (h : _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10FindCode revCodes key lo hi k = some z) :
    z < hi ∧ revCodes.getD z 0 = key := by
  induction k generalizing lo hi with
  | zero => simp [_root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10FindCode] at h
  | succ m ih =>
    unfold _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10FindCode at h
    split at h
    · contradiction
    · dsimp only at h
      have hlt : lo < hi := by omega
      have hmid : (lo + hi) / 2 < hi := by omega
      split at h
      · rename_i heq
        cases h
        exact ⟨hmid, of_decide_eq_true heq⟩
      · split at h
        · exact ih ((lo + hi) / 2 + 1) hi h
        · obtain ⟨hz, hk⟩ := ih lo ((lo + hi) / 2) h
          exact ⟨lt_trans hz hmid, hk⟩

private theorem codes_desc_of_lt {a b : Id} (h : a.val < b.val) :
    (codes[b.val]?.getD 0).toNat < (codes[a.val]?.getD 0).toNat := by
  have step : ∀ d : Nat, ∀ x y : Id, y.val = x.val + d + 1 →
      (codes[y.val]?.getD 0).toNat < (codes[x.val]?.getD 0).toNat := by
    intro d
    induction d with
    | zero =>
      intro x y hy
      have hx : x.val < 3212 := by omega
      have h1 := codes_strict_desc ⟨x.val, hx⟩
      simpa [hy] using h1
    | succ d' ih =>
      intro x y hy
      have hz : x.val + d' + 1 < 3213 := by omega
      have h1 := ih x ⟨x.val + d' + 1, hz⟩ rfl
      have h2 := codes_strict_desc ⟨x.val + d' + 1, by omega⟩
      have h3 : (codes[y.val]?.getD 0).toNat < (codes[x.val + d' + 1]?.getD 0).toNat := by
        simpa [hy, Nat.add_assoc] using h2
      exact lt_trans h3 h1
  obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d + 1 := ⟨b.val - a.val - 1, by omega⟩
  exact step d a b hd

private theorem findCode_of_mem (key : Nat) (j : Id) (hj : (codes[j.val]?.getD 0).toNat = key) :
    ∀ k lo hi, lo ≤ j.val → j.val < hi → hi ≤ 3213 → hi - lo < 2 ^ k →
      ∃ z, z < 3213 ∧ findCode key lo hi k = some z := by
  intro k
  induction k with
  | zero =>
    intro lo hi hlo hhi _ hlt
    omega
  | succ m ih =>
    intro lo hi hlo hhi hle3213 hlt
    unfold findCode
    have hge : ¬ (lo ≥ hi) := by omega
    simp only [hge, ↓reduceIte]
    set mid := (lo + hi) / 2
    have hmid_lt : mid < 3213 := by omega
    have hlo_mid : lo ≤ mid := by omega
    have hmid_hi : mid < hi := by omega
    by_cases heq : (codes[mid]?.getD 0).toNat = key
    · exact ⟨mid, hmid_lt, by simp [heq]⟩
    · have hne : ¬ ((codes[mid]?.getD 0).toNat = key) := heq
      simp only [hne, ↓reduceIte]
      by_cases hltv : (codes[mid]?.getD 0).toNat < key
      · simp only [hltv, ↓reduceIte]
        have hjlt : j.val < mid := by
          by_contra hnot
          have hge_mid : mid ≤ j.val := by omega
          rcases Nat.eq_or_lt_of_le hge_mid with heqm | hltm
          · exact False.elim (hne (by rw [heqm]; exact hj))
          · have hd := codes_desc_of_lt (a := ⟨mid, hmid_lt⟩) (b := j) hltm
            dsimp only at hd
            rw [show (j.val : Nat) = ↑j from rfl, hj] at hd
            exact False.elim (Nat.lt_asymm hd hltv)
        have hpow : mid - lo < 2 ^ m := by omega
        exact ih lo mid hlo hjlt (le_trans (le_of_lt hmid_hi) hle3213) hpow
      · simp only [hltv, ↓reduceIte]
        have hjgt : mid < j.val := by
          by_contra hnot
          have hle_mid : j.val ≤ mid := by omega
          rcases Nat.eq_or_lt_of_le hle_mid with heqm | hltm
          · exact False.elim (hne (by rw [← heqm]; exact hj))
          · have hd := codes_desc_of_lt (a := j) (b := ⟨mid, hmid_lt⟩) hltm
            dsimp only at hd
            rw [show (j.val : Nat) = ↑j from rfl, hj] at hd
            exact False.elim (Nat.lt_irrefl _ (lt_of_le_of_lt (Nat.not_lt.mp hltv) hd))
        have hpow : hi - (mid + 1) < 2 ^ m := by omega
        exact ih (mid + 1) hi (by omega) hhi hle3213 hpow

private theorem k10LeafCheck_implies_leafCheck (idxs : List FaceIndex)
    (hok : _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10LeafCheck k10Tables (idxs.map Fin.val) = true) :
    leafCheck idxs = true := by
  unfold _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10LeafCheck at hok
  have hpair : _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10LeafBestAux
      k10Tables (idxs.map Fin.val) 0 (286, 0) 120 = leafBestPair idxs := by
    rw [k10LeafBestAux_eq idxs 0 120 (286, 0) (by decide)]
    rfl
  rw [hpair] at hok
  cases hfind : _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10FindCode
      k10Tables.codes (leafBestPair idxs).2 0 3213 13 with
  | none => rw [hfind] at hok; simp at hok
  | some z =>
    rw [hfind] at hok
    have hz : z < 3213 := of_decide_eq_true hok
    have hcod := (k10FindCode_sound (leafBestPair idxs).2 0 3213 13 z hfind).2
    have hrev := revCodes_at ⟨z, hz⟩
    have hj : (codes[3212 - z]?.getD 0).toNat = (leafBestPair idxs).2 := hrev.symm.trans hcod
    obtain ⟨w, hw, hfw⟩ := findCode_of_mem (leafBestPair idxs).2 ⟨3212 - z, by omega⟩ hj
      13 0 3213 (by omega) (by omega) (le_refl _) (by decide)
    unfold leafCheck
    rw [hfw]
    exact decide_eq_true hw

private theorem k10Dfs_implies_dfsFast (n : Nat) :
    ∀ (idxs : List FaceIndex) (u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil : UInt64)
      (sCard skelCard d10 d11 d12 : Nat),
      _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10Dfs
        k10Tables (idxs.map Fin.val) u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil
        sCard skelCard d10 d11 d12 n = true →
      dfsFast idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil sCard skelCard d10 d11 d12 n = true := by
  induction n with
  | zero =>
    intro idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil sCard skelCard d10 d11 d12 hok
    unfold _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10Dfs at hok
    unfold dfsFast
    change (if skelCard != 26 || (bnd64 &&& vis) != bnd64 || (vis &&& fil) != vis ||
        (f0 ||| f1 ||| f2) != 0 || d10 < 4 || d10 > 9 || d11 < 4 || d11 > 9 ||
        d12 < 4 || d12 > 9 then true else
        _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10LeafCheck k10Tables (idxs.map Fin.val)) = true at hok
    split at hok
    · rename_i hbad; simp [hbad]
    · rename_i hgood
      rw [ite_eq_right hgood]
      exact k10LeafCheck_implies_leafCheck idxs hok
  | succ k ih =>
    intro idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil sCard skelCard d10 d11 d12 hok
    unfold _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10Dfs at hok
    unfold dfsFast
    dsimp only at hok ⊢
    by_cases hgt : skelCard > 26
    · simp [hgt]
    · simp only [hgt, ↓reduceIte] at hok ⊢
      by_cases hf : ((f0 ||| f1 ||| f2) != 0) = true
      · rw [ite_eq_left hf] at hok ⊢
        rw [pop64_swar_eq, pop64_swar_eq, pop64_swar_eq] at hok
        by_cases hcard : sCard + pop64 f0 + pop64 f1 + pop64 f2 > 14
        · simp [hcard]
        · simp only [hcard, ↓reduceIte] at hok ⊢
          rw [ctz64_swar_eq, ctz64_swar_eq, ctz64_swar_eq] at hok
          set fi := if f0 != 0 then ctz64 f0 else if f1 != 0 then 64 + ctz64 f1 else 128 + ctz64 f2
          by_cases hfi : fi < 151
          · simp only [hfi, ↓reduceIte, ↓reduceDIte] at hok ⊢
            rw [k10Tables_pool_get ⟨fi, hfi⟩] at hok
            have his : _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10IsBit3
                a0 a1 a2 (toK10Face (pool64.get ⟨fi, hfi⟩)) =
                isBit3 a0 a1 a2 (pool64.get ⟨fi, hfi⟩) := rfl
            rw [his] at hok
            by_cases hav : (!isBit3 a0 a1 a2 (pool64.get ⟨fi, hfi⟩)) = true
            · simp [hav]
            · simp only [hav, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              rw [k10StepState_eq] at hok
              dsimp only [toK10Face] at hok
              exact ih ((pool64.get ⟨fi, hfi⟩).idx :: idxs) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hok
          · simp [hfi]
      · rw [ite_eq_right hf] at hok ⊢
        change _ at hok
        rw [show k10Tables.bnd64 = bnd64 from rfl, k10BestDebt_eq] at hok
        set be := bestDebtEdge ((bnd64 ||| vis) &&& (~~~ fil)) a0 a1 a2
        by_cases h0 : (be.1 == 0) = true
        · rw [ite_eq_left h0]
        · rw [ite_eq_right h0] at hok ⊢
          have hc_eq : (if be.2 < 63 then
                (a0 &&& k10Tables.adjM0.getD be.2 0,
                 a1 &&& k10Tables.adjM1.getD be.2 0,
                 a2 &&& k10Tables.adjM2.getD be.2 0)
              else (a0, a1, a2)) =
              (if h : be.2 < 63 then
                (a0 &&& adjM0.get ⟨be.2, h⟩, a1 &&& adjM1.get ⟨be.2, h⟩, a2 &&& adjM2.get ⟨be.2, h⟩)
              else (a0, a1, a2)) := by
            by_cases hbe : be.2 < 63
            · simp only [hbe, ↓reduceIte, ↓reduceDIte, k10Tables_adjM0 ⟨be.2, hbe⟩,
                k10Tables_adjM1 ⟨be.2, hbe⟩, k10Tables_adjM2 ⟨be.2, hbe⟩]
            · simp [hbe]
          rw [hc_eq] at hok
          generalize (if h : be.2 < 63 then
            (a0 &&& adjM0.get ⟨be.2, h⟩, a1 &&& adjM1.get ⟨be.2, h⟩, a2 &&& adjM2.get ⟨be.2, h⟩)
            else (a0, a1, a2)) = cs at hok ⊢
          rw [allBits64_swar_eq, allBits64_swar_eq, allBits64_swar_eq] at hok
          simp only [Bool.and_eq_true, allBits64_iff] at hok
          obtain ⟨⟨h0ok, h1ok⟩, h2ok⟩ := hok
          unfold allMask3
          simp only [Bool.and_eq_true, allBits64_iff]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro i hbit
            by_cases hi : i.val < 151
            · have hk1 := h0ok i hbit
              simp only [hi, ↓reduceIte, ↓reduceDIte] at hk1 ⊢
              rw [k10Tables_pool_get ⟨i.val, hi⟩, k10StepState_eq] at hk1
              dsimp only [toK10Face] at hk1
              exact ih ((pool64.get ⟨i.val, hi⟩).idx :: idxs) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk1
            · simp [hi]
          · intro i hbit
            by_cases hi : 64 + i.val < 151
            · have hk1 := h1ok i hbit
              simp only [hi, ↓reduceIte, ↓reduceDIte] at hk1 ⊢
              rw [k10Tables_pool_get ⟨64 + i.val, hi⟩, k10StepState_eq] at hk1
              dsimp only [toK10Face] at hk1
              exact ih ((pool64.get ⟨64 + i.val, hi⟩).idx :: idxs) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk1
            · simp [hi]
          · intro i hbit
            by_cases hi : 128 + i.val < 151
            · have hk1 := h2ok i hbit
              simp only [hi, ↓reduceIte, ↓reduceDIte] at hk1 ⊢
              rw [k10Tables_pool_get ⟨128 + i.val, hi⟩, k10StepState_eq] at hk1
              dsimp only [toK10Face] at hk1
              exact ih ((pool64.get ⟨128 + i.val, hi⟩).idx :: idxs) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk1
            · simp [hi]

@[no_expose] def fastSearch (s : Complex) (n : ℕ) : Bool :=
  let (idxs, u0, u1, u2, a0, a1, a2, f0, f1, f2, vis, fil) := initState s
  _root_.DiskCovering.N29.Lower.NativeKernel.Bitset.k10Dfs
    k10Tables (idxs.map Fin.val) u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil
    s.card (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s).card
    (atVertex s ⟨10, by decide⟩) (atVertex s ⟨11, by decide⟩) (atVertex s ⟨12, by decide⟩) n

theorem fastSearch_sound {s : Complex} (hsub : ∀ f ∈ s, f ∈ pool) (n : ℕ)
    (hok : fastSearch s n = true) : search s n = true := by
  unfold fastSearch at hok
  dsimp only at hok
  have hdfs := k10Dfs_implies_dfsFast n (initState s).1 _ _ _ _ _ _ _ _ _ _ _
    s.card (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s).card
    (atVertex s ⟨10, by decide⟩) (atVertex s ⟨11, by decide⟩) (atVertex s ⟨12, by decide⟩) hok
  dsimp only [initState] at hdfs
  obtain ⟨hu, _⟩ := fold_setBit3_spec (fun i => decide (faceAt i ∈ s))
  obtain ⟨ha, hahi⟩ := fold_setBit3_spec (fun i => available s (faceAt i))
  obtain ⟨hf, hfhi⟩ := fold_setBit3_spec (fun i => join s (faceAt i))
  obtain ⟨hv, hvhi⟩ := fold_edge64_spec (fun e => decide (edgeAt e ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s))
  obtain ⟨hfl, hflhi⟩ := fold_edge64_spec (fun e => decide (quota (edgeAt e) ≤ atEdge s (edgeAt e)))
  have hfaces : (((List.finRange 151).filter fun i => decide (faceAt i ∈ s)).map faceAt).toFinset = s := by
    ext f
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hf
      have hmem := hsub f hf
      rw [← faceOrder] at hmem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
      exact ⟨i, hf, rfl⟩
  have hst : StateOk s ((List.finRange 151).filter fun i => decide (faceAt i ∈ s)) _ _ _ _ _ _ _ _ _ _ _
      s.card (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.skeleton s).card
      (atVertex s ⟨10, by decide⟩) (atVertex s ⟨11, by decide⟩) (atVertex s ⟨12, by decide⟩) :=
    { nodup := (List.nodup_finRange 151).filter _
      faces := hfaces
      hUsed := hu
      hAvail := ha
      hAvailHi := hahi
      hForced := hf
      hForcedHi := hfhi
      hVis := hv
      hVisHi := hvhi
      hFil := hfl
      hFilHi := hflhi
      hCard := rfl
      hSkel := rfl
      hD10 := rfl
      hD11 := rfl
      hD12 := rfl }
  exact dfsFast_sound n hst hdfs

end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.RootThreePacked
