module

public import DiskCovering.N29.Lower.B15.K11.CensusSeed
public import DiskCovering.N29.Lower.NativeKernel
public import DiskCovering.Exact.Certificate.FastBitset64
meta import DiskCovering.N29.Lower.B15.K11.CensusSeed
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.Exact.Certificate.FastBitset64

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Native


open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed
open DiskCovering.N29.Lower.Classification.CensusBits
open DiskCovering.N29.Lower.NativeKernel
open DiskCovering.Exact.Certificate.FastBitset64

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

/-! ### 1. Precomputed `K11Tables` for `B15/K11` -/

def faceAt (i : FaceIndex) : Face := (encodedAt i).1

def faceAtNat (x : Nat) : Face :=
  if h : x < 166 then faceAt ⟨x, h⟩ else ∅

def mask64W (n w : Nat) : UInt64 :=
  UInt64.ofNat ((n >>> (64 * w)) % (2 ^ 64))

def mkK11Face (idx : FaceIndex) : K11.K11Face :=
  let (f, sh) := encodedAt idx
  let es := addressesFin 69 sh
  let e0 := (es[0]?.map Fin.val).getD 0
  let e1 := (es[1]?.map Fin.val).getD 0
  let e2 := (es[2]?.map Fin.val).getD 0
  let b : UInt64 := (1 : UInt64) <<< (idx.val % 64).toUInt64
  { idx := idx.val
    word := idx.val / 64
    bit := b
    notBit := ~~~ b
    eMask0 := mask64W sh 0
    eMask1 := mask64W sh 1
    e0 := e0, e1 := e1, e2 := e2
    e0w := e0 / 64, e1w := e1 / 64, e2w := e2 / 64
    e0b := (1 : UInt64) <<< (e0 % 64).toUInt64
    e1b := (1 : UInt64) <<< (e1 % 64).toUInt64
    e2b := (1 : UInt64) <<< (e2 % 64).toUInt64
    d0 := if interiorSite 0 ∈ f then 1 else 0
    d1 := if interiorSite 1 ∈ f then 1 else 0
    d2 := if interiorSite 2 ∈ f then 1 else 0 }

@[noinline] def k11Pool : Array K11.K11Face := Array.ofFn mkK11Face

@[noinline] def k11Adj : Array (Array K11.K11Face) :=
  Array.ofFn fun e : EdgeIndex =>
    let nm := neighborBook.get e
    ((List.finRange 166).filterMap fun idx =>
      if nm.testBit idx.val then some (k11Pool.getD idx.val default) else none).toArray

@[noinline] def k11Tables : K11.K11Tables :=
  { pool := k11Pool
    adj := k11Adj
    adjM0 := Array.ofFn fun e : EdgeIndex => mask64W (neighborBook.get e) 0
    adjM1 := Array.ofFn fun e : EdgeIndex => mask64W (neighborBook.get e) 1
    adjM2 := Array.ofFn fun e : EdgeIndex => mask64W (neighborBook.get e) 2
    notAdjM0 := Array.ofFn fun e : EdgeIndex => ~~~ (mask64W (neighborBook.get e) 0)
    notAdjM1 := Array.ofFn fun e : EdgeIndex => ~~~ (mask64W (neighborBook.get e) 1)
    notAdjM2 := Array.ofFn fun e : EdgeIndex => ~~~ (mask64W (neighborBook.get e) 2)
    bnd0 := mask64W boundaryBits 0
    bnd1 := mask64W boundaryBits 1
    poseRanks := Array.ofFn fun p : Pose =>
      let tbl := tables.get p
      Array.ofFn fun idx : FaceIndex =>
        let pw := tbl[mask (faceAt idx)]?.getD 0
        if pw == 0 then 364 else 363 - pw.log2
    posePows := Array.ofFn fun p : Pose =>
      let tbl := tables.get p
      Array.ofFn fun idx : FaceIndex => tbl[mask (faceAt idx)]?.getD 0
    codes := codes.map Int.toNat }

/-! ### 2. Concrete table invariants (verified once by `native_decide`) -/

private theorem faceOrder : (List.finRange 166).map faceAt = pool := by native_decide
private theorem pool_nodup : pool.Nodup := by native_decide
private theorem two_nodup : two.Nodup := by native_decide
private theorem inner_face_at : faceAt ⟨165, by decide⟩ = innerFace := by native_decide

private theorem pool_fields :
    ∀ i : FaceIndex,
      let p := k11Tables.pool.getD i.val default
      p.idx = i.val ∧
      p.word = i.val / 64 ∧
      p.bit = (1 : UInt64) <<< (i.val % 64).toUInt64 ∧
      p.notBit = ~~~ ((1 : UInt64) <<< (i.val % 64).toUInt64) ∧
      p.e0 < 69 ∧ p.e1 < 69 ∧ p.e2 < 69 ∧
      p.e0w = p.e0 / 64 ∧ p.e1w = p.e1 / 64 ∧ p.e2w = p.e2 / 64 ∧
      p.e0b = (1 : UInt64) <<< (p.e0 % 64).toUInt64 ∧
      p.e1b = (1 : UInt64) <<< (p.e1 % 64).toUInt64 ∧
      p.e2b = (1 : UInt64) <<< (p.e2 % 64).toUInt64 ∧
      p.d0 = (if interiorSite 0 ∈ faceAt i then 1 else 0) ∧
      p.d1 = (if interiorSite 1 ∈ faceAt i then 1 else 0) ∧
      p.d2 = (if interiorSite 2 ∈ faceAt i then 1 else 0) := by
  native_decide

private theorem entries_three_edges :
    (List.finRange 166).all (fun i =>
      let p := k11Tables.pool.getD i.val default
      if h : p.e0 < 69 ∧ p.e1 < 69 ∧ p.e2 < 69 then
        let e0 := edgeAt ⟨p.e0, h.1⟩
        let e1 := edgeAt ⟨p.e1, h.2.1⟩
        let e2 := edgeAt ⟨p.e2, h.2.2⟩
        decide ((faceAt i).powersetCard 2 = {e0, e1, e2} ∧ e0 ≠ e1 ∧ e0 ≠ e2 ∧ e1 ≠ e2)
      else false) = true := by
  native_decide

private theorem edges_spec :
    ∀ (i : FaceIndex) (e : EdgeIndex),
      let p := k11Tables.pool.getD i.val default
      bit2 p.eMask0 p.eMask1 e.val = decide (edgeAt e ⊆ faceAt i) := by
  native_decide

private theorem edges1_hi :
    ∀ (i : FaceIndex) (k : Fin 64), 5 ≤ k.val →
      bit64 (k11Tables.pool.getD i.val default).eMask1 k.val = false := by
  native_decide

private theorem bnd_spec :
    ∀ e : EdgeIndex, bit2 k11Tables.bnd0 k11Tables.bnd1 e.val = decide (edgeAt e ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.boundary) := by
  native_decide

private theorem bnd1_hi :
    ∀ k : Fin 64, 5 ≤ k.val → bit64 k11Tables.bnd1 k.val = false := by
  native_decide

private theorem adjM_spec :
    ∀ (e : EdgeIndex) (i : FaceIndex),
      bit3 (k11Tables.adjM0.getD e.val 0) (k11Tables.adjM1.getD e.val 0)
        (k11Tables.adjM2.getD e.val 0) i.val = decide (edgeAt e ⊆ faceAt i) := by
  native_decide

private theorem notAdjM_spec :
    ∀ (e : EdgeIndex) (i : FaceIndex),
      bit3 (k11Tables.notAdjM0.getD e.val 0) (k11Tables.notAdjM1.getD e.val 0)
        (k11Tables.notAdjM2.getD e.val 0) i.val = !decide (edgeAt e ⊆ faceAt i) := by
  native_decide

private theorem adj_mem_spec :
    ∀ (e : EdgeIndex) (i : FaceIndex),
      ((k11Tables.adj.getD e.val #[]).toList.any fun q => decide (q.idx = i.val)) =
        decide (edgeAt e ⊆ faceAt i) := by
  native_decide

private theorem adj_all_pool (e : EdgeIndex) :
    ∀ q ∈ (k11Tables.adj.getD e.val #[]).toList,
      ∃ _ : q.idx < 166, q = k11Tables.pool.getD q.idx default := by
  intro q hq
  have hget : k11Tables.adj.getD e.val #[] = k11Adj[e.val]'(by simp [k11Adj]) := by
    change k11Adj.getD e.val #[] = _
    simp [Array.getD, k11Adj, e.isLt]
  rw [hget] at hq
  have hof : k11Adj[e.val]'(by simp [k11Adj]) =
      ((List.finRange 166).filterMap fun idx =>
        if (neighborBook.get e).testBit idx.val then some (k11Pool.getD idx.val default) else none).toArray := by
    unfold k11Adj
    exact Array.getElem_ofFn _
  rw [hof, List.toList_toArray, List.mem_filterMap] at hq
  obtain ⟨idx, _, hidx⟩ := hq
  by_cases htb : (neighborBook.get e).testBit idx.val = true
  · simp only [htb, ↓reduceIte, Option.some.injEq] at hidx
    subst hidx
    have hpi : (k11Pool.getD idx.val default).idx = idx.val := (pool_fields idx).1
    refine ⟨by rw [hpi]; exact idx.isLt, ?_⟩
    change k11Pool.getD idx.val default = k11Pool.getD (k11Pool.getD idx.val default).idx default
    rw [hpi]
  · simp only [htb, ↓reduceIte, reduceCtorEq] at hidx

private theorem triples_len_nodup :
    DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.triples.length = 364 ∧ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.triples.Nodup := by native_decide

set_option exponentiation.threshold 512 in
private theorem codes_spec :
    ∀ k : Id,
      k11Tables.codes.getD k.val 0 = (codes[k.val]?.getD 0).toNat ∧
      (codes[k.val]?.getD 0).toNat < 2 ^ 364 := by
  native_decide

private theorem pose_table_spec :
    ∀ (p : Pose) (i : FaceIndex),
      let r := (k11Tables.poseRanks.getD p.val #[]).getD i.val 364
      let pw := (k11Tables.posePows.getD p.val #[]).getD i.val 0
      r < 364 ∧
      pw = 2 ^ (363 - r) ∧
      (tables.get p)[mask (faceAt i)]?.getD 0 = pw ∧
      (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.triples[r]?.getD ∅).map (embedding p) = faceAt i := by
  native_decide

attribute [local irreducible] two pool k11Pool k11Adj k11Tables tables codes DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.triples

/-! ### 3. Index, bitset, and `K11` primitive helpers -/

private theorem k11_pop8_eq : K11.pop8 = pop8 := by native_decide
private theorem k11_ctz8_eq : K11.ctz8 = ctz8 := by native_decide
private theorem k11_bits8_eq : K11.bits8 = bits8 := by native_decide

private theorem k11_pop64_eq (x : UInt64) : K11.pop64 x = pop64 x := by
  unfold K11.pop64 pop64 K11.byteAt byteAt; rw [k11_pop8_eq]

private theorem k11_ctz64Aux_eq (x : UInt64) (n : Nat) : K11.ctz64Aux x n = ctz64Aux x n := by
  induction n with
  | zero => rfl
  | succ m ih => unfold K11.ctz64Aux ctz64Aux K11.byteAt byteAt; rw [k11_ctz8_eq, ih]

private theorem k11_ctz64_eq (x : UInt64) : K11.ctz64 x = ctz64 x := k11_ctz64Aux_eq x 8

private theorem k11_allBits64Aux_eq (x : UInt64) (f : Nat → Bool) (n : Nat) :
    K11.allBits64Aux x f n = allBits64Aux x f n := by
  induction n with
  | zero => rfl
  | succ m ih => unfold K11.allBits64Aux allBits64Aux K11.byteAt byteAt; rw [k11_bits8_eq, ih]

private theorem k11_allBits64_eq (x : UInt64) (f : Nat → Bool) :
    K11.allBits64 x f = allBits64 x f := by
  unfold K11.allBits64 allBits64; rw [k11_allBits64Aux_eq]

private theorem k11_foldBits64Aux_eq {α : Type} (x : UInt64) (f : α → Nat → α) (acc : α) (n : Nat) :
    K11.foldBits64Aux x f acc n = foldBits64Aux x f acc n := by
  induction n generalizing acc with
  | zero => rfl
  | succ m ih =>
    unfold K11.foldBits64Aux foldBits64Aux K11.byteAt byteAt
    dsimp only; rw [k11_bits8_eq, ih]

private theorem k11_foldBits64_eq {α : Type} (x : UInt64) (f : α → Nat → α) (acc : α) :
    K11.foldBits64 x f acc = foldBits64 x f acc := by
  unfold K11.foldBits64 foldBits64; rw [k11_foldBits64Aux_eq]

private theorem faceAt_mem (i : FaceIndex) : faceAt i ∈ pool :=
  faceOrder ▸ List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩

private theorem faceAt_inj {i j : FaceIndex} (h : faceAt i = faceAt j) : i = j := by
  have nd : ((List.finRange 166).map faceAt).Nodup := faceOrder.symm ▸ pool_nodup
  exact (List.nodup_map_iff_inj_on (List.nodup_finRange 166)).mp nd
    i (List.mem_finRange _) j (List.mem_finRange _) h

private theorem edgeAt_inj {i j : EdgeIndex} (h : edgeAt i = edgeAt j) : i = j := by
  have nd : ((List.finRange 69).map edgeAt).Nodup := edgeOrder.symm ▸ two_nodup
  exact (List.nodup_map_iff_inj_on (List.nodup_finRange 69)).mp nd
    i (List.mem_finRange _) j (List.mem_finRange _) h

private theorem incidence (s : Complex) (i : EdgeIndex) :
    edgeAt i ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s ↔ 0 < atEdge s (edgeAt i) := by
  rw [DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton, Finset.mem_biUnion, atEdge, Finset.card_pos]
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

private theorem bit2_or (x0 x1 y0 y1 : UInt64) {i : Nat} (hi : i < 128) :
    bit2 (x0 ||| y0) (x1 ||| y1) i = (bit2 x0 x1 i || bit2 y0 y1 i) := by
  unfold bit2
  by_cases h0 : i < 64
  · simp [h0, bit64_or _ _ h0]
  · simp [h0, bit64_or _ _ (show i - 64 < 64 by omega)]

private theorem bit2_and (x0 x1 y0 y1 : UInt64) {i : Nat} (hi : i < 128) :
    bit2 (x0 &&& y0) (x1 &&& y1) i = (bit2 x0 x1 i && bit2 y0 y1 i) := by
  unfold bit2
  by_cases h0 : i < 64
  · simp [h0, bit64_and _ _ h0]
  · simp [h0, bit64_and _ _ (show i - 64 < 64 by omega)]

private theorem bit3_and (x0 x1 x2 y0 y1 y2 : UInt64) {i : Nat} (hi : i < 192) :
    bit3 (x0 &&& y0) (x1 &&& y1) (x2 &&& y2) i = (bit3 x0 x1 x2 i && bit3 y0 y1 y2 i) := by
  unfold bit3
  by_cases h0 : i < 64
  · simp [h0, bit64_and _ _ h0]
  · by_cases h1 : i < 128
    · simp [h0, h1, bit64_and _ _ (show i - 64 < 64 by omega)]
    · simp [h0, h1, bit64_and _ _ (show i - 128 < 64 by omega)]

private theorem isEdgeSet_eq (v0 v1 : UInt64) (e : EdgeIndex) :
    K11.isEdgeSet v0 v1 (e.val / 64) ((1 : UInt64) <<< (e.val % 64).toUInt64) = bit2 v0 v1 e.val := by
  unfold K11.isEdgeSet bit2
  by_cases h0 : e.val < 64
  · have hw : e.val / 64 = 0 := by omega
    have hm : e.val % 64 = e.val := Nat.mod_eq_of_lt h0
    simp only [h0, hw, hm, beq_self_eq_true, ↓reduceIte]
    exact and_shift_bne_zero v0 h0
  · have hw : e.val / 64 = 1 := by have := e.isLt; omega
    have hm : e.val % 64 = e.val - 64 := by have := e.isLt; omega
    have hlt : e.val - 64 < 64 := by have := e.isLt; omega
    simp only [h0, hw, hm, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact and_shift_bne_zero v1 hlt

private theorem isBit3_eq (w0 w1 w2 : UInt64) (i : FaceIndex) :
    K11.isBit3 w0 w1 w2 (k11Tables.pool.getD i.val default) = bit3 w0 w1 w2 i.val := by
  obtain ⟨_, hword, hbit, _⟩ := pool_fields i
  unfold K11.isBit3 bit3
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
    · have hw : i.val / 64 = 2 := by have := i.isLt; omega
      have hm : i.val % 64 = i.val - 128 := by have := i.isLt; omega
      have hlt : i.val - 128 < 64 := by have := i.isLt; omega
      simp only [h0, h1, hw, hm, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      exact and_shift_bne_zero w2 hlt

private theorem bit3_setBit3 (w0 w1 w2 : UInt64) (j i : FaceIndex) :
    let r := K11.setBit3 w0 w1 w2 (k11Tables.pool.getD j.val default)
    bit3 r.1 r.2.1 r.2.2 i.val = (bit3 w0 w1 w2 i.val || decide (i = j)) := by
  obtain ⟨_, hword, hbit, _⟩ := pool_fields j
  dsimp only
  unfold K11.setBit3 bit3
  rw [hword, hbit]
  by_cases hj0 : j.val < 64
  · have hw : j.val / 64 = 0 := by omega
    have hm : j.val % 64 = j.val := Nat.mod_eq_of_lt hj0
    simp only [hw, hm, beq_self_eq_true, ↓reduceIte]
    by_cases hi0 : i.val < 64
    · simp only [hi0, ↓reduceIte, bit64_or _ _ hi0, bit64_one_shiftLeft hj0 hi0]
      congr 1; apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff, eq_comm]
    · by_cases hi1 : i.val < 128
      · have hne : i ≠ j := fun h => hi0 (h ▸ hj0)
        simp [hi0, hi1, hne]
      · have hne : i ≠ j := fun h => hi0 (h ▸ hj0)
        simp [hi0, hi1, hne]
  · by_cases hj1 : j.val < 128
    · have hw : j.val / 64 = 1 := by omega
      have hm : j.val % 64 = j.val - 64 := by omega
      have hlt : j.val - 64 < 64 := by omega
      simp only [hw, hm, show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hi0 : i.val < 64
      · have hne : i ≠ j := fun h => hj0 (h ▸ hi0)
        simp [hi0, hne]
      · by_cases hi1 : i.val < 128
        · have hsub : i.val - 64 < 64 := by omega
          simp only [hi0, hi1, ↓reduceIte, bit64_or _ _ hsub, bit64_one_shiftLeft hlt hsub]
          congr 1; apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, Fin.ext_iff]; omega
        · have hne : i ≠ j := fun h => hi1 (h ▸ hj1)
          simp [hi0, hi1, hne]
    · have hw : j.val / 64 = 2 := by have := j.isLt; omega
      have hm : j.val % 64 = j.val - 128 := by have := j.isLt; omega
      have hlt : j.val - 128 < 64 := by have := j.isLt; omega
      simp only [hw, hm, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hi0 : i.val < 64
      · have hne : i ≠ j := fun h => hj0 (h ▸ hi0)
        simp [hi0, hne]
      · by_cases hi1 : i.val < 128
        · have hne : i ≠ j := fun h => hj1 (h ▸ hi1)
          simp [hi0, hi1, hne]
        · have hsub : i.val - 128 < 64 := by have := i.isLt; omega
          simp only [hi0, hi1, ↓reduceIte, bit64_or _ _ hsub, bit64_one_shiftLeft hlt hsub]
          congr 1; apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, Fin.ext_iff]; omega

private theorem setBit3_hi (w0 w1 w2 : UInt64) (j : FaceIndex)
    (hhi : ∀ k : Fin 64, 166 ≤ 128 + k.val → bit64 w2 k.val = false) :
    ∀ k : Fin 64, 166 ≤ 128 + k.val →
      bit64 (K11.setBit3 w0 w1 w2 (k11Tables.pool.getD j.val default)).2.2 k.val = false := by
  obtain ⟨_, hword, hbit, _⟩ := pool_fields j
  intro k hk
  unfold K11.setBit3
  rw [hword, hbit]
  by_cases hj0 : j.val < 64
  · have hw : j.val / 64 = 0 := by omega
    simp [hw, hhi k hk]
  · by_cases hj1 : j.val < 128
    · have hw : j.val / 64 = 1 := by omega
      simp [hw, hhi k hk]
    · have hw : j.val / 64 = 2 := by have := j.isLt; omega
      have hm : j.val % 64 = j.val - 128 := by have := j.isLt; omega
      have hlt : j.val - 128 < 64 := by have := j.isLt; omega
      simp only [hw, hm, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, bit64_or _ _ k.isLt, hhi k hk,
        bit64_one_shiftLeft hlt k.isLt, Bool.false_or]
      exact decide_eq_false (by have := j.isLt; omega)

private theorem bit3_clrBit3 (w0 w1 w2 : UInt64) (j i : FaceIndex) :
    let r := K11.clrBit3 w0 w1 w2 (k11Tables.pool.getD j.val default)
    bit3 r.1 r.2.1 r.2.2 i.val = (bit3 w0 w1 w2 i.val && decide (i ≠ j)) := by
  obtain ⟨_, hword, _, hnotBit, _⟩ := pool_fields j
  dsimp only
  unfold K11.clrBit3 bit3
  rw [hword, hnotBit]
  by_cases hj0 : j.val < 64
  · have hw : j.val / 64 = 0 := by omega
    have hm : j.val % 64 = j.val := Nat.mod_eq_of_lt hj0
    simp only [hw, hm, beq_self_eq_true, ↓reduceIte]
    by_cases hi0 : i.val < 64
    · simp only [hi0, ↓reduceIte, bit64_and _ _ hi0, bit64_complement _ hi0,
        bit64_one_shiftLeft hj0 hi0]
      congr 1; apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, ne_eq, Fin.ext_iff]; omega
    · by_cases hi1 : i.val < 128
      · have hne : i ≠ j := fun h => hi0 (h ▸ hj0)
        simp [hi0, hi1, hne]
      · have hne : i ≠ j := fun h => hi0 (h ▸ hj0)
        simp [hi0, hi1, hne]
  · by_cases hj1 : j.val < 128
    · have hw : j.val / 64 = 1 := by omega
      have hm : j.val % 64 = j.val - 64 := by omega
      have hlt : j.val - 64 < 64 := by omega
      simp only [hw, hm, show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hi0 : i.val < 64
      · have hne : i ≠ j := fun h => hj0 (h ▸ hi0)
        simp [hi0, hne]
      · by_cases hi1 : i.val < 128
        · have hsub : i.val - 64 < 64 := by omega
          simp only [hi0, hi1, ↓reduceIte, bit64_and _ _ hsub, bit64_complement _ hsub,
            bit64_one_shiftLeft hlt hsub]
          congr 1; apply Bool.eq_iff_iff.mpr
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, ne_eq, Fin.ext_iff]; omega
        · have hne : i ≠ j := fun h => hi1 (h ▸ hj1)
          simp [hi0, hi1, hne]
    · have hw : j.val / 64 = 2 := by have := j.isLt; omega
      have hm : j.val % 64 = j.val - 128 := by have := j.isLt; omega
      have hlt : j.val - 128 < 64 := by have := j.isLt; omega
      simp only [hw, hm, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hi0 : i.val < 64
      · have hne : i ≠ j := fun h => hj0 (h ▸ hi0)
        simp [hi0, hne]
      · by_cases hi1 : i.val < 128
        · have hne : i ≠ j := fun h => hj1 (h ▸ hi1)
          simp [hi0, hi1, hne]
        · have hsub : i.val - 128 < 64 := by have := i.isLt; omega
          simp only [hi0, hi1, ↓reduceIte, bit64_and _ _ hsub, bit64_complement _ hsub,
            bit64_one_shiftLeft hlt hsub]
          congr 1; apply Bool.eq_iff_iff.mpr
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, ne_eq, Fin.ext_iff]; omega

private theorem clrBit3_hi (w0 w1 w2 : UInt64) (j : FaceIndex)
    (hhi : ∀ k : Fin 64, 166 ≤ 128 + k.val → bit64 w2 k.val = false) :
    ∀ k : Fin 64, 166 ≤ 128 + k.val →
      bit64 (K11.clrBit3 w0 w1 w2 (k11Tables.pool.getD j.val default)).2.2 k.val = false := by
  obtain ⟨_, hword, _, hnotBit, _⟩ := pool_fields j
  intro k hk
  unfold K11.clrBit3
  rw [hword, hnotBit]
  by_cases hj0 : j.val < 64
  · have hw : j.val / 64 = 0 := by omega
    simp [hw, hhi k hk]
  · by_cases hj1 : j.val < 128
    · have hw : j.val / 64 = 1 := by omega
      simp [hw, hhi k hk]
    · have hw : j.val / 64 = 2 := by have := j.isLt; omega
      simp only [hw, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, bit64_and _ _ k.isLt, hhi k hk, Bool.false_and]

private theorem pop3_eq (w0 w1 w2 : UInt64)
    (hhi : ∀ j : Fin 64, 166 ≤ 128 + j.val → bit64 w2 j.val = false)
    (P : FaceIndex → Bool) (hP : ∀ i : FaceIndex, bit3 w0 w1 w2 i.val = P i) :
    K11.pop64 w0 + K11.pop64 w1 + K11.pop64 w2 = ((List.finRange 166).filter P).length := by
  rw [k11_pop64_eq, k11_pop64_eq, k11_pop64_eq, pop64_eq, pop64_eq, pop64_eq]
  have hsplit : List.finRange 166 =
      (List.finRange 64).map (fun i => ⟨i.val, by omega⟩) ++
      (List.finRange 64).map (fun i => ⟨64 + i.val, by omega⟩) ++
      ((List.finRange 64).filter fun i => decide (128 + i.val < 166)).map
        (fun i => ⟨(128 + i.val) % 166, Nat.mod_lt _ (by decide)⟩) := by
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
    by_cases hlt : 128 + i.val < 166
    · have hmod : (128 + i.val) % 166 = 128 + i.val := Nat.mod_eq_of_lt hlt
      have := hP ⟨128 + i.val, hlt⟩
      unfold bit3 at this
      have h1 : ¬ (128 + i.val < 64) := by omega
      have h2 : ¬ (128 + i.val < 128) := by omega
      have h3 : 128 + i.val - 128 = i.val := by omega
      simp only [h1, h2, h3, ↓reduceIte] at this
      simp only [decide_eq_true hlt, Bool.and_true]
      simpa [hmod] using this
    · simp [decide_eq_false hlt, hhi i (by omega)]

private theorem pop2_eq (w0 w1 : UInt64)
    (hhi : ∀ k : Fin 64, 5 ≤ k.val → bit64 w1 k.val = false)
    (P : EdgeIndex → Bool) (hP : ∀ e : EdgeIndex, bit2 w0 w1 e.val = P e) :
    K11.pop64 w0 + K11.pop64 w1 = ((List.finRange 69).filter P).length := by
  rw [k11_pop64_eq, k11_pop64_eq, pop64_eq, pop64_eq]
  have hsplit : List.finRange 69 =
      (List.finRange 64).map (fun i => ⟨i.val, by omega⟩) ++
      ((List.finRange 64).filter fun i => decide (64 + i.val < 69)).map
        (fun i => ⟨(64 + i.val) % 69, Nat.mod_lt _ (by decide)⟩) := by
    native_decide
  rw [hsplit, List.filter_append, List.length_append]
  congr 1
  · rw [List.filter_map, List.length_map]
    congr 1; apply List.filter_congr; intro i _
    have := hP ⟨i.val, by omega⟩
    unfold bit2 at this
    simp only [i.isLt, ↓reduceIte] at this
    exact this
  · rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1; apply List.filter_congr; intro i _
    by_cases hlt : 64 + i.val < 69
    · have hmod : (64 + i.val) % 69 = 64 + i.val := Nat.mod_eq_of_lt hlt
      have := hP ⟨64 + i.val, hlt⟩
      unfold bit2 at this
      have h1 : ¬ (64 + i.val < 64) := by omega
      have h2 : 64 + i.val - 64 = i.val := by omega
      simp only [h1, h2, ↓reduceIte] at this
      simp only [decide_eq_true hlt, Bool.and_true]
      simpa [hmod] using this
    · simp [decide_eq_false hlt, hhi i (by omega)]

/-! ### 4. Leaf check soundness (`K11.leafCheck` → `located s = true`) -/

private theorem foldl_add_eq_sum {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (f : α → Nat) (acc : Nat) :
    l.foldl (fun a x => a + f x) acc = acc + ∑ x ∈ l.toFinset, f x := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.foldl_cons, ih hnd', List.toFinset_cons,
        Finset.sum_insert (by simpa [List.mem_toFinset] using hx)]
    omega

private theorem foldl_min_spec {α : Type*} (l : List α) (f : α → Nat) (init : Nat) :
    let m := l.foldl (fun a x => min a (f x)) init
    m ≤ init ∧ (∀ x ∈ l, m ≤ f x) ∧ (m = init ∨ ∃ x ∈ l, m = f x) := by
  induction l generalizing init with
  | nil => exact ⟨le_refl _, (fun _ h => by cases h), Or.inl rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (min init (f x))
    refine ⟨le_trans h1 (min_le_left _ _), ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact le_trans h1 (min_le_right _ _)
      · exact h2 y hy'
    · rcases h3 with hmin | ⟨y, hy, heq⟩
      · by_cases h : init ≤ f x
        · left; rw [hmin, min_eq_left h]
        · right; exact ⟨x, by simp, by rw [hmin, min_eq_right (le_of_not_ge h)]⟩
      · right; exact ⟨y, List.mem_cons_of_mem _ hy, heq⟩

private theorem poseRank_inj (p : Pose) {a b : FaceIndex}
    (h : (k11Tables.poseRanks.getD p.val #[]).getD a.val 364 =
         (k11Tables.poseRanks.getD p.val #[]).getD b.val 364) : a = b := by
  have ha := (pose_table_spec p a).2.2.2
  have hb := (pose_table_spec p b).2.2.2
  rw [h] at ha
  exact faceAt_inj (ha.symm.trans hb)

private theorem fingerprint_eq_foldl {s : Complex} {idxs : List Nat}
    (hlt : ∀ x ∈ idxs, x < 166) (hnd : idxs.Nodup) (hset : (idxs.map faceAtNat).toFinset = s)
    (p : Pose) :
    idxs.foldl (fun acc x => acc + (k11Tables.posePows.getD p.val #[]).getD x 0) 0 =
      fingerprint s (tables.get p) := by
  rw [foldl_add_eq_sum idxs hnd _ 0, Nat.zero_add, ← hset]
  unfold fingerprint
  rw [show (idxs.map faceAtNat).toFinset = idxs.toFinset.image faceAtNat by ext; simp]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro x hx
    have hxl : x < 166 := hlt x (List.mem_toFinset.mp hx)
    have hfx : faceAtNat x = faceAt ⟨x, hxl⟩ := by unfold faceAtNat; simp [hxl]
    rw [hfx]
    exact (pose_table_spec p ⟨x, hxl⟩).2.2.1.symm
  · intro a ha b hb heq
    have hal : a < 166 := hlt a (List.mem_toFinset.mp ha)
    have hbl : b < 166 := hlt b (List.mem_toFinset.mp hb)
    have hfa : faceAtNat a = faceAt ⟨a, hal⟩ := by unfold faceAtNat; simp [hal]
    have hfb : faceAtNat b = faceAt ⟨b, hbl⟩ := by unfold faceAtNat; simp [hbl]
    rw [hfa, hfb] at heq
    exact congrArg Fin.val (faceAt_inj heq)

private theorem leafBestAux_eq {s : Complex} {idxs : List Nat}
    (hlt : ∀ x ∈ idxs, x < 166) (hnd : idxs.Nodup) (hset : (idxs.map faceAtNat).toFinset = s) :
    (K11.leafBestAux k11Tables idxs 0 (364, 0, 0) 132).2.1 = (canon s).1 := by
  have haux : ∀ (k p : Nat) (hkp : p + k = 132) (bm bk bpose : Nat) (bp : Pose),
      (bk = 0 → bm = 364) →
      (0 < bk → bm < 364 ∧ 2 ^ (363 - bm) ≤ bk) →
      (K11.leafBestAux k11Tables idxs p (bm, bk, bpose) k).2.1 =
      (((List.finRange 132).drop p).foldl (fun pair q =>
        let key := fingerprint s (tables.get q)
        if pair.1 < key then (key, q) else pair) (bk, bp)).1 := by
    intro k
    induction k with
    | zero =>
      intro p hkp bm bk bpose bp _ _
      have hp : p = 132 := by omega
      subst hp
      have hdrop : (List.finRange 132).drop 132 = [] := by simp
      simp [K11.leafBestAux, hdrop]
    | succ k ih =>
      intro p hkp bm bk bpose bp hz hpos
      have hplt : p < 132 := by omega
      have hdrop : (List.finRange 132).drop p = ⟨p, hplt⟩ :: (List.finRange 132).drop (p + 1) := by
        have hlen : p < (List.finRange 132).length := by simp [hplt]
        rw [← List.cons_getElem_drop_succ (h := hlen)]
        congr 1; ext; simp
      rw [hdrop, List.foldl_cons]
      unfold K11.leafBestAux
      dsimp only
      let pf : Pose := ⟨p, hplt⟩
      have hkey : idxs.foldl (fun acc i => acc + (k11Tables.posePows.getD p #[]).getD i 0) 0 =
          fingerprint s (tables.get pf) := fingerprint_eq_foldl hlt hnd hset pf
      set mn := idxs.foldl (fun m i => min m ((k11Tables.poseRanks.getD p #[]).getD i 364)) 364 with hmn_def
      obtain ⟨hmn_le, hmn_all, hmn_ex⟩ := foldl_min_spec idxs (fun i => (k11Tables.poseRanks.getD p #[]).getD i 364) 364
      rw [← hmn_def] at hmn_le hmn_all hmn_ex
      by_cases hle : mn ≤ bm
      · rw [ite_eq_left hle, hkey]
        by_cases hltK : bk < fingerprint s (tables.get pf)
        · rw [ite_eq_left hltK, ite_eq_left hltK]
          apply ih (p + 1) (by omega) mn (fingerprint s (tables.get pf)) p pf
          · intro h0; omega
          · intro h0
            rcases hmn_ex with heq | ⟨i₀, hi₀, heq⟩
            · exfalso
              cases idxs with
              | nil => rw [← hkey] at h0; simp at h0
              | cons a _ =>
                have hal : a < 166 := hlt a (by simp)
                have ha := hmn_all a (by simp)
                have hr := (pose_table_spec pf ⟨a, hal⟩).1
                dsimp only [pf] at hr
                omega
            · have hi0l : i₀ < 166 := hlt i₀ hi₀
              have hr := (pose_table_spec pf ⟨i₀, hi0l⟩).1
              dsimp only [pf] at hr
              refine ⟨by omega, ?_⟩
              rw [← hkey, foldl_add_eq_sum idxs hnd _ 0, Nat.zero_add]
              have hmem : i₀ ∈ idxs.toFinset := List.mem_toFinset.mpr hi₀
              have hpow : (k11Tables.posePows.getD p #[]).getD i₀ 0 = 2 ^ (363 - mn) := by
                rw [heq]; exact (pose_table_spec pf ⟨i₀, hi0l⟩).2.1
              rw [← hpow]
              exact Finset.single_le_sum (f := fun i => (k11Tables.posePows.getD p #[]).getD i 0)
                (fun _ _ => Nat.zero_le _) hmem
        · rw [ite_eq_right hltK, ite_eq_right hltK]
          exact ih (p + 1) (by omega) bm bk bpose bp hz hpos
      · rw [ite_eq_right hle]
        have hbk_pos : 0 < bk := by
          by_contra h0; have : bk = 0 := by omega
          have := hz this; omega
        obtain ⟨hbm_lt, hpow_le⟩ := hpos hbk_pos
        have hfp_lt : fingerprint s (tables.get pf) < 2 ^ (363 - bm) := by
          rw [← hkey, foldl_add_eq_sum idxs hnd _ 0, Nat.zero_add]
          let S : Finset Nat := idxs.toFinset.image
            (fun i => 363 - (k11Tables.poseRanks.getD p #[]).getD i 364)
          have hsum : (∑ i ∈ idxs.toFinset, (k11Tables.posePows.getD p #[]).getD i 0) =
              ∑ k ∈ S, 2 ^ k := by
            rw [Finset.sum_image]
            · apply Finset.sum_congr rfl
              intro i hi
              have hil : i < 166 := hlt i (List.mem_toFinset.mp hi)
              exact (pose_table_spec pf ⟨i, hil⟩).2.1
            · intro a ha b hb heq
              dsimp only at heq
              have hal : a < 166 := hlt a (List.mem_toFinset.mp ha)
              have hbl : b < 166 := hlt b (List.mem_toFinset.mp hb)
              have hra := (pose_table_spec pf ⟨a, hal⟩).1
              have hrb := (pose_table_spec pf ⟨b, hbl⟩).1
              dsimp only [pf] at hra hrb
              have hrEq : (k11Tables.poseRanks.getD pf.val #[]).getD (⟨a, hal⟩ : FaceIndex).val 364 =
                  (k11Tables.poseRanks.getD pf.val #[]).getD (⟨b, hbl⟩ : FaceIndex).val 364 := by
                dsimp only [pf]; omega
              exact congrArg Fin.val (poseRank_inj pf hrEq)
          rw [hsum]
          apply sum_pow2_lt S
          intro m hm
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
          have hmi := hmn_all i (List.mem_toFinset.mp hi)
          have hil : i < 166 := hlt i (List.mem_toFinset.mp hi)
          have hri := (pose_table_spec pf ⟨i, hil⟩).1
          dsimp only [pf] at hri
          omega
        have hnot : ¬ (bk < fingerprint s (tables.get pf)) := by omega
        rw [ite_eq_right hnot]
        exact ih (p + 1) (by omega) bm bk bpose bp hz hpos
  simpa [canon] using haux 132 0 rfl 364 0 0 (0 : Pose) (fun _ => rfl) (fun h0 => by omega)

private theorem findCodeDesc_eq (key lo hi steps : Nat) (hhi : hi ≤ 1296) :
    K11.findCodeDesc k11Tables.codes key lo hi steps = findCode key lo hi steps := by
  induction steps generalizing lo hi with
  | zero => rfl
  | succ k ih =>
    unfold K11.findCodeDesc findCode
    by_cases hstop : hi ≤ lo
    · rw [ite_eq_left hstop, ite_eq_left (show lo ≥ hi by omega)]
    · rw [ite_eq_right hstop, ite_eq_right (show ¬ (lo ≥ hi) by omega)]
      dsimp only
      have hmid : (lo + hi) / 2 < 1296 := by omega
      have hcode := (codes_spec ⟨(lo + hi) / 2, hmid⟩).1
      dsimp only at hcode
      rw [hcode]
      by_cases heq : (codes[(lo + hi) / 2]?.getD 0).toNat = key
      · simp [heq]
      · have hbeq : ((codes[(lo + hi) / 2]?.getD 0).toNat == key) = false := by simp [heq]
        simp only [hbeq, Bool.false_eq_true, heq, ↓reduceIte]
        by_cases hlt : (codes[(lo + hi) / 2]?.getD 0).toNat < key
        · rw [ite_eq_left hlt, ite_eq_left hlt]
          exact ih lo ((lo + hi) / 2) (by omega)
        · rw [ite_eq_right hlt, ite_eq_right hlt]
          exact ih ((lo + hi) / 2 + 1) hi hhi

private theorem findCodeDesc_sound (key lo hi steps z : Nat) (hhi : hi ≤ 1296)
    (h : K11.findCodeDesc k11Tables.codes key lo hi steps = some z) :
    z < 1296 ∧ k11Tables.codes.getD z 0 = key := by
  induction steps generalizing lo hi with
  | zero => simp [K11.findCodeDesc] at h
  | succ k ih =>
    unfold K11.findCodeDesc at h
    by_cases hstop : hi ≤ lo
    · simp [hstop] at h
    · simp only [hstop, ↓reduceIte] at h
      by_cases heq : k11Tables.codes.getD ((lo + hi) / 2) 0 = key
      · simp only [heq, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨by omega, heq⟩
      · have hbeq : (k11Tables.codes.getD ((lo + hi) / 2) 0 == key) = false := beq_false_of_ne heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlt : k11Tables.codes.getD ((lo + hi) / 2) 0 < key
        · rw [ite_eq_left hlt] at h
          exact ih lo ((lo + hi) / 2) (by omega) h
        · rw [ite_eq_right hlt] at h
          exact ih ((lo + hi) / 2 + 1) hi hhi h

private theorem canon_fst_eq (s : Complex) :
    (canon s).1 = fingerprint s (tables.get (canon s).2) ∨ (canon s).1 = 0 := by
  suffices h : ∀ (ps : List Pose) (acc : Nat × Pose),
      (acc.1 = fingerprint s (tables.get acc.2) ∨ acc.1 = 0) →
      let r := ps.foldl (fun pair i =>
        let key := fingerprint s (tables.get i)
        if pair.1 < key then (key, i) else pair) acc
      r.1 = fingerprint s (tables.get r.2) ∨ r.1 = 0 by
    exact h (List.finRange 132) (0, 0) (Or.inr rfl)
  intro ps
  induction ps with
  | nil => intro acc hacc; exact hacc
  | cons p rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    by_cases hlt : acc.1 < fingerprint s (tables.get p)
    · rw [ite_eq_left hlt]; exact ih _ (Or.inl rfl)
    · rw [ite_eq_right hlt]; exact ih _ hacc

private theorem positioned_of_fingerprint {s : Complex} {idxs : List Nat}
    (hlt : ∀ x ∈ idxs, x < 166) (hnd : idxs.Nodup) (hset : (idxs.map faceAtNat).toFinset = s)
    (p : Pose) (z : Id)
    (hfp : fingerprint s (tables.get p) = (codes[z.val]?.getD 0).toNat) :
    positioned z p = s := by
  set code := (codes[z.val]?.getD 0).toNat
  have hcodeLt : code < 2 ^ 364 := (codes_spec z).2
  let S_s : Finset Nat := idxs.toFinset.image
    (fun i => 363 - (k11Tables.poseRanks.getD p.val #[]).getD i 364)
  let S_t : Finset Nat := (Finset.range 364).filter fun k => code.testBit k
  have hsum_s : fingerprint s (tables.get p) = ∑ m ∈ S_s, 2 ^ m := by
    rw [← fingerprint_eq_foldl hlt hnd hset p, foldl_add_eq_sum idxs hnd _ 0, Nat.zero_add]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i hi
      have hil : i < 166 := hlt i (List.mem_toFinset.mp hi)
      exact (pose_table_spec p ⟨i, hil⟩).2.1
    · intro a ha b hb heq
      dsimp only at heq
      have hal : a < 166 := hlt a (List.mem_toFinset.mp ha)
      have hbl : b < 166 := hlt b (List.mem_toFinset.mp hb)
      have hra := (pose_table_spec p ⟨a, hal⟩).1
      have hrb := (pose_table_spec p ⟨b, hbl⟩).1
      dsimp only at hra hrb
      have hrEq : (k11Tables.poseRanks.getD p.val #[]).getD (⟨a, hal⟩ : FaceIndex).val 364 =
          (k11Tables.poseRanks.getD p.val #[]).getD (⟨b, hbl⟩ : FaceIndex).val 364 := by
        dsimp only; omega
      exact congrArg Fin.val (poseRank_inj p hrEq)
  have hsum_t : code = ∑ m ∈ S_t, 2 ^ m := eq_sum_pow2_of_lt hcodeLt
  have hS_eq : S_s = S_t := by
    ext m
    have htb := congrArg (fun x => x.testBit m) (hsum_s.symm.trans (hfp.trans hsum_t))
    rw [testBit_sum_pow2, testBit_sum_pow2] at htb
    exact decide_eq_decide.mp htb
  ext f
  simp only [positioned, source, Finset.mem_image, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨g, ⟨⟨g', q⟩, ⟨hzip, hbit⟩, rfl⟩, rfl⟩
    dsimp only at hbit ⊢
    have hget := List.mk_mem_zipIdx_iff_getElem?.mp hzip
    have hqlt : q < 364 := by simpa only [triples_len_nodup.1] using (List.getElem?_eq_some_iff.mp hget).1
    have hg'_eq : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.triples[q]?.getD ∅ = g' := by simp [hget]
    have hmem_t : 363 - q ∈ S_t :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbit⟩
    rw [← hS_eq] at hmem_t
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem_t
    have hil : i < 166 := hlt i (List.mem_toFinset.mp hi)
    have hri := (pose_table_spec p ⟨i, hil⟩).1
    dsimp only at hri
    have hrank_eq : (k11Tables.poseRanks.getD p.val #[]).getD i 364 = q := by omega
    have hmap := (pose_table_spec p ⟨i, hil⟩).2.2.2
    rw [hrank_eq, hg'_eq] at hmap
    rw [hmap, ← hset, List.mem_toFinset]
    refine List.mem_map.mpr ⟨i, List.mem_toFinset.mp hi, ?_⟩
    unfold faceAtNat; simp [hil]
  · intro hf
    rw [← hset, List.mem_toFinset] at hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    have hil : i < 166 := hlt i hi
    have hfi : faceAtNat i = faceAt ⟨i, hil⟩ := by unfold faceAtNat; simp [hil]
    rw [hfi]
    have hri := (pose_table_spec p ⟨i, hil⟩).1
    dsimp only at hri
    set r := (k11Tables.poseRanks.getD p.val #[]).getD i 364
    have hmem_s : 363 - r ∈ S_s :=
      Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr hi, rfl⟩
    rw [hS_eq] at hmem_s
    have hbit : code.testBit (363 - r) = true := (Finset.mem_filter.mp hmem_s).2
    have hrl : r < DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.triples.length := by rw [triples_len_nodup.1]; exact hri
    let g := DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.triples[r]'hrl
    have hget : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.triples[r]? = some g := List.getElem?_eq_getElem hrl
    have hzip : (g, r) ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.triples.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hget
    refine ⟨g, ⟨⟨g, r⟩, ⟨hzip, hbit⟩, rfl⟩, ?_⟩
    have hmap := (pose_table_spec p ⟨i, hil⟩).2.2.2
    change (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.triples[r]?.getD ∅).map (embedding p) = faceAt ⟨i, hil⟩ at hmap
    rw [hget] at hmap
    exact hmap

private theorem leafCheck_sound {s : Complex} {idxs : List Nat}
    (hlt : ∀ x ∈ idxs, x < 166) (hnd : idxs.Nodup) (hset : (idxs.map faceAtNat).toFinset = s)
    (hne : idxs ≠ []) (hok : K11.leafCheck k11Tables idxs = true) :
    located s = true := by
  unfold K11.leafCheck at hok
  rw [leafBestAux_eq hlt hnd hset] at hok
  cases hfind : K11.findCodeDesc k11Tables.codes (canon s).1 0 1296 12 with
  | none => rw [hfind] at hok; simp at hok
  | some z =>
    rw [hfind] at hok
    have hz : z < 1296 := of_decide_eq_true hok
    have hcode := (findCodeDesc_sound (canon s).1 0 1296 12 z (le_refl _) hfind).2
    have hfindOrig : findCode (canon s).1 0 1296 12 = some z := by
      rw [← findCodeDesc_eq _ _ _ _ (le_refl _), hfind]
    have hpos : 0 < (canon s).1 := by
      cases idxs with
      | nil => contradiction
      | cons a rest =>
        have hal : a < 166 := hlt a (by simp)
        have hfp0 : 0 < fingerprint s (tables.get (0 : Pose)) := by
          rw [← fingerprint_eq_foldl hlt hnd hset (0 : Pose),
              foldl_add_eq_sum (a :: rest) hnd _ 0, Nat.zero_add]
          have hmem : a ∈ (a :: rest).toFinset := by simp
          have hpow : (k11Tables.posePows.getD 0 #[]).getD a 0 =
              2 ^ (363 - (k11Tables.poseRanks.getD 0 #[]).getD a 364) :=
            (pose_table_spec (0 : Pose) ⟨a, hal⟩).2.1
          have hge := Finset.single_le_sum (f := fun i => (k11Tables.posePows.getD 0 #[]).getD i 0)
            (fun _ _ => Nat.zero_le _) hmem
          rw [hpow] at hge
          exact lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hge
        have hge0 : ∀ (ps : List Pose) (acc : Nat × Pose), acc.1 ≤
            (ps.foldl (fun pair i =>
              if pair.1 < fingerprint s (tables.get i) then (fingerprint s (tables.get i), i) else pair) acc).1 := by
          intro ps
          induction ps with
          | nil => intro acc; exact le_refl _
          | cons q qs ih =>
            intro acc; simp only [List.foldl_cons]
            by_cases hltq : acc.1 < fingerprint s (tables.get q)
            · rw [ite_eq_left hltq]; exact (Nat.le_of_lt hltq).trans (ih (fingerprint s (tables.get q), q))
            · rw [ite_eq_right hltq]; exact ih acc
        unfold canon
        have hhead : List.finRange 132 = (0 : Pose) :: (List.finRange 132).tail := by decide
        dsimp only
        rw [hhead, List.foldl_cons, ite_eq_left hfp0]
        exact lt_of_lt_of_le hfp0 (hge0 (List.finRange 132).tail (fingerprint s (tables.get 0), 0))
    have hfp_eq : fingerprint s (tables.get (canon s).2) = (codes[z]?.getD 0).toNat := by
      have hc := (codes_spec ⟨z, hz⟩).1
      dsimp only at hc
      rcases canon_fst_eq s with h1 | h0
      · exact h1.symm.trans (hcode.symm.trans hc)
      · omega
    have hpos_eq := positioned_of_fingerprint hlt hnd hset (canon s).2 ⟨z, hz⟩ hfp_eq
    rw [located_eq]
    apply Bool.or_eq_true_iff.mpr
    right
    unfold locatedRaw
    dsimp only
    rw [hfindOrig]
    dsimp only
    rw [dite_eq_left hz]
    exact decide_eq_true hpos_eq

/-! ### 5. State invariant, `stepState`, `bestDebt`, and `k11Dfs` soundness -/

private structure StateOk (s : Complex) (idxs : List Nat)
    (u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64)
    (sCard skelCard missing d0 d1 d2 : Nat) : Prop where
  hLt : ∀ x ∈ idxs, x < 166
  nodup : idxs.Nodup
  faces : (idxs.map faceAtNat).toFinset = s
  hUsed : ∀ i : FaceIndex, bit3 u0 u1 u2 i.val = decide (faceAt i ∈ s)
  hAvail : ∀ i : FaceIndex, bit3 a0 a1 a2 i.val = available s (faceAt i)
  hAvailHi : ∀ j : Fin 64, 166 ≤ 128 + j.val → bit64 a2 j.val = false
  hForced : ∀ i : FaceIndex, bit3 f0 f1 f2 i.val = join s (faceAt i)
  hForcedHi : ∀ j : Fin 64, 166 ≤ 128 + j.val → bit64 f2 j.val = false
  hVis : ∀ e : EdgeIndex, bit2 vis0 vis1 e.val = decide (edgeAt e ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s)
  hVis1Hi : ∀ k : Fin 64, 5 ≤ k.val → bit64 vis1 k.val = false
  hFil : ∀ e : EdgeIndex, bit2 fil0 fil1 e.val = decide (quota (edgeAt e) ≤ atEdge s (edgeAt e))
  hFil1Hi : ∀ k : Fin 64, 5 ≤ k.val → bit64 fil1 k.val = false
  hCard : sCard = s.card
  hSkel : skelCard = (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s).card
  hMissing : missing = rimMissing s
  hD0 : d0 = atVertex s (interiorSite 0)
  hD1 : d1 = atVertex s (interiorSite 1)
  hD2 : d2 = atVertex s (interiorSite 2)

private theorem markForced_spec (e : EdgeIndex) (nu0 nu1 nu2 nvis0 nvis1 f0 f1 f2 : UInt64)
    (hfhi : ∀ k : Fin 64, 166 ≤ 128 + k.val → bit64 f2 k.val = false) :
    let r := K11.markForced k11Tables e.val nu0 nu1 nu2 nvis0 nvis1 f0 f1 f2
    (∀ i : FaceIndex, bit3 r.1 r.2.1 r.2.2 i.val =
      (bit3 f0 f1 f2 i.val ||
        (decide (edgeAt e ⊆ faceAt i) &&
         decide ((k11Tables.pool.getD i.val default).eMask0 &&& nvis0 = (k11Tables.pool.getD i.val default).eMask0 ∧
                 (k11Tables.pool.getD i.val default).eMask1 &&& nvis1 = (k11Tables.pool.getD i.val default).eMask1) &&
         !bit3 nu0 nu1 nu2 i.val))) ∧
    (∀ k : Fin 64, 166 ≤ 128 + k.val → bit64 r.2.2 k.val = false) := by
  suffices h : ∀ (qs : List K11.K11Face) (x0 x1 x2 : UInt64),
      (∀ q ∈ qs, ∃ h : q.idx < 166, q = k11Tables.pool.getD q.idx default) →
      (∀ k : Fin 64, 166 ≤ 128 + k.val → bit64 x2 k.val = false) →
      let r := qs.foldl (fun (y0, y1, y2) q =>
        if (q.eMask0 &&& nvis0) == q.eMask0 && (q.eMask1 &&& nvis1) == q.eMask1 &&
            !K11.isBit3 nu0 nu1 nu2 q then
          K11.setBit3 y0 y1 y2 q
        else (y0, y1, y2)) (x0, x1, x2)
      (∀ i : FaceIndex, bit3 r.1 r.2.1 r.2.2 i.val =
        (bit3 x0 x1 x2 i.val ||
          ((qs.any fun q => decide (q.idx = i.val)) &&
           decide ((k11Tables.pool.getD i.val default).eMask0 &&& nvis0 = (k11Tables.pool.getD i.val default).eMask0 ∧
                   (k11Tables.pool.getD i.val default).eMask1 &&& nvis1 = (k11Tables.pool.getD i.val default).eMask1) &&
           !bit3 nu0 nu1 nu2 i.val))) ∧
      (∀ k : Fin 64, 166 ≤ 128 + k.val → bit64 r.2.2 k.val = false) by
    have := h (k11Tables.adj.getD e.val #[]).toList f0 f1 f2 (adj_all_pool e) hfhi
    simpa only [K11.markForced, Array.foldl_toList, adj_mem_spec] using this
  intro qs
  induction qs with
  | nil => intro x0 x1 x2 _ hhi; exact ⟨fun i => by simp, hhi⟩
  | cons q rest ih =>
    intro x0 x1 x2 hq hhi
    obtain ⟨hqlt, hq0⟩ := hq q (by simp)
    have hrest : ∀ q' ∈ rest, ∃ h : q'.idx < 166, q' = k11Tables.pool.getD q'.idx default :=
      fun q' h' => hq q' (List.mem_cons_of_mem _ h')
    let qi : FaceIndex := ⟨q.idx, hqlt⟩
    dsimp only
    rw [List.foldl_cons]
    have hcond : (((q.eMask0 &&& nvis0) == q.eMask0 && (q.eMask1 &&& nvis1) == q.eMask1) &&
          !K11.isBit3 nu0 nu1 nu2 q) =
        (decide ((k11Tables.pool.getD qi.val default).eMask0 &&& nvis0 = (k11Tables.pool.getD qi.val default).eMask0 ∧
                 (k11Tables.pool.getD qi.val default).eMask1 &&& nvis1 = (k11Tables.pool.getD qi.val default).eMask1) &&
          !bit3 nu0 nu1 nu2 qi.val) := by
      conv_lhs => rw [hq0]
      rw [show q.idx = qi.val from rfl, isBit3_eq]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    dsimp only
    rw [hcond]
    by_cases hok : (decide ((k11Tables.pool.getD qi.val default).eMask0 &&& nvis0 = (k11Tables.pool.getD qi.val default).eMask0 ∧
        (k11Tables.pool.getD qi.val default).eMask1 &&& nvis1 = (k11Tables.pool.getD qi.val default).eMask1) &&
        !bit3 nu0 nu1 nu2 qi.val) = true
    · rw [ite_eq_left hok]
      let nxt := K11.setBit3 x0 x1 x2 q
      have hset_hi : ∀ k : Fin 64, 166 ≤ 128 + k.val → bit64 nxt.2.2 k.val = false := by
        have hset := setBit3_hi x0 x1 x2 qi hhi
        rw [← hq0] at hset; exact hset
      obtain ⟨h1, h2⟩ := ih nxt.1 nxt.2.1 nxt.2.2 hrest hset_hi
      refine ⟨fun i => ?_, h2⟩
      rw [h1 i]
      have hb := bit3_setBit3 x0 x1 x2 qi i
      dsimp only at hb
      have hnxt : bit3 nxt.1 nxt.2.1 nxt.2.2 i.val = (bit3 x0 x1 x2 i.val || decide (i = qi)) := by
        rw [← hq0] at hb; exact hb
      rw [hnxt]
      by_cases heq : qi = i
      · subst heq
        simp only [List.any_cons, decide_true, Bool.or_true]
        have hqi : q.idx = qi.val := rfl
        rw [hqi]
        simp only [decide_true, Bool.true_or, Bool.true_and]
        simp only [Bool.and_eq_true] at hok
        rw [hok.1, hok.2]; simp
      · have hne : i ≠ qi := Ne.symm heq
        have hneV : q.idx ≠ i.val := fun eq => heq (Fin.ext eq)
        simp [hne, hneV]
    · rw [ite_eq_right hok]
      obtain ⟨h1, h2⟩ := ih x0 x1 x2 hrest hhi
      refine ⟨fun i => ?_, h2⟩
      rw [h1 i]
      by_cases heq : qi = i
      · subst heq
        simp only [List.any_cons]
        have hqi : q.idx = qi.val := rfl
        rw [hqi]
        have hfalse : (decide ((k11Tables.pool.getD qi.val default).eMask0 &&& nvis0 = (k11Tables.pool.getD qi.val default).eMask0 ∧
            (k11Tables.pool.getD qi.val default).eMask1 &&& nvis1 = (k11Tables.pool.getD qi.val default).eMask1) &&
            !bit3 nu0 nu1 nu2 qi.val) = false := Bool.eq_false_iff.mpr hok
        simp only [decide_true, Bool.true_or, Bool.true_and, Bool.and_assoc, hfalse,
          Bool.and_false]
      · have hneV : q.idx ≠ i.val := fun eq => heq (Fin.ext eq)
        simp [hneV]

private theorem stepState_ok
    {s : Complex} {idxs : List Nat}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64}
    {sCard skelCard missing d0 d1 d2 : Nat}
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard missing d0 d1 d2)
    (j : FaceIndex) (hav : available s (faceAt j) = true) :
    let p := k11Tables.pool.getD j.val default
    let r := K11.stepState k11Tables u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 p
    StateOk (insert (faceAt j) s) (p.idx :: idxs)
      r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1
      r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.1
      r.2.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.2.1
      r.2.2.2.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.2.2.2.1
      (sCard + 1) (skelCard + r.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (missing - r.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (d0 + p.d0) (d1 + p.d1) (d2 + p.d2) := by
  have hfresh : faceAt j ∉ s := of_decide_eq_true (Bool.and_eq_true_iff.mp hav).1
  have hnotmem : j.val ∉ idxs := by
    intro hmem
    have : faceAt j ∈ s := by
      rw [← H.faces, List.mem_toFinset]
      exact List.mem_map.mpr ⟨j.val, hmem, by unfold faceAtNat; simp [j.isLt]⟩
    exact hfresh this
  set p := k11Tables.pool.getD j.val default
  obtain ⟨hpidx, _, _, _, he0lt, he1lt, he2lt, he0w, he1w, he2w, he0b, he1b, he2b, hd0, hd1, hd2⟩ :=
    pool_fields j
  let pe0 : EdgeIndex := ⟨p.e0, he0lt⟩
  let pe1 : EdgeIndex := ⟨p.e1, he1lt⟩
  let pe2 : EdgeIndex := ⟨p.e2, he2lt⟩
  have h3e := List.all_eq_true.mp entries_three_edges j (List.mem_finRange _)
  have h3d : p.e0 < 69 ∧ p.e1 < 69 ∧ p.e2 < 69 := ⟨he0lt, he1lt, he2lt⟩
  dsimp only at h3e
  rw [dite_eq_left h3d, decide_eq_true_eq] at h3e
  obtain ⟨hpow3, h01, h02, h12⟩ := h3e
  change (faceAt j).powersetCard 2 = {edgeAt pe0, edgeAt pe1, edgeAt pe2} at hpow3
  change edgeAt pe0 ≠ edgeAt pe1 at h01
  change edgeAt pe0 ≠ edgeAt pe2 at h02
  change edgeAt pe1 ≠ edgeAt pe2 at h12
  unfold K11.stepState
  dsimp only
  -- 1. Used bits
  let nu := K11.setBit3 u0 u1 u2 p
  have hUsedNew : ∀ i : FaceIndex, bit3 nu.1 nu.2.1 nu.2.2 i.val = decide (faceAt i ∈ insert (faceAt j) s) := by
    intro i
    have hb := bit3_setBit3 u0 u1 u2 j i
    dsimp only at hb
    rw [show nu = K11.setBit3 u0 u1 u2 (k11Tables.pool.getD j.val default) from rfl, hb, H.hUsed i]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert, or_comm]
    exact or_congr_left ⟨fun h => congrArg faceAt h, fun h => faceAt_inj h⟩
  -- 2. Visited bits
  let nvis0 := vis0 ||| p.eMask0
  let nvis1 := vis1 ||| p.eMask1
  have hVisNew : ∀ e : EdgeIndex, bit2 nvis0 nvis1 e.val =
      decide (edgeAt e ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton (insert (faceAt j) s)) := by
    intro e
    rw [bit2_or _ _ _ _ (by have := e.isLt; omega), H.hVis e, edges_spec j e]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, ← advance_skeleton, Finset.mem_union,
      Finset.mem_powersetCard, edgeTwo, and_true, or_comm]
  have hVis1HiNew : ∀ k : Fin 64, 5 ≤ k.val → bit64 nvis1 k.val = false := by
    intro k hk; rw [bit64_or _ _ k.isLt, H.hVis1Hi k hk, edges1_hi j k hk]; rfl
  -- 3. Filled bits
  let newFil0 := p.eMask0 &&& (vis0 ||| k11Tables.bnd0)
  let newFil1 := p.eMask1 &&& (vis1 ||| k11Tables.bnd1)
  let nfil0 := fil0 ||| newFil0
  let nfil1 := fil1 ||| newFil1
  have hNewFil : ∀ e : EdgeIndex, bit2 newFil0 newFil1 e.val =
      decide (edgeAt e ⊆ faceAt j ∧ (edgeAt e ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s ∨ edgeAt e ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.boundary)) := by
    intro e
    have he128 : e.val < 128 := by have := e.isLt; omega
    rw [bit2_and _ _ _ _ he128, bit2_or _ _ _ _ he128, edges_spec j e, H.hVis e, bnd_spec e]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  have hFilNew : ∀ e : EdgeIndex, bit2 nfil0 nfil1 e.val =
      decide (quota (edgeAt e) ≤ atEdge (insert (faceAt j) s) (edgeAt e)) := by
    intro e
    have he128 : e.val < 128 := by have := e.isLt; omega
    rw [bit2_or _ _ _ _ he128, H.hFil e, hNewFil e]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    simp only [incidence, edgeCount_insert _ _ _ hfresh, quota]
    exact advanceLogic (atEdge s (edgeAt e)) (edgeAt e ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.boundary) (edgeAt e ⊆ faceAt j)
  have hFil1HiNew : ∀ k : Fin 64, 5 ≤ k.val → bit64 nfil1 k.val = false := by
    intro k hk
    rw [bit64_or _ _ k.isLt, bit64_and _ _ k.isLt, H.hFil1Hi k hk, edges1_hi j k hk]; rfl
  -- 4. Available bits
  let a_0 := K11.clrBit3 a0 a1 a2 p
  let c0 := K11.isEdgeSet newFil0 newFil1 p.e0w p.e0b
  let c1 := K11.isEdgeSet newFil0 newFil1 p.e1w p.e1b
  let c2 := K11.isEdgeSet newFil0 newFil1 p.e2w p.e2b
  let a_1 := if c0 then K11.maskEdgeAvail k11Tables p.e0 a_0.1 a_0.2.1 a_0.2.2 else a_0
  let a_2 := if c1 then K11.maskEdgeAvail k11Tables p.e1 a_1.1 a_1.2.1 a_1.2.2 else a_1
  let a_3 := if c2 then K11.maskEdgeAvail k11Tables p.e2 a_2.1 a_2.2.1 a_2.2.2 else a_2
  have hStepAvail (x : UInt64 × UInt64 × UInt64) (ek : EdgeIndex) (cond : Bool) (i : FaceIndex) :
      let y := if cond then K11.maskEdgeAvail k11Tables ek.val x.1 x.2.1 x.2.2 else x
      bit3 y.1 y.2.1 y.2.2 i.val = (bit3 x.1 x.2.1 x.2.2 i.val && (!cond || !decide (edgeAt ek ⊆ faceAt i))) := by
    cases cond with
    | false => simp
    | true =>
      dsimp only
      simp only [↓reduceIte, K11.maskEdgeAvail, Bool.not_true, Bool.false_or]
      rw [bit3_and _ _ _ _ _ _ (by have := i.isLt; omega), notAdjM_spec]
  have hCond0 : c0 = bit2 newFil0 newFil1 pe0.val := by
    change K11.isEdgeSet newFil0 newFil1 p.e0w p.e0b = _; rw [he0w, he0b]; exact isEdgeSet_eq _ _ pe0
  have hCond1 : c1 = bit2 newFil0 newFil1 pe1.val := by
    change K11.isEdgeSet newFil0 newFil1 p.e1w p.e1b = _; rw [he1w, he1b]; exact isEdgeSet_eq _ _ pe1
  have hCond2 : c2 = bit2 newFil0 newFil1 pe2.val := by
    change K11.isEdgeSet newFil0 newFil1 p.e2w p.e2b = _; rw [he2w, he2b]; exact isEdgeSet_eq _ _ pe2
  have hAvailNew : ∀ i : FaceIndex, bit3 a_3.1 a_3.2.1 a_3.2.2 i.val = available (insert (faceAt j) s) (faceAt i) := by
    intro i
    have h2 := hStepAvail a_2 pe2 c2 i
    have h1 := hStepAvail a_1 pe1 c1 i
    have h0 := hStepAvail a_0 pe0 c0 i
    have hc := bit3_clrBit3 a0 a1 a2 j i
    dsimp only at h2 h1 h0 hc
    change bit3 a_3.1 a_3.2.1 a_3.2.2 i.val = _
    rw [show a_3 = _ from rfl, h2, h1, h0, show a_0 = K11.clrBit3 a0 a1 a2 (k11Tables.pool.getD j.val default) from rfl,
        hc, H.hAvail i, hCond0, hCond1, hCond2]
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
        have notNew (ek : EdgeIndex) (hek : e = edgeAt ek)
            (hck : bit2 newFil0 newFil1 ek.val = false ∨ ¬ edgeAt ek ⊆ faceAt i) :
            atEdge s e + 1 < quota e := by
          subst hek
          have hsub : edgeAt ek ⊆ faceAt i := (Finset.mem_powersetCard.mp he).1
          have hbf : bit2 newFil0 newFil1 ek.val = false := hck.elim id (fun hn => (hn hsub).elim)
          rw [hNewFil ek, decide_eq_false_iff_not] at hbf
          have hnb : edgeAt ek ∉ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s ∧ edgeAt ek ∉ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.boundary := by
            push Not at hbf; exact hbf hej
          have hzero : atEdge s (edgeAt ek) = 0 := by
            have := mt (incidence s ek).mpr hnb.1; omega
          simp [quota, hnb.2, hzero]
        rw [ite_eq_left hej]
        rcases Finset.mem_insert.mp hepow with h | h
        · exact notNew pe0 h hc0
        · rcases Finset.mem_insert.mp h with h | h
          · exact notNew pe1 h hc1
          · exact notNew pe2 (Finset.mem_singleton.mp h) hc2
      · rw [ite_eq_right hej, Nat.add_zero]
        exact hall e he
    · rintro ⟨⟨hne, hnmem⟩, hall⟩
      have hallOld : ∀ e ∈ (faceAt i).powersetCard 2, atEdge s e < quota e := fun e he => by
        have := hall e he
        rw [edgeCount_insert _ _ _ hfresh] at this; omega
      have chkEdge (ek : EdgeIndex) (hekj : edgeAt ek ⊆ faceAt j) :
          bit2 newFil0 newFil1 ek.val = false ∨ ¬ edgeAt ek ⊆ faceAt i := by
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
      have h0j : edgeAt pe0 ⊆ faceAt j :=
        (Finset.mem_powersetCard.mp (by rw [hpow3]; exact Finset.mem_insert_self _ _)).1
      have h1j : edgeAt pe1 ⊆ faceAt j :=
        (Finset.mem_powersetCard.mp (by rw [hpow3]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).1
      have h2j : edgeAt pe2 ⊆ faceAt j :=
        (Finset.mem_powersetCard.mp (by rw [hpow3]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1
      exact ⟨⟨⟨⟨⟨hnmem, hallOld⟩, fun eq => hne (congrArg faceAt eq)⟩,
               chkEdge pe0 h0j⟩, chkEdge pe1 h1j⟩, chkEdge pe2 h2j⟩
  have hAvailHiNew : ∀ k : Fin 64, 166 ≤ 128 + k.val → bit64 a_3.2.2 k.val = false := by
    intro k hk
    have hclr : bit64 a_0.2.2 k.val = false := clrBit3_hi a0 a1 a2 j H.hAvailHi k hk
    have hmask (x : UInt64 × UInt64 × UInt64) (hx : bit64 x.2.2 k.val = false) (cond : Bool) (e : Nat) :
        bit64 (if cond then K11.maskEdgeAvail k11Tables e x.1 x.2.1 x.2.2 else x).2.2 k.val = false := by
      cases cond <;> simp [K11.maskEdgeAvail, bit64_and _ _ k.isLt, hx]
    exact hmask a_2 (hmask a_1 (hmask a_0 hclr _ p.e0) _ p.e1) _ p.e2
  -- 5. Forced bits
  let add0 := !K11.isEdgeSet vis0 vis1 p.e0w p.e0b
  let add1 := !K11.isEdgeSet vis0 vis1 p.e1w p.e1b
  let add2 := !K11.isEdgeSet vis0 vis1 p.e2w p.e2b
  have ha0 : add0 = !decide (edgeAt pe0 ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s) := by
    change (!K11.isEdgeSet vis0 vis1 p.e0w p.e0b) = _; rw [he0w, he0b, isEdgeSet_eq _ _ pe0, H.hVis pe0]
  have ha1 : add1 = !decide (edgeAt pe1 ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s) := by
    change (!K11.isEdgeSet vis0 vis1 p.e1w p.e1b) = _; rw [he1w, he1b, isEdgeSet_eq _ _ pe1, H.hVis pe1]
  have ha2 : add2 = !decide (edgeAt pe2 ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s) := by
    change (!K11.isEdgeSet vis0 vis1 p.e2w p.e2b) = _; rw [he2w, he2b, isEdgeSet_eq _ _ pe2, H.hVis pe2]
  let f_0 := K11.clrBit3 f0 f1 f2 p
  let f_1 := if add0 then K11.markForced k11Tables p.e0 nu.1 nu.2.1 nu.2.2 nvis0 nvis1 f_0.1 f_0.2.1 f_0.2.2 else f_0
  let f_2 := if add1 then K11.markForced k11Tables p.e1 nu.1 nu.2.1 nu.2.2 nvis0 nvis1 f_1.1 f_1.2.1 f_1.2.2 else f_1
  let f_3 := if add2 then K11.markForced k11Tables p.e2 nu.1 nu.2.1 nu.2.2 nvis0 nvis1 f_2.1 f_2.2.1 f_2.2.2 else f_2
  have hfHi0 : ∀ k : Fin 64, 166 ≤ 128 + k.val → bit64 f_0.2.2 k.val = false :=
    clrBit3_hi f0 f1 f2 j H.hForcedHi
  have hStepForced (x : UInt64 × UInt64 × UInt64)
      (hx : ∀ k : Fin 64, 166 ≤ 128 + k.val → bit64 x.2.2 k.val = false)
      (ek : EdgeIndex) (cond : Bool) :
      let y := if cond then K11.markForced k11Tables ek.val nu.1 nu.2.1 nu.2.2 nvis0 nvis1 x.1 x.2.1 x.2.2 else x
      (∀ i : FaceIndex, bit3 y.1 y.2.1 y.2.2 i.val =
        (bit3 x.1 x.2.1 x.2.2 i.val ||
          (cond && decide (edgeAt ek ⊆ faceAt i) &&
           decide ((k11Tables.pool.getD i.val default).eMask0 &&& nvis0 = (k11Tables.pool.getD i.val default).eMask0 ∧
                   (k11Tables.pool.getD i.val default).eMask1 &&& nvis1 = (k11Tables.pool.getD i.val default).eMask1) &&
           !bit3 nu.1 nu.2.1 nu.2.2 i.val))) ∧
      (∀ k : Fin 64, 166 ≤ 128 + k.val → bit64 y.2.2 k.val = false) := by
    cases cond with
    | false => exact ⟨fun i => by simp, hx⟩
    | true => simpa using markForced_spec ek nu.1 nu.2.1 nu.2.2 nvis0 nvis1 x.1 x.2.1 x.2.2 hx
  obtain ⟨hf1, hfHi1⟩ := hStepForced f_0 hfHi0 pe0 add0
  obtain ⟨hf2, hfHi2⟩ := hStepForced f_1 hfHi1 pe1 add1
  obtain ⟨hf3, hfHi3⟩ := hStepForced f_2 hfHi2 pe2 add2
  have hMaskSub (i : FaceIndex) :
      ((k11Tables.pool.getD i.val default).eMask0 &&& nvis0 = (k11Tables.pool.getD i.val default).eMask0 ∧
       (k11Tables.pool.getD i.val default).eMask1 &&& nvis1 = (k11Tables.pool.getD i.val default).eMask1) ↔
      (faceAt i).powersetCard 2 ⊆ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton (insert (faceAt j) s) := by
    rw [ui64_subset_iff, ui64_subset_iff]
    constructor
    · intro ⟨h0, h1⟩ e he
      obtain ⟨ei, rfl⟩ := edgeAt_exists (pool_edge (faceAt_mem i) he)
      have hsub : edgeAt ei ⊆ faceAt i := (Finset.mem_powersetCard.mp he).1
      have hme := (edges_spec i ei).trans (decide_eq_true hsub)
      have hve := hVisNew ei
      unfold bit2 at hme hve
      by_cases hlt : ei.val < 64
      · simp only [hlt, ↓reduceIte] at hme hve
        exact of_decide_eq_true (hve.symm.trans (h0 ⟨ei.val, hlt⟩ hme))
      · simp only [hlt, ↓reduceIte] at hme hve
        exact of_decide_eq_true (hve.symm.trans (h1 ⟨ei.val - 64, by have := ei.isLt; omega⟩ hme))
    · intro hsub
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · let ei : EdgeIndex := ⟨k.val, by omega⟩
        have hme := edges_spec i ei
        unfold bit2 at hme; simp only [ei, k.isLt, ↓reduceIte] at hme
        have hinc : edgeAt ei ⊆ faceAt i := of_decide_eq_true (hme.symm.trans hk)
        have hmem := hsub (Finset.mem_powersetCard.mpr ⟨hinc, edgeTwo ei⟩)
        have hve := hVisNew ei; unfold bit2 at hve; simp only [ei, k.isLt, ↓reduceIte] at hve
        exact hve.trans (decide_eq_true hmem)
      · by_cases hk5 : k.val < 5
        · let ei : EdgeIndex := ⟨64 + k.val, by omega⟩
          have hge : ¬ (64 + k.val < 64) := by omega
          have hsubk : 64 + k.val - 64 = k.val := by omega
          have hme := edges_spec i ei; unfold bit2 at hme; simp only [ei, hge, hsubk, ↓reduceIte] at hme
          have hinc : edgeAt ei ⊆ faceAt i := of_decide_eq_true (hme.symm.trans hk)
          have hmem := hsub (Finset.mem_powersetCard.mpr ⟨hinc, edgeTwo ei⟩)
          have hve := hVisNew ei; unfold bit2 at hve; simp only [ei, hge, hsubk, ↓reduceIte] at hve
          exact hve.trans (decide_eq_true hmem)
        · rw [edges1_hi i k (by omega)] at hk; contradiction
  have hForcedNew : ∀ i : FaceIndex, bit3 f_3.1 f_3.2.1 f_3.2.2 i.val = join (insert (faceAt j) s) (faceAt i) := by
    intro i
    have h0 := bit3_clrBit3 f0 f1 f2 j i
    dsimp only at h0 hf1 hf2 hf3
    change bit3 f_3.1 f_3.2.1 f_3.2.2 i.val = _
    rw [show f_3 = _ from rfl, hf3 i, hf2 i, hf1 i,
        show f_0 = K11.clrBit3 f0 f1 f2 (k11Tables.pool.getD j.val default) from rfl, h0,
        H.hForced i, hUsedNew i, ha0, ha1, ha2]
    apply Bool.eq_iff_iff.mpr
    simp only [join, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, hMaskSub, Finset.mem_insert, not_or]
    constructor
    · rintro (((⟨⟨hns, hsub⟩, hne⟩ | ⟨⟨⟨_, _⟩, hsub⟩, hne⟩) | ⟨⟨⟨_, _⟩, hsub⟩, hne⟩) | ⟨⟨⟨_, _⟩, hsub⟩, hne⟩)
      · exact ⟨⟨fun eq => hne (faceAt_inj eq), hns⟩,
          hsub.trans (by rw [← advance_skeleton]; exact Finset.subset_union_right)⟩
      · exact ⟨hne, hsub⟩
      · exact ⟨hne, hsub⟩
      · exact ⟨hne, hsub⟩
    · rintro ⟨⟨hne, hns⟩, hsub⟩
      by_cases hold : (faceAt i).powersetCard 2 ⊆ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s
      · left; left; left; exact ⟨⟨hns, hold⟩, fun eq => hne (congrArg faceAt eq)⟩
      · obtain ⟨e, hei, hens⟩ := Finset.not_subset.mp hold
        have hen := hsub hei
        rw [← advance_skeleton, Finset.mem_union] at hen
        have hej : e ∈ (faceAt j).powersetCard 2 := hen.resolve_right hens
        rw [hpow3] at hej
        have hesub : e ⊆ faceAt i := (Finset.mem_powersetCard.mp hei).1
        rcases Finset.mem_insert.mp hej with rfl | h
        · left; left; right; exact ⟨⟨⟨hens, hesub⟩, hsub⟩, ⟨hne, hns⟩⟩
        · rcases Finset.mem_insert.mp h with rfl | h
          · left; right; exact ⟨⟨⟨hens, hesub⟩, hsub⟩, ⟨hne, hns⟩⟩
          · rw [Finset.mem_singleton.mp h] at hens hesub
            right; exact ⟨⟨⟨hens, hesub⟩, hsub⟩, ⟨hne, hns⟩⟩
  -- 6. Skeleton cardinality and missing rim edges
  have hSkelNew : skelCard + ((if add0 then 1 else 0) + (if add1 then 1 else 0) + (if add2 then 1 else 0)) =
      (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton (insert (faceAt j) s)).card := by
    rw [H.hSkel, ← advance_skeleton, hpow3, card_insert3 (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s) h01 h02 h12, ha0, ha1, ha2]
    by_cases h0 : edgeAt pe0 ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s <;>
    by_cases h1 : edgeAt pe1 ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s <;>
    by_cases h2 : edgeAt pe2 ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s <;>
    simp only [h0, h1, h2, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
  have hRimNew : missing - (K11.pop64 ((p.eMask0 &&& (~~~ vis0)) &&& k11Tables.bnd0) +
      K11.pop64 ((p.eMask1 &&& (~~~ vis1)) &&& k11Tables.bnd1)) =
      rimMissing (insert (faceAt j) s) := by
    have hhi : ∀ k : Fin 64, 5 ≤ k.val → bit64 ((p.eMask1 &&& (~~~ vis1)) &&& k11Tables.bnd1) k.val = false := by
      intro k hk; rw [bit64_and _ _ k.isLt, bnd1_hi k hk, Bool.and_false]
    have hbit : ∀ e : EdgeIndex,
        bit2 ((p.eMask0 &&& (~~~ vis0)) &&& k11Tables.bnd0)
             ((p.eMask1 &&& (~~~ vis1)) &&& k11Tables.bnd1) e.val =
        decide (edgeAt e ∈ addedRimEdges s (faceAt j)) := by
      intro e
      have he128 : e.val < 128 := by have := e.isLt; omega
      rw [bit2_and _ _ _ _ he128, bit2_and _ _ _ _ he128, edges_spec j e, bnd_spec e]
      have hnot : bit2 (~~~ vis0) (~~~ vis1) e.val = !decide (edgeAt e ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s) := by
        have hv := H.hVis e
        unfold bit2 at hv ⊢
        by_cases hlt : e.val < 64
        · simp only [hlt, ↓reduceIte, bit64_complement _ hlt] at hv ⊢; rw [hv]
        · have hsub : e.val - 64 < 64 := by have := e.isLt; omega
          simp only [hlt, ↓reduceIte, bit64_complement _ hsub] at hv ⊢; rw [hv]
      rw [hnot]
      apply Bool.eq_iff_iff.mpr
      simp only [addedRimEdges, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_powersetCard,
        edgeTwo, and_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not]
      tauto
    have hpop := pop2_eq _ _ hhi _ hbit
    have hcard : ((List.finRange 69).filter fun e => decide (edgeAt e ∈ addedRimEdges s (faceAt j))).length =
        (addedRimEdges s (faceAt j)).card := by
      have himg : (((List.finRange 69).filter fun e => decide (edgeAt e ∈ addedRimEdges s (faceAt j))).map edgeAt).toFinset =
          addedRimEdges s (faceAt j) := by
        ext e
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq]
        constructor
        · rintro ⟨ei, hei, rfl⟩; exact hei
        · intro he
          have hpe : e ∈ (faceAt j).powersetCard 2 := (Finset.mem_inter.mp (Finset.mem_sdiff.mp he).1).1
          obtain ⟨ei, rfl⟩ := edgeAt_exists (pool_edge (faceAt_mem j) hpe)
          exact ⟨ei, he, rfl⟩
      have hnd : (((List.finRange 69).filter fun e => decide (edgeAt e ∈ addedRimEdges s (faceAt j))).map edgeAt).Nodup :=
        ((List.nodup_finRange 69).filter _).map (fun _ _ h => edgeAt_inj h)
      calc ((List.finRange 69).filter fun e => decide (edgeAt e ∈ addedRimEdges s (faceAt j))).length
          = (((List.finRange 69).filter fun e => decide (edgeAt e ∈ addedRimEdges s (faceAt j))).map edgeAt).length :=
            (List.length_map _).symm
        _ = (((List.finRange 69).filter fun e => decide (edgeAt e ∈ addedRimEdges s (faceAt j))).map edgeAt).toFinset.card :=
            (List.toFinset_card_of_nodup hnd).symm
        _ = (addedRimEdges s (faceAt j)).card := congrArg Finset.card himg
    rw [H.hMissing, hpop, hcard, remainingRim s (faceAt j)]
    omega
  exact
    { hLt := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [hpidx]; exact j.isLt
        · exact H.hLt x hx'
      nodup := List.nodup_cons.mpr ⟨by rw [hpidx]; exact hnotmem, H.nodup⟩
      faces := by
        rw [List.map_cons, hpidx, List.toFinset_cons, H.faces]
        congr 1; unfold faceAtNat; simp [j.isLt]
      hUsed := hUsedNew
      hAvail := hAvailNew
      hAvailHi := hAvailHiNew
      hForced := hForcedNew
      hForcedHi := hfHi3
      hVis := hVisNew
      hVis1Hi := hVis1HiNew
      hFil := hFilNew
      hFil1Hi := hFil1HiNew
      hCard := by rw [H.hCard, Finset.card_insert_of_notMem hfresh]
      hSkel := hSkelNew
      hMissing := hRimNew
      hD0 := by rw [H.hD0, atVertex_insert _ _ _ hfresh, hd0]
      hD1 := by rw [H.hD1, atVertex_insert _ _ _ hfresh, hd1]
      hD2 := by rw [H.hD2, atVertex_insert _ _ _ hfresh, hd2] }

private theorem forced_card_eq {s : Complex} {idxs : List Nat}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64} {sCard skelCard missing d0 d1 d2 : Nat}
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard missing d0 d1 d2) :
    K11.pop64 f0 + K11.pop64 f1 + K11.pop64 f2 = (forced s).toFinset.card := by
  have hnd : (forced s).Nodup := pool_nodup.filter _
  rw [List.toFinset_card_of_nodup hnd, pop3_eq f0 f1 f2 H.hForcedHi (fun i => join s (faceAt i)) H.hForced]
  unfold forced
  rw [← faceOrder, List.filter_map, List.length_map]
  rfl

private theorem edgeDegree_eq {s : Complex} {idxs : List Nat}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64} {sCard skelCard missing d0 d1 d2 : Nat}
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard missing d0 d1 d2)
    (e : EdgeIndex) :
    K11.edgeDegreeNat k11Tables a0 a1 a2 e.val = ((choices s).filter fun f => decide (edgeAt e ⊆ f)).length := by
  unfold K11.edgeDegreeNat
  simp only [e.isLt, ↓reduceIte]
  have hhi : ∀ j : Fin 64, 166 ≤ 128 + j.val →
      bit64 (a2 &&& k11Tables.adjM2.getD e.val 0) j.val = false := by
    intro j hj; rw [bit64_and _ _ j.isLt, H.hAvailHi j hj]; rfl
  rw [pop3_eq _ _ _ hhi (fun i => available s (faceAt i) && decide (edgeAt e ⊆ faceAt i))
    (fun i => by rw [bit3_and _ _ _ _ _ _ (by have := i.isLt; omega), H.hAvail i, adjM_spec e i])]
  unfold choices
  rw [← faceOrder, List.filter_map, List.filter_map, List.filter_filter, List.length_map]
  congr 1; apply List.filter_congr; intro i _; exact Bool.and_comm _ _

private theorem dm_bit_spec {s : Complex} {idxs : List Nat}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64} {sCard skelCard missing d0 d1 d2 : Nat}
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard missing d0 d1 d2) :
    let dm0 := (k11Tables.bnd0 ||| vis0) &&& (~~~ fil0)
    let dm1 := (k11Tables.bnd1 ||| vis1) &&& (~~~ fil1)
    (∀ e : EdgeIndex, bit2 dm0 dm1 e.val =
      decide ((edgeAt e ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.boundary ∨ edgeAt e ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s) ∧
        atEdge s (edgeAt e) < quota (edgeAt e))) ∧
    (∀ k : Fin 64, 5 ≤ k.val → bit64 dm1 k.val = false) := by
  refine ⟨fun e => ?_, fun k hk => ?_⟩
  · have he128 : e.val < 128 := by have := e.isLt; omega
    rw [bit2_and _ _ _ _ he128, bit2_or _ _ _ _ he128, bnd_spec e, H.hVis e]
    have hnot : bit2 (~~~ fil0) (~~~ fil1) e.val = !decide (quota (edgeAt e) ≤ atEdge s (edgeAt e)) := by
      have hf := H.hFil e
      unfold bit2 at hf ⊢
      by_cases hlt : e.val < 64
      · simp only [hlt, ↓reduceIte, bit64_complement _ hlt] at hf ⊢; rw [hf]
      · have hsub : e.val - 64 < 64 := by have := e.isLt; omega
        simp only [hlt, ↓reduceIte, bit64_complement _ hsub] at hf ⊢; rw [hf]
    rw [hnot]
    apply Bool.eq_iff_iff.mpr; simp [not_le]
  · rw [bit64_and _ _ k.isLt, bit64_or _ _ k.isLt, bnd1_hi k hk, H.hVis1Hi k hk]; rfl

private theorem bestDebt_spec {s : Complex} {idxs : List Nat}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64} {sCard skelCard missing d0 d1 d2 : Nat}
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard missing d0 d1 d2) :
    let dm0 := (k11Tables.bnd0 ||| vis0) &&& (~~~ fil0)
    let dm1 := (k11Tables.bnd1 ||| vis1) &&& (~~~ fil1)
    let r := K11.bestDebt k11Tables dm0 dm1 a0 a1 a2
    (r.1 = 0 → minimumBranch (choices s) ((shortfalls s).map fun e => (choices s).filter fun f => decide (e ⊆ f)) = []) ∧
    (∀ h : r.2 < 69,
      minimumBranch (choices s) ((shortfalls s).map fun e => (choices s).filter fun f => decide (e ⊆ f)) =
        (choices s).filter fun f => decide (edgeAt ⟨r.2, h⟩ ⊆ f)) ∧
    (¬ r.2 < 69 → shortfalls s = []) := by
  set dm0 := (k11Tables.bnd0 ||| vis0) &&& (~~~ fil0)
  set dm1 := (k11Tables.bnd1 ||| vis1) &&& (~~~ fil1)
  obtain ⟨hdm, hdm1Hi⟩ := dm_bit_spec H
  set es0 := ((List.finRange 64).filter fun i => bit64 dm0 i.val).map Fin.val
  set es1 := ((List.finRange 64).filter fun i => bit64 dm1 i.val).map (fun i => 64 + i.val)
  set es := es0 ++ es1
  have hes_lt : ∀ x ∈ es, x < 69 := by
    intro x hx
    rcases List.mem_append.mp hx with h0 | h1
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h0; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
      have hbit := (List.mem_filter.mp hi).2
      by_contra hge
      rw [hdm1Hi i (by omega)] at hbit; contradiction
  have hshort : shortfalls s = es.map fun x => if h : x < 69 then edgeAt ⟨x, h⟩ else ∅ := by
    unfold shortfalls
    rw [← edgeOrder, List.filter_map]
    have h69 : List.finRange 69 =
        (List.finRange 64).map (fun i => ⟨i.val, by omega⟩) ++
        ((List.finRange 64).filter fun i => decide (64 + i.val < 69)).map
          (fun i => ⟨(64 + i.val) % 69, Nat.mod_lt _ (by decide)⟩) := by
      native_decide
    rw [h69, List.filter_append, List.map_append]
    change _ ++ _ = (es0 ++ es1).map _
    rw [List.map_append]
    congr 1
    · rw [List.filter_map, List.map_map]
      simp only [es0, List.map_map]
      have hflt : (List.finRange 64).filter (fun i =>
          decide ((edgeAt ⟨i.val, by omega⟩ ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.boundary ∨ edgeAt ⟨i.val, by omega⟩ ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s) ∧
            atEdge s (edgeAt ⟨i.val, by omega⟩) < quota (edgeAt ⟨i.val, by omega⟩))) =
          (List.finRange 64).filter (fun i => bit64 dm0 i.val) := by
        apply List.filter_congr; intro i _
        have h := hdm ⟨i.val, by omega⟩
        unfold bit2 at h; simpa [i.isLt] using h.symm
      rw [← hflt]
      apply List.map_congr_left
      intro i _; simp [show i.val < 69 by omega]
    · rw [List.filter_map, List.filter_filter, List.map_map]
      simp only [es1, List.map_map]
      have hflt : (List.finRange 64).filter (fun i =>
          (((fun e => decide ((e ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.boundary ∨ e ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s) ∧ atEdge s e < quota e)) ∘ edgeAt) ∘
            fun i : Fin 64 => (⟨(64 + i.val) % 69, Nat.mod_lt _ (by decide)⟩ : EdgeIndex)) i &&
          decide (64 + i.val < 69)) =
          (List.finRange 64).filter (fun i => bit64 dm1 i.val) := by
        apply List.filter_congr; intro i _
        dsimp only [Function.comp_apply]
        by_cases hlt : 64 + i.val < 69
        · have hmod : (64 + i.val) % 69 = 64 + i.val := Nat.mod_eq_of_lt hlt
          have h := hdm ⟨64 + i.val, hlt⟩
          unfold bit2 at h
          have hge : ¬ (64 + i.val < 64) := by omega
          have hsub : 64 + i.val - 64 = i.val := by omega
          simp only [hge, hsub, ↓reduceIte] at h
          simp only [decide_eq_true hlt, Bool.and_true]
          simpa [hmod] using h.symm
        · rw [decide_eq_false hlt, Bool.and_false, hdm1Hi i (by omega)]
      rw [hflt]
      apply List.map_congr_left
      intro i hi
      have hbit := (List.mem_filter.mp hi).2
      have hlt : 64 + i.val < 69 := by
        by_contra hge; rw [hdm1Hi i (by omega)] at hbit; contradiction
      have hmod : (64 + i.val) % 69 = 64 + i.val := Nat.mod_eq_of_lt hlt
      simp [hlt, hmod]
  have hlen_lt : (choices s).length < 1000 := by
    have h1 : (choices s).length ≤ pool.length := List.length_filter_le _ _
    have h2 : pool.length = 166 := by rw [← faceOrder, List.length_map, List.length_finRange]
    omega
  let stepFn : Nat × Nat → Nat → Nat × Nat := fun (bestLen, bestEdge) e =>
    let cnt := K11.edgeDegreeNat k11Tables a0 a1 a2 e
    if cnt < bestLen then (cnt, e) else (bestLen, bestEdge)
  have hbe_eq : K11.bestDebt k11Tables dm0 dm1 a0 a1 a2 = es.foldl stepFn (1000, 69) := by
    unfold K11.bestDebt
    dsimp only
    rw [k11_foldBits64_eq, k11_foldBits64_eq, foldBits64_eq dm0 _ (1000, 69), foldBits64_eq dm1 _ _]
    have hmap1 : (((List.finRange 64).filter fun i => bit64 dm1 i.val).map Fin.val).foldl
        (fun acc e => stepFn acc (64 + e)) (es0.foldl stepFn (1000, 69)) =
        es1.foldl stepFn (es0.foldl stepFn (1000, 69)) := by
      simp only [es1, List.foldl_map]
    exact hmap1.trans List.foldl_append.symm
  have hfold : ∀ (l : List Nat) (hl : ∀ x ∈ l, x < 69) (bl be : Nat) (acc : List Face),
      (bl = 1000 ∧ be = 69 ∧ acc = choices s ∨
        ∃ h : be < 69, acc = (choices s).filter (fun f => decide (edgeAt ⟨be, h⟩ ⊆ f)) ∧
          bl = acc.length ∧ bl ≤ (choices s).length) →
      let res := l.foldl stepFn (bl, be)
      let mb := minimumBranch acc (l.map fun x =>
        (choices s).filter fun f => decide ((if h : x < 69 then edgeAt ⟨x, h⟩ else ∅) ⊆ f))
      (res.1 = 0 → mb = []) ∧
      (∀ h : res.2 < 69, mb = (choices s).filter fun f => decide (edgeAt ⟨res.2, h⟩ ⊆ f)) ∧
      (¬ res.2 < 69 → l = [] ∧ mb = acc) ∧
      (be < 69 → res.2 < 69) := by
    intro l
    induction l with
    | nil =>
      intro _ bl be acc hinv
      simp only [List.map_nil, List.foldl_nil, minimumBranch]
      rcases hinv with ⟨rfl, rfl, rfl⟩ | ⟨hbe, rfl, rfl, _⟩
      · exact ⟨fun h => by omega, fun h => by omega, fun _ => by simp, fun h => by omega⟩
      · exact ⟨fun h => List.eq_nil_of_length_eq_zero h, fun _ => rfl, fun hn => (hn hbe).elim, fun _ => hbe⟩
    | cons x xs ih =>
      intro hl bl be acc hinv
      have hx : x < 69 := hl x (by simp)
      have hxs : ∀ y ∈ xs, y < 69 := fun y hy => hl y (List.mem_cons_of_mem _ hy)
      dsimp only
      simp only [List.map_cons, List.foldl_cons, minimumBranch, hx, ↓reduceDIte]
      have hdeg : K11.edgeDegreeNat k11Tables a0 a1 a2 x =
          ((choices s).filter fun f => decide (edgeAt ⟨x, hx⟩ ⊆ f)).length :=
        edgeDegree_eq H ⟨x, hx⟩
      set row := (choices s).filter fun f => decide (edgeAt ⟨x, hx⟩ ⊆ f)
      have hrow_le : row.length ≤ (choices s).length := List.length_filter_le _ _
      change let res := List.foldl stepFn (stepFn (bl, be) x) xs; _
      dsimp only
      have hst : stepFn (bl, be) x = if row.length < bl then (row.length, x) else (bl, be) := by
        simp only [stepFn, hdeg]
      simp only [hst]
      rcases hinv with ⟨rfl, rfl, rfl⟩ | ⟨hbe, rfl, rfl, hacc_le⟩
      · have hlt : row.length < 1000 := lt_of_le_of_lt hrow_le hlen_lt
        simp only [hlt, ↓reduceIte]
        have hlt_or : row.length < (choices s).length ∨ row.length = (choices s).length := by omega
        rcases hlt_or with hstrict | heq
        · simp only [hstrict, ↓reduceIte]
          obtain ⟨a, b, _, d⟩ := ih hxs row.length x row (Or.inr ⟨hx, rfl, rfl, hrow_le⟩)
          exact ⟨a, b, fun hn => (hn (d hx)).elim, fun _ => d hx⟩
        · have hsub : row = choices s := List.Sublist.eq_of_length List.filter_sublist heq
          have hite : (if row.length < (choices s).length then row else choices s) = row := by
            rw [ite_eq_right (by omega), hsub]
          simp only [hite]
          obtain ⟨a, b, _, d⟩ := ih hxs row.length x row (Or.inr ⟨hx, rfl, rfl, hrow_le⟩)
          exact ⟨a, b, fun hn => (hn (d hx)).elim, fun _ => d hx⟩
      · by_cases hlt : row.length < ((choices s).filter fun f => decide (edgeAt ⟨be, hbe⟩ ⊆ f)).length
        · simp only [hlt, ↓reduceIte]
          obtain ⟨a, b, _, d⟩ := ih hxs row.length x row (Or.inr ⟨hx, rfl, rfl, hrow_le⟩)
          exact ⟨a, b, fun hn => (hn (d hx)).elim, fun _ => d hx⟩
        · simp only [hlt, ↓reduceIte]
          obtain ⟨a, b, _, d⟩ := ih hxs _ be _ (Or.inr ⟨hbe, rfl, rfl, hacc_le⟩)
          exact ⟨a, b, fun hn => (hn (d hbe)).elim, fun _ => d hbe⟩
  obtain ⟨h0, hlt, hge, _⟩ := hfold es hes_lt 1000 69 (choices s) (Or.inl ⟨rfl, rfl, rfl⟩)
  rw [← hbe_eq] at h0 hlt hge
  have hmap_eq : (shortfalls s).map (fun e => (choices s).filter fun f => decide (e ⊆ f)) =
      es.map (fun x => (choices s).filter fun f => decide ((if h : x < 69 then edgeAt ⟨x, h⟩ else ∅) ⊆ f)) := by
    rw [hshort, List.map_map]; rfl
  rw [← hmap_eq] at h0 hlt hge
  exact ⟨h0, hlt, fun hnot => by rw [hshort, (hge hnot).1]; rfl⟩

private theorem withinReach_iff {s : Complex} {d0 d1 d2 k : Nat}
    (h0 : d0 = atVertex s (interiorSite 0))
    (h1 : d1 = atVertex s (interiorSite 1))
    (h2 : d2 = atVertex s (interiorSite 2)) :
    K11.withinReach d0 d1 d2 k = true ↔ withinDegreeReach (vertexCounts s) k := by
  unfold K11.withinReach withinDegreeReach
  have hget : ∀ i : Fin 3, (vertexCounts s).get i = atVertex s (interiorSite i) := fun i => by
    simp only [vertexCounts, Vector.get, Vector.ofFn, Array.getElem_ofFn]; rfl
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨u0, u1, u2, l0, l1, l2⟩ i
    rw [hget i]
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · change atVertex s (interiorSite 0) ≤ 8 ∧ 5 ≤ atVertex s (interiorSite 0) + k; omega
    · change atVertex s (interiorSite 1) ≤ 8 ∧ 5 ≤ atVertex s (interiorSite 1) + k; omega
    · change atVertex s (interiorSite 2) ≤ 8 ∧ 5 ≤ atVertex s (interiorSite 2) + k; omega
    · omega
  · intro h
    have c0 := h 0; have c1 := h 1; have c2 := h 2
    rw [hget 0] at c0; rw [hget 1] at c1; rw [hget 2] at c2
    omega

private theorem innerBonus_eq_u2 {s : Complex} {u0 u1 u2 : UInt64}
    (hUsed : ∀ i : FaceIndex, bit3 u0 u1 u2 i.val = decide (faceAt i ∈ s)) :
    K11.innerBonus u2 = DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed.innerBonus (selected s) := by
  rw [innerBonus_eq s]
  unfold K11.innerBonus
  have hbit : ((u2 &&& ((1 : UInt64) <<< 37)) != 0) = bit64 u2 37 :=
    and_shift_bne_zero u2 (by decide)
  have hu := hUsed ⟨165, by decide⟩
  unfold bit3 at hu
  simp only [show ¬ (165 < 64) by decide, show ¬ (165 < 128) by decide,
    show 165 - 128 = 37 by decide, ↓reduceIte, inner_face_at] at hu
  rw [hbit, hu]
  by_cases hm : innerFace ∈ s <;> simp [hm]

private theorem withinBudget_iff {s : Complex} {u0 u1 u2 : UInt64} {missing d0 d1 d2 k : Nat}
    (hUsed : ∀ i : FaceIndex, bit3 u0 u1 u2 i.val = decide (faceAt i ∈ s))
    (hM : missing = rimMissing s)
    (h0 : d0 = atVertex s (interiorSite 0))
    (h1 : d1 = atVertex s (interiorSite 1))
    (h2 : d2 = atVertex s (interiorSite 2)) :
    K11.withinBudget d0 d1 d2 missing u2 k = true ↔
      DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed.withinBudget (vertexCounts s) (rimMissing s) (selected s) k := by
  unfold K11.withinBudget DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed.withinBudget degreeDeficit
  have hget : ∀ i : Fin 3, (vertexCounts s).get i = atVertex s (interiorSite i) := fun i => by
    simp only [vertexCounts, Vector.get, Vector.ofFn, Array.getElem_ofFn]; rfl
  rw [decide_eq_true_eq, innerBonus_eq_u2 hUsed, hM, hget 0, hget 1, hget 2, h0, h1, h2]

private theorem k11Dfs_sound {s : Complex} {idxs : List Nat}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64}
    {sCard skelCard missing d0 d1 d2 : Nat}
    (n : Nat)
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard missing d0 d1 d2)
    (hok : K11.k11Dfs k11Tables idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1
      sCard skelCard missing d0 d1 d2 n = true) :
    search s n = true := by
  induction n generalizing s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard missing d0 d1 d2 with
  | zero =>
    unfold K11.k11Dfs at hok
    unfold search
    by_cases hreq : required s
    · obtain ⟨hcard, _, hskel, hbnd, hedge, hflag, hdeep⟩ := hreq
      have hsc : (sCard != 15) = false := by rw [H.hCard, hcard]; rfl
      have hsk : (skelCard != 28) = false := by rw [H.hSkel, hskel]; rfl
      have hwr : K11.withinReach d0 d1 d2 0 = true := by
        rw [withinReach_iff H.hD0 H.hD1 H.hD2]
        intro i
        have hi := hdeep (interiorSite i) (by change 11 ≤ 11 + i.val; omega)
        have hget : (vertexCounts s).get i = atVertex s (interiorSite i) := by
          simp only [vertexCounts, Vector.get, Vector.ofFn, Array.getElem_ofFn]; rfl
        rw [hget]; omega
      have hdm0 : (((k11Tables.bnd0 ||| vis0) &&& (~~~ fil0)) != 0) = false := by
        have hz : (k11Tables.bnd0 ||| vis0) &&& (~~~ fil0) = 0 := by
          rw [ui64_eq_zero_iff]
          intro k
          have hd := (dm_bit_spec H).1 ⟨k.val, by omega⟩
          unfold bit2 at hd; simp only [k.isLt, ↓reduceIte] at hd
          rw [hd, decide_eq_false_iff_not]
          rintro ⟨hmem, hlt⟩
          have hskm : edgeAt ⟨k.val, by omega⟩ ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s := hmem.elim (fun h => hbnd h) id
          have := hedge _ hskm; omega
        simp [hz]
      have hdm1 : (((k11Tables.bnd1 ||| vis1) &&& (~~~ fil1)) != 0) = false := by
        have hz : (k11Tables.bnd1 ||| vis1) &&& (~~~ fil1) = 0 := by
          rw [ui64_eq_zero_iff]
          intro k
          by_cases hk5 : k.val < 5
          · have hd := (dm_bit_spec H).1 ⟨64 + k.val, by omega⟩
            unfold bit2 at hd
            have h1 : ¬ (64 + k.val < 64) := by omega
            have h2 : 64 + k.val - 64 = k.val := by omega
            simp only [h1, h2, ↓reduceIte] at hd
            rw [hd, decide_eq_false_iff_not]
            rintro ⟨hmem, hlt⟩
            have hskm : edgeAt ⟨64 + k.val, by omega⟩ ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s := hmem.elim (fun h => hbnd h) id
            have := hedge _ hskm; omega
          · exact (dm_bit_spec H).2 k (by omega)
        simp [hz]
      have hfzero : ((f0 ||| f1 ||| f2) != 0) = false := by
        have hz : f0 ||| f1 ||| f2 = 0 := by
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
                ({x, y} : Face) ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s :=
              hsub (Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩, by simp [ne]⟩)
            have hin : ({a, b, c} : Face) ∈ s :=
              hflag a b c
                (getEdge (heq ▸ by simp) (heq ▸ by simp) ab)
                (getEdge (heq ▸ by simp) (heq ▸ by simp) bc)
                (getEdge (heq ▸ by simp) (heq ▸ by simp) ac.symm)
            exact hnmem (heq ▸ hin)
          have hb0 : bit64 f0 k.val = false := by
            have := H.hForced ⟨k.val, by omega⟩
            unfold bit3 at this; rw [ite_eq_left k.isLt, noJoin] at this; exact this
          have hb1 : bit64 f1 k.val = false := by
            have := H.hForced ⟨64 + k.val, by omega⟩
            unfold bit3 at this
            have h1 : ¬ (64 + k.val < 64) := by omega
            have h2 : 64 + k.val < 128 := by omega
            have h3 : 64 + k.val - 64 = k.val := by omega
            rw [ite_eq_right h1, ite_eq_left h2, h3, noJoin] at this; exact this
          have hb2 : bit64 f2 k.val = false := by
            by_cases hlt : 128 + k.val < 166
            · have := H.hForced ⟨128 + k.val, hlt⟩
              unfold bit3 at this
              have h1 : ¬ (128 + k.val < 64) := by omega
              have h2 : ¬ (128 + k.val < 128) := by omega
              have h3 : 128 + k.val - 128 = k.val := by omega
              rw [ite_eq_right h1, ite_eq_right h2, h3, noJoin] at this; exact this
            · exact H.hForcedHi k (by omega)
          simp [hb0, hb1, hb2]
        simp [hz]
      simp only [hsc, hsk, hwr, Bool.not_true, hdm0, hdm1, hfzero, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte] at hok
      have hne : idxs ≠ [] := by
        intro hnil; subst hnil
        have : s = ∅ := by rw [← H.faces]; rfl
        rw [this] at hcard; simp at hcard
      have hloc := leafCheck_sound H.hLt H.nodup H.faces hne hok
      simp [hloc]
    · simp [hreq]
  | succ k ih =>
    unfold K11.k11Dfs at hok
    by_cases hwr : K11.withinReach d0 d1 d2 (k + 1) = true
    · by_cases hwb : K11.withinBudget d0 d1 d2 missing u2 (k + 1) = true
      · by_cases hskel : (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s).card ≤ 28
        · have hgt : ¬ (skelCard > 28) := by rw [H.hSkel]; omega
          simp only [hwr, hwb, Bool.not_true, hgt, decide_false, Bool.false_or,
            Bool.false_eq_true, ↓reduceIte] at hok
          by_cases hfne : (f0 ||| f1 ||| f2) != 0
          · simp only [hfne, ↓reduceIte] at hok
            have hfc := forced_card_eq H
            unfold search fits
            by_cases hcard : s.card + (forced s).toFinset.card ≤ 15
            · have hgt2 : ¬ (sCard + K11.pop64 f0 + K11.pop64 f1 + K11.pop64 f2 > 15) := by
                rw [H.hCard]; omega
              simp only [hgt2, ↓reduceIte] at hok
              set fi := if f0 != 0 then K11.ctz64 f0 else if f1 != 0 then 64 + K11.ctz64 f1 else 128 + K11.ctz64 f2
              have hfi_spec : ∃ hlt : fi < 166,
                  join s (faceAt ⟨fi, hlt⟩) = true ∧
                  ∀ j : FaceIndex, j.val < fi → join s (faceAt j) = false := by
                by_cases h0 : f0 ≠ 0
                · have hne0 : (f0 != 0) = true := by simp [bne, h0]
                  have hfi : fi = ctz64 f0 := by simp [fi, hne0, k11_ctz64_eq]
                  obtain ⟨hlt64, hbit, hmin⟩ := ctz64_spec f0 h0
                  have hlt166 : fi < 166 := by omega
                  refine ⟨hlt166, ?_, ?_⟩
                  · have := H.hForced ⟨fi, hlt166⟩
                    unfold bit3 at this
                    have hlt64' : fi < 64 := hfi ▸ hlt64
                    rw [ite_eq_left hlt64'] at this
                    rw [← this, show (⟨fi, hlt166⟩ : FaceIndex).val = ctz64 f0 from hfi]; exact hbit
                  · intro j hj
                    have := H.hForced j; unfold bit3 at this
                    have hj64 : j.val < 64 := by omega
                    rw [ite_eq_left hj64] at this; rw [← this]; exact hmin j.val (by omega)
                · push Not at h0
                  have hne0 : (f0 != 0) = false := by simp [h0]
                  by_cases h1 : f1 ≠ 0
                  · have hne1 : (f1 != 0) = true := by simp [bne, h1]
                    have hfi : fi = 64 + ctz64 f1 := by simp [fi, hne0, hne1, k11_ctz64_eq]
                    obtain ⟨hlt64, hbit, hmin⟩ := ctz64_spec f1 h1
                    have hlt166 : fi < 166 := by omega
                    refine ⟨hlt166, ?_, ?_⟩
                    · have := H.hForced ⟨fi, hlt166⟩; unfold bit3 at this
                      have ha : ¬ (fi < 64) := by omega
                      have hb : fi < 128 := by omega
                      have hc : fi - 64 = ctz64 f1 := by omega
                      rw [ite_eq_right ha, ite_eq_left hb, hc] at this; rw [← this]; exact hbit
                    · intro j hj
                      have := H.hForced j; unfold bit3 at this
                      by_cases hj0 : j.val < 64
                      · rw [ite_eq_left hj0, h0, bit64_zero _ hj0] at this; exact this.symm
                      · have hj1 : j.val < 128 := by omega
                        rw [ite_eq_right hj0, ite_eq_left hj1] at this
                        rw [← this]; exact hmin (j.val - 64) (by omega)
                  · push Not at h1
                    have hne1 : (f1 != 0) = false := by simp [h1]
                    have h2 : f2 ≠ 0 := by intro h2z; simp [h0, h1, h2z] at hfne
                    have hfi : fi = 128 + ctz64 f2 := by simp [fi, hne0, hne1, k11_ctz64_eq]
                    obtain ⟨hlt64, hbit, hmin⟩ := ctz64_spec f2 h2
                    have hlt166 : fi < 166 := by
                      by_contra hge
                      have := H.hForcedHi ⟨ctz64 f2, hlt64⟩ (by dsimp only; rw [hfi] at hge; omega)
                      rw [hbit] at this; contradiction
                    refine ⟨hlt166, ?_, ?_⟩
                    · have := H.hForced ⟨fi, hlt166⟩; unfold bit3 at this
                      have ha : ¬ (fi < 64) := by omega
                      have hb : ¬ (fi < 128) := by omega
                      have hc : fi - 128 = ctz64 f2 := by omega
                      rw [ite_eq_right ha, ite_eq_right hb, hc] at this; rw [← this]; exact hbit
                    · intro j hj
                      have := H.hForced j; unfold bit3 at this
                      by_cases hj0 : j.val < 64
                      · rw [ite_eq_left hj0, h0, bit64_zero _ hj0] at this; exact this.symm
                      · by_cases hj1 : j.val < 128
                        · rw [ite_eq_right hj0, ite_eq_left hj1, h1, bit64_zero _ (by omega)] at this; exact this.symm
                        · rw [ite_eq_right hj0, ite_eq_right hj1] at this
                          rw [← this]; exact hmin (j.val - 128) (by omega)
              obtain ⟨hlt, hjoin, hmin⟩ := hfi_spec
              have hhead : (forced s).head? = some (faceAt ⟨fi, hlt⟩) := by
                unfold forced
                rw [← faceOrder, List.filter_map, List.head?_map]
                have htake : List.finRange 166 =
                    (List.finRange 166).take fi ++ ⟨fi, hlt⟩ :: (List.finRange 166).drop (fi + 1) := by
                  have hltlen : fi < (List.finRange 166).length := by simp [hlt]
                  have hget : (List.finRange 166)[fi]'hltlen = ⟨fi, hlt⟩ := Fin.ext (by simp)
                  conv_lhs => rw [← List.take_append_drop fi (List.finRange 166)]
                  congr 1; rw [← List.cons_getElem_drop_succ (h := hltlen), hget]
                have hfind : ((List.finRange 166).filter fun i => join s (faceAt i)).head? = some ⟨fi, hlt⟩ := by
                  rw [htake, List.filter_append, List.filter_cons, hjoin]
                  have hpre : ((List.finRange 166).take fi).filter (fun i => join s (faceAt i)) = [] := by
                    rw [List.filter_eq_nil_iff]
                    intro b hb
                    have hltb : b.val < fi := by
                      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hb
                      rw [List.getElem_take] at heq; simp only [List.getElem_finRange] at heq
                      rw [List.length_take, List.length_finRange] at hidx
                      have hval : idx = b.val := congrArg Fin.val heq; omega
                    simp [hmin b hltb]
                  rw [hpre, List.nil_append]; rfl
                change Option.map faceAt ((List.finRange 166).filter fun i => join s (faceAt i)).head? = _
                rw [hfind]; rfl
              simp only [hskel, hcard, and_self, decide_true, Bool.not_true, Bool.false_or]
              unfold branches branchesFromHead
              rw [hhead]; dsimp only
              simp only [hlt, ↓reduceIte] at hok
              have hisb : K11.isBit3 a0 a1 a2 (k11Tables.pool.getD fi default) = available s (faceAt ⟨fi, hlt⟩) :=
                (isBit3_eq a0 a1 a2 ⟨fi, hlt⟩).trans (H.hAvail ⟨fi, hlt⟩)
              cases hav : available s (faceAt ⟨fi, hlt⟩) with
              | false =>
                have hnotmem : faceAt ⟨fi, hlt⟩ ∉ choices s := by
                  intro hm; have := (List.mem_filter.mp hm).2; rw [hav] at this; contradiction
                simp [hnotmem]
              | true =>
                have hmem : faceAt ⟨fi, hlt⟩ ∈ choices s := List.mem_filter.mpr ⟨faceAt_mem _, hav⟩
                rw [ite_eq_left hmem, List.all_cons, List.all_nil, Bool.and_true]
                rw [hisb, hav] at hok
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                exact ih (stepState_ok H ⟨fi, hlt⟩ hav) hok
            · simp [hcard]
          · -- No forced faces
            have hfzero : f0 = 0 ∧ f1 = 0 ∧ f2 = 0 := by
              have h0eq : f0 ||| f1 ||| f2 = 0 := by
                cases h : (f0 ||| f1 ||| f2 == 0) with
                | true => exact eq_of_beq h
                | false => simp [bne, h] at hfne
              have h1 := (ui64_eq_zero_iff _).mp h0eq
              refine ⟨(ui64_eq_zero_iff _).mpr fun i => ?_, (ui64_eq_zero_iff _).mpr fun i => ?_,
                      (ui64_eq_zero_iff _).mpr fun i => ?_⟩ <;>
                (have hi := h1 i; rw [bit64_or _ _ i.isLt, bit64_or _ _ i.isLt] at hi; simp at hi; simp [hi])
            have hforced_nil : forced s = [] := by
              unfold forced
              rw [← faceOrder, List.filter_map, List.map_eq_nil_iff, List.filter_eq_nil_iff]
              intro i _
              have := H.hForced i; unfold bit3 at this
              by_cases h0 : i.val < 64
              · rw [ite_eq_left h0, hfzero.1, bit64_zero _ h0] at this; simp [← this]
              · by_cases h1 : i.val < 128
                · rw [ite_eq_right h0, ite_eq_left h1, hfzero.2.1, bit64_zero _ (by omega)] at this; simp [← this]
                · rw [ite_eq_right h0, ite_eq_right h1, hfzero.2.2, bit64_zero _ (by omega)] at this; simp [← this]
            simp only [hfne, Bool.false_eq_true, ↓reduceIte] at hok
            unfold search fits
            by_cases hcard : s.card + (forced s).toFinset.card ≤ 15
            · simp only [hskel, hcard, and_self, decide_true, Bool.not_true, Bool.false_or]
              unfold branches branchesFromHead
              rw [hforced_nil, List.head?_nil]; dsimp only
              obtain ⟨hzero, hmb_eq, hsh_nil⟩ := bestDebt_spec H
              set dm0 := (k11Tables.bnd0 ||| vis0) &&& (~~~ fil0)
              set dm1 := (k11Tables.bnd1 ||| vis1) &&& (~~~ fil1)
              set be := K11.bestDebt k11Tables dm0 dm1 a0 a1 a2
              by_cases hbl : be.1 = 0
              · rw [hzero hbl]; rfl
              · have hbl_b : (be.1 == 0) = false := by simp [hbl]
                simp only [hbl_b, Bool.false_eq_true, ↓reduceIte] at hok
                have hrun : ∀ (c0 c1 c2 : UInt64),
                    (K11.allBits64 c0 (fun i =>
                      if i < 166 then
                        let p := k11Tables.pool.getD i default
                        let r := K11.stepState k11Tables u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 p
                        K11.k11Dfs k11Tables (p.idx :: idxs) r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1
                          r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.1
                          r.2.2.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.2.2.2.1
                          (sCard + 1) (skelCard + r.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                          (missing - r.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (d0 + p.d0) (d1 + p.d1) (d2 + p.d2) k
                      else true) &&
                     K11.allBits64 c1 (fun i =>
                      if 64 + i < 166 then
                        let p := k11Tables.pool.getD (64 + i) default
                        let r := K11.stepState k11Tables u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 p
                        K11.k11Dfs k11Tables (p.idx :: idxs) r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1
                          r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.1
                          r.2.2.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.2.2.2.1
                          (sCard + 1) (skelCard + r.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                          (missing - r.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (d0 + p.d0) (d1 + p.d1) (d2 + p.d2) k
                      else true) &&
                     K11.allBits64 c2 (fun i =>
                      if 128 + i < 166 then
                        let p := k11Tables.pool.getD (128 + i) default
                        let r := K11.stepState k11Tables u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 p
                        K11.k11Dfs k11Tables (p.idx :: idxs) r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1
                          r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.1
                          r.2.2.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.2.2.2.1
                          (sCard + 1) (skelCard + r.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                          (missing - r.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (d0 + p.d0) (d1 + p.d1) (d2 + p.d2) k
                      else true)) = true →
                    ∀ fi : FaceIndex, bit3 c0 c1 c2 fi.val = true → available s (faceAt fi) = true →
                      search (insert (faceAt fi) s) k = true := by
                  intro c0 c1 c2 hall fi hbit hav
                  simp only [Bool.and_eq_true] at hall
                  obtain ⟨⟨ha0', ha1'⟩, ha2'⟩ := hall
                  rw [k11_allBits64_eq, allBits64_iff] at ha0' ha1' ha2'
                  unfold bit3 at hbit
                  by_cases lt0 : fi.val < 64
                  · simp only [lt0, ↓reduceIte] at hbit
                    have hstep := ha0' ⟨fi.val, lt0⟩ hbit
                    simp only [fi.isLt, ↓reduceIte] at hstep
                    exact ih (stepState_ok H fi hav) hstep
                  · by_cases lt1 : fi.val < 128
                    · simp only [lt0, lt1, ↓reduceIte] at hbit
                      have hstep := ha1' ⟨fi.val - 64, by omega⟩ hbit
                      have heq : 64 + (fi.val - 64) = fi.val := by omega
                      simp only [heq, fi.isLt, ↓reduceIte] at hstep
                      exact ih (stepState_ok H fi hav) hstep
                    · simp only [lt0, lt1, ↓reduceIte] at hbit
                      have hstep := ha2' ⟨fi.val - 128, by have := fi.isLt; omega⟩ hbit
                      have heq : 128 + (fi.val - 128) = fi.val := by omega
                      simp only [heq, fi.isLt, ↓reduceIte] at hstep
                      exact ih (stepState_ok H fi hav) hstep
                by_cases hlt : be.2 < 69
                · rw [hmb_eq hlt]
                  simp only [hlt, ↓reduceIte] at hok
                  rw [List.all_eq_true]
                  intro f hf
                  obtain ⟨hch, hsub⟩ := List.mem_filter.mp hf
                  obtain ⟨hpool, hav⟩ := List.mem_filter.mp hch
                  rw [← faceOrder] at hpool
                  obtain ⟨fi, _, rfl⟩ := List.mem_map.mp hpool
                  have hbit : bit3 (a0 &&& k11Tables.adjM0.getD be.2 0)
                      (a1 &&& k11Tables.adjM1.getD be.2 0)
                      (a2 &&& k11Tables.adjM2.getD be.2 0) fi.val = true := by
                    rw [bit3_and _ _ _ _ _ _ (by have := fi.isLt; omega), H.hAvail fi,
                        adjM_spec ⟨be.2, hlt⟩ fi, hav, hsub]; rfl
                  exact hrun _ _ _ hok fi hbit hav
                · rw [hsh_nil hlt, List.map_nil, minimumBranch, List.foldl_nil]
                  simp only [hlt, ↓reduceIte] at hok
                  rw [List.all_eq_true]
                  intro f hf
                  obtain ⟨hpool, hav⟩ := List.mem_filter.mp hf
                  rw [← faceOrder] at hpool
                  obtain ⟨fi, _, rfl⟩ := List.mem_map.mp hpool
                  exact hrun _ _ _ hok fi ((H.hAvail fi).trans hav) hav
            · simp [hcard]
        · unfold search fits; simp [hskel]
      · exact search_of_budget_shortfall s (k + 1) (fun h => hwb ((withinBudget_iff H.hUsed H.hMissing H.hD0 H.hD1 H.hD2).mpr h))
    · exact search_of_unreachable_degree s (k + 1) (fun h => hwr ((withinReach_iff H.hD0 H.hD1 H.hD2).mpr h))

/-! ### 6. Initializer and `branchOK_of_fast` bridge -/

def initState (s : Complex) :
    List Nat × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
      UInt64 × UInt64 × UInt64 × UInt64 :=
  let idxs := ((List.finRange 166).filter fun i => decide (faceAt i ∈ s)).map Fin.val
  let (u0, u1, u2) := ((List.finRange 166).filter fun i => decide (faceAt i ∈ s)).foldl
    (fun (x0, x1, x2) i => K11.setBit3 x0 x1 x2 (k11Tables.pool.getD i.val default)) (0, 0, 0)
  let (a0, a1, a2) := ((List.finRange 166).filter fun i => available s (faceAt i)).foldl
    (fun (x0, x1, x2) i => K11.setBit3 x0 x1 x2 (k11Tables.pool.getD i.val default)) (0, 0, 0)
  let (f0, f1, f2) := ((List.finRange 166).filter fun i => join s (faceAt i)).foldl
    (fun (x0, x1, x2) i => K11.setBit3 x0 x1 x2 (k11Tables.pool.getD i.val default)) (0, 0, 0)
  let vis0 := (List.finRange 64).foldl (fun m e =>
    if decide (edgeAt ⟨e.val, by omega⟩ ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s) then m ||| ((1 : UInt64) <<< e.val.toUInt64) else m) 0
  let vis1 := (List.finRange 5).foldl (fun m e =>
    if decide (edgeAt ⟨64 + e.val, by omega⟩ ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s) then m ||| ((1 : UInt64) <<< e.val.toUInt64) else m) 0
  let fil0 := (List.finRange 64).foldl (fun m e =>
    if decide (quota (edgeAt ⟨e.val, by omega⟩) ≤ atEdge s (edgeAt ⟨e.val, by omega⟩)) then
      m ||| ((1 : UInt64) <<< e.val.toUInt64)
    else m) 0
  let fil1 := (List.finRange 5).foldl (fun m e =>
    if decide (quota (edgeAt ⟨64 + e.val, by omega⟩) ≤ atEdge s (edgeAt ⟨64 + e.val, by omega⟩)) then
      m ||| ((1 : UInt64) <<< e.val.toUInt64)
    else m) 0
  (idxs, u0, u1, u2, a0, a1, a2, f0, f1, f2, vis0, vis1, fil0, fil1)

private theorem fold_setBit3_spec (P : FaceIndex → Bool) :
    let r := ((List.finRange 166).filter P).foldl
      (fun (x0, x1, x2) i => K11.setBit3 x0 x1 x2 (k11Tables.pool.getD i.val default)) (0, 0, 0)
    (∀ i : FaceIndex, bit3 r.1 r.2.1 r.2.2 i.val = P i) ∧
    (∀ k : Fin 64, 166 ≤ 128 + k.val → bit64 r.2.2 k.val = false) := by
  suffices h : ∀ (l : List FaceIndex) (x : UInt64 × UInt64 × UInt64),
      (∀ k : Fin 64, 166 ≤ 128 + k.val → bit64 x.2.2 k.val = false) →
      let r := l.foldl (fun (y0, y1, y2) j => K11.setBit3 y0 y1 y2 (k11Tables.pool.getD j.val default)) x
      (∀ i : FaceIndex, bit3 r.1 r.2.1 r.2.2 i.val = (bit3 x.1 x.2.1 x.2.2 i.val || decide (i ∈ l))) ∧
      (∀ k : Fin 64, 166 ≤ 128 + k.val → bit64 r.2.2 k.val = false) by
    obtain ⟨h1, h2⟩ := h ((List.finRange 166).filter P) (0, 0, 0) (fun k _ => bit64_zero k.val k.isLt)
    refine ⟨fun i => ?_, h2⟩
    have hi := h1 i
    have hz : bit3 0 0 0 i.val = false := by
      unfold bit3
      by_cases h0 : i.val < 64
      · simp [h0, bit64_zero _ h0]
      · by_cases h1 : i.val < 128
        · simp [h0, h1, bit64_zero _ (show i.val - 64 < 64 by omega)]
        · simp [h0, h1, bit64_zero _ (show i.val - 128 < 64 by have := i.isLt; omega)]
    rw [hz, Bool.false_or] at hi
    simpa [List.mem_filter] using hi
  intro l
  induction l with
  | nil => intro x hhi; exact ⟨fun i => by simp, hhi⟩
  | cons j js ih =>
    intro x hhi
    dsimp only; rw [List.foldl_cons]
    let nxt := K11.setBit3 x.1 x.2.1 x.2.2 (k11Tables.pool.getD j.val default)
    have hhi' : ∀ k : Fin 64, 166 ≤ 128 + k.val → bit64 nxt.2.2 k.val = false :=
      setBit3_hi x.1 x.2.1 x.2.2 j hhi
    obtain ⟨h1, h2⟩ := ih nxt hhi'
    refine ⟨fun i => ?_, h2⟩
    rw [h1 i]
    have hb := bit3_setBit3 x.1 x.2.1 x.2.2 j i
    dsimp only at hb
    rw [show nxt = K11.setBit3 x.1 x.2.1 x.2.2 (k11Tables.pool.getD j.val default) from rfl, hb, Bool.or_assoc]
    congr 1; apply Bool.eq_iff_iff.mpr; simp

private theorem fold_edge_low_spec (P : Fin 64 → Bool) :
    ∀ e : Fin 64,
      bit64 ((List.finRange 64).foldl (fun acc e =>
        if P e then acc ||| ((1 : UInt64) <<< e.val.toUInt64) else acc) 0) e.val = P e := by
  suffices h : ∀ (l : List (Fin 64)) (acc : UInt64) (e : Fin 64),
      bit64 (l.foldl (fun a e => if P e then a ||| ((1 : UInt64) <<< e.val.toUInt64) else a) acc) e.val =
        (bit64 acc e.val || (decide (e ∈ l) && P e)) by
    intro e; simpa [bit64_zero _ e.isLt] using h (List.finRange 64) 0 e
  intro l
  induction l with
  | nil => intro acc e; simp
  | cons e es ih =>
    intro acc x; simp only [List.foldl_cons]
    cases hp : P e with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih acc x]
      by_cases hx : x = e
      · subst hx; simp [hp]
      · simp [hx]
    | true =>
      simp only [↓reduceIte]
      rw [ih _ x, bit64_or _ _ x.isLt, bit64_one_shiftLeft e.isLt x.isLt, Bool.or_assoc]
      congr 1; by_cases hx : x = e
      · subst hx; simp [hp]
      · have hne : e.val ≠ x.val := fun eq => hx (Fin.ext eq.symm)
        simp [hx, hne]

private theorem fold_edge_hi_spec (P : Fin 5 → Bool) :
    let m := (List.finRange 5).foldl (fun acc e =>
      if P e then acc ||| ((1 : UInt64) <<< e.val.toUInt64) else acc) 0
    (∀ e : Fin 5, bit64 m e.val = P e) ∧ (∀ k : Fin 64, 5 ≤ k.val → bit64 m k.val = false) := by
  suffices h : ∀ (l : List (Fin 5)) (acc : UInt64),
      let r := l.foldl (fun a e => if P e then a ||| ((1 : UInt64) <<< e.val.toUInt64) else a) acc
      (∀ e : Fin 5, bit64 r e.val = (bit64 acc e.val || (decide (e ∈ l) && P e))) ∧
      (∀ k : Fin 64, 5 ≤ k.val → bit64 r k.val = bit64 acc k.val) by
    obtain ⟨h1, h2⟩ := h (List.finRange 5) 0
    exact ⟨fun e => by simpa [bit64_zero _ (lt_trans e.isLt (by decide))] using h1 e,
           fun k hk => by simpa [bit64_zero _ k.isLt] using h2 k hk⟩
  intro l
  induction l with
  | nil => intro acc; exact ⟨fun e => by simp, fun _ _ => rfl⟩
  | cons e es ih =>
    intro acc; simp only [List.foldl_cons]
    have he64 : e.val < 64 := lt_trans e.isLt (by decide)
    cases hp : P e with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih acc
      refine ⟨fun x => ?_, h2⟩
      rw [h1 x]; by_cases hx : x = e
      · subst hx; simp [hp]
      · simp [hx]
    | true =>
      simp only [↓reduceIte]
      obtain ⟨h1, h2⟩ := ih (acc ||| ((1 : UInt64) <<< e.val.toUInt64))
      refine ⟨fun x => ?_, fun k hk => ?_⟩
      · rw [h1 x, bit64_or _ _ (lt_trans x.isLt (by decide)),
            bit64_one_shiftLeft he64 (lt_trans x.isLt (by decide)), Bool.or_assoc]
        congr 1; by_cases hx : x = e
        · subst hx; simp [hp]
        · have hne : e.val ≠ x.val := fun eq => hx (Fin.ext eq.symm)
          simp [hx, hne]
      · rw [h2 k hk, bit64_or _ _ k.isLt, bit64_one_shiftLeft he64 k.isLt]
        have hne : e.val ≠ k.val := by have := e.isLt; omega
        simp [hne]

def fastSearch (s : Complex) (n : ℕ) : Bool :=
  let (idxs, u0, u1, u2, a0, a1, a2, f0, f1, f2, vis0, vis1, fil0, fil1) := initState s
  K11.k11Dfs k11Tables idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1
    s.card (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s).card (rimMissing s)
    (atVertex s (interiorSite 0)) (atVertex s (interiorSite 1)) (atVertex s (interiorSite 2)) n

theorem fastSearch_sound {s : Complex} (hsub : ∀ f ∈ s, f ∈ pool) (n : ℕ)
    (hok : fastSearch s n = true) : search s n = true := by
  unfold fastSearch at hok
  dsimp only [initState] at hok
  obtain ⟨hu, _⟩ := fold_setBit3_spec (fun i => decide (faceAt i ∈ s))
  obtain ⟨ha, hahi⟩ := fold_setBit3_spec (fun i => available s (faceAt i))
  obtain ⟨hf, hfhi⟩ := fold_setBit3_spec (fun i => join s (faceAt i))
  have hv0 := fold_edge_low_spec (fun e => decide (edgeAt ⟨e.val, by omega⟩ ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s))
  obtain ⟨hv1, hv1hi⟩ := fold_edge_hi_spec (fun e => decide (edgeAt ⟨64 + e.val, by omega⟩ ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s))
  have hfl0 := fold_edge_low_spec (fun e => decide (quota (edgeAt ⟨e.val, by omega⟩) ≤ atEdge s (edgeAt ⟨e.val, by omega⟩)))
  obtain ⟨hfl1, hfl1hi⟩ := fold_edge_hi_spec (fun e => decide (quota (edgeAt ⟨64 + e.val, by omega⟩) ≤ atEdge s (edgeAt ⟨64 + e.val, by omega⟩)))
  set vis0 := (List.finRange 64).foldl (fun m e =>
    if decide (edgeAt ⟨e.val, by omega⟩ ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s) then m ||| ((1 : UInt64) <<< e.val.toUInt64) else m) 0
  set vis1 := (List.finRange 5).foldl (fun m e =>
    if decide (edgeAt ⟨64 + e.val, by omega⟩ ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s) then m ||| ((1 : UInt64) <<< e.val.toUInt64) else m) 0
  set fil0 := (List.finRange 64).foldl (fun m e =>
    if decide (quota (edgeAt ⟨e.val, by omega⟩) ≤ atEdge s (edgeAt ⟨e.val, by omega⟩)) then
      m ||| ((1 : UInt64) <<< e.val.toUInt64)
    else m) 0
  set fil1 := (List.finRange 5).foldl (fun m e =>
    if decide (quota (edgeAt ⟨64 + e.val, by omega⟩) ≤ atEdge s (edgeAt ⟨64 + e.val, by omega⟩)) then
      m ||| ((1 : UInt64) <<< e.val.toUInt64)
    else m) 0
  set idxs := ((List.finRange 166).filter fun i => decide (faceAt i ∈ s)).map Fin.val
  have hLt : ∀ x ∈ idxs, x < 166 := by
    intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact i.isLt
  have hNodup : idxs.Nodup := ((List.nodup_finRange 166).filter _).map (fun _ _ h => Fin.ext h)
  have hfaces : (idxs.map faceAtNat).toFinset = s := by
    ext f
    simp only [idxs, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      unfold faceAtNat; simpa [i.isLt] using hi
    · intro hfm
      have hmem := hsub f hfm
      rw [← faceOrder] at hmem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
      refine ⟨i.val, ⟨i, hfm, rfl⟩, ?_⟩
      unfold faceAtNat; simp [i.isLt]
  have hVis : ∀ e : EdgeIndex, bit2 vis0 vis1 e.val = decide (edgeAt e ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s) := by
    intro e; unfold bit2
    by_cases hlt : e.val < 64
    · simp only [hlt, ↓reduceIte]; exact hv0 ⟨e.val, hlt⟩
    · simp only [hlt, ↓reduceIte]
      have hsub5 : e.val - 64 < 5 := by have := e.isLt; omega
      have h := hv1 ⟨e.val - 64, hsub5⟩
      have heq : (⟨64 + (e.val - 64), by omega⟩ : EdgeIndex) = e := Fin.ext (by dsimp only; omega)
      simpa [heq] using h
  have hFil : ∀ e : EdgeIndex, bit2 fil0 fil1 e.val = decide (quota (edgeAt e) ≤ atEdge s (edgeAt e)) := by
    intro e; unfold bit2
    by_cases hlt : e.val < 64
    · simp only [hlt, ↓reduceIte]; exact hfl0 ⟨e.val, hlt⟩
    · simp only [hlt, ↓reduceIte]
      have hsub5 : e.val - 64 < 5 := by have := e.isLt; omega
      have h := hfl1 ⟨e.val - 64, hsub5⟩
      have heq : (⟨64 + (e.val - 64), by omega⟩ : EdgeIndex) = e := Fin.ext (by dsimp only; omega)
      simpa [heq] using h
  have hst : StateOk s idxs _ _ _ _ _ _ _ _ _ vis0 vis1 fil0 fil1
      s.card (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s).card (rimMissing s)
      (atVertex s (interiorSite 0)) (atVertex s (interiorSite 1)) (atVertex s (interiorSite 2)) :=
    { hLt := hLt
      nodup := hNodup
      faces := hfaces
      hUsed := hu
      hAvail := ha
      hAvailHi := hahi
      hForced := hf
      hForcedHi := hfhi
      hVis := hVis
      hVis1Hi := hv1hi
      hFil := hFil
      hFil1Hi := hfl1hi
      hCard := rfl
      hSkel := rfl
      hMissing := rfl
      hD0 := rfl
      hD1 := rfl
      hD2 := rfl }
  exact k11Dfs_sound n hst hok

def branchOKFast (i : Fin 196) : Bool :=
  let s := headPair i
  !decide (s ⊆ admissible) || fastSearch s (15 - s.card)

def blockOKFast (start : Nat) : Bool :=
  (List.finRange 14).all fun i =>
    if h : start + i.val < 196 then branchOKFast ⟨start + i.val, h⟩ else true

theorem branchOK_of_fast {i : Fin 196} (h : branchOKFast i = true) : branchOK i = true := by
  unfold branchOKFast at h
  unfold branchOK
  rw [← search_eq_packed]
  by_cases hadm : headPair i ⊆ admissible
  · simp only [hadm, decide_true, Bool.not_true, Bool.false_or] at h ⊢
    exact fastSearch_sound (fun f hf => (pool_mem f).mpr (hadm hf)) (15 - (headPair i).card) h
  · simp [hadm]

theorem blockOK_of_fast {start : Nat} (h : blockOKFast start = true) :
    ∀ i : Fin 14, ∀ hi : start + i.val < 196, branchOK ⟨start + i.val, hi⟩ = true := by
  intro i hi
  have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
  simp only [hi, ↓reduceDIte] at h1
  exact branchOK_of_fast h1

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Native
