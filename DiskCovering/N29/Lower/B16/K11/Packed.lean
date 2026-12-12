module

public import DiskCovering.N29.Lower.B16.K11.PackedModel
meta import DiskCovering.N29.Lower.B16.K11.PackedModel

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Packed
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (split two)
open Geometry.Basic (length)

open DiskCovering.Exact.Certificate.FastBitset64

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

attribute [local irreducible] two pool pool64 adj64 adjM0 adjM1 adjM2 notAdjM0 notAdjM1 notAdjM2
  bnd0 cutsByEdge uniqueCutMasks rawCutMasks pow2Table fastRankMap faceTriples poseRanks posePows
  fastKeys keys tables DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.codes DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.triples fastSeek seek

-- Core state transition and DFS engine

@[inline] def maskEdgeAvail (e : EdgeIndex) (a0 a1 a2 : UInt64) : UInt64 × UInt64 × UInt64 :=
  (a0 &&& notAdjM0.get e, a1 &&& notAdjM1.get e, a2 &&& notAdjM2.get e)

@[inline] def cutsOk (e : EdgeIndex) (nvis0 : UInt64) : Bool :=
  (cutsByEdge.get e).all fun m => (m &&& nvis0) != m

def markForcedEdge (e : EdgeIndex) (nu0 nu1 nu2 nvis0 nvis1 : UInt64)
    (f0 f1 f2 : UInt64) : UInt64 × UInt64 × UInt64 :=
  (adj64.get e).foldl (fun (x0, x1, x2) q =>
    if (q.edges0 &&& nvis0) == q.edges0 && (q.edges1 &&& nvis1) == q.edges1 && !isBit3 nu0 nu1 nu2 q then
      setBit3 x0 x1 x2 q
    else (x0, x1, x2)) (f0, f1, f2)

@[inline] def edgeDegree (a0 a1 a2 : UInt64) (e : EdgeIndex) : Nat :=
  pop64 (a0 &&& adjM0.get e) + pop64 (a1 &&& adjM1.get e) + pop64 (a2 &&& adjM2.get e)

@[inline] def edgeDegreeNat (a0 a1 a2 : UInt64) (e : Nat) : Nat :=
  if h : e < 67 then edgeDegree a0 a1 a2 ⟨e, h⟩ else 1000

def bestDebtEdge (dm0 dm1 a0 a1 a2 : UInt64) : Nat × Nat :=
  let r0 := foldBits64 dm0 (fun (bestLen, bestEdge) e =>
    let cnt := edgeDegreeNat a0 a1 a2 e
    if cnt < bestLen then (cnt, e) else (bestLen, bestEdge)) (1000, 67)
  foldBits64 dm1 (fun (bestLen, bestEdge) e =>
    let cnt := edgeDegreeNat a0 a1 a2 (64 + e)
    if cnt < bestLen then (cnt, 64 + e) else (bestLen, bestEdge)) r0

@[inline] def allMask3 (c0 c1 c2 : UInt64) (P : FaceIndex → Bool) : Bool :=
  allBits64 c0 (fun i => if h : i < 176 then P ⟨i, h⟩ else true) &&
  allBits64 c1 (fun i => if h : 64 + i < 176 then P ⟨64 + i, h⟩ else true) &&
  allBits64 c2 (fun i => if h : 128 + i < 176 then P ⟨128 + i, h⟩ else true)

@[inline] def stepAndRecurse
    (next : List FaceIndex → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
      UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Nat → Nat → Nat → Nat → Bool)
    (idxs : List FaceIndex) (u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64)
    (sCard skelCard d11 d12 k : Nat) (p : F64) : Bool :=
  let nd11 := d11 + p.d11
  let nd12 := d12 + p.d12
  if nd11 > 9 || nd12 > 9 || nd11 + k < 4 || nd12 + k < 4 then true
  else
    let add0 := ((if p.e0hi then vis1 else vis0) &&& p.e0b) == 0
    let add1 := ((if p.e1hi then vis1 else vis0) &&& p.e1b) == 0
    let add2 := ((if p.e2hi then vis1 else vis0) &&& p.e2b) == 0
    let nskel := skelCard + (if add0 then 1 else 0) + (if add1 then 1 else 0) + (if add2 then 1 else 0)
    if nskel > 25 then true
    else
      let nvis0 := vis0 ||| p.edges0
      if (add0 && !cutsOk p.e0 nvis0) || (add1 && !cutsOk p.e1 nvis0) || (add2 && !cutsOk p.e2 nvis0) then true
      else
        let nvis1 := vis1 ||| p.edges1
        let newFil0 := p.edges0 &&& (vis0 ||| bnd0)
        let newFil1 := p.edges1 &&& vis1
        let nfil0 := fil0 ||| newFil0
        let nfil1 := fil1 ||| newFil1
        let (nu0, nu1, nu2) := setBit3 u0 u1 u2 p
        let (f0', f1', f2') := clrBit3 f0 f1 f2 p
        let (f0', f1', f2') := if add0 then markForcedEdge p.e0 nu0 nu1 nu2 nvis0 nvis1 f0' f1' f2' else (f0', f1', f2')
        let (f0', f1', f2') := if add1 then markForcedEdge p.e1 nu0 nu1 nu2 nvis0 nvis1 f0' f1' f2' else (f0', f1', f2')
        let (f0', f1', f2') := if add2 then markForcedEdge p.e2 nu0 nu1 nu2 nvis0 nvis1 f0' f1' f2' else (f0', f1', f2')
        let (a0', a1', a2') := clrBit3 a0 a1 a2 p
        let (a0', a1', a2') := if ((if p.e0hi then newFil1 else newFil0) &&& p.e0b) != 0 then maskEdgeAvail p.e0 a0' a1' a2' else (a0', a1', a2')
        let (a0', a1', a2') := if ((if p.e1hi then newFil1 else newFil0) &&& p.e1b) != 0 then maskEdgeAvail p.e1 a0' a1' a2' else (a0', a1', a2')
        let (a0', a1', a2') := if ((if p.e2hi then newFil1 else newFil0) &&& p.e2b) != 0 then maskEdgeAvail p.e2 a0' a1' a2' else (a0', a1', a2')
        next (p.idx :: idxs) nu0 nu1 nu2 a0' a1' a2' f0' f1' f2' nvis0 nvis1 nfil0 nfil1
          (sCard + 1) nskel nd11 nd12

def dfsFast (idxs : List FaceIndex) (u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64)
    (sCard skelCard d11 d12 : Nat) : Nat → Bool
  | 0 =>
    if skelCard != 25 || (bnd0 &&& vis0) != bnd0 || (vis0 &&& fil0) != vis0 || (vis1 &&& fil1) != vis1 ||
       (f0 ||| f1 ||| f2) != 0 || d11 < 4 || d11 > 9 || d12 < 4 || d12 > 9 then true
    else leafCheck idxs
  | k + 1 =>
    if skelCard > 25 then true
    else if (f0 ||| f1 ||| f2) != 0 then
      if (f0 &&& a0) != f0 || (f1 &&& a1) != f1 || (f2 &&& a2) != f2 then true
      else if sCard + pop64 f0 + pop64 f1 + pop64 f2 > 13 then true
      else
        let fi := if f0 != 0 then ctz64 f0 else if f1 != 0 then 64 + ctz64 f1 else 128 + ctz64 f2
        if h : fi < 176 then
          let p := pool64.get ⟨fi, h⟩
          stepAndRecurse (fun idxs' u0' u1' u2' a0' a1' a2' f0' f1' f2' v0' v1' fl0' fl1' sc' sk' d11' d12' =>
            dfsFast idxs' u0' u1' u2' a0' a1' a2' f0' f1' f2' v0' v1' fl0' fl1' sc' sk' d11' d12' k)
            idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard d11 d12 k p
        else true
    else
      let dm0 := (bnd0 ||| vis0) &&& (~~~ fil0)
      let dm1 := vis1 &&& (~~~ fil1)
      if pop64 dm0 + pop64 dm1 > 3 * (k + 1) then true
      else
        let (bestLen, bestEdge) := bestDebtEdge dm0 dm1 a0 a1 a2
        if bestLen == 0 then true
        else
          let (c0, c1, c2) :=
            if h : bestEdge < 67 then
              (a0 &&& adjM0.get ⟨bestEdge, h⟩, a1 &&& adjM1.get ⟨bestEdge, h⟩, a2 &&& adjM2.get ⟨bestEdge, h⟩)
            else (a0, a1, a2)
          allMask3 c0 c1 c2 fun fi =>
            stepAndRecurse (fun idxs' u0' u1' u2' a0' a1' a2' f0' f1' f2' v0' v1' fl0' fl1' sc' sk' d11' d12' =>
              dfsFast idxs' u0' u1' u2' a0' a1' a2' f0' f1' f2' v0' v1' fl0' fl1' sc' sk' d11' d12' k)
              idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard d11 d12 k (pool64.get fi)

-- Soundness proofs

private theorem incidence (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex) (i : EdgeIndex) :
    edgeAt i ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s ↔ 0 < atEdge s (edgeAt i) := by
  rw [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton, Finset.mem_biUnion, atEdge, Finset.card_pos]
  change (∃ f ∈ s, edgeAt i ∈ f.powersetCard 2) ↔ ∃ f, f ∈ s.filter (fun t => edgeAt i ⊆ t)
  simp only [Finset.mem_powersetCard, edgeTwo, and_true, Finset.mem_filter]

private theorem edgeCount_insert (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex) (f e : Face) (fresh : f ∉ s) :
    atEdge (insert f s) e = atEdge s e + if e ⊆ f then 1 else 0 := by
  unfold atEdge
  rw [Finset.filter_insert]
  by_cases sub : e ⊆ f
  · have missing : f ∉ s.filter (fun t => e ⊆ t) := fun h => fresh (Finset.mem_filter.mp h).1
    rw [ite_eq_left sub, Finset.card_insert_of_notMem missing, ite_eq_left sub]
  · rw [ite_eq_right sub, ite_eq_right sub, Nat.add_zero]

private theorem atVertex_insert (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex) (f : Face) (v : Site) (fresh : f ∉ s) :
    atVertex (insert f s) v = atVertex s v + if v ∈ f then 1 else 0 := by
  unfold atVertex
  rw [Finset.filter_insert]
  by_cases hv : v ∈ f
  · have missing : f ∉ s.filter (fun t => v ∈ t) := fun h => fresh (Finset.mem_filter.mp h).1
    rw [ite_eq_left hv, Finset.card_insert_of_notMem missing, ite_eq_left hv]
  · rw [ite_eq_right hv, ite_eq_right hv, Nat.add_zero]

private theorem advance_skeleton (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex) (f : Face) :
    f.powersetCard 2 ∪ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s = DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton (insert f s) := by
  simp only [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton, Finset.biUnion_insert]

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

private theorem search_true_of_impossible {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} {n : Nat}
    (himp : ∀ g : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex, required g → s ⊆ g → g.card ≤ s.card + n → False) :
    search s n = true := by
  induction n generalizing s with
  | zero =>
    unfold search
    by_cases hr : required s
    · exact (himp s hr (Finset.Subset.refl _) (by omega)).elim
    · simp [hr]
  | succ k ih =>
    unfold search
    apply Bool.or_eq_true_iff.mpr
    right
    rw [List.all_eq_true]
    intro f _
    apply ih
    intro g hg hsub hcard
    apply himp g hg (Finset.Subset.trans (Finset.subset_insert f s) hsub)
    have hle : (insert f s).card ≤ s.card + 1 := Finset.card_insert_le f s
    omega

private theorem noShortCycle_false_impossible {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex}
    (hbad : noShortCycle (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) = false) (n : Nat) :
    search s n = true := by
  apply search_true_of_impossible
  intro g hg hsub _
  have hfit := always_fits hg hsub
  unfold fits at hfit
  simp only [Bool.and_eq_true] at hfit
  rw [hbad] at hfit
  exact Bool.false_ne_true hfit.2

private theorem atVertex_mono {s g : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} (hsub : s ⊆ g) (v : Site) :
    atVertex s v ≤ atVertex g v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

private theorem atVertex_le_add_sdiff {s g : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} (_ : s ⊆ g) (v : Site) :
    atVertex g v ≤ atVertex s v + (g \ s).card := by
  unfold atVertex
  have hcov : g.filter (fun t => v ∈ t) ⊆ s.filter (fun t => v ∈ t) ∪ (g \ s) := by
    intro t ht
    obtain ⟨htg, htv⟩ := Finset.mem_filter.mp ht
    by_cases hts : t ∈ s
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hts, htv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨htg, hts⟩)
  exact (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)

structure StateOk (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex) (idxs : List FaceIndex)
    (u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64)
    (sCard skelCard d11 d12 : Nat) : Prop where
  nodup : idxs.Nodup
  faces : (idxs.map faceAt).toFinset = s
  hUsed : ∀ i : FaceIndex, bit3 u0 u1 u2 i.val = decide (faceAt i ∈ s)
  hAvail : ∀ i : FaceIndex, bit3 a0 a1 a2 i.val = available s (faceAt i)
  hAvailHi : ∀ j : Fin 64, 176 ≤ 128 + j.val → bit64 a2 j.val = false
  hForced : ∀ i : FaceIndex, bit3 f0 f1 f2 i.val = join s (faceAt i)
  hForcedHi : ∀ j : Fin 64, 176 ≤ 128 + j.val → bit64 f2 j.val = false
  hVis : ∀ e : EdgeIndex, bit2 vis0 vis1 e.val = decide (edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s)
  hVis1Hi : ∀ k : Fin 64, 3 ≤ k.val → bit64 vis1 k.val = false
  hFil : ∀ e : EdgeIndex, bit2 fil0 fil1 e.val = decide (quota (edgeAt e) ≤ atEdge s (edgeAt e))
  hFil1Hi : ∀ k : Fin 64, 3 ≤ k.val → bit64 fil1 k.val = false
  hCard : sCard = s.card
  hSkel : skelCard = (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s).card
  hD11 : d11 = atVertex s ⟨11, by decide⟩
  hD12 : d12 = atVertex s ⟨12, by decide⟩
  hNoShort : noShortCycle (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) = true

private theorem edgeBit_eq_zero (w0 w1 : UInt64) (e : EdgeIndex) :
    (((if decide (64 ≤ e.val) then w1 else w0) &&& ((1 : UInt64) <<< (e.val % 64).toUInt64)) == 0) =
      !bit2 w0 w1 e.val := by
  unfold bit2
  by_cases hlt : e.val < 64
  · have hge : ¬ 64 ≤ e.val := by omega
    have hmod : e.val % 64 = e.val := Nat.mod_eq_of_lt hlt
    simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, hlt, hmod]
    have h := and_shift_bne_zero w0 hlt
    simp only [bne] at h
    rw [← h, Bool.not_not]
  · have hge : 64 ≤ e.val := by omega
    have hmod : e.val % 64 = e.val - 64 := by have := e.isLt; omega
    have hsub : e.val - 64 < 64 := by have := e.isLt; omega
    simp only [hge, decide_true, ↓reduceIte, hlt, hmod]
    have h := and_shift_bne_zero w1 hsub
    simp only [bne] at h
    rw [← h, Bool.not_not]

private theorem edgeBit_bne_zero (w0 w1 : UInt64) (e : EdgeIndex) :
    (((if decide (64 ≤ e.val) then w1 else w0) &&& ((1 : UInt64) <<< (e.val % 64).toUInt64)) != 0) =
      bit2 w0 w1 e.val := by
  have h := edgeBit_eq_zero w0 w1 e
  simp only [bne, h, Bool.not_not]

private theorem markForcedEdge_spec (e : EdgeIndex) (nu0 nu1 nu2 nvis0 nvis1 f0 f1 f2 : UInt64)
    (hfhi : ∀ k : Fin 64, 176 ≤ 128 + k.val → bit64 f2 k.val = false) :
    let r := markForcedEdge e nu0 nu1 nu2 nvis0 nvis1 f0 f1 f2
    (∀ i : FaceIndex, bit3 r.1 r.2.1 r.2.2 i.val =
      (bit3 f0 f1 f2 i.val ||
        (decide (edgeAt e ⊆ faceAt i) &&
         decide ((pool64.get i).edges0 &&& nvis0 = (pool64.get i).edges0 ∧
                 (pool64.get i).edges1 &&& nvis1 = (pool64.get i).edges1) &&
         !bit3 nu0 nu1 nu2 i.val))) ∧
    (∀ k : Fin 64, 176 ≤ 128 + k.val → bit64 r.2.2 k.val = false) := by
  suffices h : ∀ (qs : List F64) (x0 x1 x2 : UInt64),
      (∀ q ∈ qs, q = pool64.get q.idx) →
      (∀ k : Fin 64, 176 ≤ 128 + k.val → bit64 x2 k.val = false) →
      let r := qs.foldl (fun (y0, y1, y2) q =>
        if (q.edges0 &&& nvis0) == q.edges0 && (q.edges1 &&& nvis1) == q.edges1 && !isBit3 nu0 nu1 nu2 q then
          setBit3 y0 y1 y2 q
        else (y0, y1, y2)) (x0, x1, x2)
      (∀ i : FaceIndex, bit3 r.1 r.2.1 r.2.2 i.val =
        (bit3 x0 x1 x2 i.val ||
          ((qs.any fun q => decide (q.idx = i)) &&
           decide ((pool64.get i).edges0 &&& nvis0 = (pool64.get i).edges0 ∧
                   (pool64.get i).edges1 &&& nvis1 = (pool64.get i).edges1) &&
           !bit3 nu0 nu1 nu2 i.val))) ∧
      (∀ k : Fin 64, 176 ≤ 128 + k.val → bit64 r.2.2 k.val = false) by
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
    have hcond : (((q.edges0 &&& nvis0) == q.edges0 && (q.edges1 &&& nvis1) == q.edges1) &&
          !isBit3 nu0 nu1 nu2 q) =
        (decide ((pool64.get q.idx).edges0 &&& nvis0 = (pool64.get q.idx).edges0 ∧
                 (pool64.get q.idx).edges1 &&& nvis1 = (pool64.get q.idx).edges1) &&
          !bit3 nu0 nu1 nu2 q.idx.val) := by
      conv_lhs => rw [hq0]
      rw [isBit3_eq]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    dsimp only
    rw [hcond]
    by_cases hok : (decide ((pool64.get q.idx).edges0 &&& nvis0 = (pool64.get q.idx).edges0 ∧
        (pool64.get q.idx).edges1 &&& nvis1 = (pool64.get q.idx).edges1) &&
        !bit3 nu0 nu1 nu2 q.idx.val) = true
    · rw [ite_eq_left hok]
      let nxt := setBit3 x0 x1 x2 q
      have hset_hi : ∀ k : Fin 64, 176 ≤ 128 + k.val → bit64 nxt.2.2 k.val = false := by
        have hset := setBit3_hi x0 x1 x2 q.idx hhi
        rw [← hq0] at hset
        exact hset
      obtain ⟨h1, h2⟩ := ih nxt.1 nxt.2.1 nxt.2.2 hrest hset_hi
      refine ⟨fun i => ?_, h2⟩
      rw [h1 i]
      have hb := bit3_setBit3 x0 x1 x2 q.idx i
      dsimp only at hb
      have hnxt : bit3 nxt.1 nxt.2.1 nxt.2.2 i.val = (bit3 x0 x1 x2 i.val || decide (i = q.idx)) := by
        rw [← hq0] at hb
        exact hb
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
        have hfalse : (decide ((pool64.get q.idx).edges0 &&& nvis0 = (pool64.get q.idx).edges0 ∧
            (pool64.get q.idx).edges1 &&& nvis1 = (pool64.get q.idx).edges1) &&
            !bit3 nu0 nu1 nu2 q.idx.val) = false := Bool.eq_false_iff.mpr hok
        simp only [List.any_cons, decide_true, Bool.true_or, Bool.true_and, Bool.and_assoc, hfalse,
          Bool.and_false]
      · simp [heq]

private theorem cutsOk_false_imp_bad {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} {nvis0 : UInt64}
    (hVis0 : ∀ k : Fin 64, bit64 nvis0 k.val = decide (edgeAt ⟨k.val, by omega⟩ ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s))
    (e : EdgeIndex) (hbad : cutsOk e nvis0 = false) :
    noShortCycle (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) = false := by
  unfold cutsOk at hbad
  rw [List.all_eq_false] at hbad
  obtain ⟨m, hm, hneq⟩ := hbad
  have hsub : m &&& nvis0 = m := by simpa [bne, beq_iff_eq] using hneq
  obtain ⟨i, ks, hks, rfl⟩ := cutsByEdge_mem e m hm
  have htr : edgeTrace (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) i ks = true :=
    (edgeTrace_iff_cutMask hVis0 i hks).mpr hsub
  unfold noShortCycle
  rw [List.all_eq_false]
  refine ⟨i, List.mem_finRange _, ?_⟩
  rw [Bool.not_eq_true, List.all_eq_false]
  exact ⟨ks, hks, by simp [htr]⟩

private theorem stepAndRecurse_sound
    {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} {idxs : List FaceIndex}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64}
    {sCard skelCard d11 d12 k : Nat}
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard d11 d12)
    (j : FaceIndex) (hav : available s (faceAt j) = true)
    (next : List FaceIndex → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
      UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Nat → Nat → Nat → Nat → Bool)
    (hnext : ∀ idxs' u0' u1' u2' a0' a1' a2' f0' f1' f2' v0' v1' fl0' fl1' sc' sk' d11' d12',
      StateOk (insert (faceAt j) s) idxs' u0' u1' u2' a0' a1' a2' f0' f1' f2' v0' v1' fl0' fl1' sc' sk' d11' d12' →
      next idxs' u0' u1' u2' a0' a1' a2' f0' f1' f2' v0' v1' fl0' fl1' sc' sk' d11' d12' = true →
      search (insert (faceAt j) s) k = true)
    (hok : stepAndRecurse next idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1
      sCard skelCard d11 d12 k (pool64.get j) = true) :
    search (insert (faceAt j) s) k = true := by
  have hfresh : faceAt j ∉ s := (of_decide_eq_true hav).1
  have hnotmem : j ∉ idxs := by
    intro hmem
    have : faceAt j ∈ s := by rw [← H.faces, List.mem_toFinset]; exact List.mem_map.mpr ⟨j, hmem, rfl⟩
    exact hfresh this
  have h3e := of_decide_eq_true (List.all_eq_true.mp entries_three_edges j (List.mem_finRange _))
  obtain ⟨hpow3, h01, h02, h12⟩ := h3e
  set p := pool64.get j
  obtain ⟨hpidx, _, _, _, he0hi, he1hi, he2hi, he0b, he1b, he2b⟩ := pool64_fields j
  have hdeg := f64_deg_spec j
  have hD11New : d11 + p.d11 = atVertex (insert (faceAt j) s) ⟨11, by decide⟩ := by
    rw [H.hD11, atVertex_insert _ _ _ hfresh, hdeg.1]
  have hD12New : d12 + p.d12 = atVertex (insert (faceAt j) s) ⟨12, by decide⟩ := by
    rw [H.hD12, atVertex_insert _ _ _ hfresh, hdeg.2]
  unfold stepAndRecurse at hok
  dsimp only at hok
  -- Early prune 1: deep degrees d11, d12
  by_cases hdBad : d11 + p.d11 > 9 ∨ d12 + p.d12 > 9 ∨ d11 + p.d11 + k < 4 ∨ d12 + p.d12 + k < 4
  · apply search_true_of_impossible
    intro g hg hsub hcard
    have hg11 := hg.2.2.2.2.2.2.1 ⟨11, by decide⟩ (by decide)
    have hg12 := hg.2.2.2.2.2.2.1 ⟨12, by decide⟩ (by decide)
    have hmono11 := atVertex_mono hsub ⟨11, by decide⟩
    have hmono12 := atVertex_mono hsub ⟨12, by decide⟩
    have hup11 := atVertex_le_add_sdiff hsub ⟨11, by decide⟩
    have hup12 := atVertex_le_add_sdiff hsub ⟨12, by decide⟩
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
    rw [← hD11New] at hmono11 hup11
    rw [← hD12New] at hmono12 hup12
    omega
  have hdCond : (decide (d11 + p.d11 > 9) || decide (d12 + p.d12 > 9) ||
      decide (d11 + p.d11 + k < 4) || decide (d12 + p.d12 + k < 4)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hdCond, Bool.false_eq_true, ↓reduceIte] at hok
  set add0 := ((if p.e0hi then vis1 else vis0) &&& p.e0b) == 0
  set add1 := ((if p.e1hi then vis1 else vis0) &&& p.e1b) == 0
  set add2 := ((if p.e2hi then vis1 else vis0) &&& p.e2b) == 0
  have ha0 : add0 = !decide (edgeAt p.e0 ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) := by
    change (((if p.e0hi then vis1 else vis0) &&& p.e0b) == 0) = _
    rw [he0hi, he0b, edgeBit_eq_zero vis0 vis1 p.e0, H.hVis p.e0]
  have ha1 : add1 = !decide (edgeAt p.e1 ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) := by
    change (((if p.e1hi then vis1 else vis0) &&& p.e1b) == 0) = _
    rw [he1hi, he1b, edgeBit_eq_zero vis0 vis1 p.e1, H.hVis p.e1]
  have ha2 : add2 = !decide (edgeAt p.e2 ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) := by
    change (((if p.e2hi then vis1 else vis0) &&& p.e2b) == 0) = _
    rw [he2hi, he2b, edgeBit_eq_zero vis0 vis1 p.e2, H.hVis p.e2]
  set nskel := skelCard + (if add0 then 1 else 0) + (if add1 then 1 else 0) + (if add2 then 1 else 0)
  have hSkelNew : nskel = (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton (insert (faceAt j) s)).card := by
    change skelCard + (if add0 then 1 else 0) + (if add1 then 1 else 0) + (if add2 then 1 else 0) = _
    rw [H.hSkel, ← advance_skeleton, hpow3, card_insert3 (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) h01 h02 h12, ha0, ha1, ha2]
    by_cases h0 : edgeAt p.e0 ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s <;>
    by_cases h1 : edgeAt p.e1 ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s <;>
    by_cases h2 : edgeAt p.e2 ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s <;>
    simp [h0, h1, h2]
  -- Early prune 2: skeleton size > 25
  by_cases hskBad : nskel > 25
  · apply search_true_of_impossible
    intro g hg hsub _
    have hle := (Finset.card_le_card (skel_mono hsub)).trans_eq hg.2.2.1
    omega
  simp only [hskBad, ↓reduceIte] at hok
  set nvis0 := vis0 ||| p.edges0
  set nvis1 := vis1 ||| p.edges1
  have hVisNew : ∀ e : EdgeIndex, bit2 nvis0 nvis1 e.val =
      decide (edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton (insert (faceAt j) s)) := by
    intro e
    have he128 : e.val < 128 := by have := e.isLt; omega
    rw [bit2_or _ _ _ _ he128, H.hVis e, f64_edges_spec j e]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, ← advance_skeleton, Finset.mem_union,
      Finset.mem_powersetCard, edgeTwo, and_true, or_comm]
  have hVis0New : ∀ k : Fin 64, bit64 nvis0 k.val =
      decide (edgeAt ⟨k.val, by omega⟩ ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton (insert (faceAt j) s)) := by
    intro k
    have hv := hVisNew ⟨k.val, by omega⟩
    unfold bit2 at hv
    simpa [k.isLt] using hv
  have hVis1HiNew : ∀ k : Fin 64, 3 ≤ k.val → bit64 nvis1 k.val = false := by
    intro k hk
    rw [bit64_or _ _ k.isLt, H.hVis1Hi k hk, f64_edges1_hi j k hk]; rfl
  -- Early prune 3: cutsOk
  by_cases hcutBad : ((add0 && !cutsOk p.e0 nvis0) || (add1 && !cutsOk p.e1 nvis0) ||
      (add2 && !cutsOk p.e2 nvis0)) = true
  · have hnsFalse : noShortCycle (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton (insert (faceAt j) s)) = false := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hcutBad
      rcases hcutBad with (⟨_, hc0⟩ | ⟨_, hc1⟩) | ⟨_, hc2⟩
      · exact cutsOk_false_imp_bad hVis0New p.e0 hc0
      · exact cutsOk_false_imp_bad hVis0New p.e1 hc1
      · exact cutsOk_false_imp_bad hVis0New p.e2 hc2
    exact noShortCycle_false_impossible hnsFalse k
  have hcutFalse : ((add0 && !cutsOk p.e0 nvis0) || (add1 && !cutsOk p.e1 nvis0) ||
      (add2 && !cutsOk p.e2 nvis0)) = false := Bool.eq_false_iff.mpr hcutBad
  simp only [hcutFalse, Bool.false_eq_true, ↓reduceIte] at hok
  have hNoShortNew : noShortCycle (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton (insert (faceAt j) s)) = true := by
    have hok0 : add0 = true → cutsOk p.e0 nvis0 = true := by
      intro h; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false'] at hcutFalse
      exact hcutFalse.1.1.resolve_left (by simp [h])
    have hok1 : add1 = true → cutsOk p.e1 nvis0 = true := by
      intro h; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false'] at hcutFalse
      exact hcutFalse.1.2.resolve_left (by simp [h])
    have hok2 : add2 = true → cutsOk p.e2 nvis0 = true := by
      intro h; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false'] at hcutFalse
      exact hcutFalse.2.resolve_left (by simp [h])
    have hVis0Old : ∀ k : Fin 64, bit64 vis0 k.val =
        decide (edgeAt ⟨k.val, by omega⟩ ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) := by
      intro k
      have hv := H.hVis ⟨k.val, by omega⟩
      unfold bit2 at hv
      simpa [k.isLt] using hv
    unfold noShortCycle
    rw [List.all_eq_true]
    intro i _
    rw [List.all_eq_true]
    intro ks hks
    rw [Bool.not_eq_true']
    by_contra htr
    have htrTrue : edgeTrace (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton (insert (faceAt j) s)) i ks = true :=
      Bool.eq_true_of_not_eq_false htr
    have hsubNew : cutMask64 i ks &&& nvis0 = cutMask64 i ks :=
      (edgeTrace_iff_cutMask hVis0New i hks).mp htrTrue
    have holdFalse : edgeTrace (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) i ks = false := by
      have h1 := List.all_eq_true.mp H.hNoShort i (List.mem_finRange _)
      have h2 := List.all_eq_true.mp h1 ks hks
      simpa using h2
    have hsubOldNe : cutMask64 i ks &&& vis0 ≠ cutMask64 i ks := by
      intro heq
      have := (edgeTrace_iff_cutMask hVis0Old i hks).mpr heq
      rw [holdFalse] at this; contradiction
    rw [ne_eq, ui64_subset_iff] at hsubOldNe
    push Not at hsubOldNe
    obtain ⟨ek, hmk, hvold⟩ := hsubOldNe
    have hvoldF : bit64 vis0 ek.val = false := Bool.eq_false_iff.mpr hvold
    have hvnew : bit64 nvis0 ek.val = true := (ui64_subset_iff _ _).mp hsubNew ek hmk
    have hpbit : bit64 p.edges0 ek.val = true := by
      rw [show nvis0 = vis0 ||| p.edges0 from rfl, bit64_or _ _ ek.isLt, hvoldF, Bool.false_or] at hvnew
      exact hvnew
    let ei : EdgeIndex := ⟨ek.val, by omega⟩
    have hesub : edgeAt ei ⊆ faceAt j := by
      have hsp := f64_edges_spec j ei
      unfold bit2 at hsp
      simp only [ei, ek.isLt, ↓reduceIte] at hsp
      rw [hpbit] at hsp
      exact of_decide_eq_true hsp.symm
    have hepow : edgeAt ei ∈ (faceAt j).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨hesub, edgeTwo ei⟩
    rw [hpow3] at hepow
    have hnotOld : edgeAt ei ∉ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s := by
      intro hin
      have := hVis0Old ek
      rw [hvoldF] at this
      exact Bool.false_ne_true (this.trans (decide_eq_true hin))
    have hmemCuts : cutMask64 i ks ∈ cutsByEdge.get ei := cutsByEdge_complete i hks ek hmk
    have hcheckEdge (ex : EdgeIndex) (heq : edgeAt ei = edgeAt ex)
        (hokx : !decide (edgeAt ex ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) = true → cutsOk ex nvis0 = true) : False := by
      have heix : ei = ex := edgeAt_inj heq
      subst heix
      have hcu := hokx (by simp [hnotOld])
      unfold cutsOk at hcu
      have hne := List.all_eq_true.mp hcu (cutMask64 i ks) hmemCuts
      simp [hsubNew] at hne
    rcases Finset.mem_insert.mp hepow with h | h
    · exact hcheckEdge p.e0 h (fun hm => hok0 (ha0.trans hm))
    · rcases Finset.mem_insert.mp h with h | h
      · exact hcheckEdge p.e1 h (fun hm => hok1 (ha1.trans hm))
      · exact hcheckEdge p.e2 (Finset.mem_singleton.mp h) (fun hm => hok2 (ha2.trans hm))
  -- Fill masks
  set newFil0 := p.edges0 &&& (vis0 ||| bnd0)
  set newFil1 := p.edges1 &&& vis1
  set nfil0 := fil0 ||| newFil0
  set nfil1 := fil1 ||| newFil1
  have hNewFil : ∀ e : EdgeIndex, bit2 newFil0 newFil1 e.val =
      decide (edgeAt e ⊆ faceAt j ∧ (edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s ∨ edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary)) := by
    intro e
    unfold bit2
    by_cases hlt : e.val < 64
    · simp only [hlt, ↓reduceIte, newFil0, bit64_and _ _ hlt, bit64_or _ _ hlt]
      have hpe : bit64 p.edges0 e.val = decide (edgeAt e ⊆ faceAt j) := by
        have := f64_edges_spec j e; unfold bit2 at this; simpa [hlt] using this
      have hve : bit64 vis0 e.val = decide (edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) := by
        have := H.hVis e; unfold bit2 at this; simpa [hlt] using this
      have hbe : bit64 bnd0 e.val = decide (edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary) :=
        bnd0_spec ⟨e.val, hlt⟩
      rw [hpe, hve, hbe]
      apply Bool.eq_iff_iff.mpr; simp
    · have hsub : e.val - 64 < 64 := by have := e.isLt; omega
      simp only [hlt, ↓reduceIte, newFil1, bit64_and _ _ hsub]
      have hpe : bit64 p.edges1 (e.val - 64) = decide (edgeAt e ⊆ faceAt j) := by
        have := f64_edges_spec j e; unfold bit2 at this; simpa [hlt] using this
      have hve : bit64 vis1 (e.val - 64) = decide (edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) := by
        have := H.hVis e; unfold bit2 at this; simpa [hlt] using this
      have hnb : edgeAt e ∉ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary := bnd_all_low e (by omega)
      rw [hpe, hve]
      apply Bool.eq_iff_iff.mpr; simp [hnb]
  have hFilNew : ∀ e : EdgeIndex, bit2 nfil0 nfil1 e.val =
      decide (quota (edgeAt e) ≤ atEdge (insert (faceAt j) s) (edgeAt e)) := by
    intro e
    have he128 : e.val < 128 := by have := e.isLt; omega
    rw [bit2_or _ _ _ _ he128, H.hFil e, hNewFil e]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    simp only [incidence, edgeCount_insert _ _ _ hfresh, quota]
    exact advanceLogic _ _ _
  have hFil1HiNew : ∀ k : Fin 64, 3 ≤ k.val → bit64 nfil1 k.val = false := by
    intro k hk
    rw [bit64_or _ _ k.isLt, bit64_and _ _ k.isLt, H.hFil1Hi k hk, f64_edges1_hi j k hk]; rfl
  -- Used mask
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
  -- Forced mask
  let f_0 := clrBit3 f0 f1 f2 p
  let f_1 := if add0 then markForcedEdge p.e0 nu.1 nu.2.1 nu.2.2 nvis0 nvis1 f_0.1 f_0.2.1 f_0.2.2 else f_0
  let f_2 := if add1 then markForcedEdge p.e1 nu.1 nu.2.1 nu.2.2 nvis0 nvis1 f_1.1 f_1.2.1 f_1.2.2 else f_1
  let f_3 := if add2 then markForcedEdge p.e2 nu.1 nu.2.1 nu.2.2 nvis0 nvis1 f_2.1 f_2.2.1 f_2.2.2 else f_2
  have hfHi0 : ∀ k : Fin 64, 176 ≤ 128 + k.val → bit64 f_0.2.2 k.val = false :=
    clrBit3_hi f0 f1 f2 j H.hForcedHi
  have hfStep (x : UInt64 × UInt64 × UInt64)
      (hxh : ∀ k : Fin 64, 176 ≤ 128 + k.val → bit64 x.2.2 k.val = false)
      (cond : Bool) (ek : EdgeIndex) :
      let y := if cond then markForcedEdge ek nu.1 nu.2.1 nu.2.2 nvis0 nvis1 x.1 x.2.1 x.2.2 else x
      (∀ i : FaceIndex, bit3 y.1 y.2.1 y.2.2 i.val =
        (bit3 x.1 x.2.1 x.2.2 i.val ||
          (cond && decide (edgeAt ek ⊆ faceAt i) &&
           decide ((pool64.get i).edges0 &&& nvis0 = (pool64.get i).edges0 ∧
                   (pool64.get i).edges1 &&& nvis1 = (pool64.get i).edges1) &&
           !bit3 nu.1 nu.2.1 nu.2.2 i.val))) ∧
      (∀ k : Fin 64, 176 ≤ 128 + k.val → bit64 y.2.2 k.val = false) := by
    cases cond with
    | false => exact ⟨fun i => by simp, hxh⟩
    | true => simpa using markForcedEdge_spec ek nu.1 nu.2.1 nu.2.2 nvis0 nvis1 x.1 x.2.1 x.2.2 hxh
  obtain ⟨hf1, hfHi1⟩ := hfStep f_0 hfHi0 add0 p.e0
  obtain ⟨hf2, hfHi2⟩ := hfStep f_1 hfHi1 add1 p.e1
  obtain ⟨hf3, hfHi3⟩ := hfStep f_2 hfHi2 add2 p.e2
  have hSubNvis (i : FaceIndex) :
      decide ((pool64.get i).edges0 &&& nvis0 = (pool64.get i).edges0 ∧
              (pool64.get i).edges1 &&& nvis1 = (pool64.get i).edges1) =
        decide ((faceAt i).powersetCard 2 ⊆ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton (insert (faceAt j) s)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, ui64_subset_iff]
    constructor
    · rintro ⟨hsub0, hsub1⟩ e he
      obtain ⟨ei, rfl⟩ := edgeAt_exists (pool_edge (faceAt_mem i) he)
      have hpe := f64_edges_spec i ei
      have hve := hVisNew ei
      have hsube : edgeAt ei ⊆ faceAt i := (Finset.mem_powersetCard.mp he).1
      rw [decide_eq_true hsube] at hpe
      unfold bit2 at hpe hve
      by_cases hlt : ei.val < 64
      · simp only [hlt, ↓reduceIte] at hpe hve
        have hv := hsub0 ⟨ei.val, hlt⟩ hpe
        rw [hve, decide_eq_true_eq] at hv; exact hv
      · have hlt2 : ei.val - 64 < 64 := by have := ei.isLt; omega
        simp only [hlt, ↓reduceIte] at hpe hve
        have hv := hsub1 ⟨ei.val - 64, hlt2⟩ hpe
        rw [hve, decide_eq_true_eq] at hv; exact hv
    · intro hsub
      constructor
      · intro k hk
        let ei : EdgeIndex := ⟨k.val, by omega⟩
        have hpe := f64_edges_spec i ei
        unfold bit2 at hpe; simp only [ei, k.isLt, ↓reduceIte] at hpe
        have h1 : edgeAt ei ⊆ faceAt i := of_decide_eq_true (hpe.symm.trans hk)
        have h2 := hsub (Finset.mem_powersetCard.mpr ⟨h1, edgeTwo ei⟩)
        exact (hVis0New k).trans (decide_eq_true h2)
      · intro k hk
        by_cases hk3 : k.val < 3
        · let ei : EdgeIndex := ⟨64 + k.val, by omega⟩
          have hpe := f64_edges_spec i ei
          unfold bit2 at hpe
          have hge : ¬ (64 + k.val < 64) := by omega
          have hsubk : 64 + k.val - 64 = k.val := by omega
          simp only [ei, hge, hsubk, ↓reduceIte] at hpe
          have h1 : edgeAt ei ⊆ faceAt i := of_decide_eq_true (hpe.symm.trans hk)
          have h2 := hsub (Finset.mem_powersetCard.mpr ⟨h1, edgeTwo ei⟩)
          have hv := hVisNew ei
          unfold bit2 at hv
          simp only [ei, hge, hsubk, ↓reduceIte] at hv
          exact hv.trans (decide_eq_true h2)
        · rw [f64_edges1_hi i k (by omega)] at hk; contradiction
  have hForcedNew : ∀ i : FaceIndex, bit3 f_3.1 f_3.2.1 f_3.2.2 i.val = join (insert (faceAt j) s) (faceAt i) := by
    intro i
    rw [show f_3 = _ from rfl, hf3 i, hf2 i, hf1 i]
    have hclr := bit3_clrBit3 f0 f1 f2 j i
    dsimp only at hclr
    rw [show f_0 = clrBit3 f0 f1 f2 (pool64.get j) from rfl, hclr, H.hForced i, hSubNvis i, hUsedNew i,
        ha0, ha1, ha2]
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
      by_cases hold : (faceAt i).powersetCard 2 ⊆ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s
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
  -- Availability mask
  let a_0 := clrBit3 a0 a1 a2 p
  let c0 := ((if p.e0hi then newFil1 else newFil0) &&& p.e0b) != 0
  let c1 := ((if p.e1hi then newFil1 else newFil0) &&& p.e1b) != 0
  let c2 := ((if p.e2hi then newFil1 else newFil0) &&& p.e2b) != 0
  let a_1 := if c0 then maskEdgeAvail p.e0 a_0.1 a_0.2.1 a_0.2.2 else a_0
  let a_2 := if c1 then maskEdgeAvail p.e1 a_1.1 a_1.2.1 a_1.2.2 else a_1
  let a_3 := if c2 then maskEdgeAvail p.e2 a_2.1 a_2.2.1 a_2.2.2 else a_2
  have hStepAvail (x : UInt64 × UInt64 × UInt64) (ek : EdgeIndex) (cond : Bool) (i : FaceIndex) :
      let y := if cond then maskEdgeAvail ek x.1 x.2.1 x.2.2 else x
      bit3 y.1 y.2.1 y.2.2 i.val = (bit3 x.1 x.2.1 x.2.2 i.val && (!cond || !decide (edgeAt ek ⊆ faceAt i))) := by
    cases cond with
    | false => simp
    | true => simp only [↓reduceIte, maskEdgeAvail, bit3_and, mask_notAdj, Bool.not_true, Bool.false_or]
  have hCond0 : c0 = bit2 newFil0 newFil1 p.e0.val := by
    change (((if p.e0hi then newFil1 else newFil0) &&& p.e0b) != 0) = _
    rw [he0hi, he0b, edgeBit_bne_zero newFil0 newFil1 p.e0]
  have hCond1 : c1 = bit2 newFil0 newFil1 p.e1.val := by
    change (((if p.e1hi then newFil1 else newFil0) &&& p.e1b) != 0) = _
    rw [he1hi, he1b, edgeBit_bne_zero newFil0 newFil1 p.e1]
  have hCond2 : c2 = bit2 newFil0 newFil1 p.e2.val := by
    change (((if p.e2hi then newFil1 else newFil0) &&& p.e2b) != 0) = _
    rw [he2hi, he2b, edgeBit_bne_zero newFil0 newFil1 p.e2]
  have hAvailNew : ∀ i : FaceIndex, bit3 a_3.1 a_3.2.1 a_3.2.2 i.val = available (insert (faceAt j) s) (faceAt i) := by
    intro i
    have h2 := hStepAvail a_2 p.e2 c2 i
    have h1 := hStepAvail a_1 p.e1 c1 i
    have h0 := hStepAvail a_0 p.e0 c0 i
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
            (hck : bit2 newFil0 newFil1 ek.val = false ∨ ¬edgeAt ek ⊆ faceAt i) :
            atEdge s e + 1 < quota e := by
          subst hek
          have hsub : edgeAt ek ⊆ faceAt i := (Finset.mem_powersetCard.mp he).1
          have hbf : bit2 newFil0 newFil1 ek.val = false := hck.elim id (fun hn => (hn hsub).elim)
          rw [hNewFil ek, decide_eq_false_iff_not] at hbf
          have hnb : edgeAt ek ∉ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s ∧ edgeAt ek ∉ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary := by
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
          bit2 newFil0 newFil1 ek.val = false ∨ ¬edgeAt ek ⊆ faceAt i := by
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
      have h0j : edgeAt p.e0 ⊆ faceAt j := (Finset.mem_powersetCard.mp (by rw [hpow3]; simp)).1
      have h1j : edgeAt p.e1 ⊆ faceAt j := (Finset.mem_powersetCard.mp (by rw [hpow3]; simp)).1
      have h2j : edgeAt p.e2 ⊆ faceAt j := (Finset.mem_powersetCard.mp (by rw [hpow3]; simp)).1
      exact ⟨⟨⟨⟨⟨hnmem, hallOld⟩, fun eq => hne (congrArg faceAt eq)⟩,
               chkEdge p.e0 h0j⟩, chkEdge p.e1 h1j⟩, chkEdge p.e2 h2j⟩
  have hAvailHiNew : ∀ k : Fin 64, 176 ≤ 128 + k.val → bit64 a_3.2.2 k.val = false := by
    intro k hk
    have hclr : bit64 a_0.2.2 k.val = false := clrBit3_hi a0 a1 a2 j H.hAvailHi k hk
    have hmask (x : UInt64 × UInt64 × UInt64) (hx : bit64 x.2.2 k.val = false) (cond : Bool) (e : EdgeIndex) :
        bit64 (if cond then maskEdgeAvail e x.1 x.2.1 x.2.2 else x).2.2 k.val = false := by
      cases cond <;> simp [maskEdgeAvail, bit64_and _ _ k.isLt, hx]
    exact hmask a_2 (hmask a_1 (hmask a_0 hclr _ p.e0) _ p.e1) _ p.e2
  have hSt : StateOk (insert (faceAt j) s) (p.idx :: idxs) nu.1 nu.2.1 nu.2.2
      a_3.1 a_3.2.1 a_3.2.2 f_3.1 f_3.2.1 f_3.2.2 nvis0 nvis1 nfil0 nfil1
      (sCard + 1) nskel (d11 + p.d11) (d12 + p.d12) :=
    { nodup := List.nodup_cons.mpr ⟨by rw [hpidx]; exact hnotmem, H.nodup⟩
      faces := by rw [List.map_cons, hpidx, List.toFinset_cons, H.faces]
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
      hD11 := hD11New
      hD12 := hD12New
      hNoShort := hNoShortNew }
  exact hnext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSt hok

-- Counting bridges: popcount of 3-word and 2-word masks

private theorem pop3_eq (w0 w1 w2 : UInt64)
    (hhi : ∀ j : Fin 64, 176 ≤ 128 + j.val → bit64 w2 j.val = false)
    (P : FaceIndex → Bool) (hP : ∀ i : FaceIndex, bit3 w0 w1 w2 i.val = P i) :
    pop64 w0 + pop64 w1 + pop64 w2 = ((List.finRange 176).filter P).length := by
  rw [pop64_eq, pop64_eq, pop64_eq]
  have hsplit : List.finRange 176 =
      (List.finRange 64).map (fun i => ⟨i.val, by omega⟩) ++
      (List.finRange 64).map (fun i => ⟨64 + i.val, by omega⟩) ++
      ((List.finRange 64).filter fun i => decide (128 + i.val < 176)).map
        (fun i => ⟨(128 + i.val) % 176, Nat.mod_lt _ (by decide)⟩) := by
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
    by_cases hlt : 128 + i.val < 176
    · have hmod : (128 + i.val) % 176 = 128 + i.val := Nat.mod_eq_of_lt hlt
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
    (hhi : ∀ k : Fin 64, 3 ≤ k.val → bit64 w1 k.val = false)
    (P : EdgeIndex → Bool) (hP : ∀ e : EdgeIndex, bit2 w0 w1 e.val = P e) :
    pop64 w0 + pop64 w1 = ((List.finRange 67).filter P).length := by
  rw [pop64_eq, pop64_eq]
  have hsplit : List.finRange 67 =
      (List.finRange 64).map (fun i => ⟨i.val, by omega⟩) ++
      ((List.finRange 64).filter fun i => decide (64 + i.val < 67)).map
        (fun i => ⟨(64 + i.val) % 67, Nat.mod_lt _ (by decide)⟩) := by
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
    by_cases hlt : 64 + i.val < 67
    · have hmod : (64 + i.val) % 67 = 64 + i.val := Nat.mod_eq_of_lt hlt
      have := hP ⟨64 + i.val, hlt⟩
      unfold bit2 at this
      have h1 : ¬ (64 + i.val < 64) := by omega
      have h2 : 64 + i.val - 64 = i.val := by omega
      simp only [h1, h2, ↓reduceIte] at this
      simp only [decide_eq_true hlt, Bool.and_true]
      simpa [hmod] using this
    · simp [decide_eq_false hlt, hhi i (by omega)]

private theorem forced_card_eq {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} {idxs : List FaceIndex}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64} {sCard skelCard d11 d12 : Nat}
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard d11 d12) :
    pop64 f0 + pop64 f1 + pop64 f2 = (forced s).toFinset.card := by
  have hnd : (forced s).Nodup := pool_nodup.filter _
  rw [List.toFinset_card_of_nodup hnd, pop3_eq f0 f1 f2 H.hForcedHi (fun i => join s (faceAt i)) H.hForced]
  unfold forced
  rw [← faceOrder, List.filter_map, List.length_map]
  rfl

private theorem edgeDegree_eq {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} {idxs : List FaceIndex}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64} {sCard skelCard d11 d12 : Nat}
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard d11 d12)
    (e : EdgeIndex) :
    edgeDegree a0 a1 a2 e = ((choices s).filter fun f => decide (edgeAt e ⊆ f)).length := by
  unfold edgeDegree
  have hhi : ∀ j : Fin 64, 176 ≤ 128 + j.val → bit64 (a2 &&& adjM2.get e) j.val = false := by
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
      by_cases hlt : k.val < 176
      · simp only [hlt, ↓reduceDIte]
        exact h ⟨k.val, hlt⟩ (by unfold bit3; simp [k.isLt, hk])
      · simp [hlt]
    · intro k hk
      by_cases hlt : 64 + k.val < 176
      · simp only [hlt, ↓reduceDIte]
        exact h ⟨64 + k.val, hlt⟩ (by
          unfold bit3
          have h1 : ¬ (64 + k.val < 64) := by omega
          have h2 : 64 + k.val < 128 := by omega
          have h3 : 64 + k.val - 64 = k.val := by omega
          simp [h1, h2, h3, hk])
      · simp [hlt]
    · intro k hk
      by_cases hlt : 128 + k.val < 176
      · simp only [hlt, ↓reduceDIte]
        exact h ⟨128 + k.val, hlt⟩ (by
          unfold bit3
          have h1 : ¬ (128 + k.val < 64) := by omega
          have h2 : ¬ (128 + k.val < 128) := by omega
          have h3 : 128 + k.val - 128 = k.val := by omega
          simp [h1, h2, h3, hk])
      · simp [hlt]

private theorem dm_bit_spec {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} {idxs : List FaceIndex}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64} {sCard skelCard d11 d12 : Nat}
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard d11 d12) :
    let dm0 := (bnd0 ||| vis0) &&& (~~~ fil0)
    let dm1 := vis1 &&& (~~~ fil1)
    (∀ e : EdgeIndex, bit2 dm0 dm1 e.val =
      decide ((edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary ∨ edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) ∧
        atEdge s (edgeAt e) < quota (edgeAt e))) ∧
    (∀ k : Fin 64, 3 ≤ k.val → bit64 dm1 k.val = false) := by
  refine ⟨fun e => ?_, fun k hk => ?_⟩
  · unfold bit2
    by_cases hlt : e.val < 64
    · simp only [hlt, ↓reduceIte, bit64_and _ _ hlt, bit64_or _ _ hlt, bit64_complement _ hlt]
      have hve : bit64 vis0 e.val = decide (edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) := by
        have := H.hVis e; unfold bit2 at this; simpa [hlt] using this
      have hfe : bit64 fil0 e.val = decide (quota (edgeAt e) ≤ atEdge s (edgeAt e)) := by
        have := H.hFil e; unfold bit2 at this; simpa [hlt] using this
      have hbe : bit64 bnd0 e.val = decide (edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary) := bnd0_spec ⟨e.val, hlt⟩
      rw [hbe, hve, hfe]
      apply Bool.eq_iff_iff.mpr; simp [not_le]
    · have hsub : e.val - 64 < 64 := by have := e.isLt; omega
      simp only [hlt, ↓reduceIte, bit64_and _ _ hsub, bit64_complement _ hsub]
      have hve : bit64 vis1 (e.val - 64) = decide (edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) := by
        have := H.hVis e; unfold bit2 at this; simpa [hlt] using this
      have hfe : bit64 fil1 (e.val - 64) = decide (quota (edgeAt e) ≤ atEdge s (edgeAt e)) := by
        have := H.hFil e; unfold bit2 at this; simpa [hlt] using this
      have hnb : edgeAt e ∉ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary := bnd_all_low e (by omega)
      rw [hve, hfe]
      apply Bool.eq_iff_iff.mpr; simp [hnb, not_le]
  · rw [bit64_and _ _ k.isLt, H.hVis1Hi k hk]; rfl

private theorem debt_prune_sound {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} {idxs : List FaceIndex}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64} {sCard skelCard d11 d12 n : Nat}
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard d11 d12)
    (hgt : pop64 ((bnd0 ||| vis0) &&& (~~~ fil0)) + pop64 (vis1 &&& (~~~ fil1)) > 3 * n) :
    search s n = true := by
  apply search_true_of_impossible
  intro g hg hsub hcard
  obtain ⟨hdm, hdmHi⟩ := dm_bit_spec H
  let P : EdgeIndex → Bool := fun e =>
    decide ((edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary ∨ edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) ∧
      atEdge s (edgeAt e) < quota (edgeAt e))
  have hpop : pop64 ((bnd0 ||| vis0) &&& (~~~ fil0)) + pop64 (vis1 &&& (~~~ fil1)) =
      ((List.finRange 67).filter P).length :=
    pop2_eq _ _ hdmHi P hdm
  let D : Finset Face := (((List.finRange 67).filter P).map edgeAt).toFinset
  have hDcard : D.card = ((List.finRange 67).filter P).length := by
    have hnd : (((List.finRange 67).filter P).map edgeAt).Nodup :=
      ((List.nodup_finRange 67).filter P).map (fun _ _ h => edgeAt_inj h)
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have hDsub : D ⊆ (g \ s).biUnion (fun f => f.powersetCard 2) := by
    intro e he
    rw [List.mem_toFinset] at he
    obtain ⟨ei, hei, rfl⟩ := List.mem_map.mp he
    have hpe : P ei = true := (List.mem_filter.mp hei).2
    obtain ⟨hmem, hlt⟩ := of_decide_eq_true hpe
    have hgin : edgeAt ei ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton g :=
      hmem.elim (fun h => hg.2.2.2.1 h) (fun h => skel_mono hsub h)
    have heq := hg.2.2.2.2.1 (edgeAt ei) hgin
    have hnot : ¬ (g.filter fun t => edgeAt ei ⊆ t) ⊆ (s.filter fun t => edgeAt ei ⊆ t) := by
      intro hle
      have hc := Finset.card_le_card hle
      change atEdge g (edgeAt ei) ≤ atEdge s (edgeAt ei) at hc
      omega
    obtain ⟨f, hfg, hfs⟩ := Finset.not_subset.mp hnot
    obtain ⟨hfg1, hfg2⟩ := Finset.mem_filter.mp hfg
    have hfns : f ∉ s := fun hs => hfs (Finset.mem_filter.mpr ⟨hs, hfg2⟩)
    exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_sdiff.mpr ⟨hfg1, hfns⟩,
      Finset.mem_powersetCard.mpr ⟨hfg2, edgeTwo ei⟩⟩
  have hle1 : D.card ≤ ∑ f ∈ g \ s, (f.powersetCard 2).card :=
    (Finset.card_le_card hDsub).trans Finset.card_biUnion_le
  have hle2 : ∑ f ∈ g \ s, (f.powersetCard 2).card ≤ ∑ _f ∈ g \ s, 3 := by
    apply Finset.sum_le_sum
    intro f hf
    have hfg : f ∈ g := (Finset.mem_sdiff.mp hf).1
    have hfadm : f ∈ admissible := hg.2.1 hfg
    have hftr : f ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.triples.toFinset := (Finset.mem_filter.mp hfadm).1
    rw [all_triples] at hftr
    have hfc : f.card = 3 := (Finset.mem_powersetCard.mp hftr).2
    rw [Finset.card_powersetCard, hfc]
    decide
  rw [Finset.sum_const, smul_eq_mul] at hle2
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
  omega

private theorem forced_not_subset_avail_prune {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} {idxs : List FaceIndex}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64} {sCard skelCard d11 d12 n : Nat}
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard d11 d12)
    (hbad : ((f0 &&& a0) != f0 || (f1 &&& a1) != f1 || (f2 &&& a2) != f2) = true) :
    search s n = true := by
  have hex : ∃ i : FaceIndex, bit3 f0 f1 f2 i.val = true ∧ bit3 a0 a1 a2 i.val = false := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hbad
    rcases hbad with (h0 | h1) | h2
    · rw [ui64_subset_iff] at h0; push Not at h0
      obtain ⟨k, hfk, hak⟩ := h0
      refine ⟨⟨k.val, by omega⟩, ?_, ?_⟩
      · unfold bit3; simpa [k.isLt] using hfk
      · unfold bit3; simpa [k.isLt] using Bool.eq_false_iff.mpr hak
    · rw [ui64_subset_iff] at h1; push Not at h1
      obtain ⟨k, hfk, hak⟩ := h1
      refine ⟨⟨64 + k.val, by omega⟩, ?_, ?_⟩
      · unfold bit3
        have hlt1 : ¬ (64 + k.val < 64) := by omega
        have hlt2 : 64 + k.val < 128 := by omega
        have hsub : 64 + k.val - 64 = k.val := by omega
        simpa [hlt1, hlt2, hsub] using hfk
      · unfold bit3
        have hlt1 : ¬ (64 + k.val < 64) := by omega
        have hlt2 : 64 + k.val < 128 := by omega
        have hsub : 64 + k.val - 64 = k.val := by omega
        simpa [hlt1, hlt2, hsub] using Bool.eq_false_iff.mpr hak
    · rw [ui64_subset_iff] at h2; push Not at h2
      obtain ⟨k, hfk, hak⟩ := h2
      have hlt : 128 + k.val < 176 := by
        by_contra hge
        rw [H.hForcedHi k (by omega)] at hfk; contradiction
      refine ⟨⟨128 + k.val, hlt⟩, ?_, ?_⟩
      · unfold bit3
        have hlt1 : ¬ (128 + k.val < 64) := by omega
        have hlt2 : ¬ (128 + k.val < 128) := by omega
        have hsub : 128 + k.val - 128 = k.val := by omega
        simpa [hlt1, hlt2, hsub] using hfk
      · unfold bit3
        have hlt1 : ¬ (128 + k.val < 64) := by omega
        have hlt2 : ¬ (128 + k.val < 128) := by omega
        have hsub : 128 + k.val - 128 = k.val := by omega
        simpa [hlt1, hlt2, hsub] using Bool.eq_false_iff.mpr hak
  obtain ⟨i, hf, ha⟩ := hex
  rw [H.hForced i] at hf
  rw [H.hAvail i] at ha
  apply search_true_of_impossible
  intro g hg hsub _
  have hmemF : faceAt i ∈ forced s := List.mem_filter.mpr ⟨faceAt_mem i, hf⟩
  have hgs : faceAt i ∈ g \ s := force_true hg hsub hmemF
  have hch : faceAt i ∈ choices s := may_extend hg hsub hgs
  have hav : available s (faceAt i) = true := (List.mem_filter.mp hch).2
  rw [ha] at hav; contradiction

private theorem bestDebtEdge_spec {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} {idxs : List FaceIndex}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64} {sCard skelCard d11 d12 : Nat}
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard d11 d12) :
    let dm0 := (bnd0 ||| vis0) &&& (~~~ fil0)
    let dm1 := vis1 &&& (~~~ fil1)
    let r := bestDebtEdge dm0 dm1 a0 a1 a2
    (r.1 = 0 → minimumBranch (choices s) ((shortfalls s).map fun e => (choices s).filter fun f => decide (e ⊆ f)) = []) ∧
    (∀ h : r.2 < 67,
      minimumBranch (choices s) ((shortfalls s).map fun e => (choices s).filter fun f => decide (e ⊆ f)) =
        (choices s).filter fun f => decide (edgeAt ⟨r.2, h⟩ ⊆ f)) ∧
    (¬ r.2 < 67 → shortfalls s = []) := by
  set dm0 := (bnd0 ||| vis0) &&& (~~~ fil0)
  set dm1 := vis1 &&& (~~~ fil1)
  obtain ⟨hdm, hdm1Hi⟩ := dm_bit_spec H
  set es0 := ((List.finRange 64).filter fun i => bit64 dm0 i.val).map Fin.val
  set es1 := ((List.finRange 64).filter fun i => bit64 dm1 i.val).map (fun i => 64 + i.val)
  set es := es0 ++ es1
  have hes_lt : ∀ x ∈ es, x < 67 := by
    intro x hx
    rcases List.mem_append.mp hx with h0 | h1
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h0; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
      have hbit := (List.mem_filter.mp hi).2
      by_contra hge
      rw [hdm1Hi i (by omega)] at hbit; contradiction
  have hshort : shortfalls s = es.map fun x => if h : x < 67 then edgeAt ⟨x, h⟩ else ∅ := by
    unfold shortfalls
    rw [← edgeOrder, List.filter_map]
    have h67 : List.finRange 67 =
        (List.finRange 64).map (fun i => ⟨i.val, by omega⟩) ++
        ((List.finRange 64).filter fun i => decide (64 + i.val < 67)).map
          (fun i => ⟨(64 + i.val) % 67, Nat.mod_lt _ (by decide)⟩) := by
      native_decide
    rw [h67, List.filter_append, List.map_append]
    change _ ++ _ = (es0 ++ es1).map _
    rw [List.map_append]
    congr 1
    · rw [List.filter_map, List.map_map]
      simp only [es0, List.map_map]
      have hflt : (List.finRange 64).filter (fun i =>
          decide ((edgeAt ⟨i.val, by omega⟩ ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary ∨ edgeAt ⟨i.val, by omega⟩ ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) ∧
            atEdge s (edgeAt ⟨i.val, by omega⟩) < quota (edgeAt ⟨i.val, by omega⟩))) =
          (List.finRange 64).filter (fun i => bit64 dm0 i.val) := by
        apply List.filter_congr; intro i _
        have h := hdm ⟨i.val, by omega⟩
        unfold bit2 at h; simpa [i.isLt] using h.symm
      rw [← hflt]
      apply List.map_congr_left
      intro i _; simp [show i.val < 67 by omega]
    · rw [List.filter_map, List.filter_filter, List.map_map]
      simp only [es1, List.map_map]
      have hflt : (List.finRange 64).filter (fun i =>
          (((fun e => decide ((e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary ∨ e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) ∧ atEdge s e < quota e)) ∘ edgeAt) ∘
            fun i : Fin 64 => (⟨(64 + i.val) % 67, Nat.mod_lt _ (by decide)⟩ : EdgeIndex)) i &&
          decide (64 + i.val < 67)) =
          (List.finRange 64).filter (fun i => bit64 dm1 i.val) := by
        apply List.filter_congr; intro i _
        dsimp only [Function.comp_apply]
        by_cases hlt : 64 + i.val < 67
        · have hmod : (64 + i.val) % 67 = 64 + i.val := Nat.mod_eq_of_lt hlt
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
      have hlt : 64 + i.val < 67 := by
        by_contra hge; rw [hdm1Hi i (by omega)] at hbit; contradiction
      have hmod : (64 + i.val) % 67 = 64 + i.val := Nat.mod_eq_of_lt hlt
      simp [hlt, hmod]
  have hlen_lt : (choices s).length < 1000 := by
    have h1 : (choices s).length ≤ pool.length := List.length_filter_le _ _
    have h2 : pool.length = 176 := by rw [← faceOrder, List.length_map, List.length_finRange]
    omega
  let stepFn : Nat × Nat → Nat → Nat × Nat := fun (bestLen, bestEdge) e =>
    let cnt := edgeDegreeNat a0 a1 a2 e
    if cnt < bestLen then (cnt, e) else (bestLen, bestEdge)
  have hbe_eq : bestDebtEdge dm0 dm1 a0 a1 a2 = es.foldl stepFn (1000, 67) := by
    unfold bestDebtEdge
    rw [foldBits64_eq dm0 stepFn (1000, 67), foldBits64_eq dm1 _ _]
    have hmap1 : (((List.finRange 64).filter fun i => bit64 dm1 i.val).map Fin.val).foldl
        (fun acc e => stepFn acc (64 + e)) (es0.foldl stepFn (1000, 67)) =
        es1.foldl stepFn (es0.foldl stepFn (1000, 67)) := by
      simp only [es1, List.foldl_map]
    rw [hmap1, ← List.foldl_append]
  have hfold : ∀ (l : List Nat) (hl : ∀ x ∈ l, x < 67) (bl be : Nat) (acc : List Face),
      (bl = 1000 ∧ be = 67 ∧ acc = choices s ∨
        ∃ h : be < 67, acc = (choices s).filter (fun f => decide (edgeAt ⟨be, h⟩ ⊆ f)) ∧ bl = acc.length ∧ bl ≤ (choices s).length) →
      let res := l.foldl stepFn (bl, be)
      let mb := minimumBranch acc (l.map fun x =>
        (choices s).filter fun f => decide ((if h : x < 67 then edgeAt ⟨x, h⟩ else ∅) ⊆ f))
      (res.1 = 0 → mb = []) ∧
      (∀ h : res.2 < 67, mb = (choices s).filter fun f => decide (edgeAt ⟨res.2, h⟩ ⊆ f)) ∧
      (¬ res.2 < 67 → l = [] ∧ mb = acc) ∧
      (be < 67 → res.2 < 67) := by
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
      have hx : x < 67 := hl x (by simp)
      have hxs : ∀ y ∈ xs, y < 67 := fun y hy => hl y (List.mem_cons_of_mem _ hy)
      dsimp only
      simp only [List.map_cons, List.foldl_cons, minimumBranch, hx, ↓reduceDIte]
      have hdeg : edgeDegreeNat a0 a1 a2 x = ((choices s).filter fun f => decide (edgeAt ⟨x, hx⟩ ⊆ f)).length := by
        unfold edgeDegreeNat; simp only [hx, ↓reduceDIte]; exact edgeDegree_eq H ⟨x, hx⟩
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
  obtain ⟨h0, hlt, hge, _⟩ := hfold es hes_lt 1000 67 (choices s) (Or.inl ⟨rfl, rfl, rfl⟩)
  rw [← hbe_eq] at h0 hlt hge
  have hmap_eq : (shortfalls s).map (fun e => (choices s).filter fun f => decide (e ⊆ f)) =
      es.map (fun x => (choices s).filter fun f => decide ((if h : x < 67 then edgeAt ⟨x, h⟩ else ∅) ⊆ f)) := by
    rw [hshort, List.map_map]; rfl
  rw [← hmap_eq] at h0 hlt hge
  exact ⟨h0, hlt, fun hnot => by rw [hshort, (hge hnot).1]; rfl⟩

-- Main soundness induction

private theorem dfsFast_sound {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} {idxs : List FaceIndex}
    {u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64} {sCard skelCard d11 d12 : Nat}
    (n : Nat)
    (H : StateOk s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard d11 d12)
    (hok : dfsFast idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard d11 d12 n = true) :
    search s n = true := by
  induction n generalizing s idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 sCard skelCard d11 d12 with
  | zero =>
    unfold dfsFast at hok
    unfold search
    by_cases hreq : required s
    · obtain ⟨hcard, _, hskel, hbnd, hedge, hflag, hdeep, _⟩ := hreq
      have hsc : (skelCard != 25) = false := by rw [H.hSkel, hskel]; rfl
      have hbv : ((bnd0 &&& vis0) != bnd0) = false := by
        have hsub : bnd0 &&& vis0 = bnd0 := by
          rw [ui64_subset_iff]
          intro k hk
          let e : EdgeIndex := ⟨k.val, by omega⟩
          have hb : edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary := of_decide_eq_true ((bnd0_spec k).symm.trans hk)
          have hv := H.hVis e
          unfold bit2 at hv
          simpa [e, k.isLt] using hv.trans (decide_eq_true (hbnd hb))
        simp [hsub]
      have hvf0 : ((vis0 &&& fil0) != vis0) = false := by
        have hsub : vis0 &&& fil0 = vis0 := by
          rw [ui64_subset_iff]
          intro k hk
          let e : EdgeIndex := ⟨k.val, by omega⟩
          have hve := H.hVis e; unfold bit2 at hve; simp only [e, k.isLt, ↓reduceIte] at hve
          have hv : edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s := of_decide_eq_true (hve.symm.trans hk)
          have hfe := H.hFil e; unfold bit2 at hfe; simp only [e, k.isLt, ↓reduceIte] at hfe
          exact hfe.trans (decide_eq_true (le_of_eq (hedge _ hv).symm))
        simp [hsub]
      have hvf1 : ((vis1 &&& fil1) != vis1) = false := by
        have hsub : vis1 &&& fil1 = vis1 := by
          rw [ui64_subset_iff]
          intro k hk
          by_cases hk3 : k.val < 3
          · let e : EdgeIndex := ⟨64 + k.val, by omega⟩
            have hge : ¬ (64 + k.val < 64) := by omega
            have hsubk : 64 + k.val - 64 = k.val := by omega
            have hve := H.hVis e; unfold bit2 at hve; simp only [e, hge, hsubk, ↓reduceIte] at hve
            have hv : edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s := of_decide_eq_true (hve.symm.trans hk)
            have hfe := H.hFil e; unfold bit2 at hfe; simp only [e, hge, hsubk, ↓reduceIte] at hfe
            exact hfe.trans (decide_eq_true (le_of_eq (hedge _ hv).symm))
          · rw [H.hVis1Hi k (by omega)] at hk; contradiction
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
                ({x, y} : Face) ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s :=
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
            by_cases hlt : 128 + k.val < 176
            · have := H.hForced ⟨128 + k.val, hlt⟩
              unfold bit3 at this
              have h1 : ¬ (128 + k.val < 64) := by omega
              have h2 : ¬ (128 + k.val < 128) := by omega
              have h3 : 128 + k.val - 128 = k.val := by omega
              rw [ite_eq_right h1, ite_eq_right h2, h3, noJoin] at this; exact this
            · exact H.hForcedHi k (by omega)
          simp [hbit0, hbit1, hbit2]
        simp [h0]
      have hd11 := hdeep ⟨11, by decide⟩ (by decide)
      have hd12 := hdeep ⟨12, by decide⟩ (by decide)
      have hd_false : (decide (d11 < 4) || decide (d11 > 9) || decide (d12 < 4) || decide (d12 > 9)) = false := by
        rw [H.hD11, H.hD12]
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hsc, hbv, hvf0, hvf1, hfzero, Bool.false_or, hd_false, Bool.false_eq_true, ↓reduceIte] at hok
      have hne : idxs ≠ [] := by
        intro hnil; subst hnil
        have : s = ∅ := by rw [← H.faces]; rfl
        rw [this] at hcard; simp at hcard
      have hloc := leafCheck_sound H.nodup H.faces hne hok
      simp [hloc]
    · simp [hreq]
  | succ k ih =>
    unfold dfsFast at hok
    by_cases hskel : (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s).card ≤ 25
    · have hgt : ¬ (skelCard > 25) := by rw [H.hSkel]; omega
      simp only [hgt, ↓reduceIte] at hok
      by_cases hfne : (f0 ||| f1 ||| f2) != 0
      · simp only [hfne, ↓reduceIte] at hok
        by_cases hsubBad : ((f0 &&& a0) != f0 || (f1 &&& a1) != f1 || (f2 &&& a2) != f2) = true
        · exact forced_not_subset_avail_prune H hsubBad
        have hsubFalse : ((f0 &&& a0) != f0 || (f1 &&& a1) != f1 || (f2 &&& a2) != f2) = false :=
          Bool.eq_false_iff.mpr hsubBad
        simp only [hsubFalse, Bool.false_eq_true, ↓reduceIte] at hok
        have hfc := forced_card_eq H
        unfold search fits countFits
        by_cases hcard : s.card + (forced s).toFinset.card ≤ 13
        · have hgt2 : ¬ (sCard + pop64 f0 + pop64 f1 + pop64 f2 > 13) := by rw [H.hCard]; omega
          simp only [hgt2, ↓reduceIte] at hok
          set fi := if f0 != 0 then ctz64 f0 else if f1 != 0 then 64 + ctz64 f1 else 128 + ctz64 f2
          have hfi_spec : ∃ hlt : fi < 176,
              join s (faceAt ⟨fi, hlt⟩) = true ∧
              ∀ j : FaceIndex, j.val < fi → join s (faceAt j) = false := by
            by_cases h0 : f0 ≠ 0
            · have hne0 : (f0 != 0) = true := by simp [bne, h0]
              have hfi : fi = ctz64 f0 := by simp [fi, hne0]
              obtain ⟨hlt64, hbit, hmin⟩ := ctz64_spec f0 h0
              have hlt176 : fi < 176 := by omega
              refine ⟨hlt176, ?_, ?_⟩
              · have := H.hForced ⟨fi, hlt176⟩
                unfold bit3 at this
                have hlt64' : fi < 64 := hfi ▸ hlt64
                rw [ite_eq_left hlt64'] at this
                rw [← this, show (⟨fi, hlt176⟩ : FaceIndex).val = ctz64 f0 from hfi]; exact hbit
              · intro j hj
                have := H.hForced j
                unfold bit3 at this
                have hj64 : j.val < 64 := by omega
                rw [ite_eq_left hj64] at this
                rw [← this]; exact hmin j.val (by omega)
            · push Not at h0
              have hne0 : (f0 != 0) = false := by simp [h0]
              by_cases h1 : f1 ≠ 0
              · have hne1 : (f1 != 0) = true := by simp [bne, h1]
                have hfi : fi = 64 + ctz64 f1 := by simp [fi, hne0, hne1]
                obtain ⟨hlt64, hbit, hmin⟩ := ctz64_spec f1 h1
                have hlt176 : fi < 176 := by omega
                refine ⟨hlt176, ?_, ?_⟩
                · have := H.hForced ⟨fi, hlt176⟩
                  unfold bit3 at this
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
                have hlt176 : fi < 176 := by
                  by_contra hge
                  have := H.hForcedHi ⟨ctz64 f2, hlt64⟩ (by dsimp only; rw [hfi] at hge; omega)
                  rw [hbit] at this; contradiction
                refine ⟨hlt176, ?_, ?_⟩
                · have := H.hForced ⟨fi, hlt176⟩
                  unfold bit3 at this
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
            have htake : List.finRange 176 =
                (List.finRange 176).take fi ++ ⟨fi, hlt⟩ :: (List.finRange 176).drop (fi + 1) := by
              have hltlen : fi < (List.finRange 176).length := by simp [hlt]
              have hget : (List.finRange 176)[fi]'hltlen = ⟨fi, hlt⟩ := Fin.ext (by simp)
              conv_lhs => rw [← List.take_append_drop fi (List.finRange 176)]
              congr 1
              rw [← List.cons_getElem_drop_succ (h := hltlen), hget]
            have hfind : ((List.finRange 176).filter fun i => join s (faceAt i)).head? = some ⟨fi, hlt⟩ := by
              rw [htake, List.filter_append, List.filter_cons, hjoin]
              have hpre : ((List.finRange 176).take fi).filter (fun i => join s (faceAt i)) = [] := by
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
            change Option.map faceAt ((List.finRange 176).filter fun i => join s (faceAt i)).head? = _
            rw [hfind]; rfl
          have hav : available s (faceAt ⟨fi, hlt⟩) = true := by
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hsubFalse
            obtain ⟨⟨hs0, hs1⟩, hs2⟩ := hsubFalse
            have hbf : bit3 f0 f1 f2 fi = true := (H.hForced ⟨fi, hlt⟩).trans hjoin
            rw [← H.hAvail ⟨fi, hlt⟩]
            unfold bit3 at hbf ⊢
            by_cases lt0 : fi < 64
            · simp only [lt0, ↓reduceIte] at hbf ⊢
              exact (ui64_subset_iff _ _).mp hs0 ⟨fi, lt0⟩ hbf
            · by_cases lt1 : fi < 128
              · simp only [lt0, lt1, ↓reduceIte] at hbf ⊢
                exact (ui64_subset_iff _ _).mp hs1 ⟨fi - 64, by omega⟩ hbf
              · simp only [lt0, lt1, ↓reduceIte] at hbf ⊢
                exact (ui64_subset_iff _ _).mp hs2 ⟨fi - 128, by omega⟩ hbf
          simp only [hskel, hcard, and_self, decide_true, H.hNoShort, Bool.and_true, Bool.not_true, Bool.false_or]
          unfold branches
          rw [hhead]
          dsimp only
          have hmem_ch : faceAt ⟨fi, hlt⟩ ∈ choices s := List.mem_filter.mpr ⟨faceAt_mem _, hav⟩
          rw [ite_eq_left hmem_ch, List.all_cons, List.all_nil, Bool.and_true]
          simp only [hlt, ↓reduceDIte] at hok
          exact stepAndRecurse_sound H ⟨fi, hlt⟩ hav _ (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst h => ih hst h) hok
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
          have := H.hForced i
          unfold bit3 at this
          by_cases h0 : i.val < 64
          · rw [ite_eq_left h0, hfzero.1, bit64_zero _ h0] at this; simp [← this]
          · by_cases h1 : i.val < 128
            · rw [ite_eq_right h0, ite_eq_left h1, hfzero.2.1, bit64_zero _ (by omega)] at this; simp [← this]
            · rw [ite_eq_right h0, ite_eq_right h1, hfzero.2.2, bit64_zero _ (by omega)] at this; simp [← this]
        simp only [hfne, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hdmGt : pop64 ((bnd0 ||| vis0) &&& (~~~ fil0)) + pop64 (vis1 &&& (~~~ fil1)) > 3 * (k + 1)
        · exact debt_prune_sound H hdmGt
        simp only [hdmGt, ↓reduceIte] at hok
        unfold search fits countFits
        by_cases hcard : s.card + (forced s).toFinset.card ≤ 13
        · simp only [hskel, hcard, and_self, decide_true, H.hNoShort, Bool.and_true, Bool.not_true, Bool.false_or]
          unfold branches
          rw [hforced_nil, List.head?_nil]
          dsimp only
          obtain ⟨hzero, hmb_eq, hsh_nil⟩ := bestDebtEdge_spec H
          set dm0 := (bnd0 ||| vis0) &&& (~~~ fil0)
          set dm1 := vis1 &&& (~~~ fil1)
          set be := bestDebtEdge dm0 dm1 a0 a1 a2
          by_cases hbl : be.1 = 0
          · rw [hzero hbl]; rfl
          · have hbl_b : (be.1 == 0) = false := by simp [hbl]
            simp only [hbl_b, Bool.false_eq_true, ↓reduceIte] at hok
            by_cases hlt : be.2 < 67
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
              exact stepAndRecurse_sound H fi hav _
                (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst h => ih hst h) (hok fi hbit)
            · rw [hsh_nil hlt, List.map_nil, minimumBranch, List.foldl_nil]
              simp only [hlt, ↓reduceDIte] at hok
              rw [allMask3_iff] at hok
              rw [List.all_eq_true]
              intro f hf
              obtain ⟨hpool, hav⟩ := List.mem_filter.mp hf
              rw [← faceOrder] at hpool
              obtain ⟨fi, _, rfl⟩ := List.mem_map.mp hpool
              exact stepAndRecurse_sound H fi hav _
                (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst h => ih hst h) (hok fi ((H.hAvail fi).trans hav))
        · simp [hcard]
    · unfold search fits countFits
      simp [hskel]

-- Initializer for any concrete `s : Disk.Complex` with `s ⊆ pool`

def initState (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex) :
    List FaceIndex × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
      UInt64 × UInt64 × UInt64 × UInt64 :=
  let idxs := (List.finRange 176).filter fun i => decide (faceAt i ∈ s)
  let (u0, u1, u2) := idxs.foldl (fun (x0, x1, x2) i => setBit3 x0 x1 x2 (pool64.get i)) (0, 0, 0)
  let (a0, a1, a2) := ((List.finRange 176).filter fun i => available s (faceAt i)).foldl
    (fun (x0, x1, x2) i => setBit3 x0 x1 x2 (pool64.get i)) (0, 0, 0)
  let (f0, f1, f2) := ((List.finRange 176).filter fun i => join s (faceAt i)).foldl
    (fun (x0, x1, x2) i => setBit3 x0 x1 x2 (pool64.get i)) (0, 0, 0)
  let vis0 := (List.finRange 64).foldl (fun m e =>
    if decide (edgeAt ⟨e.val, by omega⟩ ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) then m ||| ((1 : UInt64) <<< e.val.toUInt64) else m) 0
  let vis1 := (List.finRange 3).foldl (fun m e =>
    if decide (edgeAt ⟨64 + e.val, by omega⟩ ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) then m ||| ((1 : UInt64) <<< e.val.toUInt64) else m) 0
  let fil0 := (List.finRange 64).foldl (fun m e =>
    if decide (quota (edgeAt ⟨e.val, by omega⟩) ≤ atEdge s (edgeAt ⟨e.val, by omega⟩)) then
      m ||| ((1 : UInt64) <<< e.val.toUInt64)
    else m) 0
  let fil1 := (List.finRange 3).foldl (fun m e =>
    if decide (quota (edgeAt ⟨64 + e.val, by omega⟩) ≤ atEdge s (edgeAt ⟨64 + e.val, by omega⟩)) then
      m ||| ((1 : UInt64) <<< e.val.toUInt64)
    else m) 0
  (idxs, u0, u1, u2, a0, a1, a2, f0, f1, f2, vis0, vis1, fil0, fil1)

private theorem fold_setBit3_spec (P : FaceIndex → Bool) :
    let r := ((List.finRange 176).filter P).foldl
      (fun (x0, x1, x2) i => setBit3 x0 x1 x2 (pool64.get i)) (0, 0, 0)
    (∀ i : FaceIndex, bit3 r.1 r.2.1 r.2.2 i.val = P i) ∧
    (∀ k : Fin 64, 176 ≤ 128 + k.val → bit64 r.2.2 k.val = false) := by
  suffices h : ∀ (l : List FaceIndex) (x : UInt64 × UInt64 × UInt64),
      (∀ k : Fin 64, 176 ≤ 128 + k.val → bit64 x.2.2 k.val = false) →
      let r := l.foldl (fun (y0, y1, y2) j => setBit3 y0 y1 y2 (pool64.get j)) x
      (∀ i : FaceIndex, bit3 r.1 r.2.1 r.2.2 i.val = (bit3 x.1 x.2.1 x.2.2 i.val || decide (i ∈ l))) ∧
      (∀ k : Fin 64, 176 ≤ 128 + k.val → bit64 r.2.2 k.val = false) by
    obtain ⟨h1, h2⟩ := h ((List.finRange 176).filter P) (0, 0, 0) (fun k _ => bit64_zero k.val k.isLt)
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
    have hhi' : ∀ k : Fin 64, 176 ≤ 128 + k.val → bit64 nxt.2.2 k.val = false :=
      setBit3_hi x.1 x.2.1 x.2.2 j hhi
    obtain ⟨h1, h2⟩ := ih nxt hhi'
    refine ⟨fun i => ?_, h2⟩
    rw [h1 i]
    have hb := bit3_setBit3 x.1 x.2.1 x.2.2 j i
    dsimp only at hb
    rw [show nxt = setBit3 x.1 x.2.1 x.2.2 (pool64.get j) from rfl, hb, Bool.or_assoc]
    congr 1; apply Bool.eq_iff_iff.mpr; simp

private theorem fold_edge_low_spec (P : Fin 64 → Bool) :
    ∀ e : Fin 64,
      bit64 ((List.finRange 64).foldl (fun acc e =>
        if P e then acc ||| ((1 : UInt64) <<< e.val.toUInt64) else acc) 0) e.val = P e := by
  suffices h : ∀ (l : List (Fin 64)) (acc : UInt64) (e : Fin 64),
      bit64 (l.foldl (fun a e => if P e then a ||| ((1 : UInt64) <<< e.val.toUInt64) else a) acc) e.val =
        (bit64 acc e.val || (decide (e ∈ l) && P e)) by
    intro e
    simpa [bit64_zero _ e.isLt] using h (List.finRange 64) 0 e
  intro l
  induction l with
  | nil => intro acc e; simp
  | cons e es ih =>
    intro acc x
    simp only [List.foldl_cons]
    cases hp : P e with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih acc x]
      by_cases hx : x = e
      · subst hx; simp [hp]
      · simp [hx]
    | true =>
      simp only [↓reduceIte]
      rw [ih _ x, bit64_or _ _ x.isLt, bit64_one_shiftLeft e.isLt x.isLt, Bool.or_assoc]
      congr 1
      by_cases hx : x = e
      · subst hx; simp [hp]
      · have hne : e.val ≠ x.val := fun eq => hx (Fin.ext eq.symm)
        simp [hx, hne]

private theorem fold_edge_hi_spec (P : Fin 3 → Bool) :
    let m := (List.finRange 3).foldl (fun acc e =>
      if P e then acc ||| ((1 : UInt64) <<< e.val.toUInt64) else acc) 0
    (∀ e : Fin 3, bit64 m e.val = P e) ∧ (∀ k : Fin 64, 3 ≤ k.val → bit64 m k.val = false) := by
  suffices h : ∀ (l : List (Fin 3)) (acc : UInt64),
      let r := l.foldl (fun a e => if P e then a ||| ((1 : UInt64) <<< e.val.toUInt64) else a) acc
      (∀ e : Fin 3, bit64 r e.val = (bit64 acc e.val || (decide (e ∈ l) && P e))) ∧
      (∀ k : Fin 64, 3 ≤ k.val → bit64 r k.val = bit64 acc k.val) by
    obtain ⟨h1, h2⟩ := h (List.finRange 3) 0
    exact ⟨fun e => by simpa [bit64_zero _ (lt_trans e.isLt (by decide))] using h1 e,
           fun k hk => by simpa [bit64_zero _ k.isLt] using h2 k hk⟩
  intro l
  induction l with
  | nil => intro acc; exact ⟨fun e => by simp, fun _ _ => rfl⟩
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

@[no_expose] def fastSearch (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex) (n : ℕ) : Bool :=
  if !noShortCycle (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) then true
  else
    let (idxs, u0, u1, u2, a0, a1, a2, f0, f1, f2, vis0, vis1, fil0, fil1) := initState s
    dfsFast idxs u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1
      s.card (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s).card
      (atVertex s ⟨11, by decide⟩) (atVertex s ⟨12, by decide⟩) n

theorem fastSearch_sound {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Complex} (hsub : ∀ f ∈ s, f ∈ pool) (n : ℕ)
    (hok : fastSearch s n = true) : search s n = true := by
  unfold fastSearch at hok
  cases hns : noShortCycle (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) with
  | false => exact noShortCycle_false_impossible hns n
  | true =>
    simp only [hns, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    dsimp only [initState] at hok
    obtain ⟨hu, _⟩ := fold_setBit3_spec (fun i => decide (faceAt i ∈ s))
    obtain ⟨ha, hahi⟩ := fold_setBit3_spec (fun i => available s (faceAt i))
    obtain ⟨hf, hfhi⟩ := fold_setBit3_spec (fun i => join s (faceAt i))
    have hv0 := fold_edge_low_spec (fun e => decide (edgeAt ⟨e.val, by omega⟩ ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s))
    obtain ⟨hv1, hv1hi⟩ := fold_edge_hi_spec (fun e => decide (edgeAt ⟨64 + e.val, by omega⟩ ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s))
    have hfl0 := fold_edge_low_spec (fun e => decide (quota (edgeAt ⟨e.val, by omega⟩) ≤ atEdge s (edgeAt ⟨e.val, by omega⟩)))
    obtain ⟨hfl1, hfl1hi⟩ := fold_edge_hi_spec (fun e => decide (quota (edgeAt ⟨64 + e.val, by omega⟩) ≤ atEdge s (edgeAt ⟨64 + e.val, by omega⟩)))
    set vis0 := (List.finRange 64).foldl (fun m e =>
      if decide (edgeAt ⟨e.val, by omega⟩ ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) then m ||| ((1 : UInt64) <<< e.val.toUInt64) else m) 0
    set vis1 := (List.finRange 3).foldl (fun m e =>
      if decide (edgeAt ⟨64 + e.val, by omega⟩ ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) then m ||| ((1 : UInt64) <<< e.val.toUInt64) else m) 0
    set fil0 := (List.finRange 64).foldl (fun m e =>
      if decide (quota (edgeAt ⟨e.val, by omega⟩) ≤ atEdge s (edgeAt ⟨e.val, by omega⟩)) then
        m ||| ((1 : UInt64) <<< e.val.toUInt64)
      else m) 0
    set fil1 := (List.finRange 3).foldl (fun m e =>
      if decide (quota (edgeAt ⟨64 + e.val, by omega⟩) ≤ atEdge s (edgeAt ⟨64 + e.val, by omega⟩)) then
        m ||| ((1 : UInt64) <<< e.val.toUInt64)
      else m) 0
    have hfaces : (((List.finRange 176).filter fun i => decide (faceAt i ∈ s)).map faceAt).toFinset = s := by
      ext f
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hfm
        have hmem := hsub f hfm
        rw [← faceOrder] at hmem
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
        exact ⟨i, hfm, rfl⟩
    have hVis : ∀ e : EdgeIndex, bit2 vis0 vis1 e.val = decide (edgeAt e ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) := by
      intro e
      unfold bit2
      by_cases hlt : e.val < 64
      · simp only [hlt, ↓reduceIte]; exact hv0 ⟨e.val, hlt⟩
      · simp only [hlt, ↓reduceIte]
        have hsub3 : e.val - 64 < 3 := by have := e.isLt; omega
        have h := hv1 ⟨e.val - 64, hsub3⟩
        have heq : (⟨64 + (e.val - 64), by omega⟩ : EdgeIndex) = e := Fin.ext (by dsimp only; omega)
        simpa [heq] using h
    have hFil : ∀ e : EdgeIndex, bit2 fil0 fil1 e.val = decide (quota (edgeAt e) ≤ atEdge s (edgeAt e)) := by
      intro e
      unfold bit2
      by_cases hlt : e.val < 64
      · simp only [hlt, ↓reduceIte]; exact hfl0 ⟨e.val, hlt⟩
      · simp only [hlt, ↓reduceIte]
        have hsub3 : e.val - 64 < 3 := by have := e.isLt; omega
        have h := hfl1 ⟨e.val - 64, hsub3⟩
        have heq : (⟨64 + (e.val - 64), by omega⟩ : EdgeIndex) = e := Fin.ext (by dsimp only; omega)
        simpa [heq] using h
    have hst : StateOk s ((List.finRange 176).filter fun i => decide (faceAt i ∈ s))
        _ _ _ _ _ _ _ _ _ vis0 vis1 fil0 fil1
        s.card (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s).card
        (atVertex s ⟨11, by decide⟩) (atVertex s ⟨12, by decide⟩) :=
      { nodup := (List.nodup_finRange 176).filter _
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
        hD11 := rfl
        hD12 := rfl
        hNoShort := hns }
    exact dfsFast_sound n hst hok

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.Packed
