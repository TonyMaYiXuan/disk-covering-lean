module

public import DiskCovering.N30.Lower.Certificates.SectorDP.Part00
public import DiskCovering.N30.Lower.Certificates.SectorDP.Part01
public import DiskCovering.N30.Lower.Certificates.SectorDP.Part02
public import DiskCovering.N30.Lower.Certificates.SectorDP.Part03
public import DiskCovering.N30.Lower.Certificates.SectorDP.Part04
public import DiskCovering.N30.Lower.Certificates.SectorDP.Part05
public import DiskCovering.N30.Lower.Certificates.SectorDP.Part06
public import DiskCovering.N30.Lower.Certificates.SectorDP.Part07
public import DiskCovering.N30.Lower.Residual.TwoDeep.Dispatch
public import DiskCovering.N30.Lower.Residual.Oracles.FastInstances
public import DiskCovering.N30.Lower.Residual.TwoDeep.TightAlignment
public import DiskCovering.N30.Lower.Residual.Bridges.NativeSectorDP
public import DiskCovering.N30.Lower.Residual.Bridges.ShardExtract
public meta import DiskCovering.N30.Lower.Certificates.SectorDP.Part00
public meta import DiskCovering.N30.Lower.Certificates.SectorDP.Part01
public meta import DiskCovering.N30.Lower.Certificates.SectorDP.Part02
public meta import DiskCovering.N30.Lower.Certificates.SectorDP.Part03
public meta import DiskCovering.N30.Lower.Certificates.SectorDP.Part04
public meta import DiskCovering.N30.Lower.Certificates.SectorDP.Part05
public meta import DiskCovering.N30.Lower.Certificates.SectorDP.Part06
public meta import DiskCovering.N30.Lower.Certificates.SectorDP.Part07
public meta import DiskCovering.N30.Lower.Residual.TwoDeep.Dispatch
public meta import DiskCovering.N30.Lower.Residual.Oracles.FastInstances
public meta import DiskCovering.N30.Lower.Residual.TwoDeep.TightAlignment
public meta import DiskCovering.N30.Lower.Residual.Bridges.NativeSectorDP
public meta import DiskCovering.N30.Lower.Residual.Bridges.ShardExtract

/-!
Final premise-free bridge connecting `NativeKernel.VoronoiK3B.checkK302FullFromArray`
(used by all 8 `DiskCovering.N30.Lower.Certificates.SectorDP.Part00..07` shards) to
`Bridges.SectorDPOnline.checkK302FullFromArray`, `TwoDeep.OracleCore.k302_verifiedBundle_of_payload`,
and the `60/60` `SectorDP` guard bank (`Bridges.NativeSectorDPFull`).

Reuses the public `Bridges.NativeSectorDP.nk_*` lemmas directly (including the
`mergeSort`-based `nk_buildAllBucketsByBi302_eq` with zero extra sorting assumptions).

Exports:
1. `nk_checkK302FullWithMemo_eq` and `nk_checkK302FullFromArray_sound`: full kernel
   equivalence from `NativeKernel.VoronoiK3B.checkK302FullFromArray` to
   `Bridges.SectorDPOnline.checkK302FullFromArray (toOnlineK2Oracle hSound)`
   (parameterized by `TwoDeepSectorDP.checkD2Eq8Row` validity on `cert.eq8Rows`).
2. `nk_checkK302OnlineFromPayload_of_native` and `nk_k302_verifiedBundle_of_native`:
   direct payload-level bridge into `Bridges.SectorDPOnline.checkK302OnlineFromPayload`
   and `TwoDeep.OracleCore.k302_verifiedBundle_of_payload`.
3. `sectorDP_part00..07_extraGuards_ok` and `sectorDP_meta_all60_ok`: `60/60`
   verification of `decode`, `decodeK302FullCert`, `checkK302AuxGuardsTight`,
   `TwoDeepSectorDP.checkD2Eq8Row`, header/`aPairs`/`exclBkts`, and
   `(L0, L1, gX, gY)`-sorted `d2Split33Table` ownership across `SectorDP/Part00..07`.
4. `D2BundleGuardFixed` / `Bridges.NativeSectorDPFull`, `d2SectorGuardsFixed`,
   `d2BundleGuard_of_fixed_nonSplit`, and `d2Split33_pair_covered_all13`.
-/

namespace DiskCovering.N30.Lower.Residual.Bridges.NativeSectorDPFull

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (K2Key K2Map FaceKey K2Stats OnlineK2Oracle array_getD_eq_getElem)
open DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline
  (BndKeyRat K2Memo302 V302 E302 K302FullCert
   D2RawTrans D2RawFan D2BuiltBkt D2BuilderState
   GamMeta302 RoleIdxMaps302 decodeK302FullCert)
open DiskCovering.N30.Lower.Residual.Bridges.NativeSectorDP
  (VoronoiK2SectorSound toOnlineK2Oracle mapK2Map
   trFaceKey trBndKeyRat trK2Memo
   trD2Bucket trD2Eq8Row trD2GamEntry trD2BlockKind trD2NodeFlux trD2CutOption
   trD2SectorTrans trD2EndpointFan trD2BucketDP
   trV302 trE302 trCorner302 trFSpecKey302 trBSpecKey302
   trK302FullHdr trK302FullMother trK302FullTE trK302FullCert
   trGamMeta302 trD2NdKey2 trD2RawTrans trD2RawFan trD2BuiltBkt trD2BuilderState
   nk_allIdx_eq nk_allArray_eq nk_upperPiRat_eq
   nk_getOrEvalFace_eq nk_getOrEvalBndRat_eq
   nk_decodeK302FullCert_eq nk_checkD2GamEntry_eq
   nk_checkD2BucketDP_eq nk_buildAllBucketsByBi302_eq)
open DiskCovering.N30.Lower.Residual.TwoDeep.TightAlignment
  (checkK302AuxGuardsTight checkK302PayloadFullTight)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction (toCovBucket ofCovBucket)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (D2BundleSpec d2BundleTable d2BundleTable_summary_ok d2Split33Table selectOwned)
open DiskCovering.N30.Lower.Residual.TwoDeep.Dispatch (d2Oracle D2BundleGuard)
open DiskCovering.N30.Lower.Residual.Bridges.ShardExtract (extract_sectorDP_bundle)

@[expose] public section

/-! ## Section 1: Private Helpers Still Unexported by `Bridges.NativeSectorDP` -/

section PrivateHelpers

private theorem p_anyIdxAux_eq (n i : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.anyIdxAux n i f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyIdxAux n i f := by
  induction hn : n - i generalizing i with
  | zero => rw [NativeKernel.IntStream.anyIdxAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyIdxAux]; simp [show ¬(i < n) by omega]
  | succ _ ih =>
    rw [NativeKernel.IntStream.anyIdxAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyIdxAux]
    simp only [show i < n by omega, ↓reduceIte]; cases f i <;> [exact ih (i + 1) (by omega); rfl]

private theorem p_anyIdx_eq (n : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.anyIdx n f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyIdx n f := p_anyIdxAux_eq n 0 f

private theorem p_applySparseDeltaAux_eq (seen : List Nat) (cur : Array Int) (delta : List (Nat × Int)) :
    NativeKernel.VoronoiK3.applySparseDeltaAux seen cur delta =
      DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.applySparseDeltaAux seen cur delta := by
  induction delta generalizing seen cur with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨idx, _⟩
    unfold NativeKernel.VoronoiK3.applySparseDeltaAux DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.applySparseDeltaAux
    split_ifs <;> [rfl; exact ih (idx :: seen) _]

private theorem p_applySparseDelta_eq (base : Array Int) (delta : List (Nat × Int)) :
    NativeKernel.VoronoiK3.applySparseDelta base delta =
      DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.applySparseDelta base delta := p_applySparseDeltaAux_eq [] base delta

private theorem p_array_map_getD {α β : Type} (f : α → β) (a : Array α) (i : Nat) (d : α) :
    (a.map f).getD i (f d) = f (a.getD i d) := by
  by_cases hi : i < a.size
  · rw [array_getD_eq_getElem (a.map f) (by simpa using hi), array_getD_eq_getElem a hi, Array.getElem_map]
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hi)]

private theorem p_array_map_set! {α β : Type} (f : α → β) (a : Array α) (i : Nat) (x : α) :
    (a.set! i x).map f = (a.map f).set! i (f x) := by
  by_cases hi : i < a.size
  · apply Array.ext (by simp [Array.set!, Array.setIfInBounds, hi])
    intro j _ _; simp only [Array.set!, Array.setIfInBounds, hi, show i < (a.map f).size by simpa using hi, ↓reduceDIte, Array.getElem_map]
    by_cases hji : i = j <;> [subst hji; skip] <;> simp [Array.getElem_set, *]
  · simp [Array.set!, Array.setIfInBounds, hi]

private theorem p_cmpIntList_eq (xs ys : List Int) :
    NativeKernel.VoronoiK3.cmpIntList xs ys = DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpIntList xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => unfold NativeKernel.VoronoiK3.cmpIntList DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpIntList; cases compare x y <;> simp [ih]

private theorem p_mergeOrdAux_map {α β : Type} [Ord α] [Ord β] (f : α → β)
    (hcmp : ∀ x y : α, compare (f x) (f y) = compare x y) (fuel : Nat) (xs ys acc : List α) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mergeOrdAux fuel (xs.map f) (ys.map f) (acc.map f) =
      (NativeKernel.VoronoiK3.mergeOrdAux fuel xs ys acc).map f := by
  induction fuel generalizing xs ys acc with
  | zero => simp [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mergeOrdAux, NativeKernel.VoronoiK3.mergeOrdAux, List.map_reverse]
  | succ _ ih =>
    cases xs with
    | nil => simp [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mergeOrdAux, NativeKernel.VoronoiK3.mergeOrdAux, List.map_reverse]
    | cons x xs' =>
      cases ys with
      | nil => simp [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mergeOrdAux, NativeKernel.VoronoiK3.mergeOrdAux, List.map_reverse]
      | cons y ys' =>
        simp only [List.map_cons, DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mergeOrdAux, NativeKernel.VoronoiK3.mergeOrdAux, hcmp]
        cases compare x y with
        | lt => simpa using ih xs' (y :: ys') (x :: acc)
        | gt => simpa using ih (x :: xs') ys' (y :: acc)
        | eq => simpa using ih xs' ys' (x :: acc)

private theorem p_sortDedupAux_map {α β : Type} [Ord α] [Ord β] (f : α → β)
    (hcmp : ∀ x y : α, compare (f x) (f y) = compare x y) (fuel : Nat) (xs : List α) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupAux fuel (xs.map f) = (NativeKernel.VoronoiK3.sortDedupAux fuel xs).map f := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ n ih =>
    match xs with
    | [] => rfl
    | [_] => rfl
    | x :: y :: rest =>
      simp only [List.map_cons, DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupAux, NativeKernel.VoronoiK3.sortDedupAux, List.length_cons, List.length_map]
      rw [← List.map_cons, ← List.map_cons]
      have h1 := ih ((x :: y :: rest).take ((rest.length + 1 + 1) / 2))
      have h2 := ih ((x :: y :: rest).drop ((rest.length + 1 + 1) / 2))
      change DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mergeOrdAux
        ((DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupAux n (((x :: y :: rest).map f).take _)).length +
         (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupAux n (((x :: y :: rest).map f).drop _)).length + 1)
        (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupAux n (((x :: y :: rest).map f).take _))
        (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupAux n (((x :: y :: rest).map f).drop _)) [] = _
      rw [← List.map_take, ← List.map_drop, h1, h2, List.length_map, List.length_map]
      exact p_mergeOrdAux_map f hcmp _ _ _ []

private theorem p_sortDedupOrd_map {α β : Type} [Ord α] [Ord β] (f : α → β)
    (hcmp : ∀ x y : α, compare (f x) (f y) = compare x y) (xs : List α) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupOrd (xs.map f) = (NativeKernel.VoronoiK3.sortDedupOrd xs).map f := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupOrd NativeKernel.VoronoiK3.sortDedupOrd
  rw [List.length_map, p_sortDedupAux_map f hcmp]; exact Array.ext' (by simp)

private theorem p_mapK2Map_empty {α₁ α₂ β₁ β₂ : Type} (f : α₁ → α₂) (g : β₁ → β₂) (cap : Nat) :
    mapK2Map f g (NativeKernel.VoronoiK2.K2Map.empty cap) = K2Map.empty cap := by
  unfold mapK2Map NativeKernel.VoronoiK2.K2Map.empty K2Map.empty; simp [Array.map_replicate]

private theorem p_mapK2Map_findAux {α₁ α₂ β₁ β₂ : Type} [NativeKernel.VoronoiK2.K2Key α₁] [K2Key α₂]
    (f : α₁ → α₂) (g : β₁ → β₂)
    (hbeq : ∀ a b : α₁, K2Key.beqK (f a) (f b) = NativeKernel.VoronoiK2.K2Key.beqK a b)
    (bkts : Array (Option (α₁ × β₁))) (k : α₁) (rem idx : Nat) :
    K2Map.findAux (bkts.map (Option.map fun (x, v) => (f x, g v))) (f k) rem idx =
      (NativeKernel.VoronoiK2.K2Map.findAux bkts k rem idx).map g := by
  induction rem generalizing idx with
  | zero => rfl
  | succ _ ih =>
    unfold K2Map.findAux NativeKernel.VoronoiK2.K2Map.findAux
    have hget := p_array_map_getD (Option.map fun (x, v) => (f x, g v)) bkts idx none
    dsimp only [Option.map] at hget; rw [hget]
    cases bkts.getD idx none with
    | none => rfl
    | some kv =>
      rcases kv with ⟨k', v⟩; dsimp only [Option.map]; rw [hbeq]
      cases NativeKernel.VoronoiK2.K2Key.beqK k' k with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Array.size_map]; exact ih _

private theorem p_mapK2Map_find? {α₁ α₂ β₁ β₂ : Type} [NativeKernel.VoronoiK2.K2Key α₁] [K2Key α₂]
    (f : α₁ → α₂) (g : β₁ → β₂)
    (hhash : ∀ a : α₁, K2Key.hashK (f a) = NativeKernel.VoronoiK2.K2Key.hashK a)
    (hbeq : ∀ a b : α₁, K2Key.beqK (f a) (f b) = NativeKernel.VoronoiK2.K2Key.beqK a b)
    (m : NativeKernel.VoronoiK2.K2Map α₁ β₁) (k : α₁) :
    (mapK2Map f g m).find? (f k) = (m.find? k).map g := by
  unfold K2Map.find? NativeKernel.VoronoiK2.K2Map.find? mapK2Map
  simp only [Array.size_map, hhash]
  split_ifs <;> [rfl; exact p_mapK2Map_findAux f g hbeq m.buckets k _ _]

private theorem p_mapK2Map_putRawAux {α₁ α₂ β₁ β₂ : Type} [NativeKernel.VoronoiK2.K2Key α₁] [K2Key α₂]
    (f : α₁ → α₂) (g : β₁ → β₂)
    (hbeq : ∀ a b : α₁, K2Key.beqK (f a) (f b) = NativeKernel.VoronoiK2.K2Key.beqK a b)
    (bkts : Array (Option (α₁ × β₁))) (k : α₁) (v : β₁) (rem idx : Nat) :
    K2Map.putRawAux (bkts.map (Option.map fun (x, y) => (f x, g y))) (f k) (g v) rem idx =
      let res := NativeKernel.VoronoiK2.K2Map.putRawAux bkts k v rem idx
      (res.1.map (Option.map fun (x, y) => (f x, g y)), res.2) := by
  induction rem generalizing idx with
  | zero => rfl
  | succ _ ih =>
    unfold K2Map.putRawAux NativeKernel.VoronoiK2.K2Map.putRawAux
    have hget := p_array_map_getD (Option.map fun (x, y) => (f x, g y)) bkts idx none
    dsimp only [Option.map] at hget; rw [hget]
    cases bkts.getD idx none with
    | none =>
      dsimp only [Option.map]; congr 1
      exact (p_array_map_set! (Option.map fun (x, y) => (f x, g y)) bkts idx (some (k, v))).symm
    | some kv =>
      rcases kv with ⟨k', _⟩; dsimp only [Option.map]; rw [hbeq]
      cases NativeKernel.VoronoiK2.K2Key.beqK k' k with
      | true =>
        simp only [↓reduceIte]; congr 1
        exact (p_array_map_set! (Option.map fun (x, y) => (f x, g y)) bkts idx (some (k, v))).symm
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Array.size_map]; exact ih _

private theorem p_mapK2Map_rehash {α₁ α₂ β₁ β₂ : Type} [NativeKernel.VoronoiK2.K2Key α₁] [K2Key α₂]
    (f : α₁ → α₂) (g : β₁ → β₂)
    (hhash : ∀ a : α₁, K2Key.hashK (f a) = NativeKernel.VoronoiK2.K2Key.hashK a)
    (hbeq : ∀ a b : α₁, K2Key.beqK (f a) (f b) = NativeKernel.VoronoiK2.K2Key.beqK a b)
    (m : NativeKernel.VoronoiK2.K2Map α₁ β₁) (newCap : Nat) :
    (mapK2Map f g m).rehash newCap = mapK2Map f g (m.rehash newCap) := by
  unfold K2Map.rehash NativeKernel.VoronoiK2.K2Map.rehash mapK2Map; dsimp only
  have hfold : ∀ (xs : List (Option (α₁ × β₁))) (acc : Array (Option (α₁ × β₁))) (cnt : Nat),
      (xs.map (Option.map fun (x, y) => (f x, g y))).foldl
        (fun (a, c) ent =>
          match ent with
          | none => (a, c)
          | some (k, v) =>
            let (a', added) := K2Map.putRawAux a k v newCap (K2Key.hashK k % newCap.toUInt64).toNat
            (a', if added then c + 1 else c))
        (acc.map (Option.map fun (x, y) => (f x, g y)), cnt) =
      let res := xs.foldl
        (fun (a, c) ent =>
          match ent with
          | none => (a, c)
          | some (k, v) =>
            let (a', added) := NativeKernel.VoronoiK2.K2Map.putRawAux a k v newCap
              (NativeKernel.VoronoiK2.K2Key.hashK k % newCap.toUInt64).toNat
            (a', if added then c + 1 else c)) (acc, cnt)
      (res.1.map (Option.map fun (x, y) => (f x, g y)), res.2) := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons hd _ ih =>
      intro acc cnt; cases hd with
      | none => exact ih acc cnt
      | some kv => rcases kv with ⟨k, v⟩; simp only [List.map_cons, Option.map, List.foldl_cons, hhash]; rw [p_mapK2Map_putRawAux f g hbeq]; exact ih _ _
  have h0 : (Array.replicate newCap (none : Option (α₂ × β₂))) =
      (Array.replicate newCap (none : Option (α₁ × β₁))).map (Option.map fun (x, y) => (f x, g y)) := by simp [Array.map_replicate]
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, h0]
  exact congrArg (fun p : Array (Option (α₂ × β₂)) × Nat => (⟨p.1, p.2⟩ : K2Map α₂ β₂))
    (hfold m.buckets.toList (Array.replicate newCap none) 0)

private theorem p_mapK2Map_insert {α₁ α₂ β₁ β₂ : Type} [NativeKernel.VoronoiK2.K2Key α₁] [K2Key α₂]
    (f : α₁ → α₂) (g : β₁ → β₂)
    (hhash : ∀ a : α₁, K2Key.hashK (f a) = NativeKernel.VoronoiK2.K2Key.hashK a)
    (hbeq : ∀ a b : α₁, K2Key.beqK (f a) (f b) = NativeKernel.VoronoiK2.K2Key.beqK a b)
    (m : NativeKernel.VoronoiK2.K2Map α₁ β₁) (k : α₁) (v : β₁) :
    (mapK2Map f g m).insert (f k) (g v) = mapK2Map f g (m.insert k v) := by
  unfold K2Map.insert NativeKernel.VoronoiK2.K2Map.insert
  have hsz : (mapK2Map f g m).size = m.size := rfl
  have hbsz : (mapK2Map f g m).buckets.size = m.buckets.size := Array.size_map ..
  rw [hsz, hbsz]
  by_cases hre : m.size * 2 + 1 ≥ m.buckets.size
  · simp only [hre, ↓reduceIte]; rw [p_mapK2Map_rehash f g hhash hbeq]; dsimp only [mapK2Map]
    simp only [Array.size_map, hhash]; rw [p_mapK2Map_putRawAux f g hbeq]
  · simp only [hre, ↓reduceIte]; dsimp only [mapK2Map]
    simp only [Array.size_map, hhash]; rw [p_mapK2Map_putRawAux f g hbeq]

private theorem p_collectKeys301_map {α₁ α₂ : Type} (f : α₁ → α₂) (m : NativeKernel.VoronoiK2.K2Map α₁ Unit) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.collectKeys302 (mapK2Map f id m) = (NativeKernel.VoronoiK3.collectKeys301 m).map f := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.collectKeys302 NativeKernel.VoronoiK3.collectKeys301 mapK2Map
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
  have aux : ∀ (xs : List (Option (α₁ × Unit))) (acc : List α₁),
      (xs.map (Option.map fun (k, v) => (f k, id v))).foldl
        (fun a ent => match ent with | some (k, _) => k :: a | none => a) (acc.map f) =
      (xs.foldl (fun a ent => match ent with | some (k, _) => k :: a | none => a) acc).map f := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons hd _ ih => intro acc; cases hd with | none => exact ih acc | some ku => rcases ku with ⟨k, _⟩; simpa [Option.map] using ih (k :: acc)
  exact aux m.buckets.toList []

private theorem p_arrayInt_hash (a : Array Int) : K2Key.hashK a = NativeKernel.VoronoiK2.K2Key.hashK a := rfl
private theorem p_arrayInt_beq (a b : Array Int) : K2Key.beqK a b = NativeKernel.VoronoiK2.K2Key.beqK a b := by
  change (a.size == b.size && DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allIdx a.size _) = (a.size == b.size && NativeKernel.IntStream.allIdx a.size _)
  rw [nk_allIdx_eq]
private theorem p_nat_hash (n : Nat) : K2Key.hashK n = NativeKernel.VoronoiK2.K2Key.hashK n := rfl
private theorem p_nat_beq (a b : Nat) : K2Key.beqK a b = NativeKernel.VoronoiK2.K2Key.beqK a b := rfl
private theorem p_trV302_inj : Function.Injective trV302 := fun a b h => by cases a; cases b; simp [trV302] at h; rcases h with ⟨rfl, rfl⟩; rfl
private theorem p_trE302_inj : Function.Injective trE302 := fun a b h => by cases a; cases b; simp [trE302] at h; rcases h with ⟨rfl, rfl, h1, h2⟩; rw [p_trV302_inj h1, p_trV302_inj h2]
private theorem p_trV302_cmp (u v : NativeKernel.VoronoiK3B.V302) : V302.cmp (trV302 u) (trV302 v) = NativeKernel.VoronoiK3B.V302.cmp u v := by
  unfold V302.cmp NativeKernel.VoronoiK3B.V302.cmp trV302; dsimp only; rw [p_cmpIntList_eq]; rfl
private theorem p_trE302_cmp (x y : NativeKernel.VoronoiK3B.E302) : E302.cmp (trE302 x) (trE302 y) = NativeKernel.VoronoiK3B.E302.cmp x y := by
  unfold E302.cmp NativeKernel.VoronoiK3B.E302.cmp trE302; dsimp only; rw [p_trV302_cmp, p_trV302_cmp]; rfl
private theorem p_hashInt64Mix_eq (h : UInt64) (x : Int) : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix h x = NativeKernel.VoronoiK2.hashInt64Mix h x := rfl
private theorem p_trV302_hashV (h : UInt64) (v : NativeKernel.VoronoiK3B.V302) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.hashV302 h (trV302 v) = NativeKernel.VoronoiK3B.hashV302 h v := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.hashV302 NativeKernel.VoronoiK3B.hashV302 trV302; dsimp only
  rw [show DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix = NativeKernel.VoronoiK2.hashInt64Mix from funext fun a => funext fun b => p_hashInt64Mix_eq a b]
private theorem p_trV302_hash (v : NativeKernel.VoronoiK3B.V302) : K2Key.hashK (trV302 v) = NativeKernel.VoronoiK2.K2Key.hashK v := p_trV302_hashV _ v
private theorem p_trV302_beq (a b : NativeKernel.VoronoiK3B.V302) : K2Key.beqK (trV302 a) (trV302 b) = NativeKernel.VoronoiK2.K2Key.beqK a b := by
  change (trV302 a == trV302 b) = (a == b); rw [Bool.eq_iff_iff]; simp [p_trV302_inj.eq_iff]
private theorem p_trE302_hash (e : NativeKernel.VoronoiK3B.E302) : K2Key.hashK (trE302 e) = NativeKernel.VoronoiK2.K2Key.hashK e := by
  change DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.hashV302 (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.hashV302 _ (trV302 e.v0)) (trV302 e.v1) =
    NativeKernel.VoronoiK3B.hashV302 (NativeKernel.VoronoiK3B.hashV302 _ e.v0) e.v1
  rw [p_trV302_hashV, p_trV302_hashV]; rfl
private theorem p_trE302_beq (a b : NativeKernel.VoronoiK3B.E302) : K2Key.beqK (trE302 a) (trE302 b) = NativeKernel.VoronoiK2.K2Key.beqK a b := by
  change (trE302 a == trE302 b) = (a == b); rw [Bool.eq_iff_iff]; simp [p_trE302_inj.eq_iff]
private theorem p_trK2Memo_empty (fCap bCap : Nat) :
    trK2Memo (NativeKernel.VoronoiK2.K2Memo.empty fCap bCap) = K2Memo302.empty fCap bCap := by
  unfold trK2Memo NativeKernel.VoronoiK2.K2Memo.empty K2Memo302.empty; rw [p_mapK2Map_empty, p_mapK2Map_empty]; rfl

private theorem p_enumerateD2Buckets_eq (aPairs : Array (Nat × Nat)) (N B gmc gmt gmm : Nat)
    (ac4 ac6 : Bool) (e1f zm : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumerateD2BucketsArr aPairs N B gmc gmt gmm ac4 ac6 e1f zm =
      (NativeKernel.VoronoiK3B.enumerateD2Buckets aPairs N B gmc gmt gmm ac4 ac6 e1f zm).map (Array.map trD2Bucket) := by
  have heFeas : ∀ e a ac4' ac6', NativeKernel.VoronoiK3B.eFeasibleOnSector e a ac4' ac6' =
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.eFeasibleOnSectorArr e a ac4' ac6' := fun _ _ _ _ => by
    unfold NativeKernel.VoronoiK3B.eFeasibleOnSector DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.eFeasibleOnSectorArr; rw [p_anyIdx_eq]
  have hbf : ∀ a0 a1 L0 L1 gX gY eTot gmc' gmt' gmm' ac4' ac6',
      NativeKernel.VoronoiK3B.bucketFeasibleE a0 a1 L0 L1 gX gY eTot gmc' gmt' gmm' ac4' ac6' =
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bucketFeasibleEArr a0 a1 L0 L1 gX gY eTot gmc' gmt' gmm' ac4' ac6' :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ => by
      unfold NativeKernel.VoronoiK3B.bucketFeasibleE DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bucketFeasibleEArr
      rw [p_anyIdx_eq]; congr 1; funext e0; dsimp only; rw [heFeas, heFeas]
  have hL0 : ∀ a0 a1 gX gY rem eTot gmc' gmt' gmm' ac4' ac6' L0 (acc : Array NativeKernel.VoronoiK3B.D2Bucket),
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumL0LoopArr a0 a1 gX gY rem eTot gmc' gmt' gmm' ac4' ac6' L0 (acc.map trD2Bucket) =
      (NativeKernel.VoronoiK3B.enumL0Loop a0 a1 gX gY rem eTot gmc' gmt' gmm' ac4' ac6' L0 acc).map trD2Bucket := by
    intro a0 a1 gX gY rem eTot gmc' gmt' gmm' ac4' ac6' L0 acc
    induction hn : rem + 1 - L0 generalizing L0 acc with
    | zero => rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumL0LoopArr, NativeKernel.VoronoiK3B.enumL0Loop]; simp [show ¬(L0 ≤ rem) by omega]
    | succ _ ih =>
      rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumL0LoopArr, NativeKernel.VoronoiK3B.enumL0Loop]
      simp only [show L0 ≤ rem by omega, ↓reduceIte, ← hbf]
      split_ifs
      · exact ih (L0 + 1) acc (by omega)
      · rw [show (acc.map trD2Bucket).push ⟨a0, a1, L0, rem - L0, gX, gY⟩ = (acc.push ⟨a0, a1, L0, rem - L0, gX, gY⟩).map trD2Bucket by simp [trD2Bucket]]
        exact ih (L0 + 1) _ (by omega)
      · exact ih (L0 + 1) acc (by omega)
  have hGY : ∀ a0 a1 gX B0 eTot gmc' gmt' gmm' ac4' ac6' gY (acc : Array NativeKernel.VoronoiK3B.D2Bucket),
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumGYLoopArr a0 a1 gX B0 eTot gmc' gmt' gmm' ac4' ac6' gY (acc.map trD2Bucket) =
      (NativeKernel.VoronoiK3B.enumGYLoop a0 a1 gX B0 eTot gmc' gmt' gmm' ac4' ac6' gY acc).map trD2Bucket := by
    intro a0 a1 gX B0 eTot gmc' gmt' gmm' ac4' ac6' gY acc
    induction hn : gmc' + 1 - gY generalizing gY acc with
    | zero => rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumGYLoopArr, NativeKernel.VoronoiK3B.enumGYLoop]; simp [show ¬(gY ≤ gmc') by omega]
    | succ _ ih =>
      rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumGYLoopArr, NativeKernel.VoronoiK3B.enumGYLoop]
      simp only [show gY ≤ gmc' by omega, ↓reduceIte]
      split_ifs <;> [exact ih (gY + 1) acc (by omega); (rw [hL0]; exact ih (gY + 1) _ (by omega))]
  have hGX : ∀ a0 a1 B0 eTot gmc' gmt' gmm' ac4' ac6' gX (acc : Array NativeKernel.VoronoiK3B.D2Bucket),
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumGXLoopArr a0 a1 B0 eTot gmc' gmt' gmm' ac4' ac6' gX (acc.map trD2Bucket) =
      (NativeKernel.VoronoiK3B.enumGXLoop a0 a1 B0 eTot gmc' gmt' gmm' ac4' ac6' gX acc).map trD2Bucket := by
    intro a0 a1 B0 eTot gmc' gmt' gmm' ac4' ac6' gX acc
    induction hn : gmc' + 1 - gX generalizing gX acc with
    | zero => rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumGXLoopArr, NativeKernel.VoronoiK3B.enumGXLoop]; simp [show ¬(gX ≤ gmc') by omega]
    | succ _ ih => rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumGXLoopArr, NativeKernel.VoronoiK3B.enumGXLoop]; simp only [show gX ≤ gmc' by omega, ↓reduceIte]; rw [hGY]; exact ih (gX + 1) _ (by omega)
  have hAP : ∀ i (acc : Array NativeKernel.VoronoiK3B.D2Bucket),
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumAPairsLoopArr aPairs (B - e1f) (N - B - 2) gmc gmt gmm ac4 ac6 i (acc.map trD2Bucket) =
      (NativeKernel.VoronoiK3B.enumAPairsLoop aPairs (B - e1f) (N - B - 2) gmc gmt gmm ac4 ac6 i acc).map (Array.map trD2Bucket) := by
    intro i acc
    induction hn : aPairs.size - i generalizing i acc with
    | zero => rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumAPairsLoopArr, NativeKernel.VoronoiK3B.enumAPairsLoop]; simp [show ¬(i < aPairs.size) by omega]
    | succ _ ih =>
      rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumAPairsLoopArr, NativeKernel.VoronoiK3B.enumAPairsLoop]
      simp only [show i < aPairs.size by omega, ↓reduceDIte]
      split_ifs <;> [rfl; (rw [hGX]; exact ih (i + 1) _ (by omega))]
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumerateD2BucketsArr NativeKernel.VoronoiK3B.enumerateD2Buckets
  split_ifs
  · rfl
  · rw [show (#[] : Array DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.D2Bucket) = (#[] : Array NativeKernel.VoronoiK3B.D2Bucket).map trD2Bucket by simp]; exact hAP 0 #[]

private theorem p_allUniqueBuckets_eq (bkts : List NativeKernel.VoronoiK3B.D2Bucket) :
    NativeKernel.VoronoiK3B.allUniqueBuckets bkts = DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.allUniqueBuckets (bkts.map trD2Bucket) := by
  unfold NativeKernel.VoronoiK3B.allUniqueBuckets DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.allUniqueBuckets
  rw [List.length_map]
  let nkKey (b : NativeKernel.VoronoiK3B.D2Bucket) : Array Int :=
    #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY]
  have aux : ∀ (mp : NativeKernel.VoronoiK2.K2Map (Array Int) Unit) (xs : List NativeKernel.VoronoiK3B.D2Bucket),
      NativeKernel.VoronoiK3B.allUniqueBuckets.go nkKey mp xs =
        DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.allUniqueBuckets.go (mapK2Map id id mp) (xs.map trD2Bucket) := by
    intro mp xs; induction xs generalizing mp with
    | nil => rfl
    | cons b _ ih =>
      rw [List.map_cons]; unfold NativeKernel.VoronoiK3B.allUniqueBuckets.go DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.allUniqueBuckets.go
      rw [show DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bucketKey302 (trD2Bucket b) = nkKey b from rfl]; dsimp only
      have hf := p_mapK2Map_find? id id p_arrayInt_hash p_arrayInt_beq mp (nkKey b); dsimp only [id] at hf; rw [hf]
      cases mp.find? (nkKey b) with
      | some _ => rfl
      | none =>
        dsimp only [Option.map]
        have hins := p_mapK2Map_insert id id p_arrayInt_hash p_arrayInt_beq mp (nkKey b) ()
        dsimp only [id] at hins; rw [hins]; exact ih _
  have hemp : (K2Map.empty (max 64 (bkts.length * 2)) : K2Map (Array Int) Unit) =
      mapK2Map id id (NativeKernel.VoronoiK2.K2Map.empty (max 64 (bkts.length * 2))) :=
    (p_mapK2Map_empty id id _).symm
  rw [hemp]; exact aux _ bkts

end PrivateHelpers


/-! ## Section 2: Modular `NativeKernel.VoronoiK3B.checkK302FullWithMemo` Equivalence -/

private theorem p_mapK2Map_id_eq {α β : Type} (m : NativeKernel.VoronoiK2.K2Map α β) :
    (mapK2Map id id m).buckets = m.buckets := by
  unfold mapK2Map; apply Array.ext (by simp)
  intro i _ _; simp only [Array.getElem_map]; cases m.buckets[i] with | none => rfl | some p => cases p; rfl

private theorem p_insert_nat_unit_foldl (xs : Array Nat) (m : NativeKernel.VoronoiK2.K2Map Nat Unit) :
    xs.foldl (fun a x => a.insert x ()) (mapK2Map id id m) = mapK2Map id id (xs.foldl (fun a x => a.insert x ()) m) := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  induction xs.toList generalizing m with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldl_cons]
    have h := p_mapK2Map_insert id id p_nat_hash p_nat_beq m x (); dsimp only [id] at h; rw [h]; exact ih _

private def nkGamMetaStep (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (acc : Array NativeKernel.VoronoiK3B.GamMeta302 × Array (List Nat)) (gi : Nat) :
    Option (Array NativeKernel.VoronoiK3B.GamMeta302 × Array (List Nat)) :=
  let g := cert.gamEntries.getD gi default
  match cert.eq8Rows.find? (fun r => r.k == g.k) with
  | none => none
  | some row =>
    let eqD := cert.hd.eqDen.toNat
    some (acc.1.push {
      bi := g.bktIdx, uX := g.uX, uY := g.uY, side := g.side, k := g.k
      Ak := mkRat row.aNum eqD, B0k := mkRat row.b0Num eqD, ck := mkRat row.cNum eqD
      wa := mkRat (Int.ofNat g.wa100) 100, wb := mkRat (Int.ofNat g.wb100) 100
      wc := mkRat (Int.ofNat g.wc100) 100, wd := mkRat (Int.ofNat g.wd100) 100
      gInt := g.gInt }, acc.2.set! g.bktIdx (gi :: acc.2.getD g.bktIdx []))

private def nkBuildRoleMaps (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (builtAll : Array NativeKernel.VoronoiK3B.D2BuiltBkt) (st : NativeKernel.VoronoiK3B.D2BuilderState) :
    Option (NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
            NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat ×
            NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
            NativeKernel.VoronoiK2.K2Map Nat Nat) :=
  let stepTr (a : NativeKernel.VoronoiK2.K2Map Nat Unit × NativeKernel.VoronoiK2.K2Map Nat Unit × NativeKernel.VoronoiK2.K2Map Nat Unit)
      (tr : NativeKernel.VoronoiK3B.D2RawTrans) :=
    let mf' := tr.fs.foldl (fun m fi => m.insert fi ()) a.1
    let mb' := tr.bs.foldl (fun m bi => m.insert bi ()) a.2.1
    let (mf'', mb'') := tr.cs.foldl (fun (mx, my) co => (mx.insert co.cutFaceIdx (), my.insert co.cutBndIdx ())) (mf', mb')
    (mf'', mb'', tr.ies.foldl (fun m ei => m.insert ei ()) a.2.2)
  let stepFan (a : NativeKernel.VoronoiK2.K2Map Nat Unit × NativeKernel.VoronoiK2.K2Map Nat Unit × NativeKernel.VoronoiK2.K2Map Nat Unit)
      (fx : NativeKernel.VoronoiK3B.D2RawFan) :=
    let mf' := fx.fs.foldl (fun m fi => m.insert fi ()) a.1
    let mb' := fx.bs.foldl (fun m bi => m.insert bi ()) a.2.1
    let (mf'', mb'') := fx.cs.foldl (fun (mx, my) co => (mx.insert co.cutFaceIdx (), my.insert co.cutBndIdx ())) (mf', mb')
    (mf'', mb'', a.2.2)
  let (usedFAll, usedBAll, usedIeBase) := builtAll.foldl (fun (mf0, mb0, mi0) bb =>
    let a2 := bb.sec0Trans.foldl stepTr (mf0.insert bb.fSddX () |>.insert bb.fSddY (), mb0, mi0)
    bb.fansY.foldl stepFan (bb.fansX.foldl stepFan (bb.sec1Trans.foldl stepTr a2)))
    (NativeKernel.VoronoiK2.K2Map.empty (max 64 (st.fList.size * 2)),
     NativeKernel.VoronoiK2.K2Map.empty (max 32 (st.bList.size * 2)),
     NativeKernel.VoronoiK2.K2Map.empty (max 32 (st.ieList.size * 2)))
  let usedIeSet := usedFAll.buckets.foldl (fun m ent =>
    match ent with
    | some (fi, _) =>
      let f := st.fList.getD fi default
      [f.c0, f.c1, f.c2].foldl (fun m2 cn => match cn.ie with | some ei => m2.insert ei () | none => m2) m
    | none => m) usedIeBase
  let usedIeIds := ((List.range st.ieList.size).foldl (fun acc ei =>
    if (usedIeSet.find? ei).isSome then ei :: acc else acc) []).reverse
  let vMap0 := builtAll.foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Unit) bb =>
    m.insert bb.d0 () |>.insert bb.d1 () |>.insert bb.svX () |>.insert bb.svY ()) (NativeKernel.VoronoiK2.K2Map.empty 256)
  let vMap1 := usedFAll.buckets.foldl (fun m ent =>
    match ent with
    | some (fi, _) => let f := st.fList.getD fi default; m.insert f.c0.v () |>.insert f.c1.v () |>.insert f.c2.v ()
    | none => m) vMap0
  let vMap2 := usedBAll.buckets.foldl (fun m ent =>
    match ent with
    | some (bId, _) => let b := st.bList.getD bId default; m.insert b.ou () |>.insert b.ov ()
    | none => m) vMap1
  let vListSorted := NativeKernel.VoronoiK3.sortDedupOrd (NativeKernel.VoronoiK3.collectKeys301 vMap2)
  let eMap0 := usedFAll.buckets.foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Unit) ent =>
    match ent with
    | some (fi, _) =>
      let f := st.fList.getD fi default
      [f.c0, f.c1, f.c2].foldl (fun m2 cn => match cn.ek with | some ek => if cn.sgn != 0 then m2.insert ek () else m2 | none => m2) m
    | none => m) (NativeKernel.VoronoiK2.K2Map.empty 512)
  let eMap1 := usedBAll.buckets.foldl (fun m ent =>
    match ent with | some (bId, _) => m.insert (st.bList.getD bId default).ekOO () | none => m) eMap0
  let eListSorted := NativeKernel.VoronoiK3.sortDedupOrd (NativeKernel.VoronoiK3.collectKeys301 eMap1)
  let pListSorted := NativeKernel.VoronoiK3.sortDedupOrd (NativeKernel.VoronoiK3.collectKeys301
    (usedBAll.buckets.foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Unit) ent =>
      match ent with | some (bId, _) => let b := st.bList.getD bId default; m.insert b.ou () |>.insert b.ov () | none => m)
      (NativeKernel.VoronoiK2.K2Map.empty 128)))
  let okM := if cert.mothers.size == 1 then
      let mt0 := cert.mothers.getD 0 default
      mt0.p.size == vListSorted.size && mt0.lx.size == eListSorted.size && mt0.le.size == eListSorted.size &&
      mt0.f1.size == pListSorted.size && mt0.f2.size == pListSorted.size &&
      mt0.ilx.size == usedIeIds.length && mt0.ile.size == usedIeIds.length && mt0.ilam.size == usedIeIds.length
    else true
  if !okM then none else
    let vIdxMap := (List.range vListSorted.size).foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat) i =>
      m.insert (vListSorted.getD i default) i) (NativeKernel.VoronoiK2.K2Map.empty (max 32 (vListSorted.size * 2)))
    let eIdxMap := (List.range eListSorted.size).foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat) i =>
      m.insert (eListSorted.getD i default) i) (NativeKernel.VoronoiK2.K2Map.empty (max 32 (eListSorted.size * 2)))
    let pIdxMap := (List.range pListSorted.size).foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat) i =>
      m.insert (pListSorted.getD i default) i) (NativeKernel.VoronoiK2.K2Map.empty (max 32 (pListSorted.size * 2)))
    let ieIdxMap := usedIeIds.zipIdx.foldl (fun (m : NativeKernel.VoronoiK2.K2Map Nat Nat) (oldEi, pos) =>
      m.insert oldEi pos) (NativeKernel.VoronoiK2.K2Map.empty (max 32 (usedIeIds.length * 2)))
    some (vIdxMap, eIdxMap, pIdxMap, ieIdxMap)

private def trNKMaps
    (p : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
         NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat ×
         NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
         NativeKernel.VoronoiK2.K2Map Nat Nat) : RoleIdxMaps302 :=
  ⟨mapK2Map trV302 id p.1, mapK2Map trE302 id p.2.1, mapK2Map trV302 id p.2.2.1, mapK2Map id id p.2.2.2⟩

private def nkCollectUsedTid (builtAll : Array NativeKernel.VoronoiK3B.D2BuiltBkt) (locIds : List Nat) :
    NativeKernel.VoronoiK2.K2Map Nat Unit × NativeKernel.VoronoiK2.K2Map Nat Unit :=
  locIds.foldl (fun (usedF0, usedB0) lid =>
    let bb := builtAll.getD lid default
    let addTr (a : NativeKernel.VoronoiK2.K2Map Nat Unit × NativeKernel.VoronoiK2.K2Map Nat Unit) (tr : NativeKernel.VoronoiK3B.D2RawTrans) :=
      let uf := tr.fs.foldl (fun m fi => m.insert fi ()) a.1
      let ub := tr.bs.foldl (fun m bi => m.insert bi ()) a.2
      tr.cs.foldl (fun (mx, my) co => (mx.insert co.cutFaceIdx (), my.insert co.cutBndIdx ())) (uf, ub)
    let addFan (a : NativeKernel.VoronoiK2.K2Map Nat Unit × NativeKernel.VoronoiK2.K2Map Nat Unit) (fx : NativeKernel.VoronoiK3B.D2RawFan) :=
      let uf := fx.fs.foldl (fun m fi => m.insert fi ()) a.1
      let ub := fx.bs.foldl (fun m bi => m.insert bi ()) a.2
      fx.cs.foldl (fun (mx, my) co => (mx.insert co.cutFaceIdx (), my.insert co.cutBndIdx ())) (uf, ub)
    let a1 := bb.sec0Trans.foldl addTr (usedF0.insert bb.fSddX () |>.insert bb.fSddY (), usedB0)
    bb.fansY.foldl addFan (bb.fansX.foldl addFan (bb.sec1Trans.foldl addTr a1)))
    (NativeKernel.VoronoiK2.K2Map.empty 512, NativeKernel.VoronoiK2.K2Map.empty 256)

private def nkEvalCorner (vIdx : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat)
    (eIdx : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat)
    (ieIdx : NativeKernel.VoronoiK2.K2Map Nat Nat) (denN : Nat)
    (pA lxA leA ilxA ileA ilamA : Array Int) (cn : NativeKernel.VoronoiK3B.Corner302) : Rat × Rat × Rat :=
  let p0 := mkRat (pA.getD ((vIdx.find? cn.v).getD 0) 0) denN
  let (lx0, le0) := match cn.ek with
    | some ek => if cn.sgn != 0 then
        let ei := (eIdx.find? ek).getD 0
        (mkRat (cn.sgn * lxA.getD ei 0) denN, mkRat (cn.sgn * leA.getD ei 0) denN)
      else (mkRat 0 1, mkRat 0 1)
    | none => (mkRat 0 1, mkRat 0 1)
  match cn.ie with
  | some ieOld =>
    let ii := (ieIdx.find? ieOld).getD 0
    let p1 := p0 - mkRat (ilamA.getD ii 0) denN
    if cn.ies != 0 then (p1, lx0 + mkRat (cn.ies * ilxA.getD ii 0) denN, le0 + mkRat (cn.ies * ileA.getD ii 0) denN)
    else (p1, lx0, le0)
  | none => (p0, lx0, le0)

private def nkFaceStep (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (nkM : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map Nat Nat)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302)
    (pA lxA leA ilxA ileA ilamA : Array Int)
    (s : NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int × NativeKernel.VoronoiK2.K2Memo)
    (ent : Option (Nat × Unit)) :
    Option (NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int × NativeKernel.VoronoiK2.K2Memo) :=
  match ent with
  | none => some (s.1, s.2.1, s.2.2)
  | some (fi, _) =>
    let fsp := st.fList.getD fi default
    let (p0, lx0, le0) := nkEvalCorner nkM.1 nkM.2.1 nkM.2.2.2 cert.hd.den.toNat pA lxA leA ilxA ileA ilamA fsp.c0
    let (p1, lx1, le1) := nkEvalCorner nkM.1 nkM.2.1 nkM.2.2.2 cert.hd.den.toNat pA lxA leA ilxA ileA ilamA fsp.c1
    let (p2, lx2, le2) := nkEvalCorner nkM.1 nkM.2.1 nkM.2.2.2 cert.hd.den.toNat pA lxA leA ilxA ileA ilamA fsp.c2
    let (lx0', lx1', lx2') := fsp.gl.foldl (fun (a, b, c) (sl, gi, cf) =>
      let d := cf * mkRat (gamMeta.getD gi default).gInt cert.hd.den.toNat
      if sl == 0 then (a + d, b, c) else if sl == 1 then (a, b + d, c) else (a, b, c + d)) (lx0, lx1, lx2)
    let (fk, cRat) := NativeKernel.VoronoiK3B.normFaceRat302 p0 lx0' le0 p1 lx1' le1 p2 lx2' le2
    match s.2.2.getOrEvalFace fk (S / 50000) with
    | none => none
    | some (hVal, m'') =>
      some (s.1.insert fi s.2.1.size, s.2.1.push (hVal + NativeKernel.VoronoiK2.upperPiRat cRat.num (Int.ofNat cRat.den)), m'')

private def nkBndStep (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (nkM : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map Nat Nat)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (mFrac : Rat)
    (L_t : Int) (pA lxA leA f1A f2A : Array Int)
    (s : NativeKernel.VoronoiK2.K2Map Nat Nat × NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int × Array Int × NativeKernel.VoronoiK2.K2Memo)
    (ent : Option (Nat × Unit)) :
    Option (NativeKernel.VoronoiK2.K2Map Nat Nat × NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int × Array Int × NativeKernel.VoronoiK2.K2Memo) :=
  match ent with
  | none => some (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2)
  | some (bId, _) =>
    let bsp := st.bList.getD bId default
    let L_f := mkRat L_t cert.hd.den.toNat
    let sumG (xs : Array (Nat × Rat)) : Rat := xs.foldl (fun a (gi, cf) => a + cf * mkRat (gamMeta.getD gi default).gInt cert.hd.den.toNat) (mkRat 0 1)
    let sL := sumG bsp.gL; let si := sumG bsp.gf1i; let sj := sumG bsp.gf1j
    let piF := mkRat (pA.getD ((nkM.1.find? bsp.ou).getD 0) 0) cert.hd.den.toNat
    let pjF := mkRat (pA.getD ((nkM.1.find? bsp.ov).getD 0) 0) cert.hd.den.toNat
    let ei := (nkM.2.1.find? bsp.ekOO).getD 0
    let cb := NativeKernel.VoronoiK2.ratMin piF pjF
    match s.2.2.2.2.getOrEvalBndRat cert.hd.uNum cert.hd.uDen
      ⟨L_f + sL + cb, piF - cb, pjF - cb, mkRat (lxA.getD ei 0) cert.hd.den.toNat, mkRat (leA.getD ei 0) cert.hd.den.toNat,
       mkRat (f1A.getD ((nkM.2.2.1.find? bsp.ou).getD 0) 0) cert.hd.den.toNat + si,
       mkRat (f1A.getD ((nkM.2.2.1.find? bsp.ov).getD 0) 0) cert.hd.den.toNat + sj,
       mkRat (f2A.getD ((nkM.2.2.1.find? bsp.ou).getD 0) 0) cert.hd.den.toNat,
       mkRat (f2A.getD ((nkM.2.2.1.find? bsp.ov).getD 0) 0) cert.hd.den.toNat, bsp.isCut⟩ (S / 50000) (S / 1000) with
    | none => none
    | some (bVal, m'') =>
      let val := bVal + NativeKernel.VoronoiK2.upperPiRat (-cb.num) (Int.ofNat cb.den) + NativeKernel.VoronoiK3B.ceilRatS64 ((sj - si) * mFrac)
      if bsp.isCut then some (s.1, s.2.1.insert bId s.2.2.2.1.size, s.2.2.1, s.2.2.2.1.push val, m'')
      else some (s.1.insert bId s.2.2.1.size, s.2.1, s.2.2.1.push val, s.2.2.2.1, m'')

private def nkProcessTid (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (builtAll : Array NativeKernel.VoronoiK3B.D2BuiltBkt) (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (nkM : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map Nat Nat)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (bktGams : Array (List Nat)) (mFrac : Rat)
    (locIds : List Nat) (te : NativeKernel.VoronoiK3B.K302FullTE) (memo0 : NativeKernel.VoronoiK2.K2Memo) :
    Option NativeKernel.VoronoiK2.K2Memo := do
  if locIds.isEmpty then some memo0 else
  let denN := cert.hd.den.toNat
  let mt := cert.mothers.getD te.mid default
  let L_t := mt.L + te.dL
  let pA ← NativeKernel.VoronoiK3.applySparseDelta mt.p te.dp
  let lxA ← NativeKernel.VoronoiK3.applySparseDelta mt.lx te.dlx
  let leA ← NativeKernel.VoronoiK3.applySparseDelta mt.le te.dle
  let f1A ← NativeKernel.VoronoiK3.applySparseDelta mt.f1 te.df1
  let f2A ← NativeKernel.VoronoiK3.applySparseDelta mt.f2 te.df2
  let ilxA ← NativeKernel.VoronoiK3.applySparseDelta mt.ilx te.dilx
  let ileA ← NativeKernel.VoronoiK3.applySparseDelta mt.ile te.dile
  let ilamA ← NativeKernel.VoronoiK3.applySparseDelta mt.ilam te.dilam
  if !NativeKernel.IntStream.allArray ilamA (0 ≤ ·) then none else
  let (usedF, usedB) := nkCollectUsedTid builtAll locIds
  let (fRemap, faceBounds, memo1) ← usedF.buckets.foldlM (nkFaceStep cert st nkM gamMeta pA lxA leA ilxA ileA ilamA)
    (NativeKernel.VoronoiK2.K2Map.empty 512, #[], memo0)
  let (bOrdRemap, bCutRemap, bndOrdBounds, bndCutBounds, memo2) ← usedB.buckets.foldlM (nkBndStep cert st nkM gamMeta mFrac L_t pA lxA leA f1A f2A)
    (NativeKernel.VoronoiK2.K2Map.empty 256, NativeKernel.VoronoiK2.K2Map.empty 64, #[], #[], memo1)
  let d2Cert : NativeKernel.VoronoiK3B.D2BundleCert := {
    nTarget := cert.hd.nTarget, B := cert.hd.B, K := cert.hd.K, den := cert.hd.den, eqDen := cert.hd.eqDen
    gMaxCore := cert.hd.gmc, gMaxTip := cert.hd.gmt, gMinMax := cert.hd.gmm
    allowC4 := cert.hd.ac4, allowC6 := cert.hd.ac6, e1Flag := cert.hd.e1f != 0, flags := cert.hd.flags
    exclBkts := cert.exclBkts, eq8Rows := cert.eq8Rows, gamEntries := cert.gamEntries
    motherTables := #[mt.p], tableEntries := #[⟨0, []⟩]
    faceBounds, bndOrdBounds, bndCutBounds, bucketDPs := #[] }
  let rmF (fi : Nat) := (fRemap.find? fi).getD 0
  let rmBO (bi : Nat) := (bOrdRemap.find? bi).getD 0
  let rmBC (bi : Nat) := (bCutRemap.find? bi).getD 0
  let ok := locIds.all fun lid =>
    let bb := builtAll.getD lid default
    let basePSum := -2 * (pA.getD ((nkM.1.find? bb.svX).getD 0) 0 + pA.getD ((nkM.1.find? bb.svY).getD 0) 0 +
      pA.getD ((nkM.1.find? bb.d0).getD 0) 0 + pA.getD ((nkM.1.find? bb.d1).getD 0) 0 + L_t)
    let b0Sum := (bktGams.getD bb.bi []).foldl (fun a gi =>
      let gm := gamMeta.getD gi default
      a + (mkRat (-4) 1) * (mFrac * mFrac) * gm.B0k * mkRat gm.gInt denN) (mkRat 0 1)
    let zeroNodes (nds : Array NativeKernel.VoronoiK3B.D2NdKey2) := nds.map fun nd => (⟨nd.eCur, nd.h3, #[0]⟩ : NativeKernel.VoronoiK3B.D2NodeFlux)
    let zeroTrans (trs : Array NativeKernel.VoronoiK3B.D2RawTrans) := trs.map fun tr =>
      let lamS := tr.ies.foldl (fun a ei => a + ilamA.getD ((nkM.2.2.2.find? ei).getD 0) 0) 0
      let pvS := tr.svsP.foldl (fun a sv => a - 2 * pA.getD ((nkM.1.find? sv).getD 0) 0) 0
      ({ src := tr.src, dst := tr.dst, blockKind := tr.bk, faceIdxs := tr.fs.map rmF, bndIdxs := tr.bs.map rmBO,
         cutOpts := tr.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩,
         piAngleNum := lamS + pvS, fluxDelta := #[0] } : NativeKernel.VoronoiK3B.D2SectorTrans)
    let fansX := if bb.joins.isEmpty then #[] else bb.fansX.map fun fx =>
      ({ faceIdxs := fx.fs.map rmF, bndIdxs := fx.bs.map rmBO,
         cutOpts := fx.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩,
         fluxDelta := #[0] } : NativeKernel.VoronoiK3B.D2EndpointFan)
    let fansY := if bb.joins.isEmpty then #[] else bb.fansY.map fun fy =>
      ({ faceIdxs := fy.fs.map rmF, bndIdxs := fy.bs.map rmBO,
         cutOpts := fy.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩,
         fluxDelta := #[0] } : NativeKernel.VoronoiK3B.D2EndpointFan)
    bb.joins.isEmpty || NativeKernel.VoronoiK3B.checkD2BucketDP d2Cert {
      bucket := bb.bkt, eTot := bb.eTot, portGe3 := bb.portGe3, tableEntryId := 0
      baseFaceIdxs := #[rmF bb.fSddX, rmF bb.fSddY], basePiAngleNum := basePSum
      baseB0Raw := NativeKernel.VoronoiK3B.ceilRatS64 b0Sum, baseFlux := #[0]
      sec0Nodes := zeroNodes bb.sec0Nodes, sec0Trans := zeroTrans bb.sec0Trans
      sec1Nodes := zeroNodes bb.sec1Nodes, sec1Trans := zeroTrans bb.sec1Trans
      fansX, fansY, joins := bb.joins }
  if !ok then none else some memo2

private theorem p_buildGamMetaLoop_eq (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (gi : Nat) (gm : Array NativeKernel.VoronoiK3B.GamMeta302) (bg : Array (List Nat)) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildGamMetaLoop302 (trK302FullCert cert) gi (gm.map trGamMeta302) bg =
      ((List.range' gi (cert.gamEntries.size - gi)).foldlM (nkGamMetaStep cert) (gm, bg)).map
        (fun (gm', bg') => (gm'.map trGamMeta302, bg')) := by
  induction hk : cert.gamEntries.size - gi generalizing gi gm bg with
  | zero => unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildGamMetaLoop302; simp [trK302FullCert, show ¬gi < cert.gamEntries.size by omega, List.range']
  | succ _ ih =>
    have hlt : gi < cert.gamEntries.size := by omega
    have hlt2 : gi < (trK302FullCert cert).gamEntries.size := by simp [trK302FullCert, hlt]
    unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildGamMetaLoop302
    simp only [hlt2, ↓reduceDIte, List.range'_succ, List.foldlM_cons]
    have hfind : (trK302FullCert cert).eq8Rows.find? (fun r => r.k == (cert.gamEntries.getD gi default).k) =
        (cert.eq8Rows.find? (fun r => r.k == (cert.gamEntries.getD gi default).k)).map trD2Eq8Row := by
      change (cert.eq8Rows.map trD2Eq8Row).find? _ = _
      have hlist : ∀ (xs : List NativeKernel.VoronoiK3B.D2Eq8Row) (k : Nat),
          (xs.map trD2Eq8Row).find? (fun r => r.k == k) = (xs.find? (fun r => r.k == k)).map trD2Eq8Row := by
        intro xs k; induction xs with
        | nil => rfl
        | cons r rs ihr =>
          simp only [List.map_cons, List.find?_cons]
          have hkE : (trD2Eq8Row r).k = r.k := rfl
          rw [hkE]; cases r.k == k <;> simp [ihr]
      rw [← Array.find?_toList, ← Array.find?_toList, Array.toList_map]
      exact hlist cert.eq8Rows.toList _
    have hgetG : (trK302FullCert cert).gamEntries[gi]'hlt2 = trD2GamEntry (cert.gamEntries.getD gi default) := by
      simp [trK302FullCert, array_getD_eq_getElem _ hlt]
    rw [hgetG]
    dsimp only [trD2GamEntry]; rw [hfind]; unfold nkGamMetaStep; dsimp only
    cases cert.eq8Rows.find? (fun r => r.k == (cert.gamEntries.getD gi default).k) with
    | none => rfl
    | some row =>
      dsimp only [Option.map, trD2Eq8Row, trK302FullCert, trK302FullHdr, bind, Option.bind]
      rw [show (Array.map trGamMeta302 gm).push
          { bi := (cert.gamEntries.getD gi default).bktIdx, uX := (cert.gamEntries.getD gi default).uX,
            uY := (cert.gamEntries.getD gi default).uY, side := (cert.gamEntries.getD gi default).side,
            k := (cert.gamEntries.getD gi default).k, Ak := mkRat row.aNum cert.hd.eqDen.toNat,
            B0k := mkRat row.b0Num cert.hd.eqDen.toNat, ck := mkRat row.cNum cert.hd.eqDen.toNat,
            wa := mkRat (Int.ofNat (cert.gamEntries.getD gi default).wa100) 100,
            wb := mkRat (Int.ofNat (cert.gamEntries.getD gi default).wb100) 100,
            wc := mkRat (Int.ofNat (cert.gamEntries.getD gi default).wc100) 100,
            wd := mkRat (Int.ofNat (cert.gamEntries.getD gi default).wd100) 100,
            gInt := (cert.gamEntries.getD gi default).gInt } =
          (gm.push
            { bi := (cert.gamEntries.getD gi default).bktIdx, uX := (cert.gamEntries.getD gi default).uX,
              uY := (cert.gamEntries.getD gi default).uY, side := (cert.gamEntries.getD gi default).side,
              k := (cert.gamEntries.getD gi default).k, Ak := mkRat row.aNum cert.hd.eqDen.toNat,
              B0k := mkRat row.b0Num cert.hd.eqDen.toNat, ck := mkRat row.cNum cert.hd.eqDen.toNat,
              wa := mkRat (Int.ofNat (cert.gamEntries.getD gi default).wa100) 100,
              wb := mkRat (Int.ofNat (cert.gamEntries.getD gi default).wb100) 100,
              wc := mkRat (Int.ofNat (cert.gamEntries.getD gi default).wc100) 100,
              wd := mkRat (Int.ofNat (cert.gamEntries.getD gi default).wd100) 100,
              gInt := (cert.gamEntries.getD gi default).gInt }).map trGamMeta302 by
        rw [Array.map_push]; rfl]
      exact ih (gi + 1) _ _ (by omega)

private theorem p_buildRoleIdxMaps_eq (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (builtAll : Array NativeKernel.VoronoiK3B.D2BuiltBkt) (st : NativeKernel.VoronoiK3B.D2BuilderState) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildRoleIdxMaps302 (trK302FullCert cert)
      (builtAll.map trD2BuiltBkt) (trD2BuilderState st) = (nkBuildRoleMaps cert builtAll st).map trNKMaps := by
  have hInsN : ∀ (m : NativeKernel.VoronoiK2.K2Map Nat Unit) (x : Nat),
      (mapK2Map id id m).insert x () = mapK2Map id id (m.insert x ()) := fun m x => p_mapK2Map_insert id id p_nat_hash p_nat_beq m x ()
  have hInsV : ∀ {β : Type} (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 β) x v,
      (mapK2Map trV302 id m).insert (trV302 x) v = mapK2Map trV302 id (m.insert x v) := fun m x v => p_mapK2Map_insert trV302 id p_trV302_hash p_trV302_beq m x v
  have hInsE : ∀ {β : Type} (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 β) x v,
      (mapK2Map trE302 id m).insert (trE302 x) v = mapK2Map trE302 id (m.insert x v) := fun m x v => p_mapK2Map_insert trE302 id p_trE302_hash p_trE302_beq m x v
  have hFget : ∀ fi, (st.fList.map trFSpecKey302).getD fi default = trFSpecKey302 (st.fList.getD fi default) :=
    fun fi => by rw [show (default : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.FSpecKey302) = trFSpecKey302 default from rfl]; exact p_array_map_getD _ _ _ _
  have hBget : ∀ bi, (st.bList.map trBSpecKey302).getD bi default = trBSpecKey302 (st.bList.getD bi default) :=
    fun bi => by rw [show (default : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.BSpecKey302) = trBSpecKey302 default from rfl]; exact p_array_map_getD _ _ _ _
  have hCs : ∀ (cs : Array NativeKernel.VoronoiK3B.D2CutOption) mx my,
      (cs.map trD2CutOption).foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ())) (mapK2Map id id mx, mapK2Map id id my) =
      ((cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ())) (mx, my)).1 |> mapK2Map id id,
       (cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ())) (mx, my)).2 |> mapK2Map id id) := fun cs mx my => by
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
    induction cs.toList generalizing mx my with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.foldl_cons, trD2CutOption, hInsN]; exact ih _ _
  have hStep :
      (builtAll.map trD2BuiltBkt).foldl (fun x bb =>
        ((bb.fansY.foldl (fun a fx =>
          ((fx.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
            (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).1,
           (fx.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
            (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).2,
           a.2.2))
          (bb.fansX.foldl (fun a fx =>
            ((fx.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
              (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).1,
             (fx.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
              (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).2,
             a.2.2))
            (bb.sec1Trans.foldl (fun a tr =>
              ((tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
                (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).1,
               (tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
                (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).2,
               tr.ies.foldl (fun m ei => m.insert ei ()) a.2.2))
              (bb.sec0Trans.foldl (fun a tr =>
                ((tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
                  (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).1,
                 (tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
                  (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).2,
                 tr.ies.foldl (fun m ei => m.insert ei ()) a.2.2))
                ((x.1.insert bb.fSddX ()).insert bb.fSddY (), x.2.1, x.2.2)))))))
        (K2Map.empty (max 64 (st.fList.size * 2)),
         K2Map.empty (max 32 (st.bList.size * 2)),
         K2Map.empty (max 32 (st.ieList.size * 2))) =
      let r := builtAll.foldl (fun x bb =>
        ((bb.fansY.foldl (fun a fx =>
          ((fx.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
            (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).1,
           (fx.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
            (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).2,
           a.2.2))
          (bb.fansX.foldl (fun a fx =>
            ((fx.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
              (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).1,
             (fx.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
              (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).2,
             a.2.2))
            (bb.sec1Trans.foldl (fun a tr =>
              ((tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
                (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).1,
               (tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
                (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).2,
               tr.ies.foldl (fun m ei => m.insert ei ()) a.2.2))
              (bb.sec0Trans.foldl (fun a tr =>
                ((tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
                  (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).1,
                 (tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
                  (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).2,
                 tr.ies.foldl (fun m ei => m.insert ei ()) a.2.2))
                ((x.1.insert bb.fSddX ()).insert bb.fSddY (), x.2.1, x.2.2)))))))
        (NativeKernel.VoronoiK2.K2Map.empty (max 64 (st.fList.size * 2)),
         NativeKernel.VoronoiK2.K2Map.empty (max 32 (st.bList.size * 2)),
         NativeKernel.VoronoiK2.K2Map.empty (max 32 (st.ieList.size * 2)))
      (mapK2Map id id r.1, mapK2Map id id r.2.1, mapK2Map id id r.2.2) := by
    have hTrs : ∀ (trs : Array NativeKernel.VoronoiK3B.D2RawTrans) mf mb mi,
        (trs.map trD2RawTrans).foldl (fun a tr =>
          ((tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
            (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).1,
           (tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
            (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).2,
           tr.ies.foldl (fun m ei => m.insert ei ()) a.2.2))
          (mapK2Map id id mf, mapK2Map id id mb, mapK2Map id id mi) =
        let r := trs.foldl (fun a tr =>
          ((tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
            (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).1,
           (tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
            (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).2,
           tr.ies.foldl (fun m ei => m.insert ei ()) a.2.2)) (mf, mb, mi)
        (mapK2Map id id r.1, mapK2Map id id r.2.1, mapK2Map id id r.2.2) := fun trs mf mb mi => by
      rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
      induction trs.toList generalizing mf mb mi with
      | nil => rfl
      | cons _ _ ih =>
        simp only [List.map_cons, List.foldl_cons, trD2RawTrans]
        rw [p_insert_nat_unit_foldl, p_insert_nat_unit_foldl, p_insert_nat_unit_foldl, hCs]
        exact ih _ _ _
    have hFans : ∀ (fs : Array NativeKernel.VoronoiK3B.D2RawFan) mf mb mi,
        (fs.map trD2RawFan).foldl (fun (a : K2Map Nat Unit × K2Map Nat Unit × K2Map Nat Unit) (fx : D2RawFan) =>
          ((fx.cs.foldl (fun (y : K2Map Nat Unit × K2Map Nat Unit) co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
            (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).1,
           (fx.cs.foldl (fun (y : K2Map Nat Unit × K2Map Nat Unit) co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
            (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).2,
           a.2.2))
          (mapK2Map id id mf, mapK2Map id id mb, mapK2Map id id mi) =
        let r := fs.foldl (fun (a : NativeKernel.VoronoiK2.K2Map Nat Unit × NativeKernel.VoronoiK2.K2Map Nat Unit × NativeKernel.VoronoiK2.K2Map Nat Unit) (fx : NativeKernel.VoronoiK3B.D2RawFan) =>
          ((fx.cs.foldl (fun (y : NativeKernel.VoronoiK2.K2Map Nat Unit × NativeKernel.VoronoiK2.K2Map Nat Unit) co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
            (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).1,
           (fx.cs.foldl (fun (y : NativeKernel.VoronoiK2.K2Map Nat Unit × NativeKernel.VoronoiK2.K2Map Nat Unit) co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
            (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).2,
           a.2.2)) (mf, mb, mi)
        (mapK2Map id id r.1, mapK2Map id id r.2.1, mapK2Map id id r.2.2) := fun fs mf mb mi => by
      rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
      induction fs.toList generalizing mf mb mi with
      | nil => rfl
      | cons _ _ ih =>
        simp only [List.map_cons, List.foldl_cons, trD2RawFan]
        rw [p_insert_nat_unit_foldl, p_insert_nat_unit_foldl, hCs]
        exact ih _ _ _
    rw [← p_mapK2Map_empty id id, ← p_mapK2Map_empty id id, ← p_mapK2Map_empty id id,
        ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
    generalize NativeKernel.VoronoiK2.K2Map.empty (max 64 (st.fList.size * 2)) = mf0
    generalize NativeKernel.VoronoiK2.K2Map.empty (max 32 (st.bList.size * 2)) = mb0
    generalize NativeKernel.VoronoiK2.K2Map.empty (max 32 (st.ieList.size * 2)) = mi0
    induction builtAll.toList generalizing mf0 mb0 mi0 with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.foldl_cons, trD2BuiltBkt, hInsN, hTrs, hFans]; exact ih _ _ _
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildRoleIdxMaps302 nkBuildRoleMaps
  dsimp only [trK302FullCert, trD2BuilderState]
  rw [show (st.fList.map trFSpecKey302).size = st.fList.size from Array.size_map ..,
      show (st.bList.map trBSpecKey302).size = st.bList.size from Array.size_map ..,
      show (st.ieList.map DiskCovering.N30.Lower.Residual.Bridges.NativeSectorDP.trIE302).size = st.ieList.size from Array.size_map ..]
  rw [hStep]; dsimp only
  simp only [p_mapK2Map_id_eq, Array.size_map]
  generalize hUT : builtAll.foldl (fun x bb =>
    ((bb.fansY.foldl (fun a fx =>
      ((fx.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
        (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).1,
       (fx.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
        (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).2,
       a.2.2))
      (bb.fansX.foldl (fun a fx =>
        ((fx.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
          (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).1,
         (fx.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
          (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).2,
         a.2.2))
        (bb.sec1Trans.foldl (fun a tr =>
          ((tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
            (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).1,
           (tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
            (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).2,
           tr.ies.foldl (fun m ei => m.insert ei ()) a.2.2))
          (bb.sec0Trans.foldl (fun a tr =>
            ((tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
              (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).1,
             (tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
              (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2.1)).2,
             tr.ies.foldl (fun m ei => m.insert ei ()) a.2.2))
            ((x.1.insert bb.fSddX ()).insert bb.fSddY (), x.2.1, x.2.2)))))))
    (NativeKernel.VoronoiK2.K2Map.empty (max 64 (st.fList.size * 2)),
     NativeKernel.VoronoiK2.K2Map.empty (max 32 (st.bList.size * 2)),
     NativeKernel.VoronoiK2.K2Map.empty (max 32 (st.ieList.size * 2))) = usedT
  rcases usedT with ⟨usedFAll, usedBAll, usedIeBase⟩
  have hFoldOpt : ∀ {α β γ : Type} (f₁ : α → Option β → α) (f₂ : γ → Option β → γ)
      (g : γ → α) (ents : List (Option β)) (m : γ),
      (∀ c x, f₁ (g c) (some x) = g (f₂ c (some x))) →
      (∀ c, f₁ (g c) none = g (f₂ c none)) →
      ents.foldl f₁ (g m) = g (ents.foldl f₂ m) := by
    intro _ _ _ f₁ f₂ g ents m hs hn
    induction ents generalizing m with
    | nil => rfl
    | cons e _ ih => cases e with | none => rw [List.foldl_cons, List.foldl_cons, hn]; exact ih _ | some x => rw [List.foldl_cons, List.foldl_cons, hs]; exact ih _
  have hV0 : ∀ (bs : List NativeKernel.VoronoiK3B.D2BuiltBkt) m,
      (bs.map trD2BuiltBkt).foldl (fun m bb => m.insert bb.d0 () |>.insert bb.d1 () |>.insert bb.svX () |>.insert bb.svY ()) (mapK2Map trV302 id m) =
      mapK2Map trV302 id (bs.foldl (fun m bb => m.insert bb.d0 () |>.insert bb.d1 () |>.insert bb.svX () |>.insert bb.svY ()) m) := by
    intro bs; induction bs with | nil => intro _; rfl | cons _ _ ih => intro m; simp only [List.map_cons, List.foldl_cons, trD2BuiltBkt, hInsV]; exact ih _
  have hIeIds : ∀ (xs : List Nat) acc (s : NativeKernel.VoronoiK2.K2Map Nat Unit),
      xs.foldl (fun a ei => if ((mapK2Map id id s).find? ei).isSome then ei :: a else a) acc =
      xs.foldl (fun a ei => if (s.find? ei).isSome then ei :: a else a) acc := by
    intro xs acc s; induction xs generalizing acc with | nil => rfl | cons x _ ih =>
      simp only [List.foldl_cons]; have hf := p_mapK2Map_find? id id p_nat_hash p_nat_beq s x; dsimp only [id] at hf; rw [hf, Option.isSome_map]; exact ih _
  have hIdxV : ∀ (xs : List Nat) (arr : Array NativeKernel.VoronoiK3B.V302) m,
      xs.foldl (fun m i => m.insert ((arr.map trV302).getD i default) i) (mapK2Map trV302 id m) =
      mapK2Map trV302 id (xs.foldl (fun m i => m.insert (arr.getD i default) i) m) := fun xs arr m => by
    induction xs generalizing m with | nil => rfl | cons i _ ih =>
      simp only [List.foldl_cons, show (arr.map trV302).getD i default = trV302 (arr.getD i default) by rw [show (default : V302) = trV302 default from rfl]; exact p_array_map_getD _ _ _ _, hInsV]; exact ih _
  have hIdxE : ∀ (xs : List Nat) (arr : Array NativeKernel.VoronoiK3B.E302) m,
      xs.foldl (fun m i => m.insert ((arr.map trE302).getD i default) i) (mapK2Map trE302 id m) =
      mapK2Map trE302 id (xs.foldl (fun m i => m.insert (arr.getD i default) i) m) := fun xs arr m => by
    induction xs generalizing m with | nil => rfl | cons i _ ih =>
      simp only [List.foldl_cons, show (arr.map trE302).getD i default = trE302 (arr.getD i default) by rw [show (default : E302) = trE302 default from rfl]; exact p_array_map_getD _ _ _ _, hInsE]; exact ih _
  have hIdxIe : ∀ (xs : List (Nat × Nat)) m,
      xs.foldl (fun m x => m.insert x.1 x.2) (mapK2Map id id m) =
      mapK2Map id id (xs.foldl (fun m x => m.insert x.1 x.2) m) := fun xs m => by
    induction xs generalizing m with | nil => rfl | cons p _ ih =>
      rcases p with ⟨oldEi, pos⟩; simp only [List.foldl_cons]
      have h := p_mapK2Map_insert id id p_nat_hash p_nat_beq m oldEi pos; dsimp only [id] at h; rw [h]; exact ih _
  rw [show (cert.mothers.map trK302FullMother).getD 0 default = trK302FullMother (cert.mothers.getD 0 default) by
        rw [show (default : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.K302FullMother) = trK302FullMother default from rfl]; exact p_array_map_getD _ _ _ _,
      show (builtAll.map trD2BuiltBkt).foldl
          (fun m bb => (((m.insert bb.d0 ()).insert bb.d1 ()).insert bb.svX ()).insert bb.svY ())
          (K2Map.empty 256) 0 builtAll.size =
        (builtAll.map trD2BuiltBkt).toList.foldl
          (fun m bb => (((m.insert bb.d0 ()).insert bb.d1 ()).insert bb.svX ()).insert bb.svY ())
          (K2Map.empty 256) by
        rw [show builtAll.size = (builtAll.map trD2BuiltBkt).size from (Array.size_map ..).symm]
        exact (Array.foldl_toList ..).symm]
  dsimp only [trK302FullMother]
  simp only [← Array.foldl_toList, Array.toList_map, ← p_mapK2Map_empty trV302 id, ← p_mapK2Map_empty trE302 id]
  have hCong : ∀ (v₁ : Array V302) (v₂ : Array NativeKernel.VoronoiK3B.V302)
      (e₁ : Array E302) (e₂ : Array NativeKernel.VoronoiK3B.E302)
      (p₁ : Array V302) (p₂ : Array NativeKernel.VoronoiK3B.V302)
      (i₁ i₂ : List Nat),
      v₁ = v₂.map trV302 → e₁ = e₂.map trE302 → p₁ = p₂.map trV302 → i₁ = i₂ →
      (if !(if (cert.mothers.size == 1) = true then
              (cert.mothers.getD 0 default).p.size == v₁.size &&
              (cert.mothers.getD 0 default).lx.size == e₁.size &&
              (cert.mothers.getD 0 default).le.size == e₁.size &&
              (cert.mothers.getD 0 default).f1.size == p₁.size &&
              (cert.mothers.getD 0 default).f2.size == p₁.size &&
              (cert.mothers.getD 0 default).ilx.size == i₁.length &&
              (cert.mothers.getD 0 default).ile.size == i₁.length &&
              (cert.mothers.getD 0 default).ilam.size == i₁.length
            else true) then none
       else some (⟨(List.range v₁.size).foldl (fun (m : K2Map V302 Nat) i => m.insert (v₁.getD i default) i) (K2Map.empty (max 32 (v₁.size * 2))),
                   (List.range e₁.size).foldl (fun (m : K2Map E302 Nat) i => m.insert (e₁.getD i default) i) (K2Map.empty (max 32 (e₁.size * 2))),
                   (List.range p₁.size).foldl (fun (m : K2Map V302 Nat) i => m.insert (p₁.getD i default) i) (K2Map.empty (max 32 (p₁.size * 2))),
                   i₁.zipIdx.foldl (fun (m : K2Map Nat Nat) x => m.insert x.1 x.2) (K2Map.empty (max 32 (i₁.length * 2)))⟩ : RoleIdxMaps302)) =
      (if !(if (cert.mothers.size == 1) = true then
              (cert.mothers.getD 0 default).p.size == v₂.size &&
              (cert.mothers.getD 0 default).lx.size == e₂.size &&
              (cert.mothers.getD 0 default).le.size == e₂.size &&
              (cert.mothers.getD 0 default).f1.size == p₂.size &&
              (cert.mothers.getD 0 default).f2.size == p₂.size &&
              (cert.mothers.getD 0 default).ilx.size == i₂.length &&
              (cert.mothers.getD 0 default).ile.size == i₂.length &&
              (cert.mothers.getD 0 default).ilam.size == i₂.length
            else true) then none
       else some (
         (List.range v₂.size).foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat) i => m.insert (v₂.getD i default) i) (NativeKernel.VoronoiK2.K2Map.empty (max 32 (v₂.size * 2))),
         (List.range e₂.size).foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat) i => m.insert (e₂.getD i default) i) (NativeKernel.VoronoiK2.K2Map.empty (max 32 (e₂.size * 2))),
         (List.range p₂.size).foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat) i => m.insert (p₂.getD i default) i) (NativeKernel.VoronoiK2.K2Map.empty (max 32 (p₂.size * 2))),
         i₂.zipIdx.foldl (fun (m : NativeKernel.VoronoiK2.K2Map Nat Nat) x => m.insert x.1 x.2) (NativeKernel.VoronoiK2.K2Map.empty (max 32 (i₂.length * 2))))).map trNKMaps := by
    intro v₁ v₂ e₁ e₂ p₁ p₂ i₁ i₂ hv he hp hi
    subst hv; subst he; subst hp; subst hi
    simp only [Array.size_map]
    cases hOk : (if cert.mothers.size == 1 then
        (cert.mothers.getD 0 default).p.size == v₂.size &&
        (cert.mothers.getD 0 default).lx.size == e₂.size &&
        (cert.mothers.getD 0 default).le.size == e₂.size &&
        (cert.mothers.getD 0 default).f1.size == p₂.size &&
        (cert.mothers.getD 0 default).f2.size == p₂.size &&
        (cert.mothers.getD 0 default).ilx.size == i₁.length &&
        (cert.mothers.getD 0 default).ile.size == i₁.length &&
        (cert.mothers.getD 0 default).ilam.size == i₁.length
      else true) <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Option.map, trNKMaps]
    simp only [← p_mapK2Map_empty trV302 id, ← p_mapK2Map_empty trE302 id, ← p_mapK2Map_empty id id,
      hIdxV, hIdxE, hIdxIe]
  have hV_eq :
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupOrd (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.collectKeys302
        (usedBAll.buckets.toList.foldl (fun (m : K2Map V302 Unit) ent =>
          match ent with | some (bId, _) => (m.insert ((st.bList.map trBSpecKey302).getD bId default).ou ()).insert ((st.bList.map trBSpecKey302).getD bId default).ov () | none => m)
          (usedFAll.buckets.toList.foldl (fun (m : K2Map V302 Unit) ent =>
            match ent with | some (fi, _) => ((m.insert ((st.fList.map trFSpecKey302).getD fi default).c0.v ()).insert ((st.fList.map trFSpecKey302).getD fi default).c1.v ()).insert ((st.fList.map trFSpecKey302).getD fi default).c2.v () | none => m)
            ((builtAll.toList.map trD2BuiltBkt).foldl (fun (m : K2Map V302 Unit) bb => (((m.insert bb.d0 ()).insert bb.d1 ()).insert bb.svX ()).insert bb.svY ()) (mapK2Map trV302 id (NativeKernel.VoronoiK2.K2Map.empty 256)))))) =
      (NativeKernel.VoronoiK3.sortDedupOrd (NativeKernel.VoronoiK3.collectKeys301
        (usedBAll.buckets.toList.foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Unit) ent =>
          match ent with | some (bId, _) => (m.insert (st.bList.getD bId default).ou ()).insert (st.bList.getD bId default).ov () | none => m)
          (usedFAll.buckets.toList.foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Unit) ent =>
            match ent with | some (fi, _) => ((m.insert (st.fList.getD fi default).c0.v ()).insert (st.fList.getD fi default).c1.v ()).insert (st.fList.getD fi default).c2.v () | none => m)
            (builtAll.toList.foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Unit) bb => (((m.insert bb.d0 ()).insert bb.d1 ()).insert bb.svX ()).insert bb.svY ()) (NativeKernel.VoronoiK2.K2Map.empty 256)))))).map trV302 := by
    rw [← p_sortDedupOrd_map trV302 p_trV302_cmp]; congr 1
    rw [← p_collectKeys301_map]; congr 1
    have hB_tr :
        usedBAll.buckets.toList.foldl (fun (m : K2Map V302 Unit) ent =>
          match ent with | some (bId, _) => (m.insert ((st.bList.map trBSpecKey302).getD bId default).ou ()).insert ((st.bList.map trBSpecKey302).getD bId default).ov () | none => m)
          (usedFAll.buckets.toList.foldl (fun (m : K2Map V302 Unit) ent =>
            match ent with | some (fi, _) => ((m.insert ((st.fList.map trFSpecKey302).getD fi default).c0.v ()).insert ((st.fList.map trFSpecKey302).getD fi default).c1.v ()).insert ((st.fList.map trFSpecKey302).getD fi default).c2.v () | none => m)
            ((builtAll.toList.map trD2BuiltBkt).foldl (fun (m : K2Map V302 Unit) bb => (((m.insert bb.d0 ()).insert bb.d1 ()).insert bb.svX ()).insert bb.svY ()) (mapK2Map trV302 id (NativeKernel.VoronoiK2.K2Map.empty 256)))) =
        mapK2Map trV302 id (usedBAll.buckets.toList.foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Unit) ent =>
          match ent with | some (bId, _) => (m.insert (st.bList.getD bId default).ou ()).insert (st.bList.getD bId default).ov () | none => m)
          (usedFAll.buckets.toList.foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Unit) ent =>
            match ent with | some (fi, _) => ((m.insert (st.fList.getD fi default).c0.v ()).insert (st.fList.getD fi default).c1.v ()).insert (st.fList.getD fi default).c2.v () | none => m)
            (builtAll.toList.foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Unit) bb => (((m.insert bb.d0 ()).insert bb.d1 ()).insert bb.svX ()).insert bb.svY ()) (NativeKernel.VoronoiK2.K2Map.empty 256)))) := by
      have hF_tr := hFoldOpt
        (fun (m : K2Map V302 Unit) ent => match ent with | some (fi, _) => ((m.insert ((st.fList.map trFSpecKey302).getD fi default).c0.v ()).insert ((st.fList.map trFSpecKey302).getD fi default).c1.v ()).insert ((st.fList.map trFSpecKey302).getD fi default).c2.v () | none => m)
        (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Unit) ent => match ent with | some (fi, _) => ((m.insert (st.fList.getD fi default).c0.v ()).insert (st.fList.getD fi default).c1.v ()).insert (st.fList.getD fi default).c2.v () | none => m)
        (mapK2Map trV302 id) usedFAll.buckets.toList
        (builtAll.toList.foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Unit) bb => (((m.insert bb.d0 ()).insert bb.d1 ()).insert bb.svX ()).insert bb.svY ()) (NativeKernel.VoronoiK2.K2Map.empty 256))
        (fun c x => by
          rcases x with ⟨fi, _⟩; dsimp only
          rw [hFget, show (trFSpecKey302 (st.fList.getD fi default)).c0.v = trV302 (st.fList.getD fi default).c0.v from rfl,
              show (trFSpecKey302 (st.fList.getD fi default)).c1.v = trV302 (st.fList.getD fi default).c1.v from rfl,
              show (trFSpecKey302 (st.fList.getD fi default)).c2.v = trV302 (st.fList.getD fi default).c2.v from rfl,
              hInsV, hInsV, hInsV]) (fun _ => rfl)
      rw [hV0, hF_tr]
      exact hFoldOpt
        (fun (m : K2Map V302 Unit) ent => match ent with | some (bId, _) => (m.insert ((st.bList.map trBSpecKey302).getD bId default).ou ()).insert ((st.bList.map trBSpecKey302).getD bId default).ov () | none => m)
        (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Unit) ent => match ent with | some (bId, _) => (m.insert (st.bList.getD bId default).ou ()).insert (st.bList.getD bId default).ov () | none => m)
        (mapK2Map trV302 id) usedBAll.buckets.toList _ (fun c x => by
          rcases x with ⟨bId, _⟩; dsimp only
          rw [hBget, show (trBSpecKey302 (st.bList.getD bId default)).ou = trV302 (st.bList.getD bId default).ou from rfl,
              show (trBSpecKey302 (st.bList.getD bId default)).ov = trV302 (st.bList.getD bId default).ov from rfl,
              hInsV, hInsV]) (fun _ => rfl)
    rw [hB_tr]
  have hE_eq :
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupOrd (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.collectKeys302
        (usedBAll.buckets.toList.foldl (fun (m : K2Map E302 Unit) ent =>
          match ent with
          | some (bId, _) => m.insert ((st.bList.map trBSpecKey302).getD bId default).ekOO ()
          | none => m)
          (usedFAll.buckets.toList.foldl (fun (m : K2Map E302 Unit) ent =>
            match ent with
            | some (fi, _) =>
              [((st.fList.map trFSpecKey302).getD fi default).c0, ((st.fList.map trFSpecKey302).getD fi default).c1, ((st.fList.map trFSpecKey302).getD fi default).c2].foldl
                (fun m2 cn => match cn.ek with | some ek => if cn.sgn != 0 then m2.insert ek () else m2 | none => m2) m
            | none => m)
            (mapK2Map trE302 id (NativeKernel.VoronoiK2.K2Map.empty 512))))) =
      (NativeKernel.VoronoiK3.sortDedupOrd (NativeKernel.VoronoiK3.collectKeys301
        (usedBAll.buckets.toList.foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Unit) ent =>
          match ent with
          | some (bId, _) => m.insert (st.bList.getD bId default).ekOO ()
          | none => m)
          (usedFAll.buckets.toList.foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Unit) ent =>
            match ent with
            | some (fi, _) =>
              [(st.fList.getD fi default).c0, (st.fList.getD fi default).c1, (st.fList.getD fi default).c2].foldl
                (fun m2 cn => match cn.ek with | some ek => if cn.sgn != 0 then m2.insert ek () else m2 | none => m2) m
            | none => m)
            (NativeKernel.VoronoiK2.K2Map.empty 512))))).map trE302 := by
    rw [← p_sortDedupOrd_map trE302 p_trE302_cmp]; congr 1
    rw [← p_collectKeys301_map]; congr 1
    have hFE_tr := hFoldOpt
      (fun (m : K2Map E302 Unit) ent =>
        match ent with
        | some (fi, _) =>
          [((st.fList.map trFSpecKey302).getD fi default).c0, ((st.fList.map trFSpecKey302).getD fi default).c1, ((st.fList.map trFSpecKey302).getD fi default).c2].foldl
            (fun m2 cn => match cn.ek with | some ek => if cn.sgn != 0 then m2.insert ek () else m2 | none => m2) m
        | none => m)
      (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Unit) ent =>
        match ent with
        | some (fi, _) =>
          [(st.fList.getD fi default).c0, (st.fList.getD fi default).c1, (st.fList.getD fi default).c2].foldl
            (fun m2 cn => match cn.ek with | some ek => if cn.sgn != 0 then m2.insert ek () else m2 | none => m2) m
        | none => m)
      (mapK2Map trE302 id) usedFAll.buckets.toList (NativeKernel.VoronoiK2.K2Map.empty 512)
      (fun c x => by
        rcases x with ⟨fi, _⟩; dsimp only
        rw [hFget]; dsimp only [trFSpecKey302]
        simp only [List.foldl_cons, List.foldl_nil]
        have hC : ∀ (cn : NativeKernel.VoronoiK3B.Corner302) m',
            (match (trCorner302 cn).ek with | some ek => if (trCorner302 cn).sgn != 0 then (mapK2Map trE302 id m').insert ek () else mapK2Map trE302 id m' | none => mapK2Map trE302 id m') =
            mapK2Map trE302 id (match cn.ek with | some ek => if cn.sgn != 0 then m'.insert ek () else m' | none => m') := fun cn m' => by
          dsimp only [trCorner302]
          cases cn.ek with
          | none => rfl
          | some ek =>
            dsimp only [Option.map]
            exact (fun (b : Bool) => by cases b <;> [rfl; exact hInsE m' ek ()] :
              ∀ b : Bool, (if b = true then (mapK2Map trE302 id m').insert (trE302 ek) () else mapK2Map trE302 id m') =
                mapK2Map trE302 id (if b = true then m'.insert ek () else m')) (cn.sgn != 0)
        rw [hC, hC, hC]) (fun _ => rfl)
    rw [hFE_tr]
    exact hFoldOpt
      (fun (m : K2Map E302 Unit) ent =>
        match ent with
        | some (bId, _) => m.insert ((st.bList.map trBSpecKey302).getD bId default).ekOO ()
        | none => m)
      (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Unit) ent =>
        match ent with
        | some (bId, _) => m.insert (st.bList.getD bId default).ekOO ()
        | none => m)
      (mapK2Map trE302 id) usedBAll.buckets.toList _ (fun c x => by
        rcases x with ⟨bId, _⟩; dsimp only
        rw [hBget, show (trBSpecKey302 (st.bList.getD bId default)).ekOO = trE302 (st.bList.getD bId default).ekOO from rfl, hInsE]) (fun _ => rfl)
  have hP_eq :
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupOrd (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.collectKeys302
        (usedBAll.buckets.toList.foldl (fun (m : K2Map V302 Unit) ent =>
          match ent with | some (bId, _) => (m.insert ((st.bList.map trBSpecKey302).getD bId default).ou ()).insert ((st.bList.map trBSpecKey302).getD bId default).ov () | none => m)
          (mapK2Map trV302 id (NativeKernel.VoronoiK2.K2Map.empty 128)))) =
      (NativeKernel.VoronoiK3.sortDedupOrd (NativeKernel.VoronoiK3.collectKeys301
        (usedBAll.buckets.toList.foldl (fun (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Unit) ent =>
          match ent with | some (bId, _) => (m.insert (st.bList.getD bId default).ou ()).insert (st.bList.getD bId default).ov () | none => m)
          (NativeKernel.VoronoiK2.K2Map.empty 128)))).map trV302 := by
    rw [← p_sortDedupOrd_map trV302 p_trV302_cmp]; congr 1
    rw [← p_collectKeys301_map]; congr 1
    exact hFoldOpt _ _ (mapK2Map trV302 id) usedBAll.buckets.toList _ (fun c x => by
      rcases x with ⟨bId, _⟩; dsimp only
      rw [hBget, show (trBSpecKey302 (st.bList.getD bId default)).ou = trV302 (st.bList.getD bId default).ou from rfl,
          show (trBSpecKey302 (st.bList.getD bId default)).ov = trV302 (st.bList.getD bId default).ov from rfl,
          hInsV, hInsV]) (fun _ => rfl)
  have hI_eq :
      ((List.range st.ieList.size).foldl (fun acc ei =>
        if ((usedFAll.buckets.toList.foldl (fun m ent =>
          match ent with
          | some (fi, _) =>
            [((st.fList.map trFSpecKey302).getD fi default).c0, ((st.fList.map trFSpecKey302).getD fi default).c1, ((st.fList.map trFSpecKey302).getD fi default).c2].foldl
              (fun m2 cn => match cn.ie with | some ei => m2.insert ei () | none => m2) m
          | none => m)
          (mapK2Map id id usedIeBase)).find? ei).isSome then ei :: acc else acc) []).reverse =
      ((List.range st.ieList.size).foldl (fun acc ei =>
        if ((usedFAll.buckets.toList.foldl (fun m ent =>
          match ent with
          | some (fi, _) =>
            [(st.fList.getD fi default).c0, (st.fList.getD fi default).c1, (st.fList.getD fi default).c2].foldl
              (fun m2 cn => match cn.ie with | some ei => m2.insert ei () | none => m2) m
          | none => m)
          usedIeBase).find? ei).isSome then ei :: acc else acc) []).reverse := by
    congr 1
    have hIeSet := hFoldOpt
      (fun (m : K2Map Nat Unit) ent =>
        match ent with
        | some (fi, _) =>
          [((st.fList.map trFSpecKey302).getD fi default).c0, ((st.fList.map trFSpecKey302).getD fi default).c1, ((st.fList.map trFSpecKey302).getD fi default).c2].foldl
            (fun m2 cn => match cn.ie with | some ei => m2.insert ei () | none => m2) m
        | none => m)
      (fun (m : NativeKernel.VoronoiK2.K2Map Nat Unit) ent =>
        match ent with
        | some (fi, _) =>
          [(st.fList.getD fi default).c0, (st.fList.getD fi default).c1, (st.fList.getD fi default).c2].foldl
            (fun m2 cn => match cn.ie with | some ei => m2.insert ei () | none => m2) m
        | none => m)
      (mapK2Map id id) usedFAll.buckets.toList usedIeBase (fun c x => by
        rcases x with ⟨fi, _⟩; dsimp only
        rw [hFget]; dsimp only [trFSpecKey302]
        simp only [List.foldl_cons, List.foldl_nil]
        have hC : ∀ (cn : NativeKernel.VoronoiK3B.Corner302) m',
            (match (trCorner302 cn).ie with | some ei => (mapK2Map id id m').insert ei () | none => mapK2Map id id m') =
            mapK2Map id id (match cn.ie with | some ei => m'.insert ei () | none => m') := fun cn m' => by
          dsimp only [trCorner302]
          cases cn.ie with | none => rfl | some ei => exact hInsN m' ei
        rw [hC, hC, hC]) (fun _ => rfl)
    rw [hIeSet]; exact hIeIds _ _ _
  simp only [p_mapK2Map_empty]
  exact hCong _ _ _ _ _ _ _ _
    (by convert (by simpa only [p_mapK2Map_empty] using hV_eq) using 4 <;> rfl)
    (by convert (by simpa only [p_mapK2Map_empty] using hE_eq) using 4 <;> rfl)
    (by convert (by simpa only [p_mapK2Map_empty] using hP_eq) using 4; rfl)
    hI_eq

private theorem p_foldlM_option_map {α₁ α₂ β : Type}
    (f₁ : α₁ → β → Option α₁) (f₂ : α₂ → β → Option α₂) (g : α₂ → α₁)
    (xs : List β) (s : α₂) (h : ∀ c x, f₁ (g c) x = (f₂ c x).map g) :
    xs.foldlM f₁ (g s) = (xs.foldlM f₂ s).map g := by
  induction xs generalizing s with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldlM_cons, h]
    cases f₂ s x with
    | none => rfl
    | some s' => dsimp only [Option.map, bind, Option.bind]; exact ih s'

private theorem p_evalUsedFaces_eq (hSound : VoronoiK2SectorSound)
    (cert : NativeKernel.VoronoiK3B.K302FullCert) (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (nkM : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map Nat Nat)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302)
    (usedF : NativeKernel.VoronoiK2.K2Map Nat Unit) (m : NativeKernel.VoronoiK2.K2Memo)
    (L_t : Int) (pA lxA leA f1A f2A ilxA ileA ilamA : Array Int) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.evalUsedFaces302 (toOnlineK2Oracle hSound) (trD2BuilderState st) (trNKMaps nkM)
      ⟨L_t, pA, lxA, leA, f1A, f2A, ilxA, ileA, ilamA⟩ (gamMeta.map trGamMeta302) cert.hd.den.toNat (S / 50000)
      (mapK2Map id id usedF) (trK2Memo m) =
    (usedF.buckets.foldlM (nkFaceStep cert st nkM gamMeta pA lxA leA ilxA ileA ilamA)
      (NativeKernel.VoronoiK2.K2Map.empty 512, #[], m)).map (fun (x : NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int × NativeKernel.VoronoiK2.K2Memo) => (mapK2Map id id x.1, x.2.1, trK2Memo x.2.2)) := by
  have hInsNN : ∀ (mm : NativeKernel.VoronoiK2.K2Map Nat Nat) (k v : Nat),
      (mapK2Map id id mm).insert k v = mapK2Map id id (mm.insert k v) :=
    fun mm k v => p_mapK2Map_insert id id p_nat_hash p_nat_beq mm k v
  have hfV : ∀ v, (mapK2Map trV302 id nkM.1).find? (trV302 v) = nkM.1.find? v :=
    fun v => by simpa [Option.map_id] using p_mapK2Map_find? trV302 id p_trV302_hash p_trV302_beq nkM.1 v
  have hfE : ∀ e, (mapK2Map trE302 id nkM.2.1).find? (trE302 e) = nkM.2.1.find? e :=
    fun e => by simpa [Option.map_id] using p_mapK2Map_find? trE302 id p_trE302_hash p_trE302_beq nkM.2.1 e
  have hfI : ∀ ei, (mapK2Map id id nkM.2.2.2).find? ei = nkM.2.2.2.find? ei :=
    fun ei => by simpa [Option.map_id] using p_mapK2Map_find? id id p_nat_hash p_nat_beq nkM.2.2.2 ei
  have hFget : ∀ fi, (st.fList.map trFSpecKey302).getD fi default = trFSpecKey302 (st.fList.getD fi default) :=
    fun fi => by rw [show (default : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.FSpecKey302) = trFSpecKey302 default from rfl]; exact p_array_map_getD _ _ _ _
  have hGget : ∀ gi, (gamMeta.map trGamMeta302).getD gi default = trGamMeta302 (gamMeta.getD gi default) :=
    fun gi => by rw [show (default : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.GamMeta302) = trGamMeta302 default from rfl]; exact p_array_map_getD _ _ _ _
  have hEC : ∀ cn, DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.evalCorner302 (trNKMaps nkM) ⟨L_t, pA, lxA, leA, f1A, f2A, ilxA, ileA, ilamA⟩ cert.hd.den.toNat (trCorner302 cn) =
      nkEvalCorner nkM.1 nkM.2.1 nkM.2.2.2 cert.hd.den.toNat pA lxA leA ilxA ileA ilamA cn := fun cn => by
    unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.evalCorner302 nkEvalCorner; dsimp only [trNKMaps, trCorner302]; rw [hfV]
    cases cn.ek with | none => cases cn.ie <;> simp [hfI] | some _ => dsimp only [Option.map]; rw [hfE]; cases cn.ie <;> simp [hfI]
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.evalUsedFaces302
  simp only [p_mapK2Map_id_eq, ← Array.foldlM_toList]
  rw [← p_mapK2Map_empty id id]
  refine p_foldlM_option_map _ _ (fun x => (mapK2Map id id x.1, x.2.1, trK2Memo x.2.2)) usedF.buckets.toList (NativeKernel.VoronoiK2.K2Map.empty 512, #[], m) ?_
  intro ⟨fR, fB, mc⟩ ent
  cases ent with
  | none => rfl
  | some p =>
    rcases p with ⟨fi, _⟩
    dsimp only [trD2BuilderState]
    rw [hFget]
    unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.evalFaceSpec302; dsimp only [trFSpecKey302]
    have hGL : ∀ (acc : Rat × Rat × Rat),
        (st.fList.getD fi default).gl.foldl (fun (a, b, c) (sl, gi, cf) =>
          let d := cf * mkRat ((gamMeta.map trGamMeta302).getD gi default).gInt cert.hd.den.toNat
          if sl == 0 then (a + d, b, c) else if sl == 1 then (a, b + d, c) else (a, b, c + d)) acc =
        (st.fList.getD fi default).gl.foldl (fun (a, b, c) (sl, gi, cf) =>
          let d := cf * mkRat (gamMeta.getD gi default).gInt cert.hd.den.toNat
          if sl == 0 then (a + d, b, c) else if sl == 1 then (a, b + d, c) else (a, b, c + d)) acc := by
      intro acc; rw [← Array.foldl_toList, ← Array.foldl_toList]
      induction (st.fList.getD fi default).gl.toList generalizing acc with
      | nil => rfl
      | cons x _ ihg =>
        rcases x with ⟨sl, gi, cf⟩; rw [List.foldl_cons, List.foldl_cons]; dsimp only
        rw [show ((gamMeta.map trGamMeta302).getD gi default).gInt = (gamMeta.getD gi default).gInt by rw [hGget]; rfl]
        exact ihg _
    simp only [hEC, hGL]
    rw [show ∀ a0 b0 c0 a1 b1 c1 a2 b2 c2, DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.normFaceRat302 a0 b0 c0 a1 b1 c1 a2 b2 c2 =
      let r := NativeKernel.VoronoiK3B.normFaceRat302 a0 b0 c0 a1 b1 c1 a2 b2 c2; (trFaceKey r.1, r.2) from fun _ _ _ _ _ _ _ _ _ => rfl]
    dsimp only [nkFaceStep]
    generalize NativeKernel.VoronoiK3B.normFaceRat302 _ _ _ _ _ _ _ _ _ = nfr
    rcases nfr with ⟨fk, cRat⟩; dsimp only
    rw [nk_getOrEvalFace_eq hSound mc]
    cases mc.getOrEvalFace fk (S / 50000) with
    | none => simp only [Option.map, bind, Option.bind]
    | some pr =>
      rcases pr with ⟨hVal, m'⟩
      dsimp only [Option.map, bind, Option.bind]
      rw [hInsNN, nk_upperPiRat_eq]

private theorem p_evalUsedBnds_eq (hSound : VoronoiK2SectorSound)
    (cert : NativeKernel.VoronoiK3B.K302FullCert) (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (nkM : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map Nat Nat)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (mFrac : Rat)
    (usedB : NativeKernel.VoronoiK2.K2Map Nat Unit) (m : NativeKernel.VoronoiK2.K2Memo)
    (L_t : Int) (pA lxA leA f1A f2A ilxA ileA ilamA : Array Int) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.evalUsedBnds302 (toOnlineK2Oracle hSound) (trD2BuilderState st) (trNKMaps nkM)
      ⟨L_t, pA, lxA, leA, f1A, f2A, ilxA, ileA, ilamA⟩ (gamMeta.map trGamMeta302)
      cert.hd.uNum cert.hd.uDen cert.hd.den.toNat mFrac (S / 50000) (S / 1000)
      (mapK2Map id id usedB) (trK2Memo m) =
    (usedB.buckets.foldlM (nkBndStep cert st nkM gamMeta mFrac L_t pA lxA leA f1A f2A)
      (NativeKernel.VoronoiK2.K2Map.empty 256, NativeKernel.VoronoiK2.K2Map.empty 64, #[], #[], m)).map (fun (x : NativeKernel.VoronoiK2.K2Map Nat Nat × NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int × Array Int × NativeKernel.VoronoiK2.K2Memo) => (mapK2Map id id x.1, mapK2Map id id x.2.1, x.2.2.1, x.2.2.2.1, trK2Memo x.2.2.2.2)) := by
  have hInsNN : ∀ (mm : NativeKernel.VoronoiK2.K2Map Nat Nat) (k v : Nat),
      (mapK2Map id id mm).insert k v = mapK2Map id id (mm.insert k v) :=
    fun mm k v => p_mapK2Map_insert id id p_nat_hash p_nat_beq mm k v
  have hfV : ∀ v, (mapK2Map trV302 id nkM.1).find? (trV302 v) = nkM.1.find? v :=
    fun v => by simpa [Option.map_id] using p_mapK2Map_find? trV302 id p_trV302_hash p_trV302_beq nkM.1 v
  have hfP : ∀ v, (mapK2Map trV302 id nkM.2.2.1).find? (trV302 v) = nkM.2.2.1.find? v :=
    fun v => by simpa [Option.map_id] using p_mapK2Map_find? trV302 id p_trV302_hash p_trV302_beq nkM.2.2.1 v
  have hfE : ∀ e, (mapK2Map trE302 id nkM.2.1).find? (trE302 e) = nkM.2.1.find? e :=
    fun e => by simpa [Option.map_id] using p_mapK2Map_find? trE302 id p_trE302_hash p_trE302_beq nkM.2.1 e
  have hBget : ∀ bi, (st.bList.map trBSpecKey302).getD bi default = trBSpecKey302 (st.bList.getD bi default) :=
    fun bi => by rw [show (default : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.BSpecKey302) = trBSpecKey302 default from rfl]; exact p_array_map_getD _ _ _ _
  have hGget : ∀ gi, (gamMeta.map trGamMeta302).getD gi default = trGamMeta302 (gamMeta.getD gi default) :=
    fun gi => by rw [show (default : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.GamMeta302) = trGamMeta302 default from rfl]; exact p_array_map_getD _ _ _ _
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.evalUsedBnds302
  simp only [p_mapK2Map_id_eq, ← Array.foldlM_toList]
  rw [← p_mapK2Map_empty id id, ← p_mapK2Map_empty id id]
  refine p_foldlM_option_map _ _ (fun x => (mapK2Map id id x.1, mapK2Map id id x.2.1, x.2.2.1, x.2.2.2.1, trK2Memo x.2.2.2.2)) usedB.buckets.toList (NativeKernel.VoronoiK2.K2Map.empty 256, NativeKernel.VoronoiK2.K2Map.empty 64, #[], #[], m) ?_
  intro ⟨bOR, bCR, bOB, bCB, mc⟩ ent
  cases ent with
  | none => rfl
  | some p =>
    rcases p with ⟨bId, _⟩
    simp only [show (trD2BuilderState st).bList.getD bId default = trBSpecKey302 (st.bList.getD bId default) from hBget bId]
    unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.evalBndSpecAndConstM302; dsimp only [trNKMaps, trBSpecKey302]
    simp only [hfP, hfV, hfE, show ∀ (xs : Array (Nat × Rat)),
        xs.foldl (fun a (gi, cf) => a + cf * mkRat ((gamMeta.map trGamMeta302).getD gi default).gInt cert.hd.den.toNat) (mkRat 0 1) =
        xs.foldl (fun a (gi, cf) => a + cf * mkRat (gamMeta.getD gi default).gInt cert.hd.den.toNat) (mkRat 0 1) from
      fun xs => by congr 1; funext a x; rcases x with ⟨_, _⟩; dsimp only; rw [hGget]; rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.ratMin = NativeKernel.VoronoiK2.ratMin from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.ceilRatS64 = NativeKernel.VoronoiK3B.ceilRatS64 from rfl]
    dsimp only [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bndSpecOfRatKey]
    dsimp only [nkBndStep]
    rw [show ∀ a b c d e f g h i j, (⟨a, b, c, d, e, f, g, h, i, j⟩ : BndKeyRat) = trBndKeyRat ⟨a, b, c, d, e, f, g, h, i, j⟩ from fun _ _ _ _ _ _ _ _ _ _ => rfl,
        nk_getOrEvalBndRat_eq hSound mc]
    cases mc.getOrEvalBndRat _ _ _ _ _ with
    | none => simp only [Option.map, bind, Option.bind]
    | some pr =>
      rcases pr with ⟨_, m'⟩; dsimp only [Option.map, bind, Option.bind]; rw [nk_upperPiRat_eq]
      cases (st.bList.getD bId default).isCut <;> simp only [↓reduceIte, Bool.false_eq_true, hInsNN]

private theorem p_processTid_eq (hSound : VoronoiK2SectorSound)
    (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (builtAll : Array NativeKernel.VoronoiK3B.D2BuiltBkt) (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (nkM : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map Nat Nat)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (bktGams : Array (List Nat)) (mFrac : Rat)
    (locIds : List Nat) (te : NativeKernel.VoronoiK3B.K302FullTE) (memo : NativeKernel.VoronoiK2.K2Memo) :
    (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302ProcessTid (toOnlineK2Oracle hSound) (trK302FullCert cert)
      (builtAll.map trD2BuiltBkt) (trD2BuilderState st) (trNKMaps nkM) (gamMeta.map trGamMeta302) bktGams
      mFrac (S / 50000) (S / 1000) locIds (trK302FullTE te) (trK2Memo memo)).map (·.2) =
    (nkProcessTid cert builtAll st nkM gamMeta bktGams mFrac locIds te memo).map trK2Memo := by
  have hInsN : ∀ (m : NativeKernel.VoronoiK2.K2Map Nat Unit) (x : Nat), (mapK2Map id id m).insert x () = mapK2Map id id (m.insert x ()) :=
    fun m x => p_mapK2Map_insert id id p_nat_hash p_nat_beq m x ()
  have hfV : ∀ v, (mapK2Map trV302 id nkM.1).find? (trV302 v) = nkM.1.find? v := fun v => by simpa [Option.map_id] using p_mapK2Map_find? trV302 id p_trV302_hash p_trV302_beq nkM.1 v
  have hfI : ∀ ei, (mapK2Map id id nkM.2.2.2).find? ei = nkM.2.2.2.find? ei := fun ei => by simpa [Option.map_id] using p_mapK2Map_find? id id p_nat_hash p_nat_beq nkM.2.2.2 ei
  have hGget : ∀ gi, (gamMeta.map trGamMeta302).getD gi default = trGamMeta302 (gamMeta.getD gi default) :=
    fun gi => by rw [show (default : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.GamMeta302) = trGamMeta302 default from rfl]; exact p_array_map_getD _ _ _ _
  have hBBget : ∀ lid, (builtAll.map trD2BuiltBkt).getD lid default = trD2BuiltBkt (builtAll.getD lid default) := fun lid => by
    have hdef : trD2BuiltBkt (default : NativeKernel.VoronoiK3B.D2BuiltBkt) =
        (default : D2BuiltBkt) := by
      simp [trD2BuiltBkt, trD2Bucket, trV302, default, Inhabited.default,
        NativeKernel.VoronoiK3B.instInhabitedD2BuiltBkt.default,
        NativeKernel.VoronoiK3B.instInhabitedD2Bucket.default,
        NativeKernel.VoronoiK3B.instInhabitedV302.default,
        DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.instInhabitedV302.default,
        instInhabitedBool.default]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [← hdef]; exact p_array_map_getD trD2BuiltBkt builtAll lid default
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302ProcessTid nkProcessTid
  dsimp only [trK302FullCert, trK302FullHdr, trK302FullTE]
  cases locIds.isEmpty with
  | true => rfl
  | false =>
    rw [show (cert.mothers.map trK302FullMother).getD te.mid default = trK302FullMother (cert.mothers.getD te.mid default) by
      rw [show (default : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.K302FullMother) = trK302FullMother default from rfl]; exact p_array_map_getD _ _ _ _]
    dsimp only [trK302FullMother]
    simp only [← p_applySparseDelta_eq]
    simp only [bind, Option.bind]
    repeat (cases NativeKernel.VoronoiK3.applySparseDelta _ _ <;> [rfl; dsimp only])
    rename_i pA lxA leA f1A f2A ilxA ileA ilamA
    rw [nk_allArray_eq]
    cases DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray _ _ <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    all_goals try rfl
    have hColl : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.collectUsedTid302 (builtAll.map trD2BuiltBkt) locIds =
        (mapK2Map id id (nkCollectUsedTid builtAll locIds).1, mapK2Map id id (nkCollectUsedTid builtAll locIds).2) := by
      have hCs : ∀ (cs : Array NativeKernel.VoronoiK3B.D2CutOption) mx my,
          (cs.map trD2CutOption).foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ())) (mapK2Map id id mx, mapK2Map id id my) =
          (mapK2Map id id (cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ())) (mx, my)).1,
           mapK2Map id id (cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ())) (mx, my)).2) := fun cs mx my => by
        rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
        induction cs.toList generalizing mx my with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.foldl_cons, trD2CutOption, hInsN]; exact ih _ _
      have hTrs : ∀ (trs : Array NativeKernel.VoronoiK3B.D2RawTrans) mf mb,
          (trs.map trD2RawTrans).foldl (fun (a : K2Map Nat Unit × K2Map Nat Unit) (tr : D2RawTrans) =>
            tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
              (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2)) (mapK2Map id id mf, mapK2Map id id mb) =
          let r := trs.foldl (fun (a : NativeKernel.VoronoiK2.K2Map Nat Unit × NativeKernel.VoronoiK2.K2Map Nat Unit) (tr : NativeKernel.VoronoiK3B.D2RawTrans) =>
            tr.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
              (tr.fs.foldl (fun m fi => m.insert fi ()) a.1, tr.bs.foldl (fun m bi => m.insert bi ()) a.2)) (mf, mb)
          (mapK2Map id id r.1, mapK2Map id id r.2) := fun trs mf mb => by
        rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
        induction trs.toList generalizing mf mb with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.foldl_cons, trD2RawTrans, p_insert_nat_unit_foldl, hCs]; exact ih _ _
      have hFans : ∀ (fs : Array NativeKernel.VoronoiK3B.D2RawFan) mf mb,
          (fs.map trD2RawFan).foldl (fun (a : K2Map Nat Unit × K2Map Nat Unit) (fx : D2RawFan) =>
            fx.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
              (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2)) (mapK2Map id id mf, mapK2Map id id mb) =
          let r := fs.foldl (fun (a : NativeKernel.VoronoiK2.K2Map Nat Unit × NativeKernel.VoronoiK2.K2Map Nat Unit) (fx : NativeKernel.VoronoiK3B.D2RawFan) =>
            fx.cs.foldl (fun y co => (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
              (fx.fs.foldl (fun m fi => m.insert fi ()) a.1, fx.bs.foldl (fun m bi => m.insert bi ()) a.2)) (mf, mb)
          (mapK2Map id id r.1, mapK2Map id id r.2) := fun fs mf mb => by
        rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
        induction fs.toList generalizing mf mb with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.foldl_cons, trD2RawFan, p_insert_nat_unit_foldl, hCs]; exact ih _ _
      unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.collectUsedTid302 nkCollectUsedTid
      rw [← p_mapK2Map_empty id id, ← p_mapK2Map_empty id id]
      generalize NativeKernel.VoronoiK2.K2Map.empty 512 = mf0; generalize NativeKernel.VoronoiK2.K2Map.empty 256 = mb0
      induction locIds generalizing mf0 mb0 with
      | nil => rfl
      | cons lid _ ih =>
        rw [List.foldl_cons, List.foldl_cons]
        dsimp +zetaHave only
        rw [hBBget,
            show (trD2BuiltBkt (builtAll.getD lid default)).fSddX = (builtAll.getD lid default).fSddX from rfl,
            show (trD2BuiltBkt (builtAll.getD lid default)).fSddY = (builtAll.getD lid default).fSddY from rfl,
            hInsN, hInsN,
            show (trD2BuiltBkt (builtAll.getD lid default)).sec0Trans = (builtAll.getD lid default).sec0Trans.map trD2RawTrans from rfl,
            show (trD2BuiltBkt (builtAll.getD lid default)).sec1Trans = (builtAll.getD lid default).sec1Trans.map trD2RawTrans from rfl,
            show (trD2BuiltBkt (builtAll.getD lid default)).fansX = (builtAll.getD lid default).fansX.map trD2RawFan from rfl,
            show (trD2BuiltBkt (builtAll.getD lid default)).fansY = (builtAll.getD lid default).fansY.map trD2RawFan from rfl,
            hTrs, hTrs, hFans, hFans]
        exact ih _ _
    rw [hColl]; dsimp only
    have hBindMap : ∀ {α₁ α₂ β₁ β₂ γ : Type} (g : α₁ → α₂) (h₁ : β₁ → γ) (h₂ : β₂ → γ)
        (o : Option α₁) (k₁ : α₂ → Option β₁) (k₂ : α₁ → Option β₂),
        (∀ x, (k₁ (g x)).map h₁ = (k₂ x).map h₂) →
        (match o.map g, k₁ with | none, _ => none | some a, f => f a).map h₁ =
        (match o, k₂ with | none, _ => none | some a, f => f a).map h₂ := by
      intro _ _ _ _ _ g h₁ h₂ o k₁ k₂ hk; cases o with | none => rfl | some x => exact hk x
    rw [p_evalUsedFaces_eq hSound cert st nkM gamMeta]
    refine hBindMap _ _ _ _ _ _ fun (triF : NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int × NativeKernel.VoronoiK2.K2Memo) => ?_
    rcases triF with ⟨fR, fB, m1⟩
    rw [p_evalUsedBnds_eq hSound cert st nkM gamMeta mFrac]
    refine hBindMap _ _ _ _ _ _ fun (qB : NativeKernel.VoronoiK2.K2Map Nat Nat × NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int × Array Int × NativeKernel.VoronoiK2.K2Memo) => ?_
    rcases qB with ⟨bOR, bCR, bOB, bCB, m2⟩
    have hAllDP : locIds.all (fun lid =>
          let bb := (builtAll.map trD2BuiltBkt).getD lid default
          if bb.joins.isEmpty then true else
            DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkD2BucketDPArr
              (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mkTidD2Cert302 (trK302FullCert cert) (trK302FullMother (cert.mothers.getD te.mid default)) fB bOB bCB)
              (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mkCheckedBucketDP302 (trNKMaps nkM)
                ⟨(cert.mothers.getD te.mid default).L + te.dL, pA, lxA, leA, f1A, f2A, ilxA, ileA, ilamA⟩
                (gamMeta.map trGamMeta302) bktGams
                cert.hd.den.toNat (mFrac * mFrac) (mapK2Map id id fR) (mapK2Map id id bOR) (mapK2Map id id bCR) bb)) =
        locIds.all (fun lid =>
          let bb := builtAll.getD lid default
          let d2Cert : NativeKernel.VoronoiK3B.D2BundleCert := {
            nTarget := cert.hd.nTarget, B := cert.hd.B, K := cert.hd.K, den := cert.hd.den, eqDen := cert.hd.eqDen
            gMaxCore := cert.hd.gmc, gMaxTip := cert.hd.gmt, gMinMax := cert.hd.gmm
            allowC4 := cert.hd.ac4, allowC6 := cert.hd.ac6, e1Flag := cert.hd.e1f != 0, flags := cert.hd.flags
            exclBkts := cert.exclBkts, eq8Rows := cert.eq8Rows, gamEntries := cert.gamEntries
            motherTables := #[(cert.mothers.getD te.mid default).p], tableEntries := #[⟨0, []⟩]
            faceBounds := fB, bndOrdBounds := bOB, bndCutBounds := bCB, bucketDPs := #[] }
          let rmF (fi : Nat) := (fR.find? fi).getD 0
          let rmBO (bi : Nat) := (bOR.find? bi).getD 0
          let rmBC (bi : Nat) := (bCR.find? bi).getD 0
          let bktDP : NativeKernel.VoronoiK3B.D2BucketDP := {
            bucket := bb.bkt, eTot := bb.eTot, portGe3 := bb.portGe3, tableEntryId := 0
            baseFaceIdxs := #[rmF bb.fSddX, rmF bb.fSddY]
            basePiAngleNum := -2 * (pA.getD ((nkM.1.find? bb.svX).getD 0) 0 + pA.getD ((nkM.1.find? bb.svY).getD 0) 0 +
              pA.getD ((nkM.1.find? bb.d0).getD 0) 0 + pA.getD ((nkM.1.find? bb.d1).getD 0) 0 + ((cert.mothers.getD te.mid default).L + te.dL))
            baseB0Raw := NativeKernel.VoronoiK3B.ceilRatS64 ((bktGams.getD bb.bi []).foldl (fun a gi =>
              a + mkRat (-4) 1 * (mFrac * mFrac) * (gamMeta.getD gi default).B0k * mkRat (gamMeta.getD gi default).gInt cert.hd.den.toNat) (mkRat 0 1))
            baseFlux := #[0]
            sec0Nodes := bb.sec0Nodes.map fun nd => ⟨nd.eCur, nd.h3, #[0]⟩
            sec0Trans := bb.sec0Trans.map fun tr =>
              { src := tr.src, dst := tr.dst, blockKind := tr.bk
                faceIdxs := tr.fs.map rmF, bndIdxs := tr.bs.map rmBO
                cutOpts := tr.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩
                piAngleNum := tr.ies.foldl (fun a ei => a + ilamA.getD ((nkM.2.2.2.find? ei).getD 0) 0) 0 +
                  tr.svsP.foldl (fun a sv => a - 2 * pA.getD ((nkM.1.find? sv).getD 0) 0) 0
                fluxDelta := #[0] }
            sec1Nodes := bb.sec1Nodes.map fun nd => ⟨nd.eCur, nd.h3, #[0]⟩
            sec1Trans := bb.sec1Trans.map fun tr =>
              { src := tr.src, dst := tr.dst, blockKind := tr.bk
                faceIdxs := tr.fs.map rmF, bndIdxs := tr.bs.map rmBO
                cutOpts := tr.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩
                piAngleNum := tr.ies.foldl (fun a ei => a + ilamA.getD ((nkM.2.2.2.find? ei).getD 0) 0) 0 +
                  tr.svsP.foldl (fun a sv => a - 2 * pA.getD ((nkM.1.find? sv).getD 0) 0) 0
                fluxDelta := #[0] }
            fansX := if bb.joins.isEmpty then #[] else bb.fansX.map fun fx =>
              { faceIdxs := fx.fs.map rmF, bndIdxs := fx.bs.map rmBO
                cutOpts := fx.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩
                fluxDelta := #[0] }
            fansY := if bb.joins.isEmpty then #[] else bb.fansY.map fun fy =>
              { faceIdxs := fy.fs.map rmF, bndIdxs := fy.bs.map rmBO
                cutOpts := fy.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩
                fluxDelta := #[0] }
            joins := bb.joins }
          bb.joins.isEmpty || NativeKernel.VoronoiK3B.checkD2BucketDP d2Cert bktDP) := by
      congr 1; funext lid; dsimp only; rw [hBBget]
      rw [show (trD2BuiltBkt (builtAll.getD lid default)).joins.isEmpty = (builtAll.getD lid default).joins.isEmpty by simp [trD2BuiltBkt, Array.isEmpty]]
      cases hJ : (builtAll.getD lid default).joins.isEmpty with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]; rw [nk_checkD2BucketDP_eq]; congr 1
        · unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mkTidD2Cert302 DiskCovering.N30.Lower.Residual.Bridges.NativeSectorDP.trD2BundleCert trK302FullCert trK302FullHdr trK302FullMother
          simp [DiskCovering.N30.Lower.Residual.Bridges.NativeSectorDP.trD2TableEntry]
        unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mkCheckedBucketDP302; dsimp only [trD2BucketDP, trD2BuiltBkt, trNKMaps]
        simp only [hfV, hfI,
          show (Array.map DiskCovering.N30.Lower.Residual.Bridges.NativeSectorDP.trD2JoinSpec (builtAll.getD lid default).joins).isEmpty = false by
            simp only [Array.isEmpty, Array.size_map]; exact hJ,
          Bool.false_eq_true, ↓reduceIte,
          show ∀ fi, ((mapK2Map id id fR).find? fi).getD 0 = (fR.find? fi).getD 0 from fun fi => by rw [show (mapK2Map id id fR).find? fi = fR.find? fi by simpa [Option.map_id] using p_mapK2Map_find? id id p_nat_hash p_nat_beq fR fi],
          show ∀ bi, ((mapK2Map id id bOR).find? bi).getD 0 = (bOR.find? bi).getD 0 from fun bi => by rw [show (mapK2Map id id bOR).find? bi = bOR.find? bi by simpa [Option.map_id] using p_mapK2Map_find? id id p_nat_hash p_nat_beq bOR bi],
          show ∀ bi, ((mapK2Map id id bCR).find? bi).getD 0 = (bCR.find? bi).getD 0 from fun bi => by rw [show (mapK2Map id id bCR).find? bi = bCR.find? bi by simpa [Option.map_id] using p_mapK2Map_find? id id p_nat_hash p_nat_beq bCR bi],
          show ∀ (svs : Array NativeKernel.VoronoiK3B.V302),
            (svs.map trV302).foldl (fun a sv => a - 2 * pA.getD (((mapK2Map trV302 id nkM.1).find? sv).getD 0) 0) 0 =
            svs.foldl (fun a sv => a - 2 * pA.getD ((nkM.1.find? sv).getD 0) 0) 0 from fun svs => by
            rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]; congr 1; funext a sv; rw [hfV],
          show (bktGams.getD (builtAll.getD lid default).bi []).foldl (fun a gi => a + mkRat (-4) 1 * (mFrac * mFrac) * ((gamMeta.map trGamMeta302).getD gi default).B0k * mkRat ((gamMeta.map trGamMeta302).getD gi default).gInt cert.hd.den.toNat) (mkRat 0 1) =
            (bktGams.getD (builtAll.getD lid default).bi []).foldl (fun a gi => a + mkRat (-4) 1 * (mFrac * mFrac) * (gamMeta.getD gi default).B0k * mkRat (gamMeta.getD gi default).gInt cert.hd.den.toNat) (mkRat 0 1) by congr 1; funext a gi; rw [hGget]; rfl,
          show DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.ceilRatS64 = NativeKernel.VoronoiK3B.ceilRatS64 from rfl,
          Array.map_map, Function.comp_def, trD2NdKey2, trD2NodeFlux, trD2RawTrans, trD2RawFan, trD2CutOption, trD2SectorTrans, trD2EndpointFan]
    dsimp only [trK302FullCert, trK302FullHdr, trK302FullMother] at hAllDP
    have hIfAll : ∀ {b₁ b₂ : Bool} {i₁ : Decidable ((!b₁) = true)} {i₂ : Decidable ((!b₂) = true)}
        {x : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.TidChecked302} {m₁ : K2Memo302} {m₂ : NativeKernel.VoronoiK2.K2Memo},
        b₁ = b₂ → m₁ = trK2Memo m₂ →
        (@ite (Option (Option DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.TidChecked302 × K2Memo302)) ((!b₁) = true) i₁ none (some (some x, m₁))).map (·.2) =
        (@ite (Option NativeKernel.VoronoiK2.K2Memo) ((!b₂) = true) i₂ none (some m₂)).map trK2Memo := by
      intro _ _ i₁ i₂ _ _ _ hb hm; subst hb; subst hm
      cases i₁ with
      | isFalse h1 => cases i₂ with | isFalse _ => rfl | isTrue h2 => exact absurd h2 h1
      | isTrue h1 => cases i₂ with | isFalse h2 => exact absurd h1 h2 | isTrue _ => rfl
    exact hIfAll hAllDP rfl

private theorem p_forIn_yield_opt_eq_foldlM {α β : Type} (xs : List α) (f : β → α → Option β) (init : β) :
    (ForInStep.value <$> xs.foldlM (fun b a =>
      match b with
      | ForInStep.yield s => ForInStep.yield <$> f s a
      | ForInStep.done s => pure (ForInStep.done s)) (ForInStep.yield init)) =
    xs.foldlM f init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldlM_cons]
    cases f init x with
    | none => rfl
    | some s' => exact ih s'

private theorem p_forIn_list_opt_eq_foldlM {α β : Type} (xs : List α) (f : β → α → Option β) (init : β) :
    forIn (m := Option) xs init (fun a s => ForInStep.yield <$> f s a) = xs.foldlM f init := by
  rw [List.forIn_eq_foldlM]
  exact p_forIn_yield_opt_eq_foldlM xs f init

private theorem p_forIn_array_opt_eq_foldlM {α β : Type} (arr : Array α) (f : β → α → Option β) (init : β) :
    forIn (m := Option) arr init (fun a s => ForInStep.yield <$> f s a) = arr.foldlM f init := by
  rw [← Array.forIn_toList, ← Array.foldlM_toList]
  exact p_forIn_list_opt_eq_foldlM arr.toList f init

private theorem p_forIn_pure_opt_eq_foldl {α β : Type} (xs : List α) (f : β → α → β) (init : β) :
    forIn (m := Option) xs init (fun a s => pure (ForInStep.yield (f s a))) = some (xs.foldl f init) := by
  rw [show (fun a s => pure (ForInStep.yield (f s a))) =
    (fun a s => ForInStep.yield <$> some (f s a)) from rfl]
  rw [p_forIn_list_opt_eq_foldlM]
  induction xs generalizing init with
  | nil => rfl
  | cons x _ ih => simp only [List.foldlM_cons, List.foldl_cons, bind, Option.bind]; exact ih _

private theorem p_forIn_array_pure_opt {α β : Type} (arr : Array α) (f : β → α → β) (init : β) :
    forIn (m := Option) arr init (fun a s => pure (ForInStep.yield (f s a))) = some (arr.foldl f init) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact p_forIn_pure_opt_eq_foldl arr.toList f init

private theorem p_forIn_guard_all_eq {α : Type} (xs : List α) (p : α → Bool) :
    forIn (m := Option) xs (PUnit.unit : PUnit.{1}) (fun a _ => if !p a then none else pure (ForInStep.yield PUnit.unit)) =
    if !xs.all p then none else some (PUnit.unit : PUnit.{1}) := by
  rw [show (fun a (_ : PUnit.{1}) => if !p a then none else pure (ForInStep.yield (PUnit.unit : PUnit.{1}))) =
    (fun a s => ForInStep.yield <$> (if !p a then none else some s)) by
      funext a _; cases p a <;> rfl]
  refine (p_forIn_list_opt_eq_foldlM xs (fun (s : PUnit.{1}) a => if !p a then none else some s) PUnit.unit).trans ?_
  induction xs with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldlM_cons, List.all_cons]
    by_cases hpx : p x = true
    · simp only [hpx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, bind, Option.bind]
      exact ih
    · simp [hpx]

private theorem p_forIn_collect_eq (builtAll : Array NativeKernel.VoronoiK3B.D2BuiltBkt) (locIds : List Nat) :
    (forIn (m := Option) locIds
      ((NativeKernel.VoronoiK2.K2Map.empty 512, NativeKernel.VoronoiK2.K2Map.empty 256) :
        NativeKernel.VoronoiK2.K2Map Nat Unit × NativeKernel.VoronoiK2.K2Map Nat Unit)
      (fun lid r => do
        let bb := builtAll.getD lid default
        let uf0 := r.1.insert bb.fSddX () |>.insert bb.fSddY ()
        let r1 ← forIn (m := Option) bb.sec0Trans (uf0, r.2) fun tr r => do
          let uf ← forIn (m := Option) tr.fs r.1 fun fi m => pure (ForInStep.yield (m.insert fi ()))
          let ub ← forIn (m := Option) tr.bs r.2 fun bi m => pure (ForInStep.yield (m.insert bi ()))
          let rc ← forIn (m := Option) tr.cs (uf, ub) fun co y => pure (ForInStep.yield (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
          pure (ForInStep.yield rc)
        let r2 ← forIn (m := Option) bb.sec1Trans r1 fun tr r => do
          let uf ← forIn (m := Option) tr.fs r.1 fun fi m => pure (ForInStep.yield (m.insert fi ()))
          let ub ← forIn (m := Option) tr.bs r.2 fun bi m => pure (ForInStep.yield (m.insert bi ()))
          let rc ← forIn (m := Option) tr.cs (uf, ub) fun co y => pure (ForInStep.yield (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
          pure (ForInStep.yield rc)
        let r3 ← forIn (m := Option) bb.fansX r2 fun fx r => do
          let uf ← forIn (m := Option) fx.fs r.1 fun fi m => pure (ForInStep.yield (m.insert fi ()))
          let ub ← forIn (m := Option) fx.bs r.2 fun bi m => pure (ForInStep.yield (m.insert bi ()))
          let rc ← forIn (m := Option) fx.cs (uf, ub) fun co y => pure (ForInStep.yield (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
          pure (ForInStep.yield rc)
        let r4 ← forIn (m := Option) bb.fansY r3 fun fy r => do
          let uf ← forIn (m := Option) fy.fs r.1 fun fi m => pure (ForInStep.yield (m.insert fi ()))
          let ub ← forIn (m := Option) fy.bs r.2 fun bi m => pure (ForInStep.yield (m.insert bi ()))
          let rc ← forIn (m := Option) fy.cs (uf, ub) fun co y => pure (ForInStep.yield (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
          pure (ForInStep.yield rc)
        pure (ForInStep.yield r4))) =
    some (nkCollectUsedTid builtAll locIds) := by
  simp only [p_forIn_array_pure_opt, bind, Option.bind]
  unfold nkCollectUsedTid
  exact p_forIn_pure_opt_eq_foldl locIds _ _

private def nkFaceStepSwap (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (nkM : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map Nat Nat)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302)
    (pA lxA leA ilxA ileA ilamA : Array Int)
    (ent : Option (Nat × Unit))
    (s : NativeKernel.VoronoiK2.K2Memo × NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int) :
    Option (ForInStep (NativeKernel.VoronoiK2.K2Memo × NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int)) :=
  (nkFaceStep cert st nkM gamMeta pA lxA leA ilxA ileA ilamA (s.2.1, s.2.2, s.1) ent).map
    (fun t => ForInStep.yield (t.2.2, t.1, t.2.1))

private def nkBndStepSwap (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (nkM : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map Nat Nat)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (mFrac : Rat)
    (L_t : Int) (pA lxA leA f1A f2A : Array Int)
    (ent : Option (Nat × Unit))
    (s : NativeKernel.VoronoiK2.K2Memo × NativeKernel.VoronoiK2.K2Map Nat Nat × NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int × Array Int) :
    Option (ForInStep (NativeKernel.VoronoiK2.K2Memo × NativeKernel.VoronoiK2.K2Map Nat Nat × NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int × Array Int)) :=
  (nkBndStep cert st nkM gamMeta mFrac L_t pA lxA leA f1A f2A (s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2, s.1) ent).map
    (fun t => ForInStep.yield (t.2.2.2.2, t.1, t.2.1, t.2.2.1, t.2.2.2.1))

private theorem p_faceLoop_swap_eq (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (nkM : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map Nat Nat)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302)
    (pA lxA leA ilxA ileA ilamA : Array Int)
    (arr : Array (Option (Nat × Unit)))
    (m0 : NativeKernel.VoronoiK2.K2Memo) (r0 : NativeKernel.VoronoiK2.K2Map Nat Nat) (fb0 : Array Int) :
    forIn (m := Option) arr (m0, r0, fb0) (nkFaceStepSwap cert st nkM gamMeta pA lxA leA ilxA ileA ilamA) =
    (arr.foldlM (nkFaceStep cert st nkM gamMeta pA lxA leA ilxA ileA ilamA) (r0, fb0, m0)).map
      (fun s => (s.2.2, s.1, s.2.1)) := by
  rw [← Array.forIn_toList, ← Array.foldlM_toList, List.forIn_eq_foldlM]
  set xs := arr.toList
  have hAux : ∀ (xs : List (Option (Nat × Unit))) m r fb,
      (ForInStep.value <$> xs.foldlM (m := Option) (fun b ent =>
        match b with
        | ForInStep.yield s => nkFaceStepSwap cert st nkM gamMeta pA lxA leA ilxA ileA ilamA ent s
        | ForInStep.done s => pure (ForInStep.done s)) (ForInStep.yield (m, r, fb))) =
      (xs.foldlM (nkFaceStep cert st nkM gamMeta pA lxA leA ilxA ileA ilamA) (r, fb, m)).map
        (fun s => (s.2.2, s.1, s.2.1)) := by
    intro xs; induction xs with
    | nil => intros; rfl
    | cons ent _ ih =>
      intro m r fb
      simp only [List.foldlM_cons, nkFaceStepSwap]
      cases nkFaceStep cert st nkM gamMeta pA lxA leA ilxA ileA ilamA (r, fb, m) ent with
      | none => rfl
      | some t => exact ih t.2.2 t.1 t.2.1
  refine Eq.mp ?_ (hAux xs m0 r0 fb0)
  congr 1; congr 1; congr 1; funext b ent; cases b <;> rfl

private theorem p_bndLoop_swap_eq (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (nkM : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat ×
           NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
           NativeKernel.VoronoiK2.K2Map Nat Nat)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (mFrac : Rat)
    (L_t : Int) (pA lxA leA f1A f2A : Array Int)
    (arr : Array (Option (Nat × Unit)))
    (m0 : NativeKernel.VoronoiK2.K2Memo)
    (ro0 rc0 : NativeKernel.VoronoiK2.K2Map Nat Nat) (bo0 bc0 : Array Int) :
    forIn (m := Option) arr (m0, ro0, rc0, bo0, bc0) (nkBndStepSwap cert st nkM gamMeta mFrac L_t pA lxA leA f1A f2A) =
    (arr.foldlM (nkBndStep cert st nkM gamMeta mFrac L_t pA lxA leA f1A f2A) (ro0, rc0, bo0, bc0, m0)).map
      (fun s => (s.2.2.2.2, s.1, s.2.1, s.2.2.1, s.2.2.2.1)) := by
  rw [← Array.forIn_toList, ← Array.foldlM_toList, List.forIn_eq_foldlM]
  set xs := arr.toList
  have hAux : ∀ (xs : List (Option (Nat × Unit))) m ro rc bo bc,
      (ForInStep.value <$> xs.foldlM (m := Option) (fun b ent =>
        match b with
        | ForInStep.yield s => nkBndStepSwap cert st nkM gamMeta mFrac L_t pA lxA leA f1A f2A ent s
        | ForInStep.done s => pure (ForInStep.done s)) (ForInStep.yield (m, ro, rc, bo, bc))) =
      (xs.foldlM (nkBndStep cert st nkM gamMeta mFrac L_t pA lxA leA f1A f2A) (ro, rc, bo, bc, m)).map
        (fun s => (s.2.2.2.2, s.1, s.2.1, s.2.2.1, s.2.2.2.1)) := by
    intro xs; induction xs with
    | nil => intros; rfl
    | cons ent _ ih =>
      intro m ro rc bo bc
      simp only [List.foldlM_cons, nkBndStepSwap]
      cases nkBndStep cert st nkM gamMeta mFrac L_t pA lxA leA f1A f2A (ro, rc, bo, bc, m) ent with
      | none => rfl
      | some t => exact ih t.2.2.2.2 t.1 t.2.1 t.2.2.1 t.2.2.2.1
  refine Eq.mp ?_ (hAux xs m0 ro0 rc0 bo0 bc0)
  congr 1; congr 1; congr 1; funext b ent; cases b <;> rfl

private theorem p_forIn_congr {α β : Type} (arr : Array α) (init : β)
    (f g : α → β → Option (ForInStep β)) (h : ∀ a s, f a s = g a s) :
    forIn (m := Option) arr init f = forIn (m := Option) arr init g := by
  have : f = g := funext fun a => funext fun s => h a s
  rw [this]

private theorem p_nkFaceStepSwap_eq_bind (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (vIdxMap : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat)
    (eIdxMap : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat)
    (pIdxMap : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat)
    (ieIdxMap : NativeKernel.VoronoiK2.K2Map Nat Nat)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302)
    (pA lxA leA ilxA ileA ilamA : Array Int)
    (ent : Option (Nat × Unit))
    (s : NativeKernel.VoronoiK2.K2Memo × NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int) :
    nkFaceStepSwap cert st (vIdxMap, eIdxMap, pIdxMap, ieIdxMap) gamMeta pA lxA leA ilxA ileA ilamA ent s =
    let memo := s.1; let fRemap := s.2.1; let faceBounds := s.2.2; let denN := cert.hd.den.toNat
    match ent with
    | some (fi, _) =>
      let fsp := st.fList.getD fi default
      let evalCorner (cn : NativeKernel.VoronoiK3B.Corner302) : Rat × Rat × Rat :=
        let p0 := mkRat (pA.getD ((vIdxMap.find? cn.v).getD 0) 0) denN
        let (lx0, le0) := match cn.ek with
          | some ek => if cn.sgn != 0 then
              let ei := (eIdxMap.find? ek).getD 0
              (mkRat (cn.sgn * lxA.getD ei 0) denN, mkRat (cn.sgn * leA.getD ei 0) denN)
            else (mkRat 0 1, mkRat 0 1)
          | none => (mkRat 0 1, mkRat 0 1)
        match cn.ie with
        | some ieOld =>
          let ii := (ieIdxMap.find? ieOld).getD 0
          let p1 := p0 - mkRat (ilamA.getD ii 0) denN
          if cn.ies != 0 then (p1, lx0 + mkRat (cn.ies * ilxA.getD ii 0) denN, le0 + mkRat (cn.ies * ileA.getD ii 0) denN)
          else (p1, lx0, le0)
        | none => (p0, lx0, le0)
      let (p0, lx0, le0) := evalCorner fsp.c0
      let (p1, lx1, le1) := evalCorner fsp.c1
      let (p2, lx2, le2) := evalCorner fsp.c2
      let (lx0', lx1', lx2') := fsp.gl.foldl (fun (a, b, c) (sl, gi, cf) =>
        let gq := mkRat (gamMeta.getD gi default).gInt denN
        let d := cf * gq
        if sl == 0 then (a + d, b, c) else if sl == 1 then (a, b + d, c) else (a, b, c + d)) (lx0, lx1, lx2)
      let (fk, cRat) := NativeKernel.VoronoiK3B.normFaceRat302 p0 lx0' le0 p1 lx1' le1 p2 lx2' le2
      Bind.bind (m := Option) (memo.getOrEvalFace fk (S / 50000)) fun q =>
        let (hVal, memo') := q
        let shiftPi := NativeKernel.VoronoiK2.upperPiRat cRat.num (Int.ofNat cRat.den)
        pure (ForInStep.yield (memo', fRemap.insert fi faceBounds.size, faceBounds.push (hVal + shiftPi)))
    | none => pure (ForInStep.yield (memo, fRemap, faceBounds)) := by
  cases ent with
  | none => rfl
  | some p =>
    cases p with | mk fi _ =>
    dsimp only [nkFaceStepSwap, nkFaceStep, nkEvalCorner]
    cases NativeKernel.VoronoiK2.K2Memo.getOrEvalFace _ _ _ with
    | none => rfl
    | some q => cases q; rfl

private theorem p_nkBndStepSwap_eq_bind (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (vIdxMap : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat)
    (eIdxMap : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat)
    (pIdxMap : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat)
    (ieIdxMap : NativeKernel.VoronoiK2.K2Map Nat Nat)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (mFrac : Rat)
    (L_t : Int) (pA lxA leA f1A f2A : Array Int)
    (ent : Option (Nat × Unit))
    (s : NativeKernel.VoronoiK2.K2Memo × NativeKernel.VoronoiK2.K2Map Nat Nat × NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int × Array Int) :
    nkBndStepSwap cert st (vIdxMap, eIdxMap, pIdxMap, ieIdxMap) gamMeta mFrac L_t pA lxA leA f1A f2A ent s =
    let memo := s.1; let bOrdRemap := s.2.1; let bCutRemap := s.2.2.1
    let bndOrdBounds := s.2.2.2.1; let bndCutBounds := s.2.2.2.2
    let denN := cert.hd.den.toNat; let L_f := mkRat L_t denN
    match ent with
    | some (bId, _) =>
      let bsp := st.bList.getD bId default
      let sumG (xs : Array (Nat × Rat)) : Rat :=
        xs.foldl (fun a (gi, cf) => a + cf * mkRat (gamMeta.getD gi default).gInt denN) (mkRat 0 1)
      let sL := sumG bsp.gL; let si := sumG bsp.gf1i; let sj := sumG bsp.gf1j
      let L_eff := L_f + sL
      let f1i := mkRat (f1A.getD ((pIdxMap.find? bsp.ou).getD 0) 0) denN + si
      let f1j := mkRat (f1A.getD ((pIdxMap.find? bsp.ov).getD 0) 0) denN + sj
      let constM := (sj - si) * mFrac
      let piF := mkRat (pA.getD ((vIdxMap.find? bsp.ou).getD 0) 0) denN
      let pjF := mkRat (pA.getD ((vIdxMap.find? bsp.ov).getD 0) 0) denN
      let ei := (eIdxMap.find? bsp.ekOO).getD 0
      let lxF := mkRat (lxA.getD ei 0) denN
      let leF := mkRat (leA.getD ei 0) denN
      let f2i := mkRat (f2A.getD ((pIdxMap.find? bsp.ou).getD 0) 0) denN
      let f2j := mkRat (f2A.getD ((pIdxMap.find? bsp.ov).getD 0) 0) denN
      let cb := NativeKernel.VoronoiK2.ratMin piF pjF
      let bk : NativeKernel.VoronoiK2.BndKeyRat := ⟨L_eff + cb, piF - cb, pjF - cb, lxF, leF, f1i, f1j, f2i, f2j, bsp.isCut⟩
      Bind.bind (m := Option) (memo.getOrEvalBndRat cert.hd.uNum cert.hd.uDen bk (S / 50000) (S / 1000)) fun q =>
        let (bVal, memo') := q
        let val := bVal + NativeKernel.VoronoiK2.upperPiRat (-cb.num) (Int.ofNat cb.den) + NativeKernel.VoronoiK3B.ceilRatS64 constM
        if bsp.isCut then pure (ForInStep.yield (memo', bOrdRemap, bCutRemap.insert bId bndCutBounds.size, bndOrdBounds, bndCutBounds.push val))
        else pure (ForInStep.yield (memo', bOrdRemap.insert bId bndOrdBounds.size, bCutRemap, bndOrdBounds.push val, bndCutBounds))
    | none => pure (ForInStep.yield (memo, bOrdRemap, bCutRemap, bndOrdBounds, bndCutBounds)) := by
  cases ent with
  | none => rfl
  | some p =>
    cases p with | mk bId _ =>
    dsimp only [nkBndStepSwap, nkBndStep]
    cases NativeKernel.VoronoiK2.K2Memo.getOrEvalBndRat _ _ _ _ _ _ with
    | none => rfl
    | some q =>
      cases q; dsimp only
      cases (st.bList.getD bId default).isCut <;> rfl

private theorem p_forIn_opt_congr {α β : Type} (arr : Array (Option α)) (init : β)
    (f g : Option α → β → Option (ForInStep β))
    (hNone : ∀ s, f none s = g none s) (hSome : ∀ a s, f (some a) s = g (some a) s) :
    forIn (m := Option) arr init f = forIn (m := Option) arr init g :=
  p_forIn_congr arr init f g fun ent s => by
    cases ent with | none => exact hNone s | some a => exact hSome a s

private theorem p_nkFaceStepSwap_some {cert : NativeKernel.VoronoiK3B.K302FullCert}
    {st : NativeKernel.VoronoiK3B.D2BuilderState}
    {vM : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat}
    {eM : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat}
    {pM : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat}
    {ieM : NativeKernel.VoronoiK2.K2Map Nat Nat}
    {gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302}
    {pA lxA leA ilxA ileA ilamA : Array Int}
    {fi : Nat} {u : Unit}
    {s : NativeKernel.VoronoiK2.K2Memo × NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int}
    {fk' : NativeKernel.VoronoiK2.FaceKey} {cRat' : Rat}
    {rhs : Option (ForInStep (NativeKernel.VoronoiK2.K2Memo × NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int))}
    (h : Bind.bind (m := Option) (s.1.getOrEvalFace fk' (S / 50000)) (fun q =>
          pure (ForInStep.yield (q.2, s.2.1.insert fi s.2.2.size,
            s.2.2.push (q.1 + NativeKernel.VoronoiK2.upperPiRat cRat'.num (Int.ofNat cRat'.den))))) = rhs)
    (hNorm :
      (let fsp := st.fList.getD fi default
       let (p0, lx0, le0) := nkEvalCorner vM eM ieM cert.hd.den.toNat pA lxA leA ilxA ileA ilamA fsp.c0
       let (p1, lx1, le1) := nkEvalCorner vM eM ieM cert.hd.den.toNat pA lxA leA ilxA ileA ilamA fsp.c1
       let (p2, lx2, le2) := nkEvalCorner vM eM ieM cert.hd.den.toNat pA lxA leA ilxA ileA ilamA fsp.c2
       let (lx0', lx1', lx2') := fsp.gl.foldl (fun (a, b, c) (sl, gi, cf) =>
         let d := cf * mkRat (gamMeta.getD gi default).gInt cert.hd.den.toNat
         if sl == 0 then (a + d, b, c) else if sl == 1 then (a, b + d, c) else (a, b, c + d)) (lx0, lx1, lx2)
       NativeKernel.VoronoiK3B.normFaceRat302 p0 lx0' le0 p1 lx1' le1 p2 lx2' le2) = (fk', cRat')) :
    nkFaceStepSwap cert st (vM, eM, pM, ieM) gamMeta pA lxA leA ilxA ileA ilamA (some (fi, u)) s = rhs := by
  rw [← h]
  dsimp only [nkFaceStepSwap, nkFaceStep]
  have h1 := congrArg Prod.fst hNorm
  have h2 := congrArg Prod.snd hNorm
  dsimp only at h1 h2
  rw [h1, h2]
  cases NativeKernel.VoronoiK2.K2Memo.getOrEvalFace _ _ _ with
  | none => rfl
  | some q => cases q; rfl

private theorem p_nkBndStepSwap_some {cert : NativeKernel.VoronoiK3B.K302FullCert}
    {st : NativeKernel.VoronoiK3B.D2BuilderState}
    {vM : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat}
    {eM : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat}
    {pM : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat}
    {ieM : NativeKernel.VoronoiK2.K2Map Nat Nat}
    {gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302} {mFrac : Rat} {L_t : Int}
    {pA lxA leA f1A f2A : Array Int}
    {bId : Nat} {u : Unit}
    {s : NativeKernel.VoronoiK2.K2Memo × NativeKernel.VoronoiK2.K2Map Nat Nat × NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int × Array Int}
    {rhs : Option (ForInStep (NativeKernel.VoronoiK2.K2Memo × NativeKernel.VoronoiK2.K2Map Nat Nat × NativeKernel.VoronoiK2.K2Map Nat Nat × Array Int × Array Int))}
    (h : (let bsp := st.bList.getD bId default
          let denN := cert.hd.den.toNat; let L_f := mkRat L_t denN
          let sumG (xs : Array (Nat × Rat)) : Rat :=
            xs.foldl (fun a (gi, cf) => a + cf * mkRat (gamMeta.getD gi default).gInt denN) (mkRat 0 1)
          let sL := sumG bsp.gL; let si := sumG bsp.gf1i; let sj := sumG bsp.gf1j
          let piF := mkRat (pA.getD ((vM.find? bsp.ou).getD 0) 0) denN
          let pjF := mkRat (pA.getD ((vM.find? bsp.ov).getD 0) 0) denN
          let ei := (eM.find? bsp.ekOO).getD 0
          let cb := NativeKernel.VoronoiK2.ratMin piF pjF
          Bind.bind (m := Option) (s.1.getOrEvalBndRat cert.hd.uNum cert.hd.uDen
            ⟨L_f + sL + cb, piF - cb, pjF - cb, mkRat (lxA.getD ei 0) denN, mkRat (leA.getD ei 0) denN,
             mkRat (f1A.getD ((pM.find? bsp.ou).getD 0) 0) denN + si,
             mkRat (f1A.getD ((pM.find? bsp.ov).getD 0) 0) denN + sj,
             mkRat (f2A.getD ((pM.find? bsp.ou).getD 0) 0) denN,
             mkRat (f2A.getD ((pM.find? bsp.ov).getD 0) 0) denN, bsp.isCut⟩ (S / 50000) (S / 1000)) fun q =>
            let val := q.1 + NativeKernel.VoronoiK2.upperPiRat (-cb.num) (Int.ofNat cb.den) + NativeKernel.VoronoiK3B.ceilRatS64 ((sj - si) * mFrac)
            if bsp.isCut then pure (ForInStep.yield (q.2, s.2.1, s.2.2.1.insert bId s.2.2.2.2.size, s.2.2.2.1, s.2.2.2.2.push val))
            else pure (ForInStep.yield (q.2, s.2.1.insert bId s.2.2.2.1.size, s.2.2.1, s.2.2.2.1.push val, s.2.2.2.2))) = rhs) :
    nkBndStepSwap cert st (vM, eM, pM, ieM) gamMeta mFrac L_t pA lxA leA f1A f2A (some (bId, u)) s = rhs := by
  rw [← h]; exact p_nkBndStepSwap_eq_bind cert st vM eM pM ieM gamMeta mFrac L_t pA lxA leA f1A f2A (some (bId, u)) s

private theorem p_tid_step_eq (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (builtAll : Array NativeKernel.VoronoiK3B.D2BuiltBkt) (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (vIdxMap : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat)
    (eIdxMap : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Nat)
    (pIdxMap : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat)
    (ieIdxMap : NativeKernel.VoronoiK2.K2Map Nat Nat)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (bktGams : Array (List Nat))
    (mFrac : Rat) (locIds : List Nat) (te : NativeKernel.VoronoiK3B.K302FullTE)
    (m : NativeKernel.VoronoiK2.K2Memo) :
    (ForInStep.yield <$> nkProcessTid cert builtAll st (vIdxMap, eIdxMap, pIdxMap, ieIdxMap) gamMeta bktGams mFrac locIds te m) =
    if locIds.isEmpty then pure (ForInStep.yield m)
    else
      let denN := cert.hd.den.toNat
      let mt := cert.mothers.getD te.mid default
      let L_t := mt.L + te.dL
      (do
        let pA ← NativeKernel.VoronoiK3.applySparseDelta mt.p te.dp
        let lxA ← NativeKernel.VoronoiK3.applySparseDelta mt.lx te.dlx
        let leA ← NativeKernel.VoronoiK3.applySparseDelta mt.le te.dle
        let f1A ← NativeKernel.VoronoiK3.applySparseDelta mt.f1 te.df1
        let f2A ← NativeKernel.VoronoiK3.applySparseDelta mt.f2 te.df2
        let ilxA ← NativeKernel.VoronoiK3.applySparseDelta mt.ilx te.dilx
        let ileA ← NativeKernel.VoronoiK3.applySparseDelta mt.ile te.dile
        let ilamA ← NativeKernel.VoronoiK3.applySparseDelta mt.ilam te.dilam
        if !NativeKernel.IntStream.allArray ilamA (0 ≤ ·) then none
        else
          let rUsed ← forIn (m := Option) locIds
            ((NativeKernel.VoronoiK2.K2Map.empty 512, NativeKernel.VoronoiK2.K2Map.empty 256) :
              NativeKernel.VoronoiK2.K2Map Nat Unit × NativeKernel.VoronoiK2.K2Map Nat Unit)
            (fun lid r => do
              let bb := builtAll.getD lid default
              let uf0 := r.1.insert bb.fSddX () |>.insert bb.fSddY ()
              let r1 ← forIn (m := Option) bb.sec0Trans (uf0, r.2) fun tr r => do
                let uf ← forIn (m := Option) tr.fs r.1 fun fi m => pure (ForInStep.yield (m.insert fi ()))
                let ub ← forIn (m := Option) tr.bs r.2 fun bi m => pure (ForInStep.yield (m.insert bi ()))
                let rc ← forIn (m := Option) tr.cs (uf, ub) fun co y => pure (ForInStep.yield (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
                pure (ForInStep.yield rc)
              let r2 ← forIn (m := Option) bb.sec1Trans r1 fun tr r => do
                let uf ← forIn (m := Option) tr.fs r.1 fun fi m => pure (ForInStep.yield (m.insert fi ()))
                let ub ← forIn (m := Option) tr.bs r.2 fun bi m => pure (ForInStep.yield (m.insert bi ()))
                let rc ← forIn (m := Option) tr.cs (uf, ub) fun co y => pure (ForInStep.yield (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
                pure (ForInStep.yield rc)
              let r3 ← forIn (m := Option) bb.fansX r2 fun fx r => do
                let uf ← forIn (m := Option) fx.fs r.1 fun fi m => pure (ForInStep.yield (m.insert fi ()))
                let ub ← forIn (m := Option) fx.bs r.2 fun bi m => pure (ForInStep.yield (m.insert bi ()))
                let rc ← forIn (m := Option) fx.cs (uf, ub) fun co y => pure (ForInStep.yield (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
                pure (ForInStep.yield rc)
              let r4 ← forIn (m := Option) bb.fansY r3 fun fy r => do
                let uf ← forIn (m := Option) fy.fs r.1 fun fi m => pure (ForInStep.yield (m.insert fi ()))
                let ub ← forIn (m := Option) fy.bs r.2 fun bi m => pure (ForInStep.yield (m.insert bi ()))
                let rc ← forIn (m := Option) fy.cs (uf, ub) fun co y => pure (ForInStep.yield (y.1.insert co.cutFaceIdx (), y.2.insert co.cutBndIdx ()))
                pure (ForInStep.yield rc)
              pure (ForInStep.yield r4))
          let (memo1, fRemap, faceBounds) ← forIn (m := Option) rUsed.1.buckets
            (m, NativeKernel.VoronoiK2.K2Map.empty 512, #[])
            (nkFaceStepSwap cert st (vIdxMap, eIdxMap, pIdxMap, ieIdxMap) gamMeta pA lxA leA ilxA ileA ilamA)
          let (memo2, bOrdRemap, bCutRemap, bndOrdBounds, bndCutBounds) ← forIn (m := Option) rUsed.2.buckets
            (memo1, NativeKernel.VoronoiK2.K2Map.empty 256, NativeKernel.VoronoiK2.K2Map.empty 64, #[], #[])
            (nkBndStepSwap cert st (vIdxMap, eIdxMap, pIdxMap, ieIdxMap) gamMeta mFrac L_t pA lxA leA f1A f2A)
          let d2Cert : NativeKernel.VoronoiK3B.D2BundleCert := {
            nTarget := cert.hd.nTarget, B := cert.hd.B, K := cert.hd.K, den := cert.hd.den, eqDen := cert.hd.eqDen
            gMaxCore := cert.hd.gmc, gMaxTip := cert.hd.gmt, gMinMax := cert.hd.gmm
            allowC4 := cert.hd.ac4, allowC6 := cert.hd.ac6, e1Flag := cert.hd.e1f != 0, flags := cert.hd.flags
            exclBkts := cert.exclBkts, eq8Rows := cert.eq8Rows, gamEntries := cert.gamEntries
            motherTables := #[mt.p], tableEntries := #[⟨0, []⟩]
            faceBounds, bndOrdBounds, bndCutBounds, bucketDPs := #[] }
          let rmF (fi : Nat) := (fRemap.find? fi).getD 0
          let rmBO (bi : Nat) := (bOrdRemap.find? bi).getD 0
          let rmBC (bi : Nat) := (bCutRemap.find? bi).getD 0
          let _ ← forIn (m := Option) locIds PUnit.unit fun lid _ =>
            let bb := builtAll.getD lid default
            let basePSum := -2 * (pA.getD ((vIdxMap.find? bb.svX).getD 0) 0 + pA.getD ((vIdxMap.find? bb.svY).getD 0) 0 +
              pA.getD ((vIdxMap.find? bb.d0).getD 0) 0 + pA.getD ((vIdxMap.find? bb.d1).getD 0) 0 + L_t)
            let b0Sum := (bktGams.getD bb.bi []).foldl (fun a gi =>
              let gm := gamMeta.getD gi default
              a + (mkRat (-4) 1) * (mFrac * mFrac) * gm.B0k * mkRat gm.gInt denN) (mkRat 0 1)
            let zeroNodes (nds : Array NativeKernel.VoronoiK3B.D2NdKey2) := nds.map fun nd => (⟨nd.eCur, nd.h3, #[0]⟩ : NativeKernel.VoronoiK3B.D2NodeFlux)
            let zeroTrans (trs : Array NativeKernel.VoronoiK3B.D2RawTrans) := trs.map fun tr =>
              let lamS := tr.ies.foldl (fun a ei => a + ilamA.getD ((ieIdxMap.find? ei).getD 0) 0) 0
              let pvS := tr.svsP.foldl (fun a sv => a - 2 * pA.getD ((vIdxMap.find? sv).getD 0) 0) 0
              ({ src := tr.src, dst := tr.dst, blockKind := tr.bk, faceIdxs := tr.fs.map rmF, bndIdxs := tr.bs.map rmBO,
                 cutOpts := tr.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩,
                 piAngleNum := lamS + pvS, fluxDelta := #[0] } : NativeKernel.VoronoiK3B.D2SectorTrans)
            let fansX := if bb.joins.isEmpty then #[] else bb.fansX.map fun fx =>
              ({ faceIdxs := fx.fs.map rmF, bndIdxs := fx.bs.map rmBO,
                 cutOpts := fx.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩,
                 fluxDelta := #[0] } : NativeKernel.VoronoiK3B.D2EndpointFan)
            let fansY := if bb.joins.isEmpty then #[] else bb.fansY.map fun fy =>
              ({ faceIdxs := fy.fs.map rmF, bndIdxs := fy.bs.map rmBO,
                 cutOpts := fy.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩,
                 fluxDelta := #[0] } : NativeKernel.VoronoiK3B.D2EndpointFan)
            let bktDP : NativeKernel.VoronoiK3B.D2BucketDP := {
              bucket := bb.bkt, eTot := bb.eTot, portGe3 := bb.portGe3, tableEntryId := 0
              baseFaceIdxs := #[rmF bb.fSddX, rmF bb.fSddY]
              basePiAngleNum := basePSum, baseB0Raw := NativeKernel.VoronoiK3B.ceilRatS64 b0Sum, baseFlux := #[0]
              sec0Nodes := zeroNodes bb.sec0Nodes, sec0Trans := zeroTrans bb.sec0Trans
              sec1Nodes := zeroNodes bb.sec1Nodes, sec1Trans := zeroTrans bb.sec1Trans
              fansX, fansY, joins := bb.joins }
            if !bb.joins.isEmpty && !NativeKernel.VoronoiK3B.checkD2BucketDP d2Cert bktDP then none else pure (ForInStep.yield PUnit.unit)
          pure (ForInStep.yield memo2)) := by
  unfold nkProcessTid
  cases locIds.isEmpty with
  | true => rfl
  | false =>
    have hGuardAll : ∀ (xs : List Nat) (p : Nat → Bool) (q : Nat → Bool),
        forIn (m := Option) xs PUnit.unit (fun lid _ =>
          if !p lid && !q lid then none else pure (ForInStep.yield PUnit.unit)) =
        if !xs.all (fun lid => p lid || q lid) then none else some PUnit.unit := by
      intro xs p q
      have hfn : (fun lid (_ : PUnit) => if (!p lid && !q lid) = true then none else pure (ForInStep.yield PUnit.unit)) =
          (fun lid (_ : PUnit) => if !(p lid || q lid) then none else pure (ForInStep.yield PUnit.unit)) := by
        funext lid _; cases p lid <;> cases q lid <;> rfl
      rw [hfn]; exact p_forIn_guard_all_eq xs _
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [p_forIn_collect_eq]
    simp only [p_faceLoop_swap_eq, p_bndLoop_swap_eq, hGuardAll, bind, Option.bind]
    cases NativeKernel.VoronoiK3.applySparseDelta _ te.dp with | none => rfl | some pA =>
    cases NativeKernel.VoronoiK3.applySparseDelta _ te.dlx with | none => rfl | some lxA =>
    cases NativeKernel.VoronoiK3.applySparseDelta _ te.dle with | none => rfl | some leA =>
    cases NativeKernel.VoronoiK3.applySparseDelta _ te.df1 with | none => rfl | some f1A =>
    cases NativeKernel.VoronoiK3.applySparseDelta _ te.df2 with | none => rfl | some f2A =>
    cases NativeKernel.VoronoiK3.applySparseDelta _ te.dilx with | none => rfl | some ilxA =>
    cases NativeKernel.VoronoiK3.applySparseDelta _ te.dile with | none => rfl | some ileA =>
    cases NativeKernel.VoronoiK3.applySparseDelta _ te.dilam with | none => rfl | some ilamA =>
    dsimp only
    cases NativeKernel.IntStream.allArray ilamA _ with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases (nkCollectUsedTid builtAll locIds).1.buckets.foldlM (m := Option) _ _ with
      | none => rfl
      | some fRes =>
        dsimp only [Option.map, Option.bind]
        cases (nkCollectUsedTid builtAll locIds).2.buckets.foldlM (m := Option) _ _ with
        | none => rfl
        | some bRes =>
          dsimp only [Option.map, Option.bind]
          cases locIds.all _ <;> rfl

private theorem p_forInYield {α β : Type} (xs : List α) (f : β → α → Option β) (init out : β)
    (h : ForInStep.value <$> xs.foldlM (fun b a =>
      match b with
      | ForInStep.yield s => ForInStep.yield <$> f s a
      | ForInStep.done s => pure (ForInStep.done s)) (ForInStep.yield init) = some out) :
    xs.foldlM f init = some out := by
  induction xs generalizing init with
  | nil => simpa using h
  | cons x _ ih =>
    simp only [List.foldlM_cons] at h ⊢
    cases hf : f init x with
    | none => simp [hf] at h
    | some s' => simp only [hf] at h; exact ih s' (by simpa using h)

/-- Direct full-verifier soundness using `Bridges.NativeSectorDP.nk_buildAllBucketsByBi302_eq`
(zero extra sorting assumption): whenever `NativeKernel.VoronoiK3B.checkK302FullWithMemo`
returns `some res`, `Bridges.SectorDPOnline.checkK302FullWithMemo (toOnlineK2Oracle hSound)`
returns the translated result, given `TwoDeepSectorDP.checkD2Eq8Row` validity on `cert.eq8Rows`. -/
theorem nk_checkK302FullWithMemo_eq
    (hSound : VoronoiK2SectorSound)
    (data : Array Int) (memo0 : NativeKernel.VoronoiK2.K2Memo)
    {res : Nat × Nat × Nat × Nat × Nat × NativeKernel.VoronoiK2.K2Memo}
    (hRun : NativeKernel.VoronoiK3B.checkK302FullWithMemo data memo0 = some res)
    (hEq8 : ∀ cert, NativeKernel.VoronoiK3B.decodeK302FullCert data = some cert →
      ∀ r ∈ cert.eq8Rows,
        DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.checkD2Eq8Row (cert.hd.B - cert.hd.e1f) cert.hd.eqDen (trD2Eq8Row r) = true) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302FullWithMemo (toOnlineK2Oracle hSound) data (trK2Memo memo0) =
      some (res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, trK2Memo res.2.2.2.2.2) := by
  have hIfSome : ∀ {α : Type} {b : Bool} {e : Option α} {r : α},
      (if b = true then none else e) = some r → b = false ∧ e = some r := by
    intro _ b e r h; cases b <;> [exact ⟨rfl, h⟩; cases h]
  have hBindSome : ∀ {α β : Type} {o : Option α} {k : α → Option β} {r : β},
      o.bind k = some r → ∃ x, o = some x ∧ k x = some r := by
    intro _ _ o k r h; cases o with | none => cases h | some x => exact ⟨x, rfl, h⟩
  unfold NativeKernel.VoronoiK3B.checkK302FullWithMemo at hRun
  simp (config := { zeta := false }) only [bind, Option.bind] at hRun
  rcases hBindSome hRun with ⟨cert, hDec, hRun⟩
  extract_lets hd at hRun
  have hHdEq : hd = cert.hd := rfl
  simp (config := { zeta := false }) only [hHdEq] at hRun
  rcases hIfSome hRun with ⟨hg1, hRun⟩
  rcases hIfSome hRun with ⟨hg2, hRun⟩
  rcases hIfSome hRun with ⟨hg3, hRun⟩
  rcases hIfSome hRun with ⟨hg4, hRun⟩
  rcases hIfSome hRun with ⟨hg5, hRun⟩
  rcases hIfSome hRun with ⟨hg6, hRun⟩
  rcases hIfSome hRun with ⟨hg7, hRun⟩
  rcases hBindSome hRun with ⟨enumB, hEnumNK, hRun⟩
  rcases hIfSome hRun with ⟨hgUniq, hRun⟩
  rcases hIfSome hRun with ⟨hgLen, hRun⟩
  rcases hIfSome hRun with ⟨hgBij, hRun⟩
  rcases hIfSome hRun with ⟨_, hRun⟩
  rcases hIfSome hRun with ⟨hgGam, hRun⟩
  rcases hIfSome hRun with ⟨hgBkt, hRun⟩
  rcases hIfSome hRun with ⟨hgTE, hRun⟩
  rcases hBindSome hRun with ⟨⟨gamMeta, bktGams⟩, hGM, hRun⟩
  rw [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_eq_foldlM] at hGM
  rcases hBindSome hRun with ⟨⟨builtAll, st, bktRangeByTidRev⟩, hBuild, hRun⟩
  have hEq8C := hEq8 cert hDec
  have hIfF : ∀ {α : Type} {b₁ b₂ : Bool} {inst : Decidable (b₁ = true)} {e : Option α},
      b₁ = b₂ → b₂ = false → @ite (Option α) (b₁ = true) inst none e = e := by
    intro _ b₁ b₂ inst e h1 h2; subst h1; cases inst with | isFalse _ => rfl | isTrue ht => rw [h2] at ht; cases ht
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302FullWithMemo
  rw [nk_decodeK302FullCert_eq, hDec]
  simp only [bind, Option.bind, Option.map_some]
  refine (hIfF rfl hg1).trans ?_
  refine (hIfF rfl hg2).trans ?_
  refine (hIfF rfl hg3).trans ?_
  refine (hIfF rfl hg4).trans ?_
  refine (hIfF rfl hg5).trans ?_
  refine (hIfF rfl hg6).trans ?_
  refine (hIfF (by dsimp only [trK302FullCert]; simp [Array.isEmpty]) hg7).trans ?_
  dsimp only [trK302FullCert, trK302FullHdr]
  rw [p_enumerateD2Buckets_eq cert.aPairs cert.hd.nTarget cert.hd.B
        cert.hd.gmc cert.hd.gmt cert.hd.gmm cert.hd.ac4 cert.hd.ac6 cert.hd.e1f cert.hd.zm,
      hEnumNK]
  simp only [Option.map_some]
  have hUniq : (!DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.allUniqueBuckets (cert.activeBkts.map trD2Bucket).toList ||
      !DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.allUniqueBuckets (cert.exclBkts.map trD2Bucket)) =
    (!NativeKernel.VoronoiK3B.allUniqueBuckets cert.activeBkts.toList ||
      !NativeKernel.VoronoiK3B.allUniqueBuckets cert.exclBkts) := by
    rw [Array.toList_map, ← p_allUniqueBuckets_eq cert.activeBkts.toList, ← p_allUniqueBuckets_eq cert.exclBkts]
  refine (hIfF hUniq hgUniq).trans ?_
  refine (hIfF (show ((cert.activeBkts.map trD2Bucket).toList.length + (cert.exclBkts.map trD2Bucket).length != (enumB.map trD2Bucket).size) =
        (cert.activeBkts.toList.length + cert.exclBkts.length != enumB.size) by simp [Array.toList_map, List.length_map, Array.size_map]) hgLen).trans ?_
  have hSetFold : ∀ (xs : List NativeKernel.VoronoiK3B.D2Bucket) m,
      (xs.map trD2Bucket).foldl (fun m b => m.insert (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bucketKey302 b) ()) (mapK2Map id id m) =
      mapK2Map id id (xs.foldl (fun m b => m.insert
        #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY] ()) m) := fun xs m => by
    induction xs generalizing m with | nil => rfl | cons b _ ih =>
      simp only [List.map_cons, List.foldl_cons]
      have h := p_mapK2Map_insert id id p_arrayInt_hash p_arrayInt_beq m
        #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY] ()
      dsimp only [id] at h
      rw [show DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bucketKey302 (trD2Bucket b) =
          #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY] from rfl, h]
      exact ih _
  have hBij :
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray (enumB.map trD2Bucket) (fun b =>
        ((cert.activeBkts.map trD2Bucket).foldl (fun m b => m.insert (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bucketKey302 b) ())
          (K2Map.empty (max 64 ((cert.activeBkts.map trD2Bucket).size * 2)))
          |>.find? (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bucketKey302 b)).isSome !=
        ((cert.exclBkts.map trD2Bucket).foldl (fun m b => m.insert (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bucketKey302 b) ())
          (K2Map.empty (max 64 ((cert.exclBkts.map trD2Bucket).length * 2)))
          |>.find? (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bucketKey302 b)).isSome) =
      NativeKernel.IntStream.allArray enumB (fun b =>
        (cert.activeBkts.foldl (fun m b => m.insert
          #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY] ())
          (NativeKernel.VoronoiK2.K2Map.empty (max 64 (cert.activeBkts.size * 2)))
          |>.find? #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY]).isSome !=
        (cert.exclBkts.foldl (fun m b => m.insert
          #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY] ())
          (NativeKernel.VoronoiK2.K2Map.empty (max 64 (cert.exclBkts.length * 2)))
          |>.find? #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY]).isSome) := by
    rw [show (cert.activeBkts.map trD2Bucket).foldl (fun m b => m.insert (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bucketKey302 b) ())
          (K2Map.empty (max 64 ((cert.activeBkts.map trD2Bucket).size * 2))) =
        (cert.activeBkts.map trD2Bucket).toList.foldl (fun m b => m.insert (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bucketKey302 b) ())
          (K2Map.empty (max 64 (cert.activeBkts.size * 2))) by
      rw [Array.size_map]
      rw [show cert.activeBkts.size = (cert.activeBkts.map trD2Bucket).size from (Array.size_map ..).symm]
      exact (Array.foldl_toList ..).symm]
    rw [show cert.activeBkts.foldl (fun m b => m.insert
          #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY] ())
          (NativeKernel.VoronoiK2.K2Map.empty (max 64 (cert.activeBkts.size * 2))) =
        cert.activeBkts.toList.foldl (fun m b => m.insert
          #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY] ())
          (NativeKernel.VoronoiK2.K2Map.empty (max 64 (cert.activeBkts.size * 2))) from (Array.foldl_toList ..).symm]
    simp only [List.length_map, Array.toList_map, ← p_mapK2Map_empty id id, hSetFold,
      nk_allArray_eq, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all, List.all_map]
    congr 1; funext b
    have hf1 := p_mapK2Map_find? id id p_arrayInt_hash p_arrayInt_beq
      (cert.activeBkts.toList.foldl (fun m b => m.insert #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY] ())
        (NativeKernel.VoronoiK2.K2Map.empty (max 64 (cert.activeBkts.size * 2))))
      #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY]
    have hf2 := p_mapK2Map_find? id id p_arrayInt_hash p_arrayInt_beq
      (cert.exclBkts.foldl (fun m b => m.insert #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY] ())
        (NativeKernel.VoronoiK2.K2Map.empty (max 64 (cert.exclBkts.length * 2))))
      #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY]
    dsimp only [Function.comp, id] at hf1 hf2 ⊢
    rw [show DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bucketKey302 (trD2Bucket b) =
        #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY] from rfl,
      hf1, hf2]; simp only [Option.isSome_map]
  refine (hIfF (congrArg Bool.not hBij) hgBij).trans ?_
  have hEq8LHS : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray (cert.eq8Rows.map trD2Eq8Row)
      (DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.checkD2Eq8Row (cert.hd.B - cert.hd.e1f) cert.hd.eqDen) = true := by
    rw [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all, Array.toList_map, List.all_map, List.all_eq_true]
    intro r hr; exact hEq8C r (by rwa [← Array.mem_toList_iff])
  have hGamEq : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray (cert.gamEntries.map trD2GamEntry)
      (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkD2GamEntryArr (cert.activeBkts.map trD2Bucket) (cert.eq8Rows.map trD2Eq8Row)) =
      NativeKernel.IntStream.allArray cert.gamEntries (NativeKernel.VoronoiK3B.checkD2GamEntry cert.activeBkts cert.eq8Rows) := by
    rw [nk_allArray_eq, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all,
        Array.toList_map, List.all_map]; congr 1; funext g; exact (nk_checkD2GamEntry_eq _ _ g).symm
  refine (hIfF (by rw [hEq8LHS]; rfl) rfl).trans ?_
  refine (hIfF (congrArg Bool.not hGamEq) hgGam).trans ?_
  refine (hIfF (show (!DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray cert.bktTid (fun tid => tid < (cert.tEnts.map trK302FullTE).size)) =
        (!NativeKernel.IntStream.allArray cert.bktTid (fun tid => tid < cert.tEnts.size)) by
        rw [nk_allArray_eq, Array.size_map]) hgBkt).trans ?_
  refine (hIfF (show (!DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray (cert.tEnts.map trK302FullTE) (fun te => te.mid < (cert.mothers.map trK302FullMother).size)) =
        (!NativeKernel.IntStream.allArray cert.tEnts (fun te => te.mid < cert.mothers.size)) by
        rw [nk_allArray_eq, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all,
            Array.toList_map, List.all_map, Array.size_map]; rfl) hgTE).trans ?_
  simp only [Array.size_map]
  rw [show (⟨⟨cert.hd.tag, cert.hd.nTarget, cert.hd.B, cert.hd.K, cert.hd.d,
        cert.hd.uNum, cert.hd.uDen, cert.hd.den, cert.hd.eqDen,
        cert.hd.gmc, cert.hd.gmt, cert.hd.gmm, cert.hd.ac4, cert.hd.ac6,
        cert.hd.e1f, cert.hd.zm, cert.hd.fc200, cert.hd.flags⟩,
        cert.aPairs, cert.activeBkts.map trD2Bucket, cert.exclBkts.map trD2Bucket,
        cert.eq8Rows.map trD2Eq8Row, cert.gamEntries.map trD2GamEntry,
        cert.mothers.map trK302FullMother, cert.tEnts.map trK302FullTE, cert.bktTid⟩ : K302FullCert) = trK302FullCert cert from rfl]
  have hGM' : (List.range' 0 cert.gamEntries.size).foldlM (nkGamMetaStep cert)
      (Array.emptyWithCapacity cert.gamEntries.size, Array.replicate cert.activeBkts.size []) =
      some (gamMeta, bktGams) := by
    dsimp only at hGM
    rw [show List.range' [:cert.gamEntries.size].start [:cert.gamEntries.size].size [:cert.gamEntries.size].step =
      List.range' 0 cert.gamEntries.size by simp [Std.Legacy.Range.size]] at hGM
    refine p_forInYield _ (nkGamMetaStep cert) _ _ ?_
    convert hGM using 2; congr 1; funext b a
    cases b with
    | done _ => rfl
    | yield s =>
      unfold nkGamMetaStep
      dsimp only
      cases Array.find? (fun r => r.k == (cert.gamEntries.getD a default).k) cert.eq8Rows with
      | none => simp
      | some row => simp; rfl
  rw [show Array.emptyWithCapacity (α := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.GamMeta302) cert.gamEntries.size =
        (Array.emptyWithCapacity (α := NativeKernel.VoronoiK3B.GamMeta302) cert.gamEntries.size).map trGamMeta302 by
          apply Array.ext (by simp); intro i h _; simp at h,
      p_buildGamMetaLoop_eq cert 0, Nat.sub_zero, hGM']
  simp only [Option.map_some]
  rw [show Array.emptyWithCapacity (α := D2BuiltBkt) cert.activeBkts.size =
        (Array.emptyWithCapacity (α := NativeKernel.VoronoiK3B.D2BuiltBkt) cert.activeBkts.size).map trD2BuiltBkt by
          apply Array.ext (by simp); intro i h _; simp at h]
  have hInitSt :
      (⟨K2Map.empty 512, #[], K2Map.empty 4096, #[], K2Map.empty 2048, #[],
        DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.hasSecTag cert.hd.flags, DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.hasXySplit cert.hd.flags,
        DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.hasTieC6Ie cert.hd.flags, DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.hasKeepO3Gb cert.hd.flags,
        @decide (3 ≤ cert.hd.gmm) (Nat.decLe 3 (trK302FullCert cert).hd.gmm), cert.hd.e1f != 0, cert.hd.fc200,
        mkRat (cert.hd.uDen - cert.hd.uNum) cert.hd.uNum.toNat⟩ : D2BuilderState) =
      trD2BuilderState (⟨NativeKernel.VoronoiK2.K2Map.empty 512, #[],
        NativeKernel.VoronoiK2.K2Map.empty 4096, #[],
        NativeKernel.VoronoiK2.K2Map.empty 2048, #[],
        NativeKernel.VoronoiK3B.hasSecTag cert.hd.flags,
        NativeKernel.VoronoiK3B.hasXySplit cert.hd.flags,
        NativeKernel.VoronoiK3B.hasTieC6Ie cert.hd.flags,
        NativeKernel.VoronoiK3B.hasKeepO3Gb cert.hd.flags,
        decide (3 ≤ cert.hd.gmm), cert.hd.e1f != 0, cert.hd.fc200,
        mkRat (cert.hd.uDen - cert.hd.uNum) cert.hd.uNum.toNat⟩ : NativeKernel.VoronoiK3B.D2BuilderState) := by
    simp [trD2BuilderState, p_mapK2Map_empty,
      DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.hasSecTag, NativeKernel.VoronoiK3B.hasSecTag,
      DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.hasXySplit, NativeKernel.VoronoiK3B.hasXySplit,
      DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.hasTieC6Ie, NativeKernel.VoronoiK3B.hasTieC6Ie,
      DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.hasKeepO3Gb, NativeKernel.VoronoiK3B.hasKeepO3Gb,
      DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.flagSecTag, NativeKernel.VoronoiK3B.flagSecTag,
      DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.flagXySplit, NativeKernel.VoronoiK3B.flagXySplit,
      DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.flagTieC6Ie, NativeKernel.VoronoiK3B.flagTieC6Ie,
      DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.flagKeepO3Gb, NativeKernel.VoronoiK3B.flagKeepO3Gb]
    exact by_cases (p := 3 ≤ cert.hd.gmm) (fun h => by simp [h]) (fun h => by simp [h])
  rw [hInitSt, nk_buildAllBucketsByBi302_eq, hBuild]
  simp only [Option.map_some]
  have hRoleOk : ∃ nkM, nkBuildRoleMaps cert builtAll st = some nkM ∧
      (List.range' 0 cert.tEnts.size).foldlM (fun m tid =>
        nkProcessTid cert builtAll st nkM gamMeta bktGams (mkRat (cert.hd.uDen - cert.hd.uNum) cert.hd.uNum.toNat)
          ((bktRangeByTidRev.map List.reverse).getD tid []) (cert.tEnts.getD tid default) m) memo0 =
      some res.2.2.2.2.2 ∧
      res.1 = enumB.size ∧ res.2.1 = cert.activeBkts.size ∧ res.2.2.1 = cert.eq8Rows.size ∧
      res.2.2.2.1 = cert.gamEntries.size ∧ res.2.2.2.2.1 = cert.tEnts.size := by
    have hPeelIf : ∀ {α : Type} {c b : Bool} {ic : Decidable (c = true)} {ib : Decidable (b = true)}
        {e : Option α} {r : α},
        (if c = true then if b = true then none else e else e) = some r →
        (c = true → b = false) ∧ e = some r := by
      intro _ c b ic ib e r h
      cases c with
      | false => cases ic with | isFalse _ => exact ⟨(fun x => nomatch x), h⟩ | isTrue x => cases x
      | true =>
        cases ic with
        | isFalse x => cases x rfl
        | isTrue _ =>
          cases b with
          | false => cases ib with | isFalse _ => exact ⟨fun _ => rfl, h⟩ | isTrue x => cases x
          | true => cases ib with | isFalse x => cases x rfl | isTrue _ => cases h
    have hOkOfNotBad : ∀ {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ a₇ b₇ a₈ b₈ : Nat},
        ((cert.mothers.size == 1) = true →
          (a₁ != b₁ || a₂ != b₂ || a₃ != b₃ || a₄ != b₄ || a₅ != b₅ || a₆ != b₆ || a₇ != b₇ || a₈ != b₈) = false) →
        (if cert.mothers.size == 1 then
          a₁ == b₁ && a₂ == b₂ && a₃ == b₃ && a₄ == b₄ && a₅ == b₅ && a₆ == b₆ && a₇ == b₇ && a₈ == b₈
         else true) = true := by
      intro a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ a₇ b₇ a₈ b₈ h
      cases h1 : (cert.mothers.size == 1) with
      | false => simp
      | true =>
        have h' := h h1
        simpa only [↓reduceIte, Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.and_eq_true, beq_iff_eq] using h'
    dsimp (config := { zeta := false }) only at hRun
    extract_lets bktRangeByTid addFaceIes usedIeSet usedIeIds vMap0 vMap1 vMap2 vListSorted eMap0 eMap1 eListSorted pListSorted vIdxMap eIdxMap pIdxMap ieIdxMap at hRun
    rcases hPeelIf hRun with ⟨hC, hTail⟩
    have hOkM := hOkOfNotBad hC
    rcases hBindSome hTail with ⟨memoFin, hLp, hRet⟩
    rw [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_eq_foldlM] at hLp
    rw [show List.range' [:cert.tEnts.size].start [:cert.tEnts.size].size [:cert.tEnts.size].step =
      List.range' 0 cert.tEnts.size by simp [Std.Legacy.Range.size]] at hLp
    cases hRet
    have hIfT : ∀ {α : Type} {b : Bool} {i : Decidable ((!b) = true)} {x : α},
        b = true → @ite (Option α) ((!b) = true) i none (some x) = some x := by
      intro _ b i x h; subst h; cases i with | isFalse _ => rfl | isTrue ht => cases ht
    have hBR : bktRangeByTid = bktRangeByTidRev.map List.reverse := rfl
    have hMapsEq : nkBuildRoleMaps cert builtAll st = some (vIdxMap, eIdxMap, pIdxMap, ieIdxMap) := by
      unfold nkBuildRoleMaps
      extract_lets stepTr stepFan
      have hStTr : stepTr = fun a tr =>
          let (mf, mb, mi) := a
          let mf' := tr.fs.foldl (fun m fi => m.insert fi ()) mf
          let mb' := tr.bs.foldl (fun m bi => m.insert bi ()) mb
          let (mf'', mb'') := tr.cs.foldl (fun (mx, my) co => (mx.insert co.cutFaceIdx (), my.insert co.cutBndIdx ())) (mf', mb')
          let mi' := tr.ies.foldl (fun m ei => m.insert ei ()) mi
          (mf'', mb'', mi') := by funext a tr; cases a; rfl
      have hStFan : stepFan = fun a fx =>
          let (mf, mb, mi) := a
          let mf' := fx.fs.foldl (fun m fi => m.insert fi ()) mf
          let mb' := fx.bs.foldl (fun m bi => m.insert bi ()) mb
          let (mf'', mb'') := fx.cs.foldl (fun (mx, my) co => (mx.insert co.cutFaceIdx (), my.insert co.cutBndIdx ())) (mf', mb')
          (mf'', mb'', mi) := by funext a fx; cases a; rfl
      refine (hIfT ?_).trans ?_
      · rw [hStTr, hStFan]; exact hOkM
      · rw [hStTr, hStFan]; rfl
    have hV_op : ∃ vM eM pM ieM, nkBuildRoleMaps cert builtAll st = some (vM, eM, pM, ieM) ∧
        vM = vIdxMap ∧ eM = eIdxMap ∧ pM = pIdxMap ∧ ieM = ieIdxMap :=
      ⟨vIdxMap, eIdxMap, pIdxMap, ieIdxMap, hMapsEq, rfl, rfl, rfl, rfl⟩
    rcases hV_op with ⟨vM, eM, pM, ieM, hMapsEq', hvM, heM, hpM, hiM⟩
    rw [← hvM, ← heM, ← hpM, ← hiM] at hLp
    rw [hBR] at hLp
    refine ⟨(vM, eM, pM, ieM), hMapsEq',
      p_forInYield (List.range' 0 cert.tEnts.size) _ memo0 memoFin ?_, rfl, rfl, rfl, rfl, rfl⟩
    refine Eq.mp ?_ hLp
    congr 3; funext b tid
    cases b with
    | done _ => rfl
    | yield m =>
      dsimp only
      have hIteEq : ∀ {α : Type} {c : Bool} {i₁ i₂ : Decidable (c = true)} {a₁ a₂ b₁ b₂ : α},
          a₁ = a₂ → b₁ = b₂ → @ite α (c = true) i₁ a₁ b₁ = @ite α (c = true) i₂ a₂ b₂ := by
        intro _ c i₁ i₂ a₁ a₂ b₁ b₂ ha hb; subst ha; subst hb
        cases i₁ <;> cases i₂ <;> first | rfl | (exfalso; contradiction)
      have hBindEq : ∀ {α β : Type} {o₁ o₂ : Option α} {f₁ f₂ : α → Option β},
          o₁ = o₂ → (∀ x, f₁ x = f₂ x) → o₁.bind f₁ = o₂.bind f₂ := by
        intro _ _ o₁ o₂ f₁ f₂ ho hf; subst ho; cases o₁ with | none => rfl | some x => exact hf x
      refine Eq.symm ((p_tid_step_eq cert builtAll st vM eM pM ieM gamMeta bktGams
        (mkRat (cert.hd.uDen - cert.hd.uNum) cert.hd.uNum.toNat)
        ((bktRangeByTidRev.map List.reverse).getD tid []) (cert.tEnts.getD tid default) m).trans ?_)
      refine hIteEq rfl ?_
      dsimp only [bind]
      refine hBindEq rfl fun pA => hBindEq rfl fun lxA => hBindEq rfl fun leA => hBindEq rfl fun f1A =>
        hBindEq rfl fun f2A => hBindEq rfl fun ilxA => hBindEq rfl fun ileA => hBindEq rfl fun ilamA => ?_
      refine hIteEq rfl ?_
      refine hBindEq rfl fun rUsed => ?_
      have hNormCong : ∀ {c0 c1 c2 c0' c1' c2' : Rat × Rat × Rat}
          {f g : (Rat × Rat × Rat) → (Nat × Nat × Rat) → Rat × Rat × Rat}
          {gl : Array (Nat × Nat × Rat)},
          c0 = c0' → c1 = c1' → c2 = c2' → (∀ x y, f x y = g x y) →
          (let (p0, lx0, le0) := c0; let (p1, lx1, le1) := c1; let (p2, lx2, le2) := c2
           let (lx0', lx1', lx2') := gl.foldl f (lx0, lx1, lx2)
           NativeKernel.VoronoiK3B.normFaceRat302 p0 lx0' le0 p1 lx1' le1 p2 lx2' le2) =
          (let (p0, lx0, le0) := c0'; let (p1, lx1, le1) := c1'; let (p2, lx2, le2) := c2'
           let (lx0', lx1', lx2') := gl.foldl g (lx0, lx1, lx2)
           NativeKernel.VoronoiK3B.normFaceRat302 p0 lx0' le0 p1 lx1' le1 p2 lx2' le2) := by
        intro _ _ _ _ _ _ f g _ h0 h1 h2 hfg; subst h0; subst h1; subst h2
        rw [show f = g from funext fun x => funext fun y => hfg x y]
      refine hBindEq ?_ fun fRes => ?_
      · refine p_forIn_opt_congr _ _ _ _ (fun _ => rfl) fun ⟨fi, u⟩ s => ?_
        apply p_nkFaceStepSwap_some
        · refine hBindEq rfl fun q => ?_
          cases q
          rfl
        · apply hNormCong
          · rfl
          · rfl
          · rfl
          · intro x y; cases x; cases y; rfl
      refine hBindEq ?_ fun bRes => ?_
      · refine p_forIn_opt_congr _ _ _ _ (fun _ => rfl) fun ⟨bId, u⟩ s => ?_
        apply p_nkBndStepSwap_some
        refine hBindEq rfl fun q => ?_
        cases q
        rfl
      refine hBindEq rfl fun _ => rfl
  rcases hRoleOk with ⟨nkM, hMaps, hLpNK, hr1, hr2, hr3, hr4, hr5⟩
  rw [p_buildRoleIdxMaps_eq, hMaps]
  simp only [Option.map_some]
  set bktRangeByTid := bktRangeByTidRev.map List.reverse
  set mFrac : Rat := mkRat (cert.hd.uDen - cert.hd.uNum) cert.hd.uNum.toNat
  have hTidFold : ∀ (tids : List Nat) (acc : Array (Option DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.TidChecked302))
      (memo : NativeKernel.VoronoiK2.K2Memo),
      (tids.foldlM (fun ((a, m) : Array (Option DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.TidChecked302) × _) tid => do
        let (rO, m') ← DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302ProcessTid (toOnlineK2Oracle hSound)
          (trK302FullCert cert) (builtAll.map trD2BuiltBkt) (trD2BuilderState st) (trNKMaps nkM)
          (gamMeta.map trGamMeta302) bktGams mFrac (S / 50000) (S / 1000)
          (bktRangeByTid.getD tid []) ((trK302FullCert cert).tEnts.getD tid default) m
        some (a.push rO, m')) (acc, trK2Memo memo)).map Prod.snd =
      (tids.foldlM (fun m tid =>
        nkProcessTid cert builtAll st nkM gamMeta bktGams mFrac (bktRangeByTid.getD tid [])
          (cert.tEnts.getD tid default) m) memo).map trK2Memo := by
    intro tids; induction tids with | nil => intro _ _; rfl | cons tid _ ih =>
      intro acc memo; simp only [List.foldlM_cons]
      rw [show (trK302FullCert cert).tEnts.getD tid default = trK302FullTE (cert.tEnts.getD tid default) by
        rw [show (default : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.K302FullTE) = trK302FullTE default from rfl]; exact p_array_map_getD _ _ _ _]
      have hStep := p_processTid_eq hSound cert builtAll st nkM gamMeta bktGams mFrac
        (bktRangeByTid.getD tid []) (cert.tEnts.getD tid default) memo
      cases hL : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302ProcessTid _ _ _ _ _ _ _ _ _ _ _ _ _ with
      | none => rw [hL] at hStep; cases hR : nkProcessTid _ _ _ _ _ _ _ _ _ _ <;> rw [hR] at hStep <;> simp at hStep ⊢
      | some pr =>
        rcases pr with ⟨rO, m'⟩; rw [hL] at hStep
        cases hR : nkProcessTid _ _ _ _ _ _ _ _ _ _ with
        | none => rw [hR] at hStep; simp at hStep
        | some mNK => rw [hR] at hStep; simp only [Option.map, Option.some.injEq] at hStep; subst m'; dsimp only [bind, Option.bind]; exact ih (acc.push rO) mNK
  have hTidEq : ∀ k tid (_ : cert.tEnts.size - tid = k) acc memo,
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302TidLoop (toOnlineK2Oracle hSound)
        (trK302FullCert cert) (builtAll.map trD2BuiltBkt) (trD2BuilderState st) (trNKMaps nkM)
        (gamMeta.map trGamMeta302) bktGams bktRangeByTid mFrac (S / 50000) (S / 1000) tid acc memo =
      (List.range' tid k).foldlM (fun ((a, m) : Array (Option DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.TidChecked302) × _) t => do
        let (rO, m') ← DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302ProcessTid (toOnlineK2Oracle hSound)
          (trK302FullCert cert) (builtAll.map trD2BuiltBkt) (trD2BuilderState st) (trNKMaps nkM)
          (gamMeta.map trGamMeta302) bktGams mFrac (S / 50000) (S / 1000)
          (bktRangeByTid.getD t []) ((trK302FullCert cert).tEnts.getD t default) m
        some (a.push rO, m')) (acc, memo) := by
    intro k; induction k with
    | zero => intro tid hk _ _; unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302TidLoop; simp [trK302FullCert, show ¬tid < cert.tEnts.size by omega, List.range']
    | succ _ ih =>
      intro tid hk acc memo; have hlt : tid < cert.tEnts.size := by omega
      have hlt2 : tid < (trK302FullCert cert).tEnts.size := by simp [trK302FullCert, hlt]
      unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302TidLoop
      simp only [hlt2, ↓reduceDIte, List.range'_succ, List.foldlM_cons, bind, Option.bind]
      rw [show (trK302FullCert cert).tEnts.getD tid default = (trK302FullCert cert).tEnts[tid] by
        simp [Array.getD, hlt2]]
      cases DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302ProcessTid _ _ _ _ _ _ _ _ _ _ _ _ _ with
      | none => rfl
      | some pr => rcases pr with ⟨_, _⟩; dsimp only; exact ih (tid + 1) (by omega) _ _
  rw [hTidEq cert.tEnts.size 0 (Nat.sub_zero _)]
  have hLp := hTidFold (List.range' 0 cert.tEnts.size) (Array.emptyWithCapacity cert.tEnts.size) memo0
  rw [hLpNK] at hLp
  cases hL : (List.range' 0 cert.tEnts.size).foldlM (m := Option) _ (Array.emptyWithCapacity cert.tEnts.size, trK2Memo memo0) with
  | none => rw [hL] at hLp; simp at hLp
  | some pr =>
    rcases pr with ⟨_, m'⟩; rw [hL] at hLp
    simp only [Option.map, Option.some.injEq] at hLp
    subst m'; simp only [hr1, hr2, hr3, hr4, hr5]

/-- Direct soundness of `NativeKernel.VoronoiK3B.checkK302FullFromArray` into
`Bridges.SectorDPOnline.checkK302FullFromArray (toOnlineK2Oracle hSound)`
(zero extra sorting assumption). -/
theorem nk_checkK302FullFromArray_sound
    (hSound : VoronoiK2SectorSound)
    {data : Array Int}
    (hRun : NativeKernel.VoronoiK3B.checkK302FullFromArray data = true)
    (hEq8 : ∀ cert, NativeKernel.VoronoiK3B.decodeK302FullCert data = some cert →
      ∀ r ∈ cert.eq8Rows,
        DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.checkD2Eq8Row (cert.hd.B - cert.hd.e1f) cert.hd.eqDen (trD2Eq8Row r) = true) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302FullFromArray (toOnlineK2Oracle hSound) data = true := by
  unfold NativeKernel.VoronoiK3B.checkK302FullFromArray at hRun
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302FullFromArray
  rw [← p_trK2Memo_empty 8192 4096]
  cases h : NativeKernel.VoronoiK3B.checkK302FullWithMemo data (NativeKernel.VoronoiK2.K2Memo.empty 8192 4096) with
  | none => rw [h] at hRun; cases hRun
  | some res => rw [nk_checkK302FullWithMemo_eq hSound data _ h hEq8]; rfl

/-- Payload-level bridge from `NativeKernel.VoronoiK3B.checkK302FullFromArray`
to `Bridges.SectorDPOnline.checkK302OnlineFromPayload (toOnlineK2Oracle hSound)`. -/
theorem nk_checkK302OnlineFromPayload_of_native
    (hSound : VoronoiK2SectorSound)
    {payload : Payload} {data : Array Int}
    (hDec : payload.decode = some data)
    (hRun : NativeKernel.VoronoiK3B.checkK302FullFromArray data = true)
    (hEq8 : ∀ cert, NativeKernel.VoronoiK3B.decodeK302FullCert data = some cert →
      ∀ r ∈ cert.eq8Rows,
        DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.checkD2Eq8Row (cert.hd.B - cert.hd.e1f) cert.hd.eqDen (trD2Eq8Row r) = true) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302OnlineFromPayload (toOnlineK2Oracle hSound) payload = true := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkK302OnlineFromPayload
  rw [hDec]
  exact nk_checkK302FullFromArray_sound hSound hRun hEq8

/-- Direct materialization of `K302StrongBundle` and `K302VerifiedBundle` (with
`StrongVerifiedSpec`) from `NativeKernel.VoronoiK3B.checkK302FullFromArray`. -/
theorem nk_k302_verifiedBundle_of_native
    (hSound : VoronoiK2SectorSound)
    {payload : Payload} {data : Array Int} {cert : K302FullCert}
    (hDec : payload.decode = some data)
    (hCert : decodeK302FullCert data = some cert)
    (hRun : NativeKernel.VoronoiK3B.checkK302FullFromArray data = true)
    (hEq8 : ∀ r ∈ cert.eq8Rows,
      DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.checkD2Eq8Row (cert.hd.B - cert.hd.e1f) cert.hd.eqDen r = true) :
    ∃ (sb : DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring.K302StrongBundle cert)
      (vb : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.K302VerifiedBundle cert),
      DiskCovering.N30.Lower.Residual.TwoDeep.TightAlignment.StrongVerifiedSpec sb vb := by
  refine DiskCovering.N30.Lower.Residual.TwoDeep.TightAlignment.k302_verifiedBundle_of_payload
    (nk_checkK302OnlineFromPayload_of_native hSound hDec hRun ?_) hDec hCert
  intro certNK hCNK r hr
  have hTr : decodeK302FullCert data = some (trK302FullCert certNK) := by
    rw [nk_decodeK302FullCert_eq, hCNK]; rfl
  have hEqCert : trK302FullCert certNK = cert := Option.some.inj (hTr.symm.trans hCert)
  have hMem : trD2Eq8Row r ∈ cert.eq8Rows := by
    rw [← hEqCert]; dsimp only [trK302FullCert]
    rw [← Array.mem_toList_iff, Array.toList_map]
    exact List.mem_map_of_mem (Array.mem_toList_iff.mpr hr)
  simpa [← hEqCert, trK302FullCert, trK302FullHdr] using hEq8 (trD2Eq8Row r) hMem

/-! ## Section 3: `60/60` `SectorDP/Part00..07` Guard Bank & Exact `Bridges.NativeSectorDPFull` Wiring -/

/-- Exact `60`-entry map from `bi ∈ [0, 60)` (`ActivePartitionTable.d2BundleTable[bi]`)
to flat index `j ∈ [0, 60)` in `SectorDP.Part00..07.payloads` concatenated. -/
def sectorDPFlatMap : Array Nat := #[
  17, 18, 11, 55, 42, 25,  0, 43, 56, 31,
   1, 12, 26, 19, 46, 32, 47,  2, 27, 57,
  13, 33, 48, 34, 49, 58,  3,  4,  5, 20,
  35, 36, 37, 50, 51, 21, 44, 22, 38, 39,
   6, 23, 52, 40, 24,  7,  8, 14,  9, 10,
  45, 53, 15, 28, 59, 29, 54, 30, 16, 41
]

/-- Concatenate all `8` `SectorDP.Part00..07` payload arrays (`60` bundles total). -/
def allSectorDPPayloads : Array Payload :=
  SectorDP.Part00.payloads ++ SectorDP.Part01.payloads ++ SectorDP.Part02.payloads ++
  SectorDP.Part03.payloads ++ SectorDP.Part04.payloads ++ SectorDP.Part05.payloads ++
  SectorDP.Part06.payloads ++ SectorDP.Part07.payloads

/-- Exact extra payload guard checked once per `SectorDP` bundle via `native_decide`:
`decode`, `decodeK302FullCert`, `checkK302AuxGuardsTight`, and
`TwoDeepSectorDP.checkD2Eq8Row` across all `eq8Rows`. -/
def checkSectorDPExtraGuard (p : Payload) : Bool :=
  match p.decode with
  | none => false
  | some data =>
    match decodeK302FullCert data with
    | none => false
    | some cert =>
      checkK302AuxGuardsTight cert &&
      cert.eq8Rows.all (DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.checkD2Eq8Row (cert.hd.B - cert.hd.e1f) cert.hd.eqDen)

/-- Canonical `d = 2` buckets sorted lexicographically by `(L0, L1, gX, gY)`, matching
the exact index order of `ActivePartitionTable.d2Split33Table.owners`. -/
abbrev enumCanonByL (a0 a1 : Nat) : List DiskCovering.N30.Lower.Combinatorics.CoveragePartition.D2Bucket :=
  DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.enumCanonByL a0 a1

/-- Exact header, `aPairs`, `exclBkts`, and `(L0, L1, gX, gY)`-sorted `d2Split33Table`
metadata check for slot `bi < 60`. -/
def checkSectorDPMeta (bi : Nat) : Bool :=
  match d2BundleTable[bi]?, sectorDPFlatMap[bi]? with
  | some spec, some j =>
    match allSectorDPPayloads[j]? with
    | none => false
    | some p =>
      match p.decode.bind decodeK302FullCert with
      | none => false
      | some cert =>
        decide (cert.hd.nTarget = 30) &&
        decide (cert.hd.B = spec.B) &&
        decide (cert.hd.e1f = spec.e1) &&
        decide (cert.hd.gmc = spec.gMax) &&
        decide (cert.hd.gmt = spec.s1GMax) &&
        decide (cert.hd.gmm = spec.gMinMax) &&
        decide (cert.hd.ac4 = (spec.allowC4 != 0)) &&
        decide (cert.hd.ac6 = (spec.allowC6 != 0)) &&
        spec.aPairs.all (fun q => cert.aPairs.toList.contains q) &&
        ((spec.isMirrorOnlyExcl || spec.isCanonicalSplit) || cert.exclBkts.isEmpty) &&
        (!spec.isMirrorOnlyExcl || cert.exclBkts.all (fun b => !(toCovBucket b).isCanonical)) &&
        d2Split33Table.all fun sp =>
          (List.range sp.bundleIdxs.length).all fun q =>
            if sp.bundleIdxs.getD q 0 == spec.bundleIdx then
              (selectOwned (enumCanonByL sp.a0 sp.a1) sp.owners q).all fun b =>
                !cert.exclBkts.contains (ofCovBucket b)
            else true
  | _, _ => false

theorem sectorDP_part00_extraGuards_ok : SectorDP.Part00.payloads.all checkSectorDPExtraGuard = true := by native_decide
theorem sectorDP_part01_extraGuards_ok : SectorDP.Part01.payloads.all checkSectorDPExtraGuard = true := by native_decide
theorem sectorDP_part02_extraGuards_ok : SectorDP.Part02.payloads.all checkSectorDPExtraGuard = true := by native_decide
theorem sectorDP_part03_extraGuards_ok : SectorDP.Part03.payloads.all checkSectorDPExtraGuard = true := by native_decide
theorem sectorDP_part04_extraGuards_ok : SectorDP.Part04.payloads.all checkSectorDPExtraGuard = true := by native_decide
theorem sectorDP_part05_extraGuards_ok : SectorDP.Part05.payloads.all checkSectorDPExtraGuard = true := by native_decide
theorem sectorDP_part06_extraGuards_ok : SectorDP.Part06.payloads.all checkSectorDPExtraGuard = true := by native_decide
theorem sectorDP_part07_extraGuards_ok : SectorDP.Part07.payloads.all checkSectorDPExtraGuard = true := by native_decide

theorem sectorDP_meta_all60_ok : (List.range 60).all checkSectorDPMeta = true := by native_decide

theorem sectorDP_flatMap_inBounds :
    sectorDPFlatMap.size = 60 ∧
    sectorDPFlatMap.all (fun j => decide (j < allSectorDPPayloads.size)) = true := by native_decide

theorem allSectorDP_native_checked :
    allSectorDPPayloads.all (fun p =>
      match p.decode with
      | some arr => NativeKernel.VoronoiK3B.checkK302FullFromArray arr
      | none => false) = true := by
  unfold allSectorDPPayloads
  simp only [Array.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨SectorDP.Part00.checked, SectorDP.Part01.checked⟩, SectorDP.Part02.checked⟩,
    SectorDP.Part03.checked⟩, SectorDP.Part04.checked⟩, SectorDP.Part05.checked⟩,
    SectorDP.Part06.checked⟩, SectorDP.Part07.checked⟩

theorem allSectorDP_extraGuards_ok : allSectorDPPayloads.all checkSectorDPExtraGuard = true := by
  unfold allSectorDPPayloads
  simp only [Array.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨sectorDP_part00_extraGuards_ok, sectorDP_part01_extraGuards_ok⟩,
    sectorDP_part02_extraGuards_ok⟩, sectorDP_part03_extraGuards_ok⟩,
    sectorDP_part04_extraGuards_ok⟩, sectorDP_part05_extraGuards_ok⟩,
    sectorDP_part06_extraGuards_ok⟩, sectorDP_part07_extraGuards_ok⟩

/-- Corrected `TwoDeep.Dispatch.D2BundleGuard` using `enumCanonByL` (`(L0, L1, gX, gY)` order)
matching `ActivePartitionTable.d2Split33Table.owners` across all `33/33` split bundles. -/
def D2BundleGuardFixed (spec : D2BundleSpec) : Prop :=
  ∃ (payload : Payload) (data : Array Int) (cert : K302FullCert),
    checkK302PayloadFullTight d2Oracle payload = true ∧
    payload.decode = some data ∧
    decodeK302FullCert data = some cert ∧
    cert.hd.nTarget = 30 ∧
    cert.hd.B = spec.B ∧
    cert.hd.e1f = spec.e1 ∧
    cert.hd.gmc = spec.gMax ∧
    cert.hd.gmt = spec.s1GMax ∧
    cert.hd.gmm = spec.gMinMax ∧
    cert.hd.ac4 = (spec.allowC4 != 0) ∧
    cert.hd.ac6 = (spec.allowC6 != 0) ∧
    (∀ p ∈ spec.aPairs, p ∈ cert.aPairs.toList) ∧
    (spec.isMirrorOnlyExcl = false → spec.isCanonicalSplit = false → cert.exclBkts = []) ∧
    (spec.isMirrorOnlyExcl = true →
      ∀ b ∈ cert.exclBkts, (toCovBucket b).isCanonical = false) ∧
    (∀ sp ∈ d2Split33Table, ∀ p < sp.bundleIdxs.length,
      sp.bundleIdxs.getD p 0 = spec.bundleIdx →
      ∀ b ∈ selectOwned (enumCanonByL sp.a0 sp.a1) sp.owners p,
        ofCovBucket b ∉ cert.exclBkts)

abbrev D2SectorGuardsFixed : Prop :=
  ∀ bi (hbi : bi < 60),
    D2BundleGuardFixed (d2BundleTable[bi]'(by rw [d2BundleTable_summary_ok.1]; exact hbi))

theorem d2SectorGuardsFixed : D2SectorGuardsFixed := by
  intro bi hbi
  have hltFlat : bi < sectorDPFlatMap.size := by rw [sectorDP_flatMap_inBounds.1]; exact hbi
  let j := sectorDPFlatMap[bi]'hltFlat
  have hjLt : j < allSectorDPPayloads.size :=
    of_decide_eq_true (Array.all_eq_true.mp sectorDP_flatMap_inBounds.2 bi hltFlat)
  let p := allSectorDPPayloads[j]'hjLt
  obtain ⟨data, hDec, hNK⟩ := extract_sectorDP_bundle allSectorDP_native_checked j hjLt rfl
  have hEx := Array.all_eq_true.mp allSectorDP_extraGuards_ok j hjLt
  change checkSectorDPExtraGuard p = true at hEx
  unfold checkSectorDPExtraGuard at hEx; rw [hDec] at hEx; dsimp only at hEx
  cases hCert : decodeK302FullCert data with
  | none => rw [hCert] at hEx; cases hEx
  | some cert =>
    rw [hCert] at hEx; simp only [Bool.and_eq_true] at hEx
    rcases hEx with ⟨hAux, hEq8Arr⟩
    have hEq8 : ∀ certNK, NativeKernel.VoronoiK3B.decodeK302FullCert data = some certNK →
        ∀ r ∈ certNK.eq8Rows, DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.checkD2Eq8Row (certNK.hd.B - certNK.hd.e1f) certNK.hd.eqDen (trD2Eq8Row r) = true := by
      intro certNK hCNK r hr
      have hTr : decodeK302FullCert data = some (trK302FullCert certNK) := by rw [nk_decodeK302FullCert_eq, hCNK]; rfl
      have hEqCert : trK302FullCert certNK = cert := Option.some.inj (hTr.symm.trans hCert)
      have hAll := Array.all_eq_true'.mp hEq8Arr (trD2Eq8Row r) (by
        rw [← hEqCert]; dsimp only [trK302FullCert]; rw [← Array.mem_toList_iff, Array.toList_map]
        exact List.mem_map_of_mem (Array.mem_toList_iff.mpr hr))
      simpa [← hEqCert, trK302FullCert, trK302FullHdr] using hAll
    have hPay : checkK302PayloadFullTight d2Oracle p = true := by
      unfold checkK302PayloadFullTight; rw [hDec]; dsimp only; rw [hCert]; simp only [Bool.and_eq_true]
      exact ⟨nk_checkK302FullFromArray_sound DiskCovering.N30.Lower.Residual.Oracles.FastInstances.voronoiK2SectorSound hNK hEq8, hAux⟩
    have hMeta := List.all_eq_true.mp sectorDP_meta_all60_ok bi (List.mem_range.mpr hbi)
    unfold checkSectorDPMeta at hMeta
    have hBTab : bi < d2BundleTable.length := by rw [d2BundleTable_summary_ok.1]; exact hbi
    rw [List.getElem?_eq_getElem hBTab, Array.getElem?_eq_getElem hltFlat] at hMeta
    dsimp only at hMeta
    rw [Array.getElem?_eq_getElem hjLt] at hMeta
    dsimp only at hMeta
    change (match p.decode.bind decodeK302FullCert with | none => false | some _ => _) = true at hMeta
    rw [hDec] at hMeta; dsimp only [Option.bind] at hMeta; rw [hCert] at hMeta
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.contains_eq_mem, Bool.not_eq_true', List.isEmpty_iff] at hMeta
    rcases hMeta with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN, hB⟩, hE1⟩, hGm⟩, hGt⟩, hGmm⟩, hAc4⟩, hAc6⟩, hAP⟩, hNonMir⟩, hMir⟩, hSpl⟩
    refine ⟨p, data, cert, hPay, hDec, hCert, hN, hB, hE1, hGm, hGt, hGmm, hAc4, hAc6, hAP, ?_, ?_, ?_⟩
    · intro hM hS
      rcases hNonMir with (hM' | hS') | hNil
      · rw [hM] at hM'; cases hM'
      · rw [hS] at hS'; cases hS'
      · exact hNil
    · intro hM b hb
      rcases hMir with hM' | hAll
      · rw [hM] at hM'; cases hM'
      · simpa using hAll b hb
    · intro sp hsp q hq hBIdx b hb
      have h1 := hSpl sp hsp q (List.mem_range.mpr hq); rw [hBIdx] at h1; simp only [beq_self_eq_true, ↓reduceIte] at h1
      have h2 := List.all_eq_true.mp h1 b hb; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h2; exact h2

theorem d2BundleGuard_of_fixed_nonSplit
    {spec : D2BundleSpec} (hNS : spec.isCanonicalSplit = false)
    (hNotInSplit : ∀ sp ∈ d2Split33Table, spec.bundleIdx ∉ sp.bundleIdxs)
    (hg : D2BundleGuardFixed spec) : D2BundleGuard spec := by
  obtain ⟨pl, data, cert, hPay, hDec, hCert, hN, hB, hE1, hGm, hGt, hGmm, hAc4, hAc6, hAP, hNil, hMir, _⟩ := hg
  refine ⟨pl, data, cert, hPay, hDec, hCert, hN, hB, hE1, hGm, hGt, hGmm, hAc4, hAc6, hAP,
    fun hM _ => hNil hM hNS, hMir, fun sp hsp q hq hBIdx =>
      (hNotInSplit sp hsp (hBIdx ▸ List.getD_eq_getElem sp.bundleIdxs 0 hq ▸ List.getElem_mem hq)).elim⟩

theorem d2Split33_owners_cover_all13 :
    d2Split33Table.all (fun sp =>
      let canon := enumCanonByL sp.a0 sp.a1
      decide (canon.length = sp.owners.length) &&
      (List.range canon.length).all (fun i =>
        match sp.owners[i]? with | some o => decide (o < sp.bundleIdxs.length) | none => false)) = true := by
  have hlen : ∀ a0 a1, (enumCanonByL a0 a1).length =
      ((DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.enumerateD2Buckets [(a0, a1)] 17 3 3 3 1 0 0).filter
        DiskCovering.N30.Lower.Combinatorics.CoveragePartition.D2Bucket.isCanonical).length := fun a0 a1 => by
    unfold enumCanonByL; exact List.length_mergeSort ..
  simp only [hlen]
  decide +kernel

theorem d2Split33_pair_covered_all13 (hSG : D2SectorGuardsFixed) :
    ∀ sp ∈ d2Split33Table, ∀ b ∈ enumCanonByL sp.a0 sp.a1,
      ∃ (p : Nat) (_ : p < sp.bundleIdxs.length) (pl : Payload) (data : Array Int) (cert : K302FullCert),
        checkK302PayloadFullTight d2Oracle pl = true ∧
        pl.decode = some data ∧ decodeK302FullCert data = some cert ∧
        ofCovBucket b ∉ cert.exclBkts := by
  have hMeta : d2Split33Table.all (fun sp => (List.range sp.bundleIdxs.length).all fun p =>
      let bi := sp.bundleIdxs.getD p 0
      match d2BundleTable[bi]? with | none => false | some s => decide (bi < 60) && (s.bundleIdx == bi)) = true := by
    decide +kernel
  intro sp hsp b hb
  have hCov := List.all_eq_true.mp d2Split33_owners_cover_all13 sp hsp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCov
  rcases hCov with ⟨hLen, hOwn⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hIL : i < sp.owners.length := by rw [← hLen]; exact hi
  have hOi := hOwn i (List.mem_range.mpr hi); rw [List.getElem?_eq_getElem hIL] at hOi; simp only [decide_eq_true_eq] at hOi
  set p := sp.owners[i]'hIL
  have hM := List.all_eq_true.mp (List.all_eq_true.mp hMeta sp hsp) p (List.mem_range.mpr hOi)
  dsimp only at hM; set bi := sp.bundleIdxs.getD p 0
  have hlt : bi < d2BundleTable.length := by
    cases h : d2BundleTable[bi]? with | none => simp [h] at hM | some _ => exact (List.getElem?_eq_some_iff.mp h).1
  have hlt60 : bi < 60 := by rw [← d2BundleTable_summary_ok.1]; exact hlt
  rw [List.getElem?_eq_getElem hlt] at hM; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hM
  obtain ⟨pl, data, cert, hPay, hDec, hCert, _, _, _, _, _, _, _, _, _, _, _, hExSpl⟩ := hSG bi hlt60
  refine ⟨p, hOi, pl, data, cert, hPay, hDec, hCert, hExSpl sp hsp p hOi hM.2.symm _ ?_⟩
  unfold selectOwned; rw [List.mem_filterMap]
  refine ⟨((enumCanonByL sp.a0 sp.a1)[i]'hi, sp.owners[i]'hIL), ?_, by simp [p]⟩
  rw [List.mem_iff_getElem]; exact ⟨i, by simp [hi, hIL], by simp⟩

end

end DiskCovering.N30.Lower.Residual.Bridges.NativeSectorDPFull
