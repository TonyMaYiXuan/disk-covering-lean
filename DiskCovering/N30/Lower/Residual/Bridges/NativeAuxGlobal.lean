module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Energy.Schur.HermitianSchurNative
public import DiskCovering.N30.Lower.NativeKernel
public import DiskCovering.N30.Lower.Residual.Bridges.AuxNative
public import DiskCovering.N30.Lower.Residual.OneDeep.ExclusionBridge
public import DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative
import Mathlib.Tactic

@[expose] public section

/-!
Direct kernel-proved equivalence and soundness bridge connecting the compiled
pure-`Init` computational kernel `DiskCovering.N30.Lower.NativeKernel` to the
formal soundness bridges `Bridges.AuxNative`, `OneDeep.ExclusionBridge`, and
`Bridges.GlobalOracleNative`:

1. **Shared `IntStream` & `FixedIv` Backend (`nkIvOps`)**:
   - Proves exact equality between `NativeKernel.IntStream` and the stream
     primitives in `Bridges.AuxNative` and `Bridges.GlobalOracleNative`.
   - Proves exact isomorphism between `NativeKernel.VoronoiK2.FixedIv` and
     `FixedInterval.FixedIv` / `Bridges.AuxNative.{mulFast, sqFast, sinCosPtFast,
     asinFast}`, proves real-analytic containment of `sinCosIvFast`, and
     constructs the certified `Bridges.GlobalOracleNative.IvOps` instance `nkIvOps` with
     `nkIvOps_sound: nkIvOps.Sound`.
2. **Bank 1A — One-Deep Ring (`Certificates/RingCover/Part00Online`, `VoronoiD1`)**:
   - Proves exact equality of `NativeKernel.VoronoiD1.checkD1RingLeavesFromArray`
     and `checkD1SlabPartitionFromArray` with `Bridges.AuxNative`, lifting to
     `CompactStream.Payload`-parameterized soundness and `OneDeep.ExclusionBridge`
     40-row exclusion.
3. **Bank 1B — Nine Typed Frontend Checkers (`RingCover/Part01`, `VoronoiFrontend`)**:
   - Proves exact equality of all nine `NativeKernel.VoronoiFrontend.check*FromArray`
     entry points (including `checkOOOBundleFromArray` via exact `asin` parity)
     with `Bridges.AuxNative`, exporting per-bundle and combined 9-bundle
     `CompactStream.Payload` soundness theorems.
4. **Bank 1C — Partition Tree & Physical-Price Leaves (`PartitionTree`, `VoronoiK3`)**:
   - Proves exact equality of `NativeKernel.VoronoiK3.checkPartitionTreeBundleFromArray`
     and `checkPhysLeafFromArray` with `Bridges.AuxNative`, chaining directly to
     `partition_tree_bundle_payload_excluded` and `phys_leaf_payload_excluded`.
5. **Bank 2 — K5 Hermitian & Schur-RLT (`GlobalOracle`, `VoronoiK5`)**:
   - Proves exact equality of `NativeKernel.VoronoiK5.checkHermitianBundleFromArray`
     and `checkSchurBundleFromArray` with `Bridges.GlobalOracleNative` specialized at
     `nkIvOps`, exporting `CompactStream.Payload`-parameterized soundness and
     exclusion theorems.
6. **non-unfolding Shard-Extraction Lemmas**:
   - Provides constant-time extractors for `Certificates.RingCover.Part00Online`, `RingCover.Part01`,
     `PartitionTree`, and `GlobalOracle` that never unfold irreducible payload
     constants.

All theorems are universally parameterized over abstract `CompactStream.Payload`
values (zero shard payload literals inlined).
-/

namespace DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal

open DiskCovering.Exact.Certificate
open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Energy.Schur
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Exact.FixedInterval (S piLo piHi halfPiLo halfPiHi)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
  (S_pos_real S_ne_zero_real contains_iff_mul)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks (q30Num q30Den)

/-! ## Section 1: Pure `IntStream` & `FixedIv` Equivalence + Certified `nkIvOps` -/

/-! ### 1.1 `NativeKernel.IntStream` ↔ `Bridges.AuxNative` & `Bridges.GlobalOracleNative` -/

private theorem option_bind_congr_map {α β γ δ : Type} {f : α → β} {g : γ → δ}
    {ox : Option α} {oy : Option β} {k1 : α → Option γ} {k2 : β → Option δ}
    (h1 : ox.map f = oy) (h2 : ∀ a : α, (k1 a).map g = k2 (f a)) :
    (ox >>= k1).map g = (oy >>= k2) := by
  cases ox with
  | none => cases h1; rfl
  | some a => cases h1; exact h2 a

private theorem option_bind_congr_eq_map {α γ δ : Type} {g : γ → δ}
    {ox oy : Option α} {k1 : α → Option γ} {k2 : α → Option δ}
    (h1 : ox = oy) (h2 : ∀ a : α, (k1 a).map g = k2 a) :
    (ox >>= k1).map g = (oy >>= k2) := by
  subst h1
  cases ox with
  | none => rfl
  | some a => exact h2 a

private theorem option_bind_congr_same {α γ : Type}
    {ox oy : Option α} {k1 k2 : α → Option γ}
    (h1 : ox = oy) (h2 : ∀ a : α, k1 a = k2 a) :
    (ox >>= k1) = (oy >>= k2) := by
  subst h1
  cases ox with
  | none => rfl
  | some a => exact h2 a

private theorem option_map_ite_none {α β : Type} (f : α → β) {b1 b2 : Bool} (hb : b1 = b2) (x : α) :
    (if b1 = true then some x else none).map f = (if b2 = true then some (f x) else none) := by
  subst hb; cases b1 <;> rfl

theorem nk_allIdxAux_eq_aux (n i : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.allIdxAux n i f = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.allIdxAux n i f := by
  unfold NativeKernel.IntStream.allIdxAux DiskCovering.N30.Lower.Residual.Bridges.AuxNative.allIdxAux
  split_ifs with h1 h2
  · exact nk_allIdxAux_eq_aux n (i + 1) f
  · rfl
  · rfl
termination_by n - i

theorem nk_allIdx_eq_aux (n : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.allIdx n f = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.allIdx n f :=
  nk_allIdxAux_eq_aux n 0 f

theorem nk_anyIdxAux_eq_aux (n i : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.anyIdxAux n i f = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.anyIdxAux n i f := by
  unfold NativeKernel.IntStream.anyIdxAux DiskCovering.N30.Lower.Residual.Bridges.AuxNative.anyIdxAux
  split_ifs with h1 h2
  · rfl
  · exact nk_anyIdxAux_eq_aux n (i + 1) f
  · rfl
termination_by n - i

theorem nk_anyIdx_eq_aux (n : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.anyIdx n f = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.anyIdx n f :=
  nk_anyIdxAux_eq_aux n 0 f

theorem nk_allArrayAux_map_aux {α β : Type} (g : α → β) (a : Array α) (i : Nat)
    (f1 : α → Bool) (f2 : β → Bool) (hf : ∀ x : α, f1 x = f2 (g x)) :
    NativeKernel.IntStream.allArrayAux a i f1 =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.allArrayAux (a.map g) i f2 := by
  unfold NativeKernel.IntStream.allArrayAux DiskCovering.N30.Lower.Residual.Bridges.AuxNative.allArrayAux
  by_cases h : i < a.size
  · have hm : i < (a.map g).size := by simpa using h
    simp only [h, hm, ↓reduceDIte, Array.getElem_map, ← hf]
    split_ifs
    · exact nk_allArrayAux_map_aux g a (i + 1) f1 f2 hf
    · rfl
  · have hm : ¬ (i < (a.map g).size) := by simpa using h
    simp only [h, hm, ↓reduceDIte]
termination_by a.size - i

theorem nk_allArray_map_aux {α β : Type} (g : α → β) (a : Array α)
    (f1 : α → Bool) (f2 : β → Bool) (hf : ∀ x : α, f1 x = f2 (g x)) :
    NativeKernel.IntStream.allArray a f1 =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.allArray (a.map g) f2 :=
  nk_allArrayAux_map_aux g a 0 f1 f2 hf

theorem nk_allArray_eq_aux {α : Type} (a : Array α) (f : α → Bool) :
    NativeKernel.IntStream.allArray a f = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.allArray a f := by
  simpa [Array.map_id] using nk_allArray_map_aux id a f f (fun _ => rfl)

theorem nk_sumBoundIdxsAux_eq_aux (bounds : Array Int) (idxs : Array Nat) (pos : Nat) (acc : Int) :
    NativeKernel.IntStream.sumBoundIdxsAux bounds idxs pos acc =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumBoundIdxsAux bounds idxs pos acc := by
  unfold NativeKernel.IntStream.sumBoundIdxsAux DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumBoundIdxsAux
  by_cases h1 : pos < idxs.size
  · simp only [h1, ↓reduceDIte]
    split_ifs
    · rfl
    · exact nk_sumBoundIdxsAux_eq_aux bounds idxs (pos + 1) _
  · simp only [h1, ↓reduceDIte]
termination_by idxs.size - pos

theorem nk_sumBoundIdxsArr_eq_aux (bounds : Array Int) (idxs : Array Nat) :
    NativeKernel.IntStream.sumBoundIdxsArr bounds idxs =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumBoundIdxsArr bounds idxs :=
  nk_sumBoundIdxsAux_eq_aux bounds idxs 0 0

theorem nk_readInt_eq_aux (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readInt data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data pos := rfl

theorem nk_readNat_eq_aux (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readNat data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data pos := rfl

theorem nk_readBool_eq_aux (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readBool data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readBool data pos := rfl

theorem nk_readRat_eq_aux (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readRat data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readRat data pos := rfl

theorem nk_readNatPair_eq_aux (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readNatPair data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNatPair data pos := rfl

theorem nk_readIntPair_eq_aux (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readIntPair data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readIntPair data pos := rfl

theorem nk_readNatIntPair_eq_aux (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readNatIntPair data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNatIntPair data pos := rfl

theorem nk_readNatTriple_eq_aux (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readNatTriple data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNatTriple data pos := rfl

theorem nk_readNatNatInt_eq_aux (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readNatNatInt data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNatNatInt data pos := rfl

theorem nk_readArrayAux_map_aux {α β : Type} (f : α → β)
    (r1 : Array Int → Nat → Option (α × Nat))
    (r2 : Array Int → Nat → Option (β × Nat))
    (data : Array Int)
    (hr : ∀ pos : Nat, (r1 data pos).map (fun x => (f x.1, x.2)) = r2 data pos) :
    ∀ (rem pos : Nat) (acc : Array α),
      (NativeKernel.IntStream.readArrayAux r1 data rem pos acc).map (fun x => (x.1.map f, x.2)) =
        DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArrayAux r2 data rem pos (acc.map f)
  | 0, _, _ => rfl
  | rem + 1, pos, acc => by
    unfold NativeKernel.IntStream.readArrayAux DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArrayAux
    have hpos := hr pos
    cases h1 : r1 data pos with
    | none =>
      rw [h1] at hpos
      simp only [Option.map_none] at hpos
      rw [← hpos]; rfl
    | some xp =>
      rcases xp with ⟨x, pos'⟩
      rw [h1] at hpos
      simp only [Option.map_some] at hpos
      rw [← hpos]
      simpa [Array.map_push] using nk_readArrayAux_map_aux f r1 r2 data hr rem pos' (acc.push x)

theorem nk_readArray_map_aux {α β : Type} (f : α → β)
    (r1 : Array Int → Nat → Option (α × Nat))
    (r2 : Array Int → Nat → Option (β × Nat))
    (data : Array Int) (pos : Nat)
    (hr : ∀ p : Nat, (r1 data p).map (fun x => (f x.1, x.2)) = r2 data p) :
    (NativeKernel.IntStream.readArray r1 data pos).map (fun x => (x.1.map f, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArray r2 data pos := by
  unfold NativeKernel.IntStream.readArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArray
  rw [nk_readNat_eq_aux]
  cases DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data pos with
  | none => rfl
  | some np =>
    rcases np with ⟨n, p1⟩
    simpa [Array.map_empty] using
      nk_readArrayAux_map_aux f r1 r2 data hr n p1 (Array.emptyWithCapacity n)

theorem nk_readList_map_aux {α β : Type} (f : α → β)
    (r1 : Array Int → Nat → Option (α × Nat))
    (r2 : Array Int → Nat → Option (β × Nat))
    (data : Array Int) (pos : Nat)
    (hr : ∀ p : Nat, (r1 data p).map (fun x => (f x.1, x.2)) = r2 data p) :
    (NativeKernel.IntStream.readList r1 data pos).map (fun x => (x.1.map f, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readList r2 data pos := by
  unfold NativeKernel.IntStream.readList DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readList
  have h := nk_readArray_map_aux f r1 r2 data pos hr
  cases h1 : NativeKernel.IntStream.readArray r1 data pos with
  | none =>
    rw [h1] at h; simp only [Option.map_none] at h; rw [← h]; rfl
  | some ap =>
    rcases ap with ⟨arr, p1⟩
    rw [h1] at h; simp only [Option.map_some] at h; rw [← h]
    simp [Array.toList_map]

theorem nk_readArray_eq_aux {α : Type}
    (r1 r2 : Array Int → Nat → Option (α × Nat)) (data : Array Int) (pos : Nat)
    (hr : ∀ p : Nat, r1 data p = r2 data p) :
    NativeKernel.IntStream.readArray r1 data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArray r2 data pos := by
  have h := nk_readArray_map_aux id r1 r2 data pos (fun p => by
    rw [hr p]; cases r2 data p <;> rfl)
  simpa [Array.map_id] using h

theorem nk_readList_eq_aux {α : Type}
    (r1 r2 : Array Int → Nat → Option (α × Nat)) (data : Array Int) (pos : Nat)
    (hr : ∀ p : Nat, r1 data p = r2 data p) :
    NativeKernel.IntStream.readList r1 data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readList r2 data pos := by
  have h := nk_readList_map_aux id r1 r2 data pos (fun p => by
    rw [hr p]; cases r2 data p <;> rfl)
  simpa [List.map_id] using h

theorem nk_readIntArray_eq_aux (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readIntArray data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readIntArray data pos :=
  nk_readArray_eq_aux _ _ data pos (fun _ => rfl)

theorem nk_readNatArray_eq_aux (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readNatArray data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNatArray data pos :=
  nk_readArray_eq_aux _ _ data pos (fun _ => rfl)

theorem nk_allIdxAux_eq_k5 (n i : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.allIdxAux n i f = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.allIdxAux n i f := by
  unfold NativeKernel.IntStream.allIdxAux DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.allIdxAux
  split_ifs with h1 h2
  · exact nk_allIdxAux_eq_k5 n (i + 1) f
  · rfl
  · rfl
termination_by n - i

theorem nk_allIdx_eq_k5 (n : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.allIdx n f = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.allIdx n f :=
  nk_allIdxAux_eq_k5 n 0 f

theorem nk_anyIdxAux_eq_k5 (n i : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.anyIdxAux n i f = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.anyIdxAux n i f := by
  unfold NativeKernel.IntStream.anyIdxAux DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.anyIdxAux
  split_ifs with h1 h2
  · rfl
  · exact nk_anyIdxAux_eq_k5 n (i + 1) f
  · rfl
termination_by n - i

theorem nk_anyIdx_eq_k5 (n : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.anyIdx n f = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.anyIdx n f :=
  nk_anyIdxAux_eq_k5 n 0 f

theorem nk_allArrayAux_map_k5 {α β : Type} (g : α → β) (a : Array α) (i : Nat)
    (f1 : α → Bool) (f2 : β → Bool) (hf : ∀ x : α, f1 x = f2 (g x)) :
    NativeKernel.IntStream.allArrayAux a i f1 =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.allArrayAux (a.map g) i f2 := by
  unfold NativeKernel.IntStream.allArrayAux DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.allArrayAux
  by_cases h : i < a.size
  · have hm : i < (a.map g).size := by simpa using h
    simp only [h, hm, ↓reduceDIte, Array.getElem_map, ← hf]
    split_ifs
    · exact nk_allArrayAux_map_k5 g a (i + 1) f1 f2 hf
    · rfl
  · have hm : ¬ (i < (a.map g).size) := by simpa using h
    simp only [h, hm, ↓reduceDIte]
termination_by a.size - i

theorem nk_allArray_map_k5 {α β : Type} (g : α → β) (a : Array α)
    (f1 : α → Bool) (f2 : β → Bool) (hf : ∀ x : α, f1 x = f2 (g x)) :
    NativeKernel.IntStream.allArray a f1 = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.allArray (a.map g) f2 :=
  nk_allArrayAux_map_k5 g a 0 f1 f2 hf

theorem nk_allArray_eq_k5 {α : Type} (a : Array α) (f : α → Bool) :
    NativeKernel.IntStream.allArray a f = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.allArray a f := by
  simpa [Array.map_id] using nk_allArray_map_k5 id a f f (fun _ => rfl)

theorem nk_readArrayAux_map_k5 {α β : Type} (f : α → β)
    (r1 : Array Int → Nat → Option (α × Nat))
    (r2 : Array Int → Nat → Option (β × Nat))
    (data : Array Int)
    (hr : ∀ pos : Nat, (r1 data pos).map (fun x => (f x.1, x.2)) = r2 data pos) :
    ∀ (rem pos : Nat) (acc : Array α),
      (NativeKernel.IntStream.readArrayAux r1 data rem pos acc).map (fun x => (x.1.map f, x.2)) =
        DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readArrayAux r2 data rem pos (acc.map f)
  | 0, _, _ => rfl
  | rem + 1, pos, acc => by
    unfold NativeKernel.IntStream.readArrayAux DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readArrayAux
    have hpos := hr pos
    cases h1 : r1 data pos with
    | none =>
      rw [h1] at hpos; simp only [Option.map_none] at hpos; rw [← hpos]; rfl
    | some xp =>
      rcases xp with ⟨x, pos'⟩
      rw [h1] at hpos; simp only [Option.map_some] at hpos; rw [← hpos]
      simpa [Array.map_push] using nk_readArrayAux_map_k5 f r1 r2 data hr rem pos' (acc.push x)

theorem nk_readArray_map_k5 {α β : Type} (f : α → β)
    (r1 : Array Int → Nat → Option (α × Nat))
    (r2 : Array Int → Nat → Option (β × Nat))
    (data : Array Int) (pos : Nat)
    (hr : ∀ p : Nat, (r1 data p).map (fun x => (f x.1, x.2)) = r2 data p) :
    (NativeKernel.IntStream.readArray r1 data pos).map (fun x => (x.1.map f, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readArray r2 data pos := by
  unfold NativeKernel.IntStream.readArray DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readArray
  change (match DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readNat data pos with
    | none => none
    | some (n, p1) =>
      NativeKernel.IntStream.readArrayAux r1 data n p1 (Array.emptyWithCapacity n)).map _ = _
  cases DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readNat data pos with
  | none => rfl
  | some np =>
    rcases np with ⟨n, p1⟩
    simpa [Array.map_empty] using
      nk_readArrayAux_map_k5 f r1 r2 data hr n p1 (Array.emptyWithCapacity n)

theorem nk_readList_map_k5 {α β : Type} (f : α → β)
    (r1 : Array Int → Nat → Option (α × Nat))
    (r2 : Array Int → Nat → Option (β × Nat))
    (data : Array Int) (pos : Nat)
    (hr : ∀ p : Nat, (r1 data p).map (fun x => (f x.1, x.2)) = r2 data p) :
    (NativeKernel.IntStream.readList r1 data pos).map (fun x => (x.1.map f, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readList r2 data pos := by
  unfold NativeKernel.IntStream.readList DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readList
  have h := nk_readArray_map_k5 f r1 r2 data pos hr
  cases h1 : NativeKernel.IntStream.readArray r1 data pos with
  | none =>
    rw [h1] at h; simp only [Option.map_none] at h; rw [← h]; rfl
  | some ap =>
    rcases ap with ⟨arr, p1⟩
    rw [h1] at h; simp only [Option.map_some] at h; rw [← h]
    simp [Array.toList_map]

theorem nk_readArray_eq_k5 {α : Type}
    (r1 r2 : Array Int → Nat → Option (α × Nat)) (data : Array Int) (pos : Nat)
    (hr : ∀ p : Nat, r1 data p = r2 data p) :
    NativeKernel.IntStream.readArray r1 data pos = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readArray r2 data pos := by
  have h := nk_readArray_map_k5 id r1 r2 data pos (fun p => by
    rw [hr p]; cases r2 data p <;> rfl)
  simpa [Array.map_id] using h

theorem nk_readIntArray_eq_k5 (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readIntArray data pos = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readIntArray data pos :=
  nk_readArray_eq_k5 _ _ data pos (fun _ => rfl)

theorem nk_readNatArray_eq_k5 (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readNatArray data pos = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readNatArray data pos :=
  nk_readArray_eq_k5 _ _ data pos (fun _ => rfl)

/-! ### 1.2 `NativeKernel.VoronoiK2.FixedIv` Isomorphism & `nkIvOps` Soundness -/

def ofNKIv (a : NativeKernel.VoronoiK2.FixedIv) : DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv := ⟨a.lo, a.hi⟩
def toNKIv (a : DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv) : NativeKernel.VoronoiK2.FixedIv := ⟨a.lo, a.hi⟩

@[simp] theorem ofNKIv_toNKIv (a : DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv) : ofNKIv (toNKIv a) = a := by
  cases a; rfl

@[simp] theorem toNKIv_ofNKIv (a : NativeKernel.VoronoiK2.FixedIv) : toNKIv (ofNKIv a) = a := by
  cases a; rfl

theorem ofNKIv_zero : ofNKIv NativeKernel.VoronoiK2.FixedIv.zero = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.zero := rfl
theorem ofNKIv_one : ofNKIv NativeKernel.VoronoiK2.FixedIv.one = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.one := rfl
theorem ofNKIv_pi : ofNKIv NativeKernel.VoronoiK2.FixedIv.pi = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.pi := rfl
theorem ofNKIv_halfPi : ofNKIv NativeKernel.VoronoiK2.FixedIv.halfPi = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.halfPi := rfl
theorem ofNKIv_twoPi : ofNKIv NativeKernel.VoronoiK2.FixedIv.twoPi = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.twoPi := rfl
theorem ofNKIv_point (r : Int) : ofNKIv (NativeKernel.VoronoiK2.FixedIv.point r) = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.point r := rfl
theorem ofNKIv_ofInt (k : Int) : ofNKIv (NativeKernel.VoronoiK2.FixedIv.ofInt k) = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofInt k := rfl

theorem ofNKIv_ofFrac (num den : Int) :
    ofNKIv (NativeKernel.VoronoiK2.FixedIv.ofFrac num den) = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofFrac num den := by
  unfold NativeKernel.VoronoiK2.FixedIv.ofFrac DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofFrac
  split_ifs <;> rfl

theorem ofNKIv_ofRat (q : Rat) :
    ofNKIv (NativeKernel.VoronoiK2.FixedIv.ofRat q) = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat q :=
  ofNKIv_ofFrac q.num (Int.ofNat q.den)

theorem ofNKIv_add (a b : NativeKernel.VoronoiK2.FixedIv) :
    ofNKIv (NativeKernel.VoronoiK2.FixedIv.add a b) = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.add (ofNKIv a) (ofNKIv b) := rfl

theorem ofNKIv_neg (a : NativeKernel.VoronoiK2.FixedIv) :
    ofNKIv (NativeKernel.VoronoiK2.FixedIv.neg a) = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.neg (ofNKIv a) := rfl

theorem ofNKIv_sub (a b : NativeKernel.VoronoiK2.FixedIv) :
    ofNKIv (NativeKernel.VoronoiK2.FixedIv.sub a b) = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.sub (ofNKIv a) (ofNKIv b) := rfl

theorem ofNKIv_scaleInt (k : Int) (a : NativeKernel.VoronoiK2.FixedIv) :
    ofNKIv (NativeKernel.VoronoiK2.FixedIv.scaleInt k a) = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.scaleInt k (ofNKIv a) := by
  unfold NativeKernel.VoronoiK2.FixedIv.scaleInt DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.scaleInt
  split_ifs <;> rfl

theorem ofNKIv_divPosInt (a : NativeKernel.VoronoiK2.FixedIv) (d : Int) :
    ofNKIv (NativeKernel.VoronoiK2.FixedIv.divPosInt a d) = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.divPosInt (ofNKIv a) d := rfl

theorem ofNKIv_inv (a : NativeKernel.VoronoiK2.FixedIv) :
    (NativeKernel.VoronoiK2.FixedIv.inv a).map ofNKIv = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.inv (ofNKIv a) := by
  cases a
  unfold NativeKernel.VoronoiK2.FixedIv.inv DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.inv ofNKIv
  split_ifs <;> rfl

theorem ofNKIv_mul (a b : NativeKernel.VoronoiK2.FixedIv) :
    ofNKIv (NativeKernel.VoronoiK2.FixedIv.mul a b) = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.mulFast (ofNKIv a) (ofNKIv b) := by
  cases a; cases b
  unfold NativeKernel.VoronoiK2.FixedIv.mul DiskCovering.N30.Lower.Residual.Bridges.AuxNative.mulFast ofNKIv
  split_ifs <;> rfl

theorem ofNKIv_sq (a : NativeKernel.VoronoiK2.FixedIv) :
    ofNKIv (NativeKernel.VoronoiK2.FixedIv.sq a) = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sqFast (ofNKIv a) := by
  cases a
  unfold NativeKernel.VoronoiK2.FixedIv.sq DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sqFast ofNKIv
  split_ifs <;> rfl

private theorem nk_S_eq : NativeKernel.VoronoiK2.S = S := rfl
private theorem nk_piLo_eq : NativeKernel.VoronoiK2.piLo = piLo := rfl
private theorem nk_piHi_eq : NativeKernel.VoronoiK2.piHi = piHi := rfl
private theorem nk_halfPiLo_eq : NativeKernel.VoronoiK2.halfPiLo = halfPiLo := rfl
private theorem nk_halfPiHi_eq : NativeKernel.VoronoiK2.halfPiHi = halfPiHi := rfl
private theorem nk_fdivPos_eq : NativeKernel.VoronoiK2.fdivPos = DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos := rfl
private theorem nk_trigStep_eq : NativeKernel.VoronoiK2.FixedIv.trigStep = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.trigStep := rfl

theorem nk_upperPiRat_eq (num den : Int) :
    NativeKernel.VoronoiK2.upperPiRat num den = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.upperPiRatFast num den := by
  unfold NativeKernel.VoronoiK2.upperPiRat DiskCovering.N30.Lower.Residual.Bridges.AuxNative.upperPiRatFast
  have h := ofNKIv_mul (NativeKernel.VoronoiK2.FixedIv.ofFrac num den) NativeKernel.VoronoiK2.FixedIv.pi
  rw [ofNKIv_ofFrac, ofNKIv_pi] at h
  exact congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.hi h

private theorem ofNKIv_sinHornerAux (x2 : NativeKernel.VoronoiK2.FixedIv) :
    ∀ (k : Nat) (acc : NativeKernel.VoronoiK2.FixedIv),
      ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinHornerAux x2 k acc) =
        DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinHornerAuxFast (ofNKIv x2) k (ofNKIv acc)
  | 0, _ => rfl
  | k + 1, acc => by
    unfold NativeKernel.VoronoiK2.FixedIv.sinHornerAux DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinHornerAuxFast
    rw [ofNKIv_sinHornerAux x2 k]
    simp only [ofNKIv_sub, ofNKIv_one, ofNKIv_divPosInt, ofNKIv_mul]

private theorem ofNKIv_cosHornerAux (x2 : NativeKernel.VoronoiK2.FixedIv) :
    ∀ (k : Nat) (acc : NativeKernel.VoronoiK2.FixedIv),
      ofNKIv (NativeKernel.VoronoiK2.FixedIv.cosHornerAux x2 k acc) =
        DiskCovering.N30.Lower.Residual.Bridges.AuxNative.cosHornerAuxFast (ofNKIv x2) k (ofNKIv acc)
  | 0, _ => rfl
  | k + 1, acc => by
    unfold NativeKernel.VoronoiK2.FixedIv.cosHornerAux DiskCovering.N30.Lower.Residual.Bridges.AuxNative.cosHornerAuxFast
    rw [ofNKIv_cosHornerAux x2 k]
    simp only [ofNKIv_sub, ofNKIv_one, ofNKIv_divPosInt, ofNKIv_mul]

theorem ofNKIv_sinPtRaw (r : Int) :
    ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinPtRaw r) = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinPtRawFast r := by
  unfold NativeKernel.VoronoiK2.FixedIv.sinPtRaw DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinPtRawFast
  rw [nk_S_eq]
  split_ifs with h
  · unfold NativeKernel.VoronoiK2.FixedIv.sinTaylorIv DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinTaylorIvFast
    have hmul := ofNKIv_mul (NativeKernel.VoronoiK2.FixedIv.point r)
      (NativeKernel.VoronoiK2.FixedIv.sinHornerAux
        (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point r))
        24 NativeKernel.VoronoiK2.FixedIv.one)
    rw [ofNKIv_point, ofNKIv_sinHornerAux, ofNKIv_sq, ofNKIv_point, ofNKIv_one] at hmul
    have hlo := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.lo hmul
    have hhi := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.hi hmul
    simp only [ofNKIv] at hlo hhi ⊢
    rw [hlo, hhi]
  · rfl

theorem ofNKIv_cosPtRaw (r : Int) :
    ofNKIv (NativeKernel.VoronoiK2.FixedIv.cosPtRaw r) = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.cosPtRawFast r := by
  unfold NativeKernel.VoronoiK2.FixedIv.cosPtRaw DiskCovering.N30.Lower.Residual.Bridges.AuxNative.cosPtRawFast
  rw [nk_S_eq]
  split_ifs with h
  · unfold NativeKernel.VoronoiK2.FixedIv.cosTaylorIv DiskCovering.N30.Lower.Residual.Bridges.AuxNative.cosTaylorIvFast
    have hcos := ofNKIv_cosHornerAux
      (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point r))
      24 NativeKernel.VoronoiK2.FixedIv.one
    rw [ofNKIv_sq, ofNKIv_point, ofNKIv_one] at hcos
    have hlo := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.lo hcos
    have hhi := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.hi hcos
    simp only [ofNKIv] at hlo hhi ⊢
    rw [hlo, hhi]
  · rfl

private theorem nk_buildTrigTabAux_eq :
    ∀ (rem k : Nat) (acc : Array (NativeKernel.VoronoiK2.FixedIv × NativeKernel.VoronoiK2.FixedIv)),
      (NativeKernel.VoronoiK2.FixedIv.buildTrigTabAux rem k acc).map (fun p => (ofNKIv p.1, ofNKIv p.2)) =
        DiskCovering.N30.Lower.Residual.Bridges.AuxNative.buildTrigTabAux rem k (acc.map (fun p => (ofNKIv p.1, ofNKIv p.2)))
  | 0, _, _ => rfl
  | rem + 1, k, acc => by
    unfold NativeKernel.VoronoiK2.FixedIv.buildTrigTabAux DiskCovering.N30.Lower.Residual.Bridges.AuxNative.buildTrigTabAux
    rw [nk_buildTrigTabAux_eq rem (k + 1), nk_trigStep_eq]
    simp only [Array.map_push, ofNKIv_sinPtRaw, ofNKIv_cosPtRaw]

private theorem nk_trigTab_eq :
    NativeKernel.VoronoiK2.FixedIv.trigTab.map (fun p => (ofNKIv p.1, ofNKIv p.2)) = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.trigTab := by
  unfold NativeKernel.VoronoiK2.FixedIv.trigTab DiskCovering.N30.Lower.Residual.Bridges.AuxNative.trigTab
  have hemp : (Array.emptyWithCapacity
      (α := NativeKernel.VoronoiK2.FixedIv × NativeKernel.VoronoiK2.FixedIv) 514).map
      (fun p => (ofNKIv p.1, ofNKIv p.2)) = Array.emptyWithCapacity 514 := by
    simp [Array.emptyWithCapacity]
  rw [nk_buildTrigTabAux_eq, hemp]

private theorem array_getElem_of_map_eq {α β : Type} (f : α → β) (a : Array α) (b : Array β)
    (heq : a.map f = b) (k : Nat) (hk : k < a.size) :
    f a[k] = b[k]'(by rw [← heq, Array.size_map]; exact hk) := by
  subst heq; simp

private theorem ofNKIv_clampUnit_pair (a : NativeKernel.VoronoiK2.FixedIv)
    (b : DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv) (h : ofNKIv a = b) :
    ofNKIv ⟨max (-NativeKernel.VoronoiK2.S) a.lo, min NativeKernel.VoronoiK2.S a.hi⟩ =
      ⟨max (-S) b.lo, min S b.hi⟩ := by
  have hlo := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.lo h
  have hhi := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.hi h
  simp only [ofNKIv] at hlo hhi ⊢
  rw [nk_S_eq, hlo, hhi]

private theorem ofNKIv_clampUnit_pad (a : NativeKernel.VoronoiK2.FixedIv)
    (b : DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv) (h : ofNKIv a = b) :
    ofNKIv ⟨max (-NativeKernel.VoronoiK2.S) (a.lo - 1), min NativeKernel.VoronoiK2.S (a.hi + 1)⟩ =
      ⟨max (-S) (b.lo - 1), min S (b.hi + 1)⟩ := by
  have hlo := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.lo h
  have hhi := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.hi h
  simp only [ofNKIv] at hlo hhi ⊢
  rw [nk_S_eq, hlo, hhi]

private theorem ofNKIv_sinCosPtFastPos (r : Int) :
    (ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos r).1,
     ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos r).2) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinCosPtFastPos r := by
  unfold NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinCosPtFastPos
  rw [nk_fdivPos_eq, nk_trigStep_eq]
  have hmap0 := nk_trigTab_eq
  generalize NativeKernel.VoronoiK2.FixedIv.trigTab = tab1 at hmap0 ⊢
  generalize DiskCovering.N30.Lower.Residual.Bridges.AuxNative.trigTab = tab2 at hmap0 ⊢
  subst hmap0
  dsimp only
  set k : Nat := (DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos (r + DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos DiskCovering.N30.Lower.Residual.Bridges.AuxNative.trigStep 2)
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.trigStep).toNat
  by_cases hk : k < tab1.size
  · have hk' : k < (tab1.map (fun p => (ofNKIv p.1, ofNKIv p.2))).size := by simpa using hk
    simp only [hk, hk', ↓reduceDIte, Array.getElem_map]
    split_ifs with h0 h1
    · rfl
    · set h := r - Int.ofNat k * DiskCovering.N30.Lower.Residual.Bridges.AuxNative.trigStep
      have hsh0 :
          ofNKIv (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.point h)
            (NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one
              (NativeKernel.VoronoiK2.FixedIv.divPosInt
                (NativeKernel.VoronoiK2.FixedIv.mul
                  (NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one
                    (NativeKernel.VoronoiK2.FixedIv.divPosInt
                      (NativeKernel.VoronoiK2.FixedIv.mul
                        (NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one
                          (NativeKernel.VoronoiK2.FixedIv.divPosInt
                            (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point h)) 42))
                        (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point h))) 20))
                  (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point h))) 6))) =
          DiskCovering.N30.Lower.Residual.Bridges.AuxNative.mulFast (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.point h)
            (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.sub DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.one
              (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.divPosInt
                (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.mulFast
                  (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.sub DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.one
                    (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.divPosInt
                      (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.mulFast
                        (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.sub DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.one
                          (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.divPosInt
                            (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sqFast (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.point h)) 42))
                        (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sqFast (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.point h))) 20))
                  (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sqFast (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.point h))) 6)) := by
        simp only [ofNKIv_mul, ofNKIv_sub, ofNKIv_one, ofNKIv_divPosInt, ofNKIv_sq, ofNKIv_point]
      have hch0 :
          ofNKIv (NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one
            (NativeKernel.VoronoiK2.FixedIv.divPosInt
              (NativeKernel.VoronoiK2.FixedIv.mul
                (NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one
                  (NativeKernel.VoronoiK2.FixedIv.divPosInt
                    (NativeKernel.VoronoiK2.FixedIv.mul
                      (NativeKernel.VoronoiK2.FixedIv.sub NativeKernel.VoronoiK2.FixedIv.one
                        (NativeKernel.VoronoiK2.FixedIv.divPosInt
                          (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point h)) 30))
                      (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point h))) 12))
                (NativeKernel.VoronoiK2.FixedIv.sq (NativeKernel.VoronoiK2.FixedIv.point h))) 2)) =
          DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.sub DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.one
            (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.divPosInt
              (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.mulFast
                (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.sub DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.one
                  (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.divPosInt
                    (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.mulFast
                      (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.sub DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.one
                        (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.divPosInt
                          (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sqFast (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.point h)) 30))
                      (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sqFast (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.point h))) 12))
                (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sqFast (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.point h))) 2) := by
        simp only [ofNKIv_mul, ofNKIv_sub, ofNKIv_one, ofNKIv_divPosInt, ofNKIv_sq, ofNKIv_point]
      have hsh := ofNKIv_clampUnit_pad _ _ hsh0
      have hch := ofNKIv_clampUnit_pad _ _ hch0
      dsimp only
      refine Prod.ext (ofNKIv_clampUnit_pair _ _ ?_) (ofNKIv_clampUnit_pair _ _ ?_)
      · rw [ofNKIv_add, ofNKIv_mul, ofNKIv_mul, hch, hsh]
      · rw [ofNKIv_sub, ofNKIv_mul, ofNKIv_mul, hch, hsh]
    · exact Prod.ext (ofNKIv_sinPtRaw r) (ofNKIv_cosPtRaw r)
  · have hk' : ¬ (k < (tab1.map (fun p => (ofNKIv p.1, ofNKIv p.2))).size) := by simpa using hk
    simp only [hk, hk', ↓reduceDIte]
    exact Prod.ext (ofNKIv_sinPtRaw r) (ofNKIv_cosPtRaw r)

theorem ofNKIv_sinCosPtFast (r : Int) :
    (ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast r).1,
     ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast r).2) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinCosPtFast r := by
  unfold NativeKernel.VoronoiK2.FixedIv.sinCosPtFast DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinCosPtFast
  rw [nk_piHi_eq]
  split_ifs with h1 h2
  · exact ofNKIv_sinCosPtFastPos r
  · have hp := ofNKIv_sinCosPtFastPos (-r)
    rcases hnk : NativeKernel.VoronoiK2.FixedIv.sinCosPtFastPos (-r) with ⟨sp1, cp1⟩
    rcases haux : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinCosPtFastPos (-r) with ⟨sp2, cp2⟩
    rw [hnk, haux] at hp
    simp only [Prod.mk.injEq] at hp
    dsimp only
    exact Prod.ext (by rw [ofNKIv_neg, hp.1]) hp.2
  · exact Prod.ext (ofNKIv_sinPtRaw r) (ofNKIv_cosPtRaw r)

private theorem nk_certAsinLo_eq (y lo : Int) :
    NativeKernel.VoronoiK2.FixedIv.certAsinLo y lo = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.certAsinLoFast y lo := by
  unfold NativeKernel.VoronoiK2.FixedIv.certAsinLo DiskCovering.N30.Lower.Residual.Bridges.AuxNative.certAsinLoFast
  have h := congrArg (fun p : DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv × DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv => p.1.hi) (ofNKIv_sinCosPtFast lo)
  simp only [ofNKIv] at h
  rw [nk_halfPiHi_eq, nk_halfPiLo_eq, h]

private theorem nk_certAsinHi_eq (y hi : Int) :
    NativeKernel.VoronoiK2.FixedIv.certAsinHi y hi = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.certAsinHiFast y hi := by
  unfold NativeKernel.VoronoiK2.FixedIv.certAsinHi DiskCovering.N30.Lower.Residual.Bridges.AuxNative.certAsinHiFast
  have h := congrArg (fun p : DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv × DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv => p.1.lo) (ofNKIv_sinCosPtFast hi)
  simp only [ofNKIv] at h
  rw [nk_halfPiHi_eq, nk_halfPiLo_eq, h]

private theorem nk_bisectBracket_eq (cLo1 cHi1 cLo2 cHi2 : Int → Bool)
    (hLo : ∀ z : Int, cLo1 z = cLo2 z) (hHi : ∀ z : Int, cHi1 z = cHi2 z) :
    ∀ (n : Nat) (lo hi : Int),
      NativeKernel.VoronoiK2.FixedIv.bisectBracket cLo1 cHi1 n lo hi =
        DiskCovering.N30.Lower.Residual.Bridges.AuxNative.bisectBracketFast cLo2 cHi2 n lo hi
  | 0, _, _ => rfl
  | n + 1, lo, hi => by
    unfold NativeKernel.VoronoiK2.FixedIv.bisectBracket DiskCovering.N30.Lower.Residual.Bridges.AuxNative.bisectBracketFast
    rw [nk_fdivPos_eq]
    have hmLo := hLo (DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos (lo + hi) 2)
    have hmHi := hHi (DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos (lo + hi) 2)
    simp only [hmLo, hmHi]
    split_ifs
    · rfl
    · exact nk_bisectBracket_eq cLo1 cHi1 cLo2 cHi2 hLo hHi n _ _
    · exact nk_bisectBracket_eq cLo1 cHi1 cLo2 cHi2 hLo hHi n _ _
    · rfl

private theorem nk_tryMargins_eq (cLo1 cHi1 cLo2 cHi2 : Int → Bool)
    (hLo : ∀ z : Int, cLo1 z = cLo2 z) (hHi : ∀ z : Int, cHi1 z = cHi2 z)
    (est loDom hiDom : Int) :
    ∀ ms : List Int,
      NativeKernel.VoronoiK2.FixedIv.tryMargins cLo1 cHi1 est loDom hiDom ms =
        DiskCovering.N30.Lower.Residual.Bridges.AuxNative.tryMarginsFast cLo2 cHi2 est loDom hiDom ms
  | [] => rfl
  | m :: ms => by
    unfold NativeKernel.VoronoiK2.FixedIv.tryMargins DiskCovering.N30.Lower.Residual.Bridges.AuxNative.tryMarginsFast
    simp only [hLo, hHi]
    split_ifs
    · rfl
    · exact nk_tryMargins_eq cLo1 cHi1 cLo2 cHi2 hLo hHi est loDom hiDom ms

private theorem nk_newtonAsin_eq (y : Int) :
    ∀ (n : Nat) (t : Int), NativeKernel.VoronoiK2.FixedIv.newtonAsin y n t = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.newtonAsinFast y n t
  | 0, _ => rfl
  | n + 1, t => by
    unfold NativeKernel.VoronoiK2.FixedIv.newtonAsin DiskCovering.N30.Lower.Residual.Bridges.AuxNative.newtonAsinFast
    rw [nk_halfPiLo_eq, nk_fdivPos_eq, nk_S_eq]
    set tc := max (-halfPiLo) (min halfPiLo t)
    have hpt := ofNKIv_sinCosPtFast tc
    have hsLo := congrArg (fun p : DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv × DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv => p.1.lo) hpt
    have hsHi := congrArg (fun p : DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv × DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv => p.1.hi) hpt
    have hcLo := congrArg (fun p : DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv × DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv => p.2.lo) hpt
    have hcHi := congrArg (fun p : DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv × DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv => p.2.hi) hpt
    simp only [ofNKIv] at hsLo hsHi hcLo hcHi
    dsimp only
    rw [hsLo, hsHi, hcLo, hcHi]
    split_ifs
    · rfl
    · exact nk_newtonAsin_eq y n _

private theorem nk_findAsinBracket_eq (y : Int) :
    NativeKernel.VoronoiK2.FixedIv.findAsinBracket y = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.findAsinBracketFast y := by
  unfold NativeKernel.VoronoiK2.FixedIv.findAsinBracket DiskCovering.N30.Lower.Residual.Bridges.AuxNative.findAsinBracketFast
  rw [nk_S_eq, nk_halfPiLo_eq, nk_halfPiHi_eq]
  by_cases h1 : y ≤ -S
  · simp [h1]
  · by_cases h2 : S ≤ y
    · simp [h1, h2]
    · by_cases h3 : (y == 0) = true
      · simp [h1, h2, h3]
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [nk_newtonAsin_eq,
            nk_tryMargins_eq _ _ _ _ (nk_certAsinLo_eq y) (nk_certAsinHi_eq y),
            nk_bisectBracket_eq _ _ _ _ (nk_certAsinLo_eq y) (nk_certAsinHi_eq y)]
        rfl

theorem ofNKIv_asinPtRaw (y : Int) :
    ofNKIv (NativeKernel.VoronoiK2.FixedIv.asinPtRaw y) = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.asinPtRawFast y := by
  unfold NativeKernel.VoronoiK2.FixedIv.asinPtRaw DiskCovering.N30.Lower.Residual.Bridges.AuxNative.asinPtRawFast
  rw [nk_findAsinBracket_eq y, nk_halfPiHi_eq]
  dsimp only
  rw [nk_certAsinLo_eq, nk_certAsinHi_eq]
  split_ifs <;> rfl

theorem ofNKIv_asin (a : NativeKernel.VoronoiK2.FixedIv) :
    (NativeKernel.VoronoiK2.FixedIv.asin a).map ofNKIv = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.asinFast (ofNKIv a) := by
  cases a with | mk lo hi =>
  unfold NativeKernel.VoronoiK2.FixedIv.asin DiskCovering.N30.Lower.Residual.Bridges.AuxNative.asinFast ofNKIv
  rw [nk_S_eq]
  split_ifs with h1 h2
  · rfl
  · simp only [Option.map_some, Option.some.injEq]
    exact ofNKIv_asinPtRaw lo
  · simp only [Option.map_some, Option.some.injEq]
    have hlo := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.lo (ofNKIv_asinPtRaw lo)
    have hhi := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.hi (ofNKIv_asinPtRaw hi)
    simp only [ofNKIv] at hlo hhi ⊢
    rw [hlo, hhi]

/-! ### 1.3 Real Containment of `NativeKernel.VoronoiK2.FixedIv.{sin, cos, div}` & `nkIvOps` -/

private theorem nk_sin_mem_of_endpoints {a b x : ℝ}
    (ha7 : -7 ≤ a) (hb7 : b ≤ 7) (hax : a ≤ x) (hxb : x ≤ b) :
    (min (Real.sin a) (Real.sin b) ≤ Real.sin x ∨
      (a ≤ -(Real.pi / 2) ∧ -(Real.pi / 2) ≤ b) ∨
      (a ≤ 3 * (Real.pi / 2) ∧ 3 * (Real.pi / 2) ≤ b)) ∧
    (Real.sin x ≤ max (Real.sin a) (Real.sin b) ∨
      (a ≤ -3 * (Real.pi / 2) ∧ -3 * (Real.pi / 2) ≤ b) ∨
      (a ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ b)) := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (3.15 : ℝ) := by linarith [Real.pi_lt_d2]
  constructor
  · by_cases hle : min (Real.sin a) (Real.sin b) ≤ Real.sin x
    · exact Or.inl hle
    · right
      obtain ⟨c, hcI, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hax, hxb⟩
        Real.continuous_sin.continuousOn
      have hcx : Real.sin c ≤ Real.sin x := hmin ⟨hax, hxb⟩
      have hca : a < c := lt_of_le_of_ne hcI.1 (fun h => by
        subst h; exact hle (le_trans (min_le_left _ _) hcx))
      have hcb : c < b := lt_of_le_of_ne hcI.2 (fun h => by
        subst h; exact hle (le_trans (min_le_right _ _) hcx))
      have hcos0 : Real.cos c = 0 := by
        have hd := (hmin.isLocalMin (Icc_mem_nhds hca hcb)).deriv_eq_zero
        rwa [Real.deriv_sin] at hd
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos0
      have hc7_lo : -7 < c := by linarith
      have hc7_hi : c < 7 := by linarith
      have hk_lo : -3 < k := by
        by_contra h; have hk' : (k : ℝ) ≤ -3 := by exact_mod_cast (le_of_not_gt h)
        nlinarith [hk]
      have hk_hi : k < 2 := by
        by_contra h; have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_not_gt h)
        nlinarith [hk]
      have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · exfalso
        have hs1 : Real.sin c = 1 := by
          rw [hk, show (2 * ((-2 : ℤ) : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 - 2 * Real.pi by
            push_cast; ring, Real.sin_sub_two_pi, Real.sin_pi_div_two]
        linarith [Real.sin_le_one a, min_le_left (Real.sin a) (Real.sin b)]
      · left; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩
      · exfalso
        have hs1 : Real.sin c = 1 := by
          rw [hk, show (2 * ((0 : ℤ) : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 by push_cast; ring,
            Real.sin_pi_div_two]
        linarith [Real.sin_le_one a, min_le_left (Real.sin a) (Real.sin b)]
      · right; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩
  · by_cases hle : Real.sin x ≤ max (Real.sin a) (Real.sin b)
    · exact Or.inl hle
    · right
      obtain ⟨c, hcI, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hax, hxb⟩
        Real.continuous_sin.continuousOn
      have hcx : Real.sin x ≤ Real.sin c := hmax ⟨hax, hxb⟩
      have hca : a < c := lt_of_le_of_ne hcI.1 (fun h => by
        subst h; exact hle (le_trans hcx (le_max_left _ _)))
      have hcb : c < b := lt_of_le_of_ne hcI.2 (fun h => by
        subst h; exact hle (le_trans hcx (le_max_right _ _)))
      have hcos0 : Real.cos c = 0 := by
        have hd := (hmax.isLocalMax (Icc_mem_nhds hca hcb)).deriv_eq_zero
        rwa [Real.deriv_sin] at hd
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos0
      have hc7_lo : -7 < c := by linarith
      have hc7_hi : c < 7 := by linarith
      have hk_lo : -3 < k := by
        by_contra h; have hk' : (k : ℝ) ≤ -3 := by exact_mod_cast (le_of_not_gt h)
        nlinarith [hk]
      have hk_hi : k < 2 := by
        by_contra h; have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_not_gt h)
        nlinarith [hk]
      have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · left; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩
      · exfalso
        have hsm1 : Real.sin c = -1 := by
          rw [hk, show (2 * ((-1 : ℤ) : ℝ) + 1) * Real.pi / 2 = -(Real.pi / 2) by
            push_cast; ring, Real.sin_neg, Real.sin_pi_div_two]
        linarith [Real.neg_one_le_sin a, le_max_left (Real.sin a) (Real.sin b)]
      · right; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩
      · exfalso
        have hsm1 : Real.sin c = -1 := by
          rw [hk, show (2 * ((1 : ℤ) : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 + Real.pi by
            push_cast; ring, Real.sin_add_pi, Real.sin_pi_div_two]
        linarith [Real.neg_one_le_sin a, le_max_left (Real.sin a) (Real.sin b)]

private theorem nk_cos_mem_of_endpoints {a b x : ℝ}
    (ha7 : -7 ≤ a) (hb7 : b ≤ 7) (hax : a ≤ x) (hxb : x ≤ b) :
    (min (Real.cos a) (Real.cos b) ≤ Real.cos x ∨
      (a ≤ -Real.pi ∧ -Real.pi ≤ b) ∨
      (a ≤ Real.pi ∧ Real.pi ≤ b)) ∧
    (Real.cos x ≤ max (Real.cos a) (Real.cos b) ∨
      (a ≤ -2 * Real.pi ∧ -2 * Real.pi ≤ b) ∨
      (a ≤ 0 ∧ 0 ≤ b) ∨
      (a ≤ 2 * Real.pi ∧ 2 * Real.pi ≤ b)) := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (3.15 : ℝ) := by linarith [Real.pi_lt_d2]
  constructor
  · by_cases hle : min (Real.cos a) (Real.cos b) ≤ Real.cos x
    · exact Or.inl hle
    · right
      obtain ⟨c, hcI, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hax, hxb⟩
        Real.continuous_cos.continuousOn
      have hcx : Real.cos c ≤ Real.cos x := hmin ⟨hax, hxb⟩
      have hca : a < c := lt_of_le_of_ne hcI.1 (fun h => by
        subst h; exact hle (le_trans (min_le_left _ _) hcx))
      have hcb : c < b := lt_of_le_of_ne hcI.2 (fun h => by
        subst h; exact hle (le_trans (min_le_right _ _) hcx))
      have hsin0 : Real.sin c = 0 := by
        have hd := (hmin.isLocalMin (Icc_mem_nhds hca hcb)).deriv_eq_zero
        rw [Real.deriv_cos] at hd; linarith
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
      have hc7_lo : -7 < c := by linarith
      have hc7_hi : c < 7 := by linarith
      have hk_lo : -3 < k := by
        by_contra h; have hk' : (k : ℝ) ≤ -3 := by exact_mod_cast (le_of_not_gt h)
        nlinarith [hk]
      have hk_hi : k < 3 := by
        by_contra h; have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_not_gt h)
        nlinarith [hk]
      have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      · exfalso
        have h1 : Real.cos c = 1 := by rw [← hk]; simp [Real.cos_neg, Real.cos_two_pi]
        linarith [Real.cos_le_one a, min_le_left (Real.cos a) (Real.cos b)]
      · left; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩
      · exfalso
        have h1 : Real.cos c = 1 := by rw [← hk]; simp
        linarith [Real.cos_le_one a, min_le_left (Real.cos a) (Real.cos b)]
      · right; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩
      · exfalso
        have h1 : Real.cos c = 1 := by rw [← hk]; simp [Real.cos_two_pi]
        linarith [Real.cos_le_one a, min_le_left (Real.cos a) (Real.cos b)]
  · by_cases hle : Real.cos x ≤ max (Real.cos a) (Real.cos b)
    · exact Or.inl hle
    · right
      obtain ⟨c, hcI, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hax, hxb⟩
        Real.continuous_cos.continuousOn
      have hcx : Real.cos x ≤ Real.cos c := hmax ⟨hax, hxb⟩
      have hca : a < c := lt_of_le_of_ne hcI.1 (fun h => by
        subst h; exact hle (le_trans hcx (le_max_left _ _)))
      have hcb : c < b := lt_of_le_of_ne hcI.2 (fun h => by
        subst h; exact hle (le_trans hcx (le_max_right _ _)))
      have hsin0 : Real.sin c = 0 := by
        have hd := (hmax.isLocalMax (Icc_mem_nhds hca hcb)).deriv_eq_zero
        rw [Real.deriv_cos] at hd; linarith
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
      have hc7_lo : -7 < c := by linarith
      have hc7_hi : c < 7 := by linarith
      have hk_lo : -3 < k := by
        by_contra h; have hk' : (k : ℝ) ≤ -3 := by exact_mod_cast (le_of_not_gt h)
        nlinarith [hk]
      have hk_hi : k < 3 := by
        by_contra h; have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_not_gt h)
        nlinarith [hk]
      have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      · left; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩
      · exfalso
        have hm1 : Real.cos c = -1 := by rw [← hk]; simp
        linarith [Real.neg_one_le_cos a, le_max_left (Real.cos a) (Real.cos b)]
      · right; left; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩
      · exfalso
        have hm1 : Real.cos c = -1 := by rw [← hk]; simp
        linarith [Real.neg_one_le_cos a, le_max_left (Real.cos a) (Real.cos b)]
      · right; right; push_cast at hk; exact ⟨by linarith [hk], by linarith [hk]⟩

private theorem max_div_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

private theorem min_div_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc)]

private theorem clampUnit_contains {lo hi : Int} {y : ℝ}
    (hlo : (lo : ℝ) / (S : ℝ) ≤ y) (hhi : y ≤ (hi : ℝ) / (S : ℝ))
    (hy0 : -1 ≤ y) (hy1 : y ≤ 1) :
    (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.mk (max (-S) lo) (min S hi)).Contains y := by
  constructor
  · dsimp only
    rw [Int.cast_max, max_div_nonneg S_pos_real.le]
    exact max_le (by simp [neg_div, div_self S_ne_zero_real, hy0]) hlo
  · dsimp only
    rw [Int.cast_min, min_div_nonneg S_pos_real.le]
    exact le_min (by simp [div_self S_ne_zero_real, hy1]) hhi

theorem ofNKIv_sinCosIvFast_contains {a : NativeKernel.VoronoiK2.FixedIv} {x : ℝ} (hx : (ofNKIv a).Contains x) :
    (ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast a).1).Contains (Real.sin x) ∧
    (ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinCosIvFast a).2).Contains (Real.cos x) := by
  unfold NativeKernel.VoronoiK2.FixedIv.sinCosIvFast
  rw [nk_S_eq, nk_piLo_eq, nk_piHi_eq, nk_halfPiLo_eq, nk_halfPiHi_eq]
  have hunit : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.mk (-S) S).Contains y := fun y h0 h1 => by
    constructor <;> simp [neg_div, div_self S_ne_zero_real, h0, h1]
  by_cases hout : (a.lo < -7 * S || 7 * S < a.hi || a.hi < a.lo) = true
  · simp only [hout, ↓reduceIte, ofNKIv]
    exact ⟨hunit _ (Real.neg_one_le_sin x) (Real.sin_le_one x),
           hunit _ (Real.neg_one_le_cos x) (Real.cos_le_one x)⟩
  · rw [Bool.eq_false_iff.mpr hout]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases heq : (a.lo == a.hi) = true
    · simp only [heq, ↓reduceIte]
      have hEq : a.lo = a.hi := beq_iff_eq.mp heq
      have hx2 : x ≤ (a.lo : ℝ) / (S : ℝ) := by simpa [ofNKIv, hEq] using hx.2
      have hx_eq : x = (a.lo : ℝ) / (S : ℝ) := le_antisymm hx2 hx.1
      rw [hx_eq]
      have hpt := ofNKIv_sinCosPtFast a.lo
      rw [show ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast a.lo).1 = (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinCosPtFast a.lo).1 from
        congrArg Prod.fst hpt]
      rw [show ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast a.lo).2 = (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinCosPtFast a.lo).2 from
        congrArg Prod.snd hpt]
      exact DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinCosPtFast_contains a.lo
    · rw [Bool.eq_false_iff.mpr heq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hlo7 : -7 * S ≤ a.lo := by
        by_contra h
        have hlt : a.lo < -(7 * S) := by omega
        exact hout (by simp [hlt])
      have hhi7 : a.hi ≤ 7 * S := by
        by_contra h
        have hlt : 7 * S < a.hi := lt_of_not_ge h
        exact hout (by simp [hlt])
      have ha7 : -7 ≤ (a.lo : ℝ) / (S : ℝ) := by
        rw [le_div_iff₀ S_pos_real]; exact_mod_cast hlo7
      have hb7 : (a.hi : ℝ) / (S : ℝ) ≤ 7 := by
        rw [div_le_iff₀ S_pos_real]; exact_mod_cast hhi7
      have hptA := DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinCosPtFast_contains a.lo
      have hptB := DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinCosPtFast_contains a.hi
      have hptAEq := ofNKIv_sinCosPtFast a.lo
      have hptBEq := ofNKIv_sinCosPtFast a.hi
      have hptA1 : ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast a.lo).1 = (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinCosPtFast a.lo).1 :=
        congrArg Prod.fst hptAEq
      have hptA2 : ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast a.lo).2 = (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinCosPtFast a.lo).2 :=
        congrArg Prod.snd hptAEq
      have hptB1 : ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast a.hi).1 = (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinCosPtFast a.hi).1 :=
        congrArg Prod.fst hptBEq
      have hptB2 : ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast a.hi).2 = (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sinCosPtFast a.hi).2 :=
        congrArg Prod.snd hptBEq
      have hptA' : (ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast a.lo).1).Contains (Real.sin ((a.lo : ℝ) / (S : ℝ))) ∧
          (ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast a.lo).2).Contains (Real.cos ((a.lo : ℝ) / (S : ℝ))) := by
        rw [hptA1, hptA2]; exact hptA
      have hptB' : (ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast a.hi).1).Contains (Real.sin ((a.hi : ℝ) / (S : ℝ))) ∧
          (ofNKIv (NativeKernel.VoronoiK2.FixedIv.sinCosPtFast a.hi).2).Contains (Real.cos ((a.hi : ℝ) / (S : ℝ))) := by
        rw [hptB1, hptB2]; exact hptB
      have hsin := nk_sin_mem_of_endpoints ha7 hb7 hx.1 hx.2
      have hcos := nk_cos_mem_of_endpoints ha7 hb7 hx.1 hx.2
      have hpi' : (piLo : ℝ) ≤ (S : ℝ) * Real.pi ∧ (S : ℝ) * Real.pi ≤ (piHi : ℝ) :=
        (contains_iff_mul DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.pi Real.pi).mp DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.pi_contains
      have hhp' : (halfPiLo : ℝ) ≤ (S : ℝ) * (Real.pi / 2) ∧ (S : ℝ) * (Real.pi / 2) ≤ (halfPiHi : ℝ) :=
        (contains_iff_mul DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.halfPi (Real.pi / 2)).mp DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.halfPi_contains
      set sHitMin := (a.lo ≤ -halfPiLo && -halfPiHi ≤ a.hi) || (a.lo ≤ 3 * halfPiHi && 3 * halfPiLo ≤ a.hi)
      set sHitMax := (a.lo ≤ -3 * halfPiLo && -3 * halfPiHi ≤ a.hi) || (a.lo ≤ halfPiHi && halfPiLo ≤ a.hi)
      set cHitMin := (a.lo ≤ -piLo && -piHi ≤ a.hi) || (a.lo ≤ piHi && piLo ≤ a.hi)
      set cHitMax := (a.lo ≤ -2 * piLo && -2 * piHi ≤ a.hi) || (a.lo ≤ 0 && 0 ≤ a.hi) || (a.lo ≤ 2 * piHi && 2 * piLo ≤ a.hi)
      dsimp only [ofNKIv]
      constructor
      · refine clampUnit_contains ?_ ?_ (Real.neg_one_le_sin x) (Real.sin_le_one x)
        · rcases hsin.1 with hmin | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases hm : sHitMin = true
            · simp [hm, neg_div, div_self S_ne_zero_real, Real.neg_one_le_sin x]
            · rw [Bool.eq_false_iff.mpr hm]
              simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_min, min_div_nonneg S_pos_real.le]
              exact le_trans (min_le_min hptA'.1.1 hptB'.1.1) hmin
          · have hhit : sHitMin = true := by
              have h1' : a.lo ≤ -halfPiLo := by
                have := (div_le_iff₀ S_pos_real).mp h1
                have : (a.lo : ℝ) ≤ -(halfPiLo : ℝ) := by nlinarith [hhp'.1]
                exact_mod_cast this
              have h2' : -halfPiHi ≤ a.hi := by
                have := (le_div_iff₀ S_pos_real).mp h2
                have : -(halfPiHi : ℝ) ≤ (a.hi : ℝ) := by nlinarith [hhp'.2]
                exact_mod_cast this
              simp only [sHitMin, h1', h2', decide_true, Bool.true_and, Bool.true_or]
            simp [hhit, neg_div, div_self S_ne_zero_real, Real.neg_one_le_sin x]
          · have hhit : sHitMin = true := by
              have h1' : a.lo ≤ 3 * halfPiHi := by
                have := (div_le_iff₀ S_pos_real).mp h1
                have : (a.lo : ℝ) ≤ 3 * (halfPiHi : ℝ) := by nlinarith [hhp'.2]
                exact_mod_cast this
              have h2' : 3 * halfPiLo ≤ a.hi := by
                have := (le_div_iff₀ S_pos_real).mp h2
                have : 3 * (halfPiLo : ℝ) ≤ (a.hi : ℝ) := by nlinarith [hhp'.1]
                exact_mod_cast this
              simp only [sHitMin, h1', h2', decide_true, Bool.true_and, Bool.or_true]
            simp [hhit, neg_div, div_self S_ne_zero_real, Real.neg_one_le_sin x]
        · rcases hsin.2 with hmax | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases hm : sHitMax = true
            · simp [hm, div_self S_ne_zero_real, Real.sin_le_one x]
            · rw [Bool.eq_false_iff.mpr hm]
              simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_max, max_div_nonneg S_pos_real.le]
              exact hmax.trans (max_le_max hptA'.1.2 hptB'.1.2)
          · have hhit : sHitMax = true := by
              have h1' : a.lo ≤ -3 * halfPiLo := by
                have := (div_le_iff₀ S_pos_real).mp h1
                have : (a.lo : ℝ) ≤ -3 * (halfPiLo : ℝ) := by nlinarith [hhp'.1]
                exact_mod_cast this
              have h2' : -3 * halfPiHi ≤ a.hi := by
                have := (le_div_iff₀ S_pos_real).mp h2
                have : -3 * (halfPiHi : ℝ) ≤ (a.hi : ℝ) := by nlinarith [hhp'.2]
                exact_mod_cast this
              simp only [sHitMax, h1', h2', decide_true, Bool.true_and, Bool.true_or]
            simp [hhit, div_self S_ne_zero_real, Real.sin_le_one x]
          · have hhit : sHitMax = true := by
              have h1' : a.lo ≤ halfPiHi := by
                have := (div_le_iff₀ S_pos_real).mp h1
                have : (a.lo : ℝ) ≤ (halfPiHi : ℝ) := by nlinarith [hhp'.2]
                exact_mod_cast this
              have h2' : halfPiLo ≤ a.hi := by
                have := (le_div_iff₀ S_pos_real).mp h2
                have : (halfPiLo : ℝ) ≤ (a.hi : ℝ) := by nlinarith [hhp'.1]
                exact_mod_cast this
              simp only [sHitMax, h1', h2', decide_true, Bool.true_and, Bool.or_true]
            simp [hhit, div_self S_ne_zero_real, Real.sin_le_one x]
      · refine clampUnit_contains ?_ ?_ (Real.neg_one_le_cos x) (Real.cos_le_one x)
        · rcases hcos.1 with hmin | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases hm : cHitMin = true
            · simp [hm, neg_div, div_self S_ne_zero_real, Real.neg_one_le_cos x]
            · rw [Bool.eq_false_iff.mpr hm]
              simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_min, min_div_nonneg S_pos_real.le]
              exact le_trans (min_le_min hptA'.2.1 hptB'.2.1) hmin
          · have hhit : cHitMin = true := by
              have h1' : a.lo ≤ -piLo := by
                have := (div_le_iff₀ S_pos_real).mp h1
                have : (a.lo : ℝ) ≤ -(piLo : ℝ) := by nlinarith [hpi'.1]
                exact_mod_cast this
              have h2' : -piHi ≤ a.hi := by
                have := (le_div_iff₀ S_pos_real).mp h2
                have : -(piHi : ℝ) ≤ (a.hi : ℝ) := by nlinarith [hpi'.2]
                exact_mod_cast this
              simp only [cHitMin, h1', h2', decide_true, Bool.true_and, Bool.true_or]
            simp [hhit, neg_div, div_self S_ne_zero_real, Real.neg_one_le_cos x]
          · have hhit : cHitMin = true := by
              have h1' : a.lo ≤ piHi := by
                have := (div_le_iff₀ S_pos_real).mp h1
                have : (a.lo : ℝ) ≤ (piHi : ℝ) := by nlinarith [hpi'.2]
                exact_mod_cast this
              have h2' : piLo ≤ a.hi := by
                have := (le_div_iff₀ S_pos_real).mp h2
                have : (piLo : ℝ) ≤ (a.hi : ℝ) := by nlinarith [hpi'.1]
                exact_mod_cast this
              simp only [cHitMin, h1', h2', decide_true, Bool.true_and, Bool.or_true]
            simp [hhit, neg_div, div_self S_ne_zero_real, Real.neg_one_le_cos x]
        · rcases hcos.2 with hmax | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases hm : cHitMax = true
            · simp [hm, div_self S_ne_zero_real, Real.cos_le_one x]
            · rw [Bool.eq_false_iff.mpr hm]
              simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_max, max_div_nonneg S_pos_real.le]
              exact hmax.trans (max_le_max hptA'.2.2 hptB'.2.2)
          · have hhit : cHitMax = true := by
              have h1' : a.lo ≤ -2 * piLo := by
                have := (div_le_iff₀ S_pos_real).mp h1
                have : (a.lo : ℝ) ≤ -2 * (piLo : ℝ) := by nlinarith [hpi'.1]
                exact_mod_cast this
              have h2' : -2 * piHi ≤ a.hi := by
                have := (le_div_iff₀ S_pos_real).mp h2
                have : -2 * (piHi : ℝ) ≤ (a.hi : ℝ) := by nlinarith [hpi'.2]
                exact_mod_cast this
              simp only [cHitMax, h1', h2', decide_true, Bool.true_and, Bool.true_or]
            simp [hhit, div_self S_ne_zero_real, Real.cos_le_one x]
          · have hhit : cHitMax = true := by
              have h1' : a.lo ≤ 0 := by
                have : (a.lo : ℝ) ≤ 0 := by simpa using (div_le_iff₀ S_pos_real).mp h1
                exact_mod_cast this
              have h2' : 0 ≤ a.hi := by
                have : (0 : ℝ) ≤ (a.hi : ℝ) := by simpa using (le_div_iff₀ S_pos_real).mp h2
                exact_mod_cast this
              simp only [cHitMax, h1', h2', decide_true, Bool.true_and, Bool.or_true, Bool.true_or]
            simp [hhit, div_self S_ne_zero_real, Real.cos_le_one x]
          · have hhit : cHitMax = true := by
              have h1' : a.lo ≤ 2 * piHi := by
                have := (div_le_iff₀ S_pos_real).mp h1
                have : (a.lo : ℝ) ≤ 2 * (piHi : ℝ) := by nlinarith [hpi'.2]
                exact_mod_cast this
              have h2' : 2 * piLo ≤ a.hi := by
                have := (le_div_iff₀ S_pos_real).mp h2
                have : 2 * (piLo : ℝ) ≤ (a.hi : ℝ) := by nlinarith [hpi'.1]
                exact_mod_cast this
              simp only [cHitMax, h1', h2', decide_true, Bool.true_and, Bool.or_true]
            simp [hhit, div_self S_ne_zero_real, Real.cos_le_one x]

/-- Certified `Bridges.GlobalOracleNative.IvOps` instance backed directly by
`NativeKernel.VoronoiK2.FixedIv`. -/
def nkIvOps : DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.IvOps where
  mul a b := ofNKIv (NativeKernel.VoronoiK2.FixedIv.mul (toNKIv a) (toNKIv b))
  sq a := ofNKIv (NativeKernel.VoronoiK2.FixedIv.sq (toNKIv a))
  div a b := (NativeKernel.VoronoiK2.FixedIv.div (toNKIv a) (toNKIv b)).map ofNKIv
  sin a := ofNKIv (NativeKernel.VoronoiK2.FixedIv.sin (toNKIv a))
  cos a := ofNKIv (NativeKernel.VoronoiK2.FixedIv.cos (toNKIv a))
  asin a := (NativeKernel.VoronoiK2.FixedIv.asin (toNKIv a)).map ofNKIv

theorem nkIvOps_sound : nkIvOps.Sound where
  mul_contains := fun hx hy => by
    change (ofNKIv (NativeKernel.VoronoiK2.FixedIv.mul (toNKIv _) (toNKIv _))).Contains _
    rw [ofNKIv_mul, ofNKIv_toNKIv, ofNKIv_toNKIv]
    exact DiskCovering.N30.Lower.Residual.Bridges.AuxNative.mulFast_contains hx hy
  sq_contains := fun hx => by
    change (ofNKIv (NativeKernel.VoronoiK2.FixedIv.sq (toNKIv _))).Contains _
    rw [ofNKIv_sq, ofNKIv_toNKIv]
    exact DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sqFast_contains hx
  div_contains := fun {a b r} {x y} hdiv hx hy => by
    change ((NativeKernel.VoronoiK2.FixedIv.div (toNKIv a) (toNKIv b)).map ofNKIv) = some r at hdiv
    unfold NativeKernel.VoronoiK2.FixedIv.div at hdiv
    have hinv := ofNKIv_inv (toNKIv b)
    rw [ofNKIv_toNKIv] at hinv
    cases hbi : NativeKernel.VoronoiK2.FixedIv.inv (toNKIv b) with
    | none => simp [hbi] at hdiv
    | some bi =>
      simp only [hbi, Option.map_some, Option.some.injEq] at hdiv hinv
      rw [← hdiv, ofNKIv_mul, ofNKIv_toNKIv]
      have hbiC := (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.inv_contains hinv.symm hy).1
      simpa [div_eq_mul_inv] using DiskCovering.N30.Lower.Residual.Bridges.AuxNative.mulFast_contains hx hbiC
  sin_contains := fun {a} {x} hx =>
    (ofNKIv_sinCosIvFast_contains (a := toNKIv a) (by simpa using hx)).1
  cos_contains := fun {a} {x} hx =>
    (ofNKIv_sinCosIvFast_contains (a := toNKIv a) (by simpa using hx)).2
  asin_contains := fun {a r} {x} hx hasin => by
    change ((NativeKernel.VoronoiK2.FixedIv.asin (toNKIv a)).map ofNKIv) = some r at hasin
    rw [ofNKIv_asin, ofNKIv_toNKIv] at hasin
    exact DiskCovering.N30.Lower.Residual.Bridges.AuxNative.asinFast_contains hx hasin

/-! ## Section 2: Bank 1A — `VoronoiD1` (`Certificates/RingCover/Part00Online`) Bridge -/

def ofNKSlab (s : NativeKernel.VoronoiD1.RadialSlab) : DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.RadialSlab := ⟨s.lo, s.hi⟩

def ofNKGTMode : NativeKernel.VoronoiD1.GTMode → DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.GTMode
  | .all => .all
  | .tle2 => .tle2
  | .tge3 => .tge3

def ofNKC2Mode : NativeKernel.VoronoiD1.C2Mode → DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.C2Mode
  | .all => .all
  | .m00 => .m00
  | .m0p => .m0p
  | .mp0 => .mp0
  | .mpp => .mpp

def ofNKR0Mode : NativeKernel.VoronoiD1.R0Mode → DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.R0Mode
  | .all => .all
  | .eq2 => .eq2
  | .ge3 => .ge3

def ofNKC2Side : NativeKernel.VoronoiD1.C2Side → DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.C2Side
  | .all => .all
  | .side2L => .side2L
  | .side2R => .side2R

def ofNKD1Transition (tr : NativeKernel.VoronoiD1.D1Transition) : DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.D1Transition :=
  { faceTerms := tr.faceTerms
    bndTerms := tr.bndTerms
    dualTerms := tr.dualTerms
    piTerms := tr.piTerms
    piAngleTerms := tr.piAngleTerms
    nEq := tr.nEq }

def ofNKD1RingLeafCert (c : NativeKernel.VoronoiD1.D1RingLeafCert) : DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.D1RingLeafCert :=
  { nTarget := c.nTarget
    B := c.B
    k := c.k
    h := c.h
    hasZeroFan := c.hasZeroFan
    gTMode := ofNKGTMode c.gTMode
    c2Mode := ofNKC2Mode c.c2Mode
    r0Mode := ofNKR0Mode c.r0Mode
    c2Side := ofNKC2Side c.c2Side
    slab := ofNKSlab c.slab
    den := c.den
    denPi := c.denPi
    L := c.L
    pZ := c.pZ
    mu1 := c.mu1
    mu2 := c.mu2
    mu0 := c.mu0
    muM := c.muM
    muT3 := c.muT3
    muR0 := c.muR0
    hCyc := c.hCyc
    muB := c.muB
    faceBounds := c.faceBounds
    bndBounds := c.bndBounds
    transitions := c.transitions.map ofNKD1Transition }

private theorem nk_sumIndexedBoundsAux_eq (bounds : Array Int) (terms : Array (Nat × Nat))
    (i : Nat) (acc : Int) :
    NativeKernel.VoronoiD1.sumIndexedBoundsAux bounds terms i acc =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumIndexedBoundsAux bounds terms i acc := by
  unfold NativeKernel.VoronoiD1.sumIndexedBoundsAux DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumIndexedBoundsAux
  by_cases h1 : i < terms.size
  · simp only [h1, ↓reduceDIte]
    split_ifs
    · rfl
    · exact nk_sumIndexedBoundsAux_eq bounds terms (i + 1) _
  · simp only [h1, ↓reduceDIte]
termination_by terms.size - i

private theorem nk_sumScaledFracsAux_eq (den : Int) (terms : Array (Int × Int))
    (i : Nat) (acc : NativeKernel.VoronoiK2.FixedIv) :
    ofNKIv (NativeKernel.VoronoiD1.sumScaledFracsAux den terms i acc) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumScaledFracsAux den terms i (ofNKIv acc) := by
  unfold NativeKernel.VoronoiD1.sumScaledFracsAux DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumScaledFracsAux
  split_ifs with h1
  · rw [nk_sumScaledFracsAux_eq den terms (i + 1)]
    simp only [ofNKIv_add, ofNKIv_scaleInt, ofNKIv_ofFrac]
  · rfl
termination_by terms.size - i

private theorem nk_sumScaledPiFracsAux_eq (den : Int) (terms : Array (Int × Int))
    (i : Nat) (acc : NativeKernel.VoronoiK2.FixedIv) :
    ofNKIv (NativeKernel.VoronoiD1.sumScaledPiFracsAux den terms i acc) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumScaledPiFracsAux den terms i (ofNKIv acc) := by
  unfold NativeKernel.VoronoiD1.sumScaledPiFracsAux DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumScaledPiFracsAux
  split_ifs with h1
  · rw [nk_sumScaledPiFracsAux_eq den terms (i + 1)]
    simp only [ofNKIv_add, ofNKIv_scaleInt, ofNKIv_mul, ofNKIv_pi, ofNKIv_ofFrac]
  · rfl
termination_by terms.size - i

private theorem nk_eqmFactorIv_eq (qNum qDen muM den : Int) :
    ofNKIv (NativeKernel.VoronoiD1.eqmFactorIv qNum qDen muM den) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.eqmFactorIvFast qNum qDen muM den := by
  unfold NativeKernel.VoronoiD1.eqmFactorIv DiskCovering.N30.Lower.Residual.Bridges.AuxNative.eqmFactorIvFast
  simp only [ofNKIv_mul, ofNKIv_sub, ofNKIv_one, ofNKIv_divPosInt, ofNKIv_sq,
    ofNKIv_ofInt, ofNKIv_ofFrac]

private theorem nk_checkD1Transition_eq (qNum qDen : Int) (cert : NativeKernel.VoronoiD1.D1RingLeafCert)
    (tr : NativeKernel.VoronoiD1.D1Transition) :
    NativeKernel.VoronoiD1.checkD1Transition qNum qDen cert tr =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1TransitionFast qNum qDen (ofNKD1RingLeafCert cert) (ofNKD1Transition tr) := by
  unfold NativeKernel.VoronoiD1.checkD1Transition DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1TransitionFast
  dsimp only [ofNKD1RingLeafCert, ofNKD1Transition, NativeKernel.VoronoiD1.sumIndexedBounds, DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumIndexedBoundsFast,
    NativeKernel.VoronoiD1.sumScaledFracs, DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumScaledFracsFast, NativeKernel.VoronoiD1.sumScaledPiFracs, DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumScaledPiFracsFast]
  rw [nk_sumIndexedBoundsAux_eq, nk_sumIndexedBoundsAux_eq]
  cases DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumIndexedBoundsAux cert.faceBounds tr.faceTerms 0 0 with
  | none => rfl
  | some fHi =>
    cases DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumIndexedBoundsAux cert.bndBounds tr.bndTerms 0 0 with
    | none => rfl
    | some bHi =>
      have hlin :
          ofNKIv (NativeKernel.VoronoiK2.FixedIv.add
            (NativeKernel.VoronoiK2.FixedIv.add
              (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiD1.sumScaledFracsAux cert.den tr.dualTerms 0 NativeKernel.VoronoiK2.FixedIv.zero)
                (NativeKernel.VoronoiD1.sumScaledFracsAux cert.denPi tr.piTerms 0 NativeKernel.VoronoiK2.FixedIv.zero))
              (NativeKernel.VoronoiD1.sumScaledPiFracsAux cert.den tr.piAngleTerms 0 NativeKernel.VoronoiK2.FixedIv.zero))
            (if tr.nEq == 0 then NativeKernel.VoronoiK2.FixedIv.zero
             else NativeKernel.VoronoiK2.FixedIv.scaleInt (Int.ofNat tr.nEq) (NativeKernel.VoronoiD1.eqmFactorIv qNum qDen cert.muM cert.den))) =
          DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.add
            (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.add
              (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.add (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumScaledFracsAux cert.den tr.dualTerms 0 DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.zero)
                (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumScaledFracsAux cert.denPi tr.piTerms 0 DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.zero))
              (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumScaledPiFracsAux cert.den tr.piAngleTerms 0 DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.zero))
            (if tr.nEq == 0 then DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.zero
             else DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.scaleInt (Int.ofNat tr.nEq)
               (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.eqmFactorIvFast qNum qDen cert.muM cert.den)) := by
        simp only [ofNKIv_add, nk_sumScaledFracsAux_eq, nk_sumScaledPiFracsAux_eq, ofNKIv_zero]
        split_ifs
        · rfl
        · rw [ofNKIv_scaleInt, nk_eqmFactorIv_eq]
      have hhi := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.hi hlin
      simp only [ofNKIv] at hhi
      dsimp only
      rw [hhi]
      rfl

private theorem nk_evalD1ObjectiveIv_eq (cert : NativeKernel.VoronoiD1.D1RingLeafCert) (c1 c2 : Nat) :
    ofNKIv (NativeKernel.VoronoiD1.evalD1ObjectiveIv cert c1 c2) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.evalD1ObjectiveIvFast (ofNKD1RingLeafCert cert) c1 c2 := by
  unfold NativeKernel.VoronoiD1.evalD1ObjectiveIv DiskCovering.N30.Lower.Residual.Bridges.AuxNative.evalD1ObjectiveIvFast
  dsimp only [ofNKD1RingLeafCert]
  simp only [ofNKIv_sub, ofNKIv_add, ofNKIv_scaleInt, ofNKIv_mul, ofNKIv_pi, ofNKIv_ofFrac]
  have hgt : (cert.gTMode == .tge3) = (ofNKGTMode cert.gTMode == .tge3) := by
    cases cert.gTMode <;> rfl
  have hr0 : NativeKernel.VoronoiD1.r0ModeCoeff cert.r0Mode = DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.r0ModeCoeff (ofNKR0Mode cert.r0Mode) := by
    cases cert.r0Mode <;> rfl
  rw [hgt, hr0]
  by_cases h1 : cert.hasZeroFan = true <;>
    by_cases h2 : (ofNKGTMode cert.gTMode == DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.GTMode.tge3) = true
  · simp only [h1, h2, ↓reduceIte, ofNKIv_ofFrac]
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, ofNKIv_ofFrac, ofNKIv_zero]
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, ofNKIv_ofFrac, ofNKIv_zero]
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, ofNKIv_zero]

theorem nk_checkD1RingLeaf_eq (qNum qDen : Int) (cert : NativeKernel.VoronoiD1.D1RingLeafCert) :
    NativeKernel.VoronoiD1.checkD1RingLeaf qNum qDen cert =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1RingLeafFast qNum qDen (ofNKD1RingLeafCert cert) := by
  rcases cert with ⟨nTarget, B, k, h, hasZeroFan, gTMode, c2Mode, r0Mode, c2Side,
    slab, den, denPi, L, pZ, mu1, mu2, mu0, muM, muT3, muR0, hCyc, muB, faceBounds, bndBounds, transitions⟩
  unfold NativeKernel.VoronoiD1.checkD1RingLeaf DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1RingLeafFast
  set cert : NativeKernel.VoronoiD1.D1RingLeafCert :=
    ⟨nTarget, B, k, h, hasZeroFan, gTMode, c2Mode, r0Mode, c2Side,
      slab, den, denPi, L, pZ, mu1, mu2, mu0, muM, muT3, muR0, hCyc, muB, faceBounds, bndBounds, transitions⟩
  have hobj := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.hi (nk_evalD1ObjectiveIv_eq cert
    (2 * h - (nTarget - 1 - B - k)) (nTarget - 1 - B - k - h))
  simp only [ofNKIv] at hobj
  have hall := nk_allArray_map_aux ofNKD1Transition transitions
    (NativeKernel.VoronoiD1.checkD1Transition qNum qDen cert)
    (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1TransitionFast qNum qDen (ofNKD1RingLeafCert cert))
    (nk_checkD1Transition_eq qNum qDen cert)
  dsimp only [ofNKD1RingLeafCert, ofNKSlab, cert] at hall hobj ⊢
  rw [hall, hobj]
  cases gTMode <;> cases c2Mode <;> cases c2Side <;> cases r0Mode <;> rfl

private theorem nk_checkSlabChain_eq (curHi sHi : Int) :
    ∀ sls : List NativeKernel.VoronoiD1.RadialSlab,
      NativeKernel.VoronoiD1.checkSlabChain curHi sHi sls =
        DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkSlabChain curHi sHi (sls.map ofNKSlab)
  | [] => rfl
  | sl :: rest => by
    unfold NativeKernel.VoronoiD1.checkSlabChain DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkSlabChain
    simp only [List.map_cons, ofNKSlab, nk_checkSlabChain_eq sl.hi sHi rest]

private theorem nk_checkSlabPartition_eq (sLo sHi : Int) :
    ∀ sls : List NativeKernel.VoronoiD1.RadialSlab,
      NativeKernel.VoronoiD1.checkSlabPartition sLo sHi sls =
        DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkSlabPartition sLo sHi (sls.map ofNKSlab)
  | [] => rfl
  | sl :: rest => by
    unfold NativeKernel.VoronoiD1.checkSlabPartition DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkSlabPartition
    simp only [List.map_cons, ofNKSlab, nk_checkSlabChain_eq sl.hi sHi rest]

private theorem nk_decodeD1Transition_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiD1.decodeD1Transition data pos).map (fun x => (ofNKD1Transition x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeD1Transition data pos := by
  unfold NativeKernel.VoronoiD1.decodeD1Transition DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeD1Transition
  refine option_bind_congr_eq_map (nk_readArray_eq_aux NativeKernel.IntStream.readNatPair DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNatPair data pos (fun _ => rfl)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readArray_eq_aux NativeKernel.IntStream.readNatPair DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNatPair data p (fun _ => rfl)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readArray_eq_aux NativeKernel.IntStream.readIntPair DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readIntPair data p (fun _ => rfl)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readArray_eq_aux NativeKernel.IntStream.readIntPair DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readIntPair data p (fun _ => rfl)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readArray_eq_aux NativeKernel.IntStream.readIntPair DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readIntPair data p (fun _ => rfl)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, _⟩ => rfl

private theorem nk_decodeGTMode_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiD1.decodeGTMode data pos).map (fun x => (ofNKGTMode x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeGTMode data pos := by
  unfold NativeKernel.VoronoiD1.decodeGTMode DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeGTMode
  rw [nk_readNat_eq_aux]
  cases DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data pos with
  | none => rfl
  | some xp =>
    rcases xp with ⟨x, p⟩
    match x with
    | 0 | 1 | 2 | _ + 3 => rfl

private theorem nk_decodeC2Mode_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiD1.decodeC2Mode data pos).map (fun x => (ofNKC2Mode x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeC2Mode data pos := by
  unfold NativeKernel.VoronoiD1.decodeC2Mode DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeC2Mode
  rw [nk_readNat_eq_aux]
  cases DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data pos with
  | none => rfl
  | some xp =>
    rcases xp with ⟨x, p⟩
    match x with
    | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

private theorem nk_decodeR0Mode_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiD1.decodeR0Mode data pos).map (fun x => (ofNKR0Mode x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeR0Mode data pos := by
  unfold NativeKernel.VoronoiD1.decodeR0Mode DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeR0Mode
  rw [nk_readNat_eq_aux]
  cases DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data pos with
  | none => rfl
  | some xp =>
    rcases xp with ⟨x, p⟩
    match x with
    | 0 | 1 | 2 | _ + 3 => rfl

private theorem nk_decodeC2Side_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiD1.decodeC2Side data pos).map (fun x => (ofNKC2Side x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeC2Side data pos := by
  unfold NativeKernel.VoronoiD1.decodeC2Side DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeC2Side
  rw [nk_readNat_eq_aux]
  cases DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data pos with
  | none => rfl
  | some xp =>
    rcases xp with ⟨x, p⟩
    match x with
    | 0 | 1 | 2 | _ + 3 => rfl

private theorem nk_decodeD1RingLeafCert_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiD1.decodeD1RingLeafCert data pos).map (fun x => (ofNKD1RingLeafCert x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeD1RingLeafCert data pos := by
  unfold NativeKernel.VoronoiD1.decodeD1RingLeafCert DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeD1RingLeafCert
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_map (nk_decodeGTMode_eq data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_map (nk_decodeC2Mode_eq data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_map (nk_decodeR0Mode_eq data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_map (nk_decodeC2Side_eq data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readIntArray_eq_aux data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readIntArray_eq_aux data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_map (nk_readArray_map_aux ofNKD1Transition NativeKernel.VoronoiD1.decodeD1Transition
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeD1Transition data p (nk_decodeD1Transition_eq data)) fun ⟨_, _⟩ => rfl

theorem nk_decodeD1RingLeaves_eq (data : Array Int) :
    (NativeKernel.VoronoiD1.decodeD1RingLeaves data).map (List.map ofNKD1RingLeafCert) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeD1RingLeaves data := by
  unfold NativeKernel.VoronoiD1.decodeD1RingLeaves DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeD1RingLeaves
  have h := nk_readList_map_aux ofNKD1RingLeafCert NativeKernel.VoronoiD1.decodeD1RingLeafCert
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeD1RingLeafCert data 0 (nk_decodeD1RingLeafCert_eq data)
  cases h1 : NativeKernel.IntStream.readList NativeKernel.VoronoiD1.decodeD1RingLeafCert data 0 with
  | none => rw [h1] at h; simp only [Option.map_none] at h; rw [← h]; rfl
  | some lp =>
    rcases lp with ⟨leaves, pos⟩
    rw [h1] at h; simp only [Option.map_some] at h; rw [← h]
    dsimp only; split_ifs <;> rfl

theorem nk_checkD1RingLeavesFromArray_eq (qNum qDen : Int) (data : Array Int) :
    NativeKernel.VoronoiD1.checkD1RingLeavesFromArray qNum qDen data =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1RingLeavesFromArray qNum qDen data := by
  unfold NativeKernel.VoronoiD1.checkD1RingLeavesFromArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1RingLeavesFromArray
  have h := nk_decodeD1RingLeaves_eq data
  cases h1 : NativeKernel.VoronoiD1.decodeD1RingLeaves data with
  | none => rw [h1] at h; simp only [Option.map_none] at h; rw [← h]
  | some leaves =>
    rw [h1] at h; simp only [Option.map_some] at h; rw [← h]; dsimp only
    simp only [List.isEmpty_map, List.all_map]
    congr 1; congr 1; funext c
    exact nk_checkD1RingLeaf_eq qNum qDen c

theorem nk_checkD1SlabPartitionFromArray_eq (qNum qDen sLo sHi : Int) (data : Array Int) :
    NativeKernel.VoronoiD1.checkD1SlabPartitionFromArray qNum qDen sLo sHi data =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1SlabPartitionFromArray qNum qDen sLo sHi data := by
  unfold NativeKernel.VoronoiD1.checkD1SlabPartitionFromArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1SlabPartitionFromArray
  unfold NativeKernel.VoronoiD1.checkD1SlabPartition DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1SlabPartitionFast
  unfold NativeKernel.VoronoiD1.decodeD1SlabPartition DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeD1SlabPartition
  have h := nk_decodeD1RingLeaves_eq data
  change (match NativeKernel.VoronoiD1.decodeD1RingLeaves data with | none => false | some leaves => _) =
    (match DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeD1RingLeaves data with | none => false | some leaves => _)
  cases h1 : NativeKernel.VoronoiD1.decodeD1RingLeaves data with
  | none => rw [h1] at h; simp only [Option.map_none] at h; rw [← h]
  | some leaves =>
    rw [h1] at h; simp only [Option.map_some] at h; rw [← h]; dsimp only
    rw [nk_checkSlabPartition_eq sLo sHi]
    simp only [List.map_map, List.all_map]
    congr 1
    · congr 1; funext c; exact nk_checkD1RingLeaf_eq qNum qDen c

theorem nk_checkD1RingLeavesPayload_eq (qNum qDen : Int) (payload : Payload) :
    (match payload.decode with
     | some arr => NativeKernel.VoronoiD1.checkD1RingLeavesFromArray qNum qDen arr
     | none => false) = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1RingLeavesFromPayload qNum qDen payload := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1RingLeavesFromPayload
  cases payload.decode with
  | none => rfl
  | some arr => exact nk_checkD1RingLeavesFromArray_eq qNum qDen arr

theorem nk_checkD1RingLeavesPayload_sound (qNum qDen : Int) (payload : Payload)
    (h : (match payload.decode with
          | some arr => NativeKernel.VoronoiD1.checkD1RingLeavesFromArray qNum qDen arr
          | none => false) = true) :
    ∃ leaves : List DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.D1RingLeafCert,
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeD1RingLeavesFromPayload payload = some leaves ∧
      leaves ≠ [] ∧
      ∀ leaf ∈ leaves, DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1RingLeaf qNum qDen leaf = true := by
  rw [nk_checkD1RingLeavesPayload_eq] at h
  exact DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1RingLeavesFromPayload_sound payload h

theorem nk_checkD1SlabPartitionPayload_sound (qNum qDen sLo sHi : Int) (payload : Payload)
    (h : (match payload.decode with
          | some arr => NativeKernel.VoronoiD1.checkD1SlabPartitionFromArray qNum qDen sLo sHi arr
          | none => false) = true) :
    ∃ leaves : List DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.D1RingLeafCert,
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeD1SlabPartitionFromPayload payload = some leaves ∧
      DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1SlabPartition qNum qDen sLo sHi leaves = true := by
  have haux : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1SlabPartitionFromPayload qNum qDen sLo sHi payload = true := by
    unfold DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1SlabPartitionFromPayload
    cases hdec : payload.decode with
    | none => simp [hdec] at h
    | some arr =>
      simp only [hdec] at h ⊢
      rwa [← nk_checkD1SlabPartitionFromArray_eq]
  exact DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1SlabPartitionFromPayload_sound payload haux

/-- Bridge from `NativeKernel.VoronoiD1.checkD1RingLeavesFromArray 1000000000 218039432`
(exact `Certificates.RingCover.Part00Online` entrypoint) plus 40-row class coverage directly to
`OneDeep.ExclusionBridge.checkD1LeafBank40RowsFromPayload`. -/
theorem nk_checkD1LeafBank40RowsFromPayload_of_nk (payload : Payload)
    (hNK : (match payload.decode with
            | some arr => NativeKernel.VoronoiD1.checkD1RingLeavesFromArray 1000000000 218039432 arr
            | none => false) = true)
    (hCov : (match DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeD1RingLeavesFromPayload payload with
             | some leaves =>
               DiskCovering.N30.Lower.Residual.OneDeep.PocketDecomposition.d1Clean40RowClasses.all fun row =>
                 !(DiskCovering.N30.Lower.Residual.OneDeep.ExclusionBridge.rowLeavesFromList leaves row).isEmpty
             | none => false) = true) :
    DiskCovering.N30.Lower.Residual.OneDeep.ExclusionBridge.checkD1LeafBank40RowsFromPayload payload = true := by
  have hAux : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1RingLeavesFromPayload q30Num q30Den payload = true := by
    rwa [← nk_checkD1RingLeavesPayload_eq q30Num q30Den payload]
  unfold DiskCovering.N30.Lower.Residual.OneDeep.ExclusionBridge.checkD1LeafBank40RowsFromPayload
  unfold DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1RingLeavesFromPayload at hAux
  unfold DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeD1RingLeavesFromPayload at hCov
  cases hpay : payload.decode with
  | none => simp [hpay] at hAux
  | some data =>
    simp only [hpay, Bind.bind, Option.bind] at hAux hCov ⊢
    unfold DiskCovering.N30.Lower.Residual.OneDeep.ExclusionBridge.checkD1LeafBank40RowsFromArray
    unfold DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1RingLeavesFromArray at hAux
    cases hdec : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeD1RingLeaves data with
    | none => simp [hdec] at hAux
    | some leaves =>
      simp only [hdec] at hAux hCov ⊢
      change ((!leaves.isEmpty && leaves.all (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1RingLeafFast q30Num q30Den)) && _) = true
      rw [hAux, hCov]; rfl

/-! ## Section 3: Bank 1B — Nine Typed Frontend Checkers (`RingCover/Part01`) -/

def ofNKDeepStarBudgetRow (r : NativeKernel.VoronoiFrontend.DeepStarBudgetRow) : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.DeepStarBudgetRow :=
  { B := r.B, e := r.e, modeTag := r.modeTag, earRef := r.earRef, sqRef := r.sqRef,
    ordRef := r.ordRef, nbrRef := r.nbrRef, ordSq := r.ordSq, nbrSq := r.nbrSq,
    dUpper := r.dUpper, exclDegGe := r.exclDegGe }

def ofNKDeepStarTarget (t : NativeKernel.VoronoiFrontend.DeepStarTarget) : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.DeepStarTarget :=
  { N := t.N, F0 := t.F0, U := t.U, earResWidth := t.earResWidth,
    budgets := t.budgets.map ofNKDeepStarBudgetRow }

def ofNKGap2Cert (c : NativeKernel.VoronoiFrontend.Gap2Cert) : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.Gap2Cert :=
  { N := c.N, U := c.U, b1EarResWidth := c.b1EarResWidth, b1OrdRef := c.b1OrdRef,
    b1NbrRef := c.b1NbrRef, b1OrdSq := c.b1OrdSq, b1NbrSq := c.b1NbrSq, b1DUpper := c.b1DUpper,
    b2Slope := c.b2Slope, b2ZRef := c.b2ZRef, b2OrdLine := c.b2OrdLine,
    b2LeafAngle := c.b2LeafAngle, b2LeafSchur := c.b2LeafSchur, b3Price := c.b3Price,
    b3LowCut := c.b3LowCut, b3Tau := c.b3Tau, b3Square := c.b3Square,
    b3RadialAngle := c.b3RadialAngle, b3ContactAngle := c.b3ContactAngle }

def ofNKOOOp0Row (r : NativeKernel.VoronoiFrontend.OOOp0Row) : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.OOOp0Row :=
  { B := r.B, nCut := r.nCut, kSum := r.kSum, tauOrd := r.tauOrd, vCut := r.vCut, minGap := r.minGap }

def ofNKOOOHalfFluxRow (r : NativeKernel.VoronoiFrontend.OOOHalfFluxRow) : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.OOOHalfFluxRow :=
  { modeTag := r.modeTag, nOrd := r.nOrd, nCut := r.nCut, cutAngleRef := r.cutAngleRef,
    cutZRef := r.cutZRef, ordZRef := r.ordZRef, rAngleRef := r.rAngleRef,
    obtusePhiRef := r.obtusePhiRef, minGapA := r.minGapA, minGapB := r.minGapB }

def ofNKShortSepSingleRow (r : NativeKernel.VoronoiFrontend.ShortSepSingleRow) : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.ShortSepSingleRow :=
  { n := r.n, fRemMax := r.fRemMax, tau := r.tau, minGap := r.minGap }

def ofNKShortSepTwoLeafRow (r : NativeKernel.VoronoiFrontend.ShortSepTwoLeafRow) : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.ShortSepTwoLeafRow :=
  { spanA := r.spanA, spanB := r.spanB, tauA := r.tauA, tauB := r.tauB, minGap := r.minGap }

private theorem nk_decodeDeepStarBudgetRow_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiFrontend.decodeDeepStarBudgetRow data pos).map (fun x => (ofNKDeepStarBudgetRow x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeDeepStarBudgetRow data pos := by
  unfold NativeKernel.VoronoiFrontend.decodeDeepStarBudgetRow DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeDeepStarBudgetRow
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, _⟩ => rfl

private theorem nk_decodeDeepStarTarget_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiFrontend.decodeDeepStarTarget data pos).map (fun x => (ofNKDeepStarTarget x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeDeepStarTarget data pos := by
  unfold NativeKernel.VoronoiFrontend.decodeDeepStarTarget DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeDeepStarTarget
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_map (nk_readArray_map_aux ofNKDeepStarBudgetRow NativeKernel.VoronoiFrontend.decodeDeepStarBudgetRow
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeDeepStarBudgetRow data p (nk_decodeDeepStarBudgetRow_eq data)) fun ⟨_, _⟩ => rfl

theorem nk_checkDeepStarBundleFromArray_eq (data : Array Int) :
    NativeKernel.VoronoiFrontend.checkDeepStarBundleFromArray data = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkDeepStarBundleFromArray data := by
  unfold NativeKernel.VoronoiFrontend.checkDeepStarBundleFromArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkDeepStarBundleFromArray
  have h := nk_readArray_map_aux ofNKDeepStarTarget NativeKernel.VoronoiFrontend.decodeDeepStarTarget
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeDeepStarTarget data 0 (nk_decodeDeepStarTarget_eq data)
  cases h1 : NativeKernel.IntStream.readArray NativeKernel.VoronoiFrontend.decodeDeepStarTarget data 0 with
  | none => rw [h1] at h; simp only [Option.map_none] at h; rw [← h]
  | some tp =>
    rcases tp with ⟨ts, pos⟩
    rw [h1] at h; simp only [Option.map_some] at h; rw [← h]; dsimp only
    have hts : ts.isEmpty = (ts.map ofNKDeepStarTarget).isEmpty := by simp [Array.isEmpty]
    rw [hts]
    congr 1
    exact nk_allArray_map_aux ofNKDeepStarTarget ts _ _ (fun t => by
      dsimp only [ofNKDeepStarTarget]
      have hb : t.budgets.isEmpty = (t.budgets.map ofNKDeepStarBudgetRow).isEmpty := by simp [Array.isEmpty]
      rw [hb]
      congr 1
      exact nk_allArray_map_aux ofNKDeepStarBudgetRow t.budgets _ _ (fun _ => rfl))

private theorem nk_decodeGap2Cert_eq (data : Array Int) :
    (NativeKernel.VoronoiFrontend.decodeGap2Cert data).map ofNKGap2Cert = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeGap2Cert data := by
  unfold NativeKernel.VoronoiFrontend.decodeGap2Cert DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeGap2Cert
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, _⟩ => ?_
  dsimp only; split_ifs <;> rfl

theorem nk_checkGap2BundleFromArray_eq (data : Array Int) :
    NativeKernel.VoronoiFrontend.checkGap2BundleFromArray data = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkGap2BundleFromArray data := by
  unfold NativeKernel.VoronoiFrontend.checkGap2BundleFromArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkGap2BundleFromArray
  have h := nk_decodeGap2Cert_eq data
  cases h1 : NativeKernel.VoronoiFrontend.decodeGap2Cert data with
  | none => rw [h1] at h; simp only [Option.map_none] at h; rw [← h]
  | some c => rw [h1] at h; simp only [Option.map_some] at h; rw [← h]; rfl

private theorem nk_decodeOOOp0Row_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiFrontend.decodeOOOp0Row data pos).map (fun x => (ofNKOOOp0Row x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOOOp0Row data pos := by
  unfold NativeKernel.VoronoiFrontend.decodeOOOp0Row DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOOOp0Row
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, _⟩ => rfl

private theorem nk_decodeOOOHalfFluxRow_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiFrontend.decodeOOOHalfFluxRow data pos).map (fun x => (ofNKOOOHalfFluxRow x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOOOHalfFluxRow data pos := by
  unfold NativeKernel.VoronoiFrontend.decodeOOOHalfFluxRow DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOOOHalfFluxRow
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, _⟩ => rfl

theorem nk_checkOOOBundleFromArray_eq (data : Array Int) :
    NativeKernel.VoronoiFrontend.checkOOOBundleFromArray data = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkOOOBundleFromArray data := by
  unfold NativeKernel.VoronoiFrontend.checkOOOBundleFromArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkOOOBundleFromArray
  have hdec :
      (do
        let (N, p) ← NativeKernel.IntStream.readNat data 0
        let (U, p) ← NativeKernel.IntStream.readRat data p
        let (angImp, p) ← NativeKernel.IntStream.readArray NativeKernel.IntStream.readNatTriple data p
        let (p0Rows, p) ← NativeKernel.IntStream.readArray NativeKernel.VoronoiFrontend.decodeOOOp0Row data p
        let (hfRows, p) ← NativeKernel.IntStream.readArray NativeKernel.VoronoiFrontend.decodeOOOHalfFluxRow data p
        if p == data.size then some (N, U, angImp, p0Rows, hfRows) else none).map
        (fun (x : Nat × Rat × Array (Nat × Nat × Nat) × Array NativeKernel.VoronoiFrontend.OOOp0Row × Array NativeKernel.VoronoiFrontend.OOOHalfFluxRow) =>
          (x.1, x.2.1, x.2.2.1, x.2.2.2.1.map ofNKOOOp0Row, x.2.2.2.2.map ofNKOOOHalfFluxRow)) =
      (do
        let (N, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data 0
        let (U, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readRat data p
        let (angImp, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNatTriple data p
        let (p0Rows, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOOOp0Row data p
        let (hfRows, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOOOHalfFluxRow data p
        if p == data.size then some (N, U, angImp, p0Rows, hfRows) else none) := by
    refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_eq_map (nk_readArray_eq_aux NativeKernel.IntStream.readNatTriple DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNatTriple data p (fun _ => rfl)) fun ⟨_, p⟩ => ?_
    refine option_bind_congr_map (nk_readArray_map_aux ofNKOOOp0Row NativeKernel.VoronoiFrontend.decodeOOOp0Row DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOOOp0Row data p (nk_decodeOOOp0Row_eq data)) fun ⟨_, p⟩ => ?_
    refine option_bind_congr_map (nk_readArray_map_aux ofNKOOOHalfFluxRow NativeKernel.VoronoiFrontend.decodeOOOHalfFluxRow DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOOOHalfFluxRow data p (nk_decodeOOOHalfFluxRow_eq data)) fun ⟨_, p⟩ => ?_
    dsimp only; split_ifs <;> rfl
  cases h1 : (do
        let (N, p) ← NativeKernel.IntStream.readNat data 0
        let (U, p) ← NativeKernel.IntStream.readRat data p
        let (angImp, p) ← NativeKernel.IntStream.readArray NativeKernel.IntStream.readNatTriple data p
        let (p0Rows, p) ← NativeKernel.IntStream.readArray NativeKernel.VoronoiFrontend.decodeOOOp0Row data p
        let (hfRows, p) ← NativeKernel.IntStream.readArray NativeKernel.VoronoiFrontend.decodeOOOHalfFluxRow data p
        if p == data.size then some (N, U, angImp, p0Rows, hfRows) else none) with
  | none => rw [h1] at hdec; simp only [Option.map_none] at hdec; rw [← hdec]
  | some tup =>
    rcases tup with ⟨N, U, angImp, p0Rows, hfRows⟩
    rw [h1] at hdec; simp only [Option.map_some] at hdec; rw [← hdec]; dsimp only
    have ha : (NativeKernel.VoronoiK2.FixedIv.ofRat NativeKernel.VoronoiFrontend.u30Rat).asin.map ofNKIv =
        DiskCovering.N30.Lower.Residual.Bridges.AuxNative.asinFast (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat DiskCovering.N30.Lower.Residual.Bridges.AuxNative.u30Rat) := by
      rw [ofNKIv_asin, ofNKIv_ofRat]; rfl
    have hinv : ((NativeKernel.VoronoiK2.FixedIv.ofFrac NativeKernel.VoronoiFrontend.u30Den NativeKernel.VoronoiFrontend.u30Num).sub NativeKernel.VoronoiK2.FixedIv.one).inv.map ofNKIv =
        ((DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofFrac DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.u30Den DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.u30Num).sub DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.one).inv := by
      rw [ofNKIv_inv, ofNKIv_sub, ofNKIv_ofFrac, ofNKIv_one]; rfl
    cases hA : NativeKernel.VoronoiK2.FixedIv.asin (NativeKernel.VoronoiK2.FixedIv.ofRat NativeKernel.VoronoiFrontend.u30Rat) with
    | none =>
      rw [hA] at ha; simp only [Option.map_none] at ha; rw [← ha]
    | some alphaIv =>
      rw [hA] at ha; simp only [Option.map_some] at ha
      cases hI : NativeKernel.VoronoiK2.FixedIv.inv (NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.ofFrac NativeKernel.VoronoiFrontend.u30Den NativeKernel.VoronoiFrontend.u30Num) NativeKernel.VoronoiK2.FixedIv.one) with
      | none =>
        rw [hI] at hinv; simp only [Option.map_none] at hinv; rw [← ha, ← hinv]
      | some invM =>
        rw [hI] at hinv; simp only [Option.map_some] at hinv
        have hb := ofNKIv_asin invM
        rw [← ha, ← hinv]; dsimp only
        cases hB : NativeKernel.VoronoiK2.FixedIv.asin invM with
        | none => rw [hB] at hb; simp only [Option.map_none] at hb; rw [← hb]
        | some halfBetaIv =>
          rw [hB] at hb; simp only [Option.map_some] at hb; rw [← hb]; dsimp only
          simp only [Array.size_map]
          have h1eq := nk_allArray_eq_aux angImp
            (fun (B, nCut, kSum) =>
              nCut + kSum ≤ B &&
              ((NativeKernel.VoronoiK2.FixedIv.scaleInt (Int.ofNat (B - nCut - kSum)) (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 alphaIv)).add
                (NativeKernel.VoronoiK2.FixedIv.scaleInt (Int.ofNat nCut) (NativeKernel.VoronoiK2.FixedIv.scaleInt 2 halfBetaIv))).hi <
              2 * NativeKernel.VoronoiK2.piLo)
          rw [h1eq]
          congr 1
          · congr 1
            exact nk_allArray_map_aux ofNKOOOp0Row p0Rows _ _ (fun _ => rfl)
          · exact nk_allArray_map_aux ofNKOOOHalfFluxRow hfRows _ _ (fun _ => rfl)

private theorem nk_decodeShortSepSingleRow_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiFrontend.decodeShortSepSingleRow data pos).map (fun x => (ofNKShortSepSingleRow x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeShortSepSingleRow data pos := by
  unfold NativeKernel.VoronoiFrontend.decodeShortSepSingleRow DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeShortSepSingleRow
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, _⟩ => rfl

private theorem nk_decodeShortSepTwoLeafRow_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiFrontend.decodeShortSepTwoLeafRow data pos).map (fun x => (ofNKShortSepTwoLeafRow x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeShortSepTwoLeafRow data pos := by
  unfold NativeKernel.VoronoiFrontend.decodeShortSepTwoLeafRow DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeShortSepTwoLeafRow
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, _⟩ => rfl

theorem nk_checkShortSepBundleFromArray_eq (data : Array Int) :
    NativeKernel.VoronoiFrontend.checkShortSepBundleFromArray data = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkShortSepBundleFromArray data := by
  unfold NativeKernel.VoronoiFrontend.checkShortSepBundleFromArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkShortSepBundleFromArray
  have hdec :
      (do
        let (N, p) ← NativeKernel.IntStream.readNat data 0
        let (U, p) ← NativeKernel.IntStream.readRat data p
        let (singles, p) ← NativeKernel.IntStream.readArray NativeKernel.VoronoiFrontend.decodeShortSepSingleRow data p
        let (pairs, p) ← NativeKernel.IntStream.readArray NativeKernel.VoronoiFrontend.decodeShortSepTwoLeafRow data p
        let (a1, p) ← NativeKernel.IntStream.readRat data p
        let (a2, p) ← NativeKernel.IntStream.readRat data p
        let (a3, p) ← NativeKernel.IntStream.readRat data p
        let (a4, p) ← NativeKernel.IntStream.readRat data p
        if p == data.size then some (N, U, singles, pairs, a1, a2, a3, a4) else none).map
        (fun (x : Nat × Rat × Array NativeKernel.VoronoiFrontend.ShortSepSingleRow × Array NativeKernel.VoronoiFrontend.ShortSepTwoLeafRow × Rat × Rat × Rat × Rat) =>
          (x.1, x.2.1, x.2.2.1.map ofNKShortSepSingleRow, x.2.2.2.1.map ofNKShortSepTwoLeafRow, x.2.2.2.2)) =
      (do
        let (N, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data 0
        let (U, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readRat data p
        let (singles, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeShortSepSingleRow data p
        let (pairs, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeShortSepTwoLeafRow data p
        let (a1, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readRat data p
        let (a2, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readRat data p
        let (a3, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readRat data p
        let (a4, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readRat data p
        if p == data.size then some (N, U, singles, pairs, a1, a2, a3, a4) else none) := by
    refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_map (nk_readArray_map_aux ofNKShortSepSingleRow NativeKernel.VoronoiFrontend.decodeShortSepSingleRow DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeShortSepSingleRow data p (nk_decodeShortSepSingleRow_eq data)) fun ⟨_, p⟩ => ?_
    refine option_bind_congr_map (nk_readArray_map_aux ofNKShortSepTwoLeafRow NativeKernel.VoronoiFrontend.decodeShortSepTwoLeafRow DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeShortSepTwoLeafRow data p (nk_decodeShortSepTwoLeafRow_eq data)) fun ⟨_, p⟩ => ?_
    refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
    dsimp only; split_ifs <;> rfl
  cases h1 : (do
        let (N, p) ← NativeKernel.IntStream.readNat data 0
        let (U, p) ← NativeKernel.IntStream.readRat data p
        let (singles, p) ← NativeKernel.IntStream.readArray NativeKernel.VoronoiFrontend.decodeShortSepSingleRow data p
        let (pairs, p) ← NativeKernel.IntStream.readArray NativeKernel.VoronoiFrontend.decodeShortSepTwoLeafRow data p
        let (a1, p) ← NativeKernel.IntStream.readRat data p
        let (a2, p) ← NativeKernel.IntStream.readRat data p
        let (a3, p) ← NativeKernel.IntStream.readRat data p
        let (a4, p) ← NativeKernel.IntStream.readRat data p
        if p == data.size then some (N, U, singles, pairs, a1, a2, a3, a4) else none) with
  | none => rw [h1] at hdec; simp only [Option.map_none] at hdec; rw [← hdec]
  | some tup =>
    rcases tup with ⟨_, _, singles, pairs, _, _, _, _⟩
    rw [h1] at hdec; simp only [Option.map_some] at hdec; rw [← hdec]; dsimp only
    simp only [Array.size_map]
    have h1eq := nk_allArray_map_aux ofNKShortSepSingleRow singles
      (fun r => decide (12 ≤ r.n) && decide (r.n ≤ 15) && NativeKernel.VoronoiFrontend.isPosRat r.tau && NativeKernel.VoronoiFrontend.isPosRat r.minGap)
      (fun r => decide (12 ≤ r.n) && decide (r.n ≤ 15) && DiskCovering.N30.Lower.Residual.Bridges.AuxNative.isPosRat r.tau && DiskCovering.N30.Lower.Residual.Bridges.AuxNative.isPosRat r.minGap) (fun _ => rfl)
    have h2eq := nk_allArray_map_aux ofNKShortSepTwoLeafRow pairs
      (fun r => decide (2 ≤ r.spanA) && decide (2 ≤ r.spanB) && NativeKernel.VoronoiFrontend.isPosRat r.tauA && NativeKernel.VoronoiFrontend.isPosRat r.tauB && NativeKernel.VoronoiFrontend.isPosRat r.minGap)
      (fun r => decide (2 ≤ r.spanA) && decide (2 ≤ r.spanB) && DiskCovering.N30.Lower.Residual.Bridges.AuxNative.isPosRat r.tauA && DiskCovering.N30.Lower.Residual.Bridges.AuxNative.isPosRat r.tauB && DiskCovering.N30.Lower.Residual.Bridges.AuxNative.isPosRat r.minGap) (fun _ => rfl)
    rw [h1eq, h2eq]; rfl

theorem nk_checkThreeSpan16BundleFromArray_eq (data : Array Int) :
    NativeKernel.VoronoiFrontend.checkThreeSpan16BundleFromArray data = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkThreeSpan16BundleFromArray data := rfl

theorem nk_checkM29DegCapBundleFromArray_eq (data : Array Int) :
    NativeKernel.VoronoiFrontend.checkM29DegCapBundleFromArray data = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29DegCapBundleFromArray data := by
  unfold NativeKernel.VoronoiFrontend.checkM29DegCapBundleFromArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29DegCapBundleFromArray
  have hdec :
      (do
        let (tag, p) ← NativeKernel.IntStream.readNat data 0
        let (mN, p) ← NativeKernel.IntStream.readNat data p
        let (tgtN, p) ← NativeKernel.IntStream.readNat data p
        let (B, p) ← NativeKernel.IntStream.readNat data p
        let (e1, p) ← NativeKernel.IntStream.readNat data p
        let (f29, p) ← NativeKernel.IntStream.readNat data p
        let (f30, p) ← NativeKernel.IntStream.readNat data p
        let (un, p) ← NativeKernel.IntStream.readInt data p
        let (ud, p) ← NativeKernel.IntStream.readInt data p
        let (den, p) ← NativeKernel.IntStream.readInt data p
        let (lNum, p) ← NativeKernel.IntStream.readInt data p
        let (degCap, p) ← NativeKernel.IntStream.readNat data p
        let (digest, p) ← NativeKernel.IntStream.readNatArray data p
        if p == data.size then some (tag, mN, tgtN, B, e1, f29, f30, un, ud, den, lNum, degCap, digest) else none) =
      (do
        let (tag, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data 0
        let (mN, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (tgtN, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (B, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (e1, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (f29, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (f30, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (un, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (ud, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (den, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (lNum, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (degCap, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (digest, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNatArray data p
        if p == data.size then some (tag, mN, tgtN, B, e1, f29, f30, un, ud, den, lNum, degCap, digest) else none) := by
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same (nk_readNatArray_eq_aux data p) fun ⟨_, _⟩ => rfl
  rw [hdec]; rfl

theorem nk_checkM29No00BundleFromArray_eq (data : Array Int) :
    NativeKernel.VoronoiFrontend.checkM29No00BundleFromArray data = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29No00BundleFromArray data := by
  unfold NativeKernel.VoronoiFrontend.checkM29No00BundleFromArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29No00BundleFromArray
  have hdec :
      (do
        let (tag, p) ← NativeKernel.IntStream.readNat data 0
        let (mN, p) ← NativeKernel.IntStream.readNat data p
        let (tgtN, p) ← NativeKernel.IntStream.readNat data p
        let (B, p) ← NativeKernel.IntStream.readNat data p
        let (e1, p) ← NativeKernel.IntStream.readNat data p
        let (f29, p) ← NativeKernel.IntStream.readNat data p
        let (f30, p) ← NativeKernel.IntStream.readNat data p
        let (un, p) ← NativeKernel.IntStream.readInt data p
        let (ud, p) ← NativeKernel.IntStream.readInt data p
        let (den, p) ← NativeKernel.IntStream.readInt data p
        let (lNum, p) ← NativeKernel.IntStream.readInt data p
        let (margin, p) ← NativeKernel.IntStream.readInt data p
        let (digest, p) ← NativeKernel.IntStream.readNatArray data p
        if p == data.size then some (tag, mN, tgtN, B, e1, f29, f30, un, ud, den, lNum, margin, digest) else none) =
      (do
        let (tag, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data 0
        let (mN, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (tgtN, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (B, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (e1, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (f29, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (f30, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (un, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (ud, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (den, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (lNum, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (margin, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (digest, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNatArray data p
        if p == data.size then some (tag, mN, tgtN, B, e1, f29, f30, un, ud, den, lNum, margin, digest) else none) := by
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same (nk_readNatArray_eq_aux data p) fun ⟨_, _⟩ => rfl
  rw [hdec]; rfl

private theorem nk_decodeOC203Cap_eq (data : Array Int) (pos : Nat) :
    NativeKernel.VoronoiFrontend.decodeOC203Cap data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC203Cap data pos := by
  unfold NativeKernel.VoronoiFrontend.decodeOC203Cap DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC203Cap
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same (nk_readArray_eq_aux NativeKernel.IntStream.readRat DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readRat data p (fun _ => rfl)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same (nk_readArray_eq_aux NativeKernel.IntStream.readRat DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readRat data p (fun _ => rfl)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, _⟩ => rfl

private theorem nk_decodeOC203Reg_eq (data : Array Int) (pos : Nat) :
    NativeKernel.VoronoiFrontend.decodeOC203Reg data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC203Reg data pos := by
  unfold NativeKernel.VoronoiFrontend.decodeOC203Reg DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC203Reg
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same (nk_readArray_eq_aux NativeKernel.VoronoiFrontend.decodeOC203Cap DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC203Cap data p (nk_decodeOC203Cap_eq data)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same (nk_readArray_eq_aux NativeKernel.VoronoiFrontend.decodeOC203Cap DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC203Cap data p (nk_decodeOC203Cap_eq data)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same (nk_readArray_eq_aux NativeKernel.VoronoiFrontend.decodeOC203Cap DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC203Cap data p (nk_decodeOC203Cap_eq data)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same (nk_readArray_eq_aux NativeKernel.IntStream.readNatPair DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNatPair data p (fun _ => rfl)) fun ⟨_, _⟩ => rfl

theorem nk_checkM29OpenChain203FromArray_eq (data : Array Int) :
    NativeKernel.VoronoiFrontend.checkM29OpenChain203FromArray data = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29OpenChain203FromArray data := by
  unfold NativeKernel.VoronoiFrontend.checkM29OpenChain203FromArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29OpenChain203FromArray
  have hdec :
      (do
        let (tag, p) ← NativeKernel.IntStream.readNat data 0
        let (mN, p) ← NativeKernel.IntStream.readNat data p
        let (tgtN, p) ← NativeKernel.IntStream.readNat data p
        let (B, p) ← NativeKernel.IntStream.readNat data p
        let (d, p) ← NativeKernel.IntStream.readNat data p
        let (e1, p) ← NativeKernel.IntStream.readNat data p
        let (un, p) ← NativeKernel.IntStream.readInt data p
        let (ud, p) ← NativeKernel.IntStream.readInt data p
        let (regs, p) ← NativeKernel.IntStream.readArray NativeKernel.VoronoiFrontend.decodeOC203Reg data p
        if p == data.size then some (tag, mN, tgtN, B, d, e1, un, ud, regs) else none) =
      (do
        let (tag, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data 0
        let (mN, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (tgtN, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (B, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (d, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (e1, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (un, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (ud, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (regs, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC203Reg data p
        if p == data.size then some (tag, mN, tgtN, B, d, e1, un, ud, regs) else none) := by
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same (nk_readArray_eq_aux NativeKernel.VoronoiFrontend.decodeOC203Reg DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC203Reg data p (nk_decodeOC203Reg_eq data)) fun ⟨_, _⟩ => rfl
  rw [hdec]
  cases (do
        let (tag, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data 0
        let (mN, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (tgtN, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (B, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (d, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (e1, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (un, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (ud, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (regs, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC203Reg data p
        if p == data.size then some (tag, mN, tgtN, B, d, e1, un, ud, regs) else none) with
  | none => rfl
  | some tup =>
    rcases tup with ⟨_, _, _, _, _, _, _, _, regs⟩
    dsimp only
    rw [nk_allArray_eq_aux]; rfl

private theorem nk_decodeOC1Cap_eq (data : Array Int) (pos : Nat) :
    NativeKernel.VoronoiFrontend.decodeOC1Cap data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC1Cap data pos := by
  unfold NativeKernel.VoronoiFrontend.decodeOC1Cap DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC1Cap
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same (nk_readArray_eq_aux NativeKernel.IntStream.readRat DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readRat data p (fun _ => rfl)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, _⟩ => rfl

private theorem nk_decodeOC1Row_eq (data : Array Int) (pos : Nat) :
    NativeKernel.VoronoiFrontend.decodeOC1Row data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC1Row data pos := by
  unfold NativeKernel.VoronoiFrontend.decodeOC1Row DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC1Row
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same (nk_readArray_eq_aux _ _ data p fun p0 => by
    refine option_bind_congr_same rfl fun ⟨_, p1⟩ => ?_
    refine option_bind_congr_same (nk_readArray_eq_aux NativeKernel.IntStream.readNatPair DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNatPair data p1 (fun _ => rfl)) fun ⟨_, _⟩ => rfl) fun ⟨_, _⟩ => rfl

private theorem nk_decodeOC1Reg_eq (data : Array Int) (pos : Nat) :
    NativeKernel.VoronoiFrontend.decodeOC1Reg data pos = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC1Reg data pos := by
  unfold NativeKernel.VoronoiFrontend.decodeOC1Reg DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC1Reg
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same (nk_readArray_eq_aux NativeKernel.VoronoiFrontend.decodeOC1Cap DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC1Cap data p (nk_decodeOC1Cap_eq data)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_same (nk_readArray_eq_aux NativeKernel.VoronoiFrontend.decodeOC1Row DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC1Row data p (nk_decodeOC1Row_eq data)) fun ⟨_, _⟩ => rfl

theorem nk_checkOpenChainB18FromArray_eq (data : Array Int) :
    NativeKernel.VoronoiFrontend.checkOpenChainB18FromArray data = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkOpenChainB18FromArray data := by
  unfold NativeKernel.VoronoiFrontend.checkOpenChainB18FromArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkOpenChainB18FromArray
  have hdec :
      (do
        let (kind, p) ← NativeKernel.IntStream.readNat data 0
        let (ver, p) ← NativeKernel.IntStream.readNat data p
        let (u30n, p) ← NativeKernel.IntStream.readInt data p
        let (u30d, p) ← NativeKernel.IntStream.readInt data p
        let (un, p) ← NativeKernel.IntStream.readInt data p
        let (ud, p) ← NativeKernel.IntStream.readInt data p
        let (mn, p) ← NativeKernel.IntStream.readInt data p
        let (md, p) ← NativeKernel.IntStream.readInt data p
        let (en, p) ← NativeKernel.IntStream.readInt data p
        let (ed, p) ← NativeKernel.IntStream.readInt data p
        let (regs, p) ← NativeKernel.IntStream.readArray NativeKernel.VoronoiFrontend.decodeOC1Reg data p
        if p == data.size then some (kind, ver, u30n, u30d, un, ud, mn, md, en, ed, regs) else none) =
      (do
        let (kind, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data 0
        let (ver, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (u30n, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (u30d, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (un, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (ud, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (mn, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (md, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (en, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (ed, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (regs, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC1Reg data p
        if p == data.size then some (kind, ver, u30n, u30d, un, ud, mn, md, en, ed, regs) else none) := by
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_same (nk_readArray_eq_aux NativeKernel.VoronoiFrontend.decodeOC1Reg DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC1Reg data p (nk_decodeOC1Reg_eq data)) fun ⟨_, _⟩ => rfl
  rw [hdec]
  cases (do
        let (kind, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data 0
        let (ver, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p
        let (u30n, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (u30d, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (un, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (ud, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (mn, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (md, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (en, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (ed, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readInt data p
        let (regs, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeOC1Reg data p
        if p == data.size then some (kind, ver, u30n, u30d, un, ud, mn, md, en, ed, regs) else none) with
  | none => rfl
  | some tup =>
    rcases tup with ⟨_, _, _, _, _, _, _, _, _, _, regs⟩
    dsimp only
    congr 1
    exact nk_allArray_eq_aux regs _

/-- Helper matching `RingCover.Part01.checkBundle`. -/
def checkNKBundle (chk : Array Int → Bool) (p : Payload) : Bool :=
  match p.decode with
  | some arr => chk arr
  | none => false

theorem nk_checkDeepStarPayload_eq (p : Payload) :
    checkNKBundle NativeKernel.VoronoiFrontend.checkDeepStarBundleFromArray p = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkDeepStarBundleFromPayload p := by
  unfold checkNKBundle DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkDeepStarBundleFromPayload
  cases p.decode with | none => rfl | some a => exact nk_checkDeepStarBundleFromArray_eq a

theorem nk_checkGap2Payload_eq (p : Payload) :
    checkNKBundle NativeKernel.VoronoiFrontend.checkGap2BundleFromArray p = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkGap2BundleFromPayload p := by
  unfold checkNKBundle DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkGap2BundleFromPayload
  cases p.decode with | none => rfl | some a => exact nk_checkGap2BundleFromArray_eq a

theorem nk_checkOOOPayload_eq (p : Payload) :
    checkNKBundle NativeKernel.VoronoiFrontend.checkOOOBundleFromArray p = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkOOOBundleFromPayload p := by
  unfold checkNKBundle DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkOOOBundleFromPayload
  cases p.decode with | none => rfl | some a => exact nk_checkOOOBundleFromArray_eq a

theorem nk_checkShortSepPayload_eq (p : Payload) :
    checkNKBundle NativeKernel.VoronoiFrontend.checkShortSepBundleFromArray p = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkShortSepBundleFromPayload p := by
  unfold checkNKBundle DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkShortSepBundleFromPayload
  cases p.decode with | none => rfl | some a => exact nk_checkShortSepBundleFromArray_eq a

theorem nk_checkThreeSpan16Payload_eq (p : Payload) :
    checkNKBundle NativeKernel.VoronoiFrontend.checkThreeSpan16BundleFromArray p = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkThreeSpan16BundleFromPayload p := by
  unfold checkNKBundle DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkThreeSpan16BundleFromPayload
  cases p.decode with | none => rfl | some a => exact nk_checkThreeSpan16BundleFromArray_eq a

theorem nk_checkM29DegCapPayload_eq (p : Payload) :
    checkNKBundle NativeKernel.VoronoiFrontend.checkM29DegCapBundleFromArray p = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29DegCapBundleFromPayload p := by
  unfold checkNKBundle DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29DegCapBundleFromPayload
  cases p.decode with | none => rfl | some a => exact nk_checkM29DegCapBundleFromArray_eq a

theorem nk_checkM29No00Payload_eq (p : Payload) :
    checkNKBundle NativeKernel.VoronoiFrontend.checkM29No00BundleFromArray p = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29No00BundleFromPayload p := by
  unfold checkNKBundle DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29No00BundleFromPayload
  cases p.decode with | none => rfl | some a => exact nk_checkM29No00BundleFromArray_eq a

theorem nk_checkM29OpenChain203Payload_eq (p : Payload) :
    checkNKBundle NativeKernel.VoronoiFrontend.checkM29OpenChain203FromArray p = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29OpenChain203FromPayload p := by
  unfold checkNKBundle DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29OpenChain203FromPayload
  cases p.decode with | none => rfl | some a => exact nk_checkM29OpenChain203FromArray_eq a

theorem nk_checkOpenChainB18Payload_eq (p : Payload) :
    checkNKBundle NativeKernel.VoronoiFrontend.checkOpenChainB18FromArray p = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkOpenChainB18FromPayload p := by
  unfold checkNKBundle DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkOpenChainB18FromPayload
  cases p.decode with | none => rfl | some a => exact nk_checkOpenChainB18FromArray_eq a

theorem nk_checkFrontendSuiteFromPayloads_eq
    (pDeepStar pGap2 pOOO pShortSep pThreeSpan16 pM29Deg pM29No00 pM29OC pOCB18 : Payload) :
    (checkNKBundle NativeKernel.VoronoiFrontend.checkDeepStarBundleFromArray pDeepStar &&
     checkNKBundle NativeKernel.VoronoiFrontend.checkGap2BundleFromArray pGap2 &&
     checkNKBundle NativeKernel.VoronoiFrontend.checkOOOBundleFromArray pOOO &&
     checkNKBundle NativeKernel.VoronoiFrontend.checkShortSepBundleFromArray pShortSep &&
     checkNKBundle NativeKernel.VoronoiFrontend.checkThreeSpan16BundleFromArray pThreeSpan16 &&
     checkNKBundle NativeKernel.VoronoiFrontend.checkM29DegCapBundleFromArray pM29Deg &&
     checkNKBundle NativeKernel.VoronoiFrontend.checkM29No00BundleFromArray pM29No00 &&
     checkNKBundle NativeKernel.VoronoiFrontend.checkM29OpenChain203FromArray pM29OC &&
     checkNKBundle NativeKernel.VoronoiFrontend.checkOpenChainB18FromArray pOCB18) =
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkFrontendSuiteFromPayloads
      pDeepStar pGap2 pOOO pShortSep pThreeSpan16 pM29Deg pM29No00 pM29OC pOCB18 := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkFrontendSuiteFromPayloads
  rw [nk_checkDeepStarPayload_eq, nk_checkGap2Payload_eq, nk_checkOOOPayload_eq,
      nk_checkShortSepPayload_eq, nk_checkThreeSpan16Payload_eq, nk_checkM29DegCapPayload_eq,
      nk_checkM29No00Payload_eq, nk_checkM29OpenChain203Payload_eq, nk_checkOpenChainB18Payload_eq]

/-! ## Section 4: Bank 1C — `PartitionTree` & `PhysLeaf` (`VoronoiK3`) Bridge -/

/-! ### 4.1 Partition-Tree Bundle Bridge (`64/64`) -/

def ofNKRegimeKind : NativeKernel.VoronoiK3.RegimeKind → DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.RegimeKind
  | .all => .all
  | .bh => .bh
  | .z => .z

def ofNKWordPred : NativeKernel.VoronoiK3.WordPred → DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.WordPred
  | .hasZero => .hasZero
  | .degS5 => .degS5
  | .hasNonportZ => .hasNonportZ
  | .br1MaxG2 => .br1MaxG2
  | .noOrd00 => .noOrd00
  | .noOrd000 => .noOrd000
  | .skInSet sids => .skInSet sids
  | .wordInSet words => .wordInSet words
  | .posGe pos thr => .posGe pos thr

def ofNKPartitionTree : NativeKernel.VoronoiK3.PartitionTree → DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PartitionTree
  | .split pred ct cf => .split (ofNKWordPred pred) (ofNKPartitionTree ct) (ofNKPartitionTree cf)
  | .leaf lid => .leaf lid
  | .empty => .empty
  | .cand => .cand
  | .k5 => .k5

def ofNKSkelMeta (sk : NativeKernel.VoronoiK3.SkelMeta) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.SkelMeta :=
  { sid := sk.sid, hShell := sk.hShell, earTips := sk.earTips }

def ofNKDomainSpec (dom : NativeKernel.VoronoiK3.DomainSpec) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DomainSpec :=
  { nTarget := dom.nTarget, B := dom.B, K := dom.K, d := dom.d, gMax := dom.gMax,
    regime := ofNKRegimeKind dom.regime, cSS := dom.cSS, sids := dom.sids }

def ofNKLeafKind : NativeKernel.VoronoiK3.LeafKind → DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.LeafKind
  | .active lid => .active lid
  | .empty => .empty
  | .cand => .cand
  | .k5 => .k5

def ofNKLeafObligation (ob : NativeKernel.VoronoiK3.LeafObligation) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.LeafObligation :=
  { kind := ofNKLeafKind ob.kind
    sids := ob.sids
    constraints := ob.constraints.map (fun pw => (ofNKWordPred pw.1, pw.2))
    k5ExclWords := ob.k5ExclWords }

def ofNKPartitionTreeBundle (b : NativeKernel.VoronoiK3.PartitionTreeBundle) : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.PartitionTreeBundle :=
  { dom := ofNKDomainSpec b.dom
    skels := b.skels.map ofNKSkelMeta
    nLeaves := b.nLeaves
    tree := ofNKPartitionTree b.tree }

private theorem nk_evalWordPred_eq (pred : NativeKernel.VoronoiK3.WordPred) (hShell : Array Nat)
    (sid : Nat) (word : List Nat) :
    NativeKernel.VoronoiK3.evalWordPred pred hShell sid word =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.evalWordPredFast (ofNKWordPred pred) hShell sid word := by
  cases pred <;> simp [NativeKernel.VoronoiK3.evalWordPred, DiskCovering.N30.Lower.Residual.Bridges.AuxNative.evalWordPredFast, ofNKWordPred, nk_anyIdx_eq_aux]

private theorem nk_wordInBaseDomain_eq (dom : NativeKernel.VoronoiK3.DomainSpec) (sk : NativeKernel.VoronoiK3.SkelMeta)
    (sid : Nat) (word : List Nat) :
    NativeKernel.VoronoiK3.wordInBaseDomain dom sk sid word =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.wordInBaseDomain (ofNKDomainSpec dom) (ofNKSkelMeta sk) sid word := by
  unfold NativeKernel.VoronoiK3.wordInBaseDomain DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.wordInBaseDomain
  dsimp only [ofNKDomainSpec, ofNKSkelMeta]
  cases dom.regime <;> rfl

private theorem nk_wordInObligation_eq (dom : NativeKernel.VoronoiK3.DomainSpec) (sk : NativeKernel.VoronoiK3.SkelMeta)
    (sid : Nat) (word : List Nat) (ob : NativeKernel.VoronoiK3.LeafObligation) :
    NativeKernel.VoronoiK3.wordInObligation dom sk sid word ob =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.wordInObligationFast (ofNKDomainSpec dom) (ofNKSkelMeta sk) sid word
        (ofNKLeafObligation ob) := by
  unfold NativeKernel.VoronoiK3.wordInObligation DiskCovering.N30.Lower.Residual.Bridges.AuxNative.wordInObligationFast
  rw [nk_wordInBaseDomain_eq]
  dsimp only [ofNKLeafObligation, ofNKSkelMeta]
  simp only [List.all_map]
  congr 1; congr 1; funext ⟨pred, want⟩
  dsimp only; rw [nk_evalWordPred_eq]; rfl

private theorem nk_checkStrictSortedIn_eq (allowed : List Nat) :
    ∀ xs : List Nat, NativeKernel.VoronoiK3.checkStrictSortedIn allowed xs = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkStrictSortedIn allowed xs
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    unfold NativeKernel.VoronoiK3.checkStrictSortedIn DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkStrictSortedIn
    rw [nk_checkStrictSortedIn_eq allowed (y :: rest)]

private theorem nk_lexLt_eq : ∀ a b : List Nat, NativeKernel.VoronoiK3.lexLt a b = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.lexLt a b
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    unfold NativeKernel.VoronoiK3.lexLt DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.lexLt
    rw [nk_lexLt_eq xs ys]

private theorem nk_checkValidWordList_eq (K B gMax : Nat) :
    ∀ ws : List (List Nat),
      NativeKernel.VoronoiK3.checkValidWordList K B gMax ws = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkValidWordList K B gMax ws
  | [] => rfl
  | [_] => rfl
  | w1 :: w2 :: rest => by
    unfold NativeKernel.VoronoiK3.checkValidWordList DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkValidWordList
    rw [nk_lexLt_eq, nk_checkValidWordList_eq K B gMax (w2 :: rest)]

private theorem nk_checkPredValid_eq (dom : NativeKernel.VoronoiK3.DomainSpec) (pred : NativeKernel.VoronoiK3.WordPred) :
    NativeKernel.VoronoiK3.checkPredValid dom pred = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPredValid (ofNKDomainSpec dom) (ofNKWordPred pred) := by
  cases pred with
  | skInSet sids => exact nk_checkStrictSortedIn_eq dom.sids sids
  | wordInSet ws => exact nk_checkValidWordList_eq dom.K dom.B dom.gMax ws
  | _ => rfl

private theorem nk_nextK5Excl_eq (childT : NativeKernel.VoronoiK3.PartitionTree) (ws k5Excl : List (List Nat)) :
    NativeKernel.VoronoiK3.nextK5Excl childT ws k5Excl = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.nextK5Excl (ofNKPartitionTree childT) ws k5Excl := by
  cases childT <;> rfl

private theorem nk_collectObligationsAux_eq (dom : NativeKernel.VoronoiK3.DomainSpec) (nLeaves : Nat) :
    ∀ (t : NativeKernel.VoronoiK3.PartitionTree) (sids : List Nat) (cs : List (NativeKernel.VoronoiK3.WordPred × Bool))
      (k5Excl : List (List Nat)),
      (NativeKernel.VoronoiK3.collectObligationsAux dom nLeaves sids cs k5Excl t).map (List.map ofNKLeafObligation) =
        DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.collectObligationsAux (ofNKDomainSpec dom) nLeaves sids
          (cs.map (fun pw => (ofNKWordPred pw.1, pw.2))) k5Excl (ofNKPartitionTree t)
  | .empty, sids, cs, k5Excl => rfl
  | .cand, sids, cs, k5Excl => by
    unfold NativeKernel.VoronoiK3.collectObligationsAux DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.collectObligationsAux
    dsimp only [ofNKPartitionTree]
    exact option_map_ite_none (List.map ofNKLeafObligation)
      (by rw [List.any_map]; congr 1; funext ⟨p, w⟩; cases p <;> rfl) _
  | .k5, sids, cs, k5Excl => by
    unfold NativeKernel.VoronoiK3.collectObligationsAux DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.collectObligationsAux
    dsimp only [ofNKPartitionTree]
    exact option_map_ite_none (List.map ofNKLeafObligation)
      (by rw [List.any_map]; congr 1; funext ⟨p, w⟩; cases p <;> rfl) _
  | .leaf lid, sids, cs, k5Excl => by
    unfold NativeKernel.VoronoiK3.collectObligationsAux DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.collectObligationsAux
    dsimp only [ofNKPartitionTree]
    split_ifs <;> rfl
  | .split pred childT childF, sids, cs, k5Excl => by
    unfold NativeKernel.VoronoiK3.collectObligationsAux DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.collectObligationsAux
    dsimp only [ofNKPartitionTree]
    rw [nk_checkPredValid_eq]
    by_cases hbad : (!DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPredValid (ofNKDomainSpec dom) (ofNKWordPred pred)) = true
    · simp only [hbad, ↓reduceIte]; rfl
    · rw [Bool.eq_false_iff.mpr hbad]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases pred with
      | skInSet pset =>
        have hT := nk_collectObligationsAux_eq dom nLeaves childT
          (sids.filter fun s => pset.contains s) cs k5Excl
        have hF := nk_collectObligationsAux_eq dom nLeaves childF
          (sids.filter fun s => !pset.contains s) cs k5Excl
        change (match NativeKernel.VoronoiK3.collectObligationsAux dom nLeaves (sids.filter fun s => pset.contains s) cs k5Excl childT,
            NativeKernel.VoronoiK3.collectObligationsAux dom nLeaves (sids.filter fun s => !pset.contains s) cs k5Excl childF with
          | some oT, some oF => some (oT ++ oF) | _, _ => none).map _ =
          (match DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.collectObligationsAux (ofNKDomainSpec dom) nLeaves (sids.filter fun s => pset.contains s) (cs.map fun pw => (ofNKWordPred pw.1, pw.2)) k5Excl (ofNKPartitionTree childT),
            DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.collectObligationsAux (ofNKDomainSpec dom) nLeaves (sids.filter fun s => !pset.contains s) (cs.map fun pw => (ofNKWordPred pw.1, pw.2)) k5Excl (ofNKPartitionTree childF) with
          | some oT, some oF => some (oT ++ oF) | _, _ => none)
        cases h1 : NativeKernel.VoronoiK3.collectObligationsAux dom nLeaves (sids.filter fun s => pset.contains s) cs k5Excl childT with
        | none => rw [h1] at hT; simp only [Option.map_none] at hT; rw [← hT]; rfl
        | some oT =>
          rw [h1] at hT; simp only [Option.map_some] at hT; rw [← hT]
          cases h2 : NativeKernel.VoronoiK3.collectObligationsAux dom nLeaves (sids.filter fun s => !pset.contains s) cs k5Excl childF with
          | none => rw [h2] at hF; simp only [Option.map_none] at hF; rw [← hF]; rfl
          | some oF => rw [h2] at hF; simp only [Option.map_some] at hF; rw [← hF]; simp [List.map_append]
      | wordInSet ws =>
        have hT := nk_collectObligationsAux_eq dom nLeaves childT sids (cs ++ [(.wordInSet ws, true)]) k5Excl
        have hF := nk_collectObligationsAux_eq dom nLeaves childF sids (cs ++ [(.wordInSet ws, false)])
          (DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.nextK5Excl (ofNKPartitionTree childT) ws k5Excl)
        simp only [List.map_append, List.map_cons, List.map_nil] at hT hF
        change (match NativeKernel.VoronoiK3.collectObligationsAux dom nLeaves sids (cs ++ [(NativeKernel.VoronoiK3.WordPred.wordInSet ws, true)]) k5Excl childT,
            NativeKernel.VoronoiK3.collectObligationsAux dom nLeaves sids (cs ++ [(NativeKernel.VoronoiK3.WordPred.wordInSet ws, false)]) (NativeKernel.VoronoiK3.nextK5Excl childT ws k5Excl) childF with
          | some oT, some oF => some (oT ++ oF) | _, _ => none).map _ =
          (match DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.collectObligationsAux (ofNKDomainSpec dom) nLeaves sids ((cs.map fun pw => (ofNKWordPred pw.1, pw.2)) ++ [(ofNKWordPred (NativeKernel.VoronoiK3.WordPred.wordInSet ws), true)]) k5Excl (ofNKPartitionTree childT),
            DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.collectObligationsAux (ofNKDomainSpec dom) nLeaves sids ((cs.map fun pw => (ofNKWordPred pw.1, pw.2)) ++ [(ofNKWordPred (NativeKernel.VoronoiK3.WordPred.wordInSet ws), false)]) (DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.nextK5Excl (ofNKPartitionTree childT) ws k5Excl) (ofNKPartitionTree childF) with
          | some oT, some oF => some (oT ++ oF) | _, _ => none)
        rw [nk_nextK5Excl_eq]
        cases h1 : NativeKernel.VoronoiK3.collectObligationsAux dom nLeaves sids (cs ++ [(.wordInSet ws, true)]) k5Excl childT with
        | none => rw [h1] at hT; simp only [Option.map_none] at hT; rw [← hT]; rfl
        | some oT =>
          rw [h1] at hT; simp only [Option.map_some] at hT; rw [← hT]
          cases h2 : NativeKernel.VoronoiK3.collectObligationsAux dom nLeaves sids (cs ++ [(.wordInSet ws, false)])
              (DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.nextK5Excl (ofNKPartitionTree childT) ws k5Excl) childF with
          | none => rw [h2] at hF; simp only [Option.map_none] at hF; rw [← hF]; rfl
          | some oF => rw [h2] at hF; simp only [Option.map_some] at hF; rw [← hF]; simp [List.map_append]
      | hasZero | degS5 | hasNonportZ | br1MaxG2 | noOrd00 | noOrd000 | posGe _ _ =>
        have hstep : ∀ p : NativeKernel.VoronoiK3.WordPred,
            (match NativeKernel.VoronoiK3.collectObligationsAux dom nLeaves sids (cs ++ [(p, true)]) k5Excl childT,
                NativeKernel.VoronoiK3.collectObligationsAux dom nLeaves sids (cs ++ [(p, false)]) k5Excl childF with
              | some oT, some oF => some (oT ++ oF) | _, _ => none).map (List.map ofNKLeafObligation) =
              (match DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.collectObligationsAux (ofNKDomainSpec dom) nLeaves sids ((cs.map fun pw => (ofNKWordPred pw.1, pw.2)) ++ [(ofNKWordPred p, true)]) k5Excl (ofNKPartitionTree childT),
                DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.collectObligationsAux (ofNKDomainSpec dom) nLeaves sids ((cs.map fun pw => (ofNKWordPred pw.1, pw.2)) ++ [(ofNKWordPred p, false)]) k5Excl (ofNKPartitionTree childF) with
              | some oT, some oF => some (oT ++ oF) | _, _ => none) := fun p => by
          have hT := nk_collectObligationsAux_eq dom nLeaves childT sids (cs ++ [(p, true)]) k5Excl
          have hF := nk_collectObligationsAux_eq dom nLeaves childF sids (cs ++ [(p, false)]) k5Excl
          simp only [List.map_append, List.map_cons, List.map_nil] at hT hF
          cases h1 : NativeKernel.VoronoiK3.collectObligationsAux dom nLeaves sids (cs ++ [(p, true)]) k5Excl childT with
          | none => rw [h1] at hT; simp only [Option.map_none] at hT; rw [← hT]; rfl
          | some oT =>
            rw [h1] at hT; simp only [Option.map_some] at hT; rw [← hT]
            cases h2 : NativeKernel.VoronoiK3.collectObligationsAux dom nLeaves sids (cs ++ [(p, false)]) k5Excl childF with
            | none => rw [h2] at hF; simp only [Option.map_none] at hF; rw [← hF]; rfl
            | some oF => rw [h2] at hF; simp only [Option.map_some] at hF; rw [← hF]; simp [List.map_append]
        exact hstep _

private theorem nk_checkLeafIdBijection_eq (nLeaves : Nat) (obs : List NativeKernel.VoronoiK3.LeafObligation) :
    NativeKernel.VoronoiK3.checkLeafIdBijection nLeaves obs =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkLeafIdBijectionFast nLeaves (obs.map ofNKLeafObligation) := by
  unfold NativeKernel.VoronoiK3.checkLeafIdBijection DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkLeafIdBijectionFast
  dsimp only
  rw [nk_allIdx_eq_aux]
  refine congrArg (fun l : List Nat => l.length == nLeaves && DiskCovering.N30.Lower.Residual.Bridges.AuxNative.allIdx nLeaves fun lid => l.contains lid) ?_
  rw [List.filterMap_map]
  congr 1; funext ob
  cases h : ob.kind <;> dsimp only [Function.comp, ofNKLeafObligation] <;> rw [h] <;> rfl

theorem nk_validatePartitionTree_eq (dom : NativeKernel.VoronoiK3.DomainSpec) (nLeaves : Nat)
    (tree : NativeKernel.VoronoiK3.PartitionTree) :
    (NativeKernel.VoronoiK3.validatePartitionTree dom nLeaves tree).map (List.map ofNKLeafObligation) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.validatePartitionTreeFast (ofNKDomainSpec dom) nLeaves (ofNKPartitionTree tree) := by
  rcases dom with ⟨nTarget, B, K, d, gMax, regime, cSS, sids⟩
  unfold NativeKernel.VoronoiK3.validatePartitionTree DiskCovering.N30.Lower.Residual.Bridges.AuxNative.validatePartitionTreeFast
  change (if (B < 3 || K < 3 || d < 2 || B + K + d != nTarget || gMax == 0 || sids.isEmpty) = true then none
      else match NativeKernel.VoronoiK3.collectObligationsAux ⟨nTarget, B, K, d, gMax, regime, cSS, sids⟩ nLeaves sids [] [] tree with
        | none => none
        | some obs => if NativeKernel.VoronoiK3.checkLeafIdBijection nLeaves obs = true then some obs else none).map
      (List.map ofNKLeafObligation) =
    (if (B < 3 || K < 3 || d < 2 || B + K + d != nTarget || gMax == 0 || sids.isEmpty) = true then none
      else match DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.collectObligationsAux (ofNKDomainSpec ⟨nTarget, B, K, d, gMax, regime, cSS, sids⟩) nLeaves sids [] [] (ofNKPartitionTree tree) with
        | none => none
        | some obs => if DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkLeafIdBijectionFast nLeaves obs = true then some obs else none)
  cases (B < 3 || K < 3 || d < 2 || B + K + d != nTarget || gMax == 0 || sids.isEmpty) with
  | true => rfl
  | false =>
    have hc := nk_collectObligationsAux_eq ⟨nTarget, B, K, d, gMax, regime, cSS, sids⟩ nLeaves tree sids [] []
    simp only [List.map_nil] at hc
    cases h1 : NativeKernel.VoronoiK3.collectObligationsAux ⟨nTarget, B, K, d, gMax, regime, cSS, sids⟩ nLeaves sids [] [] tree with
    | none => rw [h1] at hc; simp only [Option.map_none] at hc; rw [← hc]; rfl
    | some obs =>
      rw [h1] at hc; simp only [Option.map_some] at hc; rw [← hc]; dsimp only
      rw [nk_checkLeafIdBijection_eq]
      split_ifs <;> rfl

private theorem nk_tightenPosBounds_eq (dom : NativeKernel.VoronoiK3.DomainSpec) (sk : NativeKernel.VoronoiK3.SkelMeta)
    (cs : List (NativeKernel.VoronoiK3.WordPred × Bool)) :
    NativeKernel.VoronoiK3.tightenPosBounds dom sk cs =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.tightenPosBounds (ofNKDomainSpec dom) (ofNKSkelMeta sk)
        (cs.map (fun pw => (ofNKWordPred pw.1, pw.2))) := by
  unfold NativeKernel.VoronoiK3.tightenPosBounds DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.tightenPosBounds
  dsimp only [ofNKDomainSpec, ofNKSkelMeta]
  have hrg : NativeKernel.VoronoiK3.regimeMinG dom.regime = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.regimeMinG (ofNKRegimeKind dom.regime) := by
    cases dom.regime <;> rfl
  rw [hrg, List.foldl_map]
  congr 1; funext ⟨lo, hi⟩ ⟨pred, want⟩
  cases pred <;> cases want <;> rfl

private theorem nk_existsWordInBox_eq (dom : NativeKernel.VoronoiK3.DomainSpec) (sk : NativeKernel.VoronoiK3.SkelMeta)
    (ob : NativeKernel.VoronoiK3.LeafObligation) (lo hi : Array Nat) :
    ∀ (k remB : Nat) (acc : List Nat),
      NativeKernel.VoronoiK3.existsWordInBox dom sk ob lo hi k remB acc =
        DiskCovering.N30.Lower.Residual.Bridges.AuxNative.existsWordInBoxFast (ofNKDomainSpec dom) (ofNKSkelMeta sk)
          (ofNKLeafObligation ob) lo hi k remB acc
  | 0, remB, acc => by
    unfold NativeKernel.VoronoiK3.existsWordInBox DiskCovering.N30.Lower.Residual.Bridges.AuxNative.existsWordInBoxFast
    rw [nk_wordInObligation_eq]; rfl
  | k + 1, remB, acc => by
    unfold NativeKernel.VoronoiK3.existsWordInBox DiskCovering.N30.Lower.Residual.Bridges.AuxNative.existsWordInBoxFast
    dsimp only [ofNKDomainSpec]
    split_ifs
    · rfl
    · rw [nk_anyIdx_eq_aux]
      congr 1; funext d
      exact nk_existsWordInBox_eq dom sk ob lo hi k _ _

private theorem nk_checkEmptySkel_eq (dom : NativeKernel.VoronoiK3.DomainSpec) (sk : NativeKernel.VoronoiK3.SkelMeta)
    (ob : NativeKernel.VoronoiK3.LeafObligation) :
    NativeKernel.VoronoiK3.checkEmptySkel dom sk ob =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkEmptySkelFast (ofNKDomainSpec dom) (ofNKSkelMeta sk) (ofNKLeafObligation ob) := by
  rcases dom with ⟨nTarget, B, K, d, gMax, regime, cSS, sids⟩
  rcases sk with ⟨sid, hShell, portNodes⟩
  rcases ob with ⟨kind, osids, constraints, k5Excl⟩
  unfold NativeKernel.VoronoiK3.checkEmptySkel DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkEmptySkelFast
  rw [nk_tightenPosBounds_eq]
  have hcons : (ofNKLeafObligation ⟨kind, osids, constraints, k5Excl⟩).constraints =
      constraints.map (fun pw => (ofNKWordPred pw.1, pw.2)) := rfl
  rw [hcons]; clear hcons
  cases DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.tightenPosBounds
      (ofNKDomainSpec ⟨nTarget, B, K, d, gMax, regime, cSS, sids⟩) (ofNKSkelMeta ⟨sid, hShell, portNodes⟩)
      (constraints.map fun pw => (ofNKWordPred pw.1, pw.2)) with
  | mk lo hi =>
    change (if NativeKernel.IntStream.anyIdx K (fun i => hi.getD i 0 < lo.getD i 0) = true then true
        else if (B < lo.toList.sum || hi.toList.sum < B) = true then true
        else match constraints.find? NativeKernel.VoronoiK3.isWordInSetTrue with
          | some (.wordInSet ws, true) => ws.all fun w => !NativeKernel.VoronoiK3.wordInObligation ⟨nTarget, B, K, d, gMax, regime, cSS, sids⟩ ⟨sid, hShell, portNodes⟩ sid w ⟨kind, osids, constraints, k5Excl⟩
          | _ => !NativeKernel.VoronoiK3.existsWordInBox ⟨nTarget, B, K, d, gMax, regime, cSS, sids⟩ ⟨sid, hShell, portNodes⟩ ⟨kind, osids, constraints, k5Excl⟩ lo hi K B []) =
      (if DiskCovering.N30.Lower.Residual.Bridges.AuxNative.anyIdx K (fun i => hi.getD i 0 < lo.getD i 0) = true then true
        else if (B < lo.toList.sum || hi.toList.sum < B) = true then true
        else match (constraints.map fun pw => (ofNKWordPred pw.1, pw.2)).find? DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.isWordInSetTrue with
          | some (.wordInSet ws, true) => ws.all fun w => !DiskCovering.N30.Lower.Residual.Bridges.AuxNative.wordInObligationFast (ofNKDomainSpec ⟨nTarget, B, K, d, gMax, regime, cSS, sids⟩) (ofNKSkelMeta ⟨sid, hShell, portNodes⟩) sid w (ofNKLeafObligation ⟨kind, osids, constraints, k5Excl⟩)
          | _ => !DiskCovering.N30.Lower.Residual.Bridges.AuxNative.existsWordInBoxFast (ofNKDomainSpec ⟨nTarget, B, K, d, gMax, regime, cSS, sids⟩) (ofNKSkelMeta ⟨sid, hShell, portNodes⟩) (ofNKLeafObligation ⟨kind, osids, constraints, k5Excl⟩) lo hi K B [])
    rw [nk_anyIdx_eq_aux]
    cases DiskCovering.N30.Lower.Residual.Bridges.AuxNative.anyIdx K (fun i => hi.getD i 0 < lo.getD i 0) with
    | true => rfl
    | false =>
      cases (B < lo.toList.sum || hi.toList.sum < B) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hfind :
            (constraints.find? NativeKernel.VoronoiK3.isWordInSetTrue).map (fun pw => (ofNKWordPred pw.1, pw.2)) =
              (constraints.map (fun pw => (ofNKWordPred pw.1, pw.2))).find? DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.isWordInSetTrue := by
          induction constraints with
          | nil => rfl
          | cons pw rest ih =>
            rcases pw with ⟨pred, want⟩
            have his : NativeKernel.VoronoiK3.isWordInSetTrue (pred, want) =
                DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.isWordInSetTrue (ofNKWordPred pred, want) := by
              cases pred <;> cases want <;> rfl
            simp only [List.map_cons, List.find?_cons, his]
            cases DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.isWordInSetTrue (ofNKWordPred pred, want)
            · exact ih
            · rfl
        cases hf : constraints.find? NativeKernel.VoronoiK3.isWordInSetTrue with
        | none =>
          rw [hf] at hfind; simp only [Option.map_none] at hfind; rw [← hfind]
          exact congrArg (! ·) (nk_existsWordInBox_eq ⟨nTarget, B, K, d, gMax, regime, cSS, sids⟩
            ⟨sid, hShell, portNodes⟩ ⟨kind, osids, constraints, k5Excl⟩ lo hi K B [])
        | some pw =>
          rw [hf] at hfind; simp only [Option.map_some] at hfind; rw [← hfind]
          rcases pw with ⟨pred, want⟩
          cases pred <;> cases want <;> try (
            exact congrArg (! ·) (nk_existsWordInBox_eq ⟨nTarget, B, K, d, gMax, regime, cSS, sids⟩
              ⟨sid, hShell, portNodes⟩ ⟨kind, osids, constraints, k5Excl⟩ lo hi K B []))
          dsimp only [ofNKWordPred]
          congr 1; funext w
          exact congrArg (! ·) (nk_wordInObligation_eq ⟨nTarget, B, K, d, gMax, regime, cSS, sids⟩
            ⟨sid, hShell, portNodes⟩ sid w ⟨kind, osids, constraints, k5Excl⟩)

private theorem nk_checkEmptyObligation_eq (dom : NativeKernel.VoronoiK3.DomainSpec) (skels : Array NativeKernel.VoronoiK3.SkelMeta)
    (ob : NativeKernel.VoronoiK3.LeafObligation) :
    NativeKernel.VoronoiK3.checkEmptyObligation dom skels ob =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkEmptyObligationFast (ofNKDomainSpec dom) (skels.map ofNKSkelMeta)
        (ofNKLeafObligation ob) := by
  unfold NativeKernel.VoronoiK3.checkEmptyObligation DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkEmptyObligationFast
  dsimp only [ofNKLeafObligation]
  congr 1; funext sid
  have hfind :
      (skels.toList.find? (fun sk => sk.sid == sid)).map ofNKSkelMeta =
        (skels.map ofNKSkelMeta).toList.find? (fun sk => sk.sid == sid) := by
    rw [Array.toList_map]
    induction skels.toList with
    | nil => rfl
    | cons sk rest ih =>
      simp only [List.map_cons, List.find?_cons, ofNKSkelMeta]
      cases sk.sid == sid
      · exact ih
      · rfl
  cases hf : skels.toList.find? (fun sk => sk.sid == sid) with
  | none => rw [hf] at hfind; simp only [Option.map_none] at hfind; rw [← hfind]
  | some sk => rw [hf] at hfind; simp only [Option.map_some] at hfind; rw [← hfind]; dsimp only; exact nk_checkEmptySkel_eq dom sk ob

private theorem nk_checkAllEmptyLeaves_eq (dom : NativeKernel.VoronoiK3.DomainSpec) (skels : Array NativeKernel.VoronoiK3.SkelMeta)
    (obs : List NativeKernel.VoronoiK3.LeafObligation) :
    NativeKernel.VoronoiK3.checkAllEmptyLeaves dom skels obs =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkAllEmptyLeavesFast (ofNKDomainSpec dom) (skels.map ofNKSkelMeta)
        (obs.map ofNKLeafObligation) := by
  unfold NativeKernel.VoronoiK3.checkAllEmptyLeaves DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkAllEmptyLeavesFast
  rw [List.all_map]
  congr 1; funext ob
  rcases ob with ⟨kind, sids, constraints, k5Excl⟩
  cases kind with
  | empty => exact nk_checkEmptyObligation_eq dom skels ⟨.empty, sids, constraints, k5Excl⟩
  | active _ | cand | k5 => rfl

private theorem nk_decodeRegimeKind_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiK3.decodeRegimeKind data pos).map (fun x => (ofNKRegimeKind x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeRegimeKind data pos := by
  unfold NativeKernel.VoronoiK3.decodeRegimeKind DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeRegimeKind
  rw [nk_readNat_eq_aux]
  cases DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data pos with
  | none => rfl
  | some xp =>
    rcases xp with ⟨x, p⟩
    match x with | 0 | 1 | 2 | _ + 3 => rfl

private theorem nk_decodeWordPred_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiK3.decodeWordPred data pos).map (fun x => (ofNKWordPred x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeWordPred data pos := by
  unfold NativeKernel.VoronoiK3.decodeWordPred DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeWordPred
  refine option_bind_congr_eq_map rfl fun ⟨tag, p⟩ => ?_
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | 6 =>
    refine option_bind_congr_eq_map (nk_readList_eq_aux NativeKernel.IntStream.readNat DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p (fun _ => rfl)) fun ⟨_, _⟩ => rfl
  | 7 =>
    refine option_bind_congr_eq_map (nk_readList_eq_aux _ _ data p (fun p0 => nk_readList_eq_aux NativeKernel.IntStream.readNat DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p0 (fun _ => rfl))) fun ⟨_, _⟩ => rfl
  | 8 =>
    refine option_bind_congr_eq_map rfl fun ⟨_, p1⟩ => ?_
    refine option_bind_congr_eq_map rfl fun ⟨_, _⟩ => rfl
  | _ + 9 => rfl

private theorem nk_decodePartitionTreeFuel_eq (data : Array Int) :
    ∀ (fuel pos : Nat),
      (NativeKernel.VoronoiK3.decodePartitionTreeFuel data fuel pos).map (fun x => (ofNKPartitionTree x.1, x.2)) =
        DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePartitionTreeFuel data fuel pos
  | 0, _ => rfl
  | fuel + 1, pos => by
    unfold NativeKernel.VoronoiK3.decodePartitionTreeFuel DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePartitionTreeFuel
    refine option_bind_congr_eq_map rfl fun ⟨tag, p⟩ => ?_
    match tag with
    | 0 =>
      refine option_bind_congr_map (nk_decodeWordPred_eq data p) fun ⟨_, p1⟩ => ?_
      refine option_bind_congr_map (nk_decodePartitionTreeFuel_eq data fuel p1) fun ⟨_, p2⟩ => ?_
      refine option_bind_congr_map (nk_decodePartitionTreeFuel_eq data fuel p2) fun ⟨_, _⟩ => rfl
    | 1 =>
      refine option_bind_congr_eq_map rfl fun ⟨_, _⟩ => rfl
    | 2 | 3 | 4 | _ + 5 => rfl

private theorem nk_decodeSkelMeta_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiK3.decodeSkelMeta data pos).map (fun x => (ofNKSkelMeta x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeSkelMeta data pos := by
  unfold NativeKernel.VoronoiK3.decodeSkelMeta DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeSkelMeta
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readNatArray_eq_aux data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readList_eq_aux NativeKernel.IntStream.readNat DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p (fun _ => rfl)) fun ⟨_, _⟩ => rfl

private theorem nk_decodeDomainSpec_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiK3.decodeDomainSpec data pos).map (fun x => (ofNKDomainSpec x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeDomainSpec data pos := by
  unfold NativeKernel.VoronoiK3.decodeDomainSpec DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeDomainSpec
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_map (nk_decodeRegimeKind_eq data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readList_eq_aux NativeKernel.IntStream.readNat DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p (fun _ => rfl)) fun ⟨_, _⟩ => rfl

theorem nk_decodePartitionTreeBundle_eq (data : Array Int) :
    (NativeKernel.VoronoiK3.decodePartitionTreeBundle data).map ofNKPartitionTreeBundle =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePartitionTreeBundle data := by
  unfold NativeKernel.VoronoiK3.decodePartitionTreeBundle DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePartitionTreeBundle
  refine option_bind_congr_map (nk_decodeDomainSpec_eq data 0) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_map (nk_readArray_map_aux ofNKSkelMeta NativeKernel.VoronoiK3.decodeSkelMeta DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeSkelMeta data p (nk_decodeSkelMeta_eq data)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_map (nk_decodePartitionTreeFuel_eq data (data.size + 1) p) fun ⟨_, p⟩ => ?_
  dsimp only; split_ifs <;> rfl

theorem nk_checkPartitionTreeBundleFromArray_eq (data : Array Int) :
    NativeKernel.VoronoiK3.checkPartitionTreeBundleFromArray data = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPartitionTreeBundleFromArray data := by
  unfold NativeKernel.VoronoiK3.checkPartitionTreeBundleFromArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPartitionTreeBundleFromArray
  have h := nk_decodePartitionTreeBundle_eq data
  cases h1 : NativeKernel.VoronoiK3.decodePartitionTreeBundle data with
  | none => rw [h1] at h; simp only [Option.map_none] at h; rw [← h]
  | some b =>
    rw [h1] at h; simp only [Option.map_some] at h; rw [← h]; dsimp only [ofNKPartitionTreeBundle]
    have hv := nk_validatePartitionTree_eq b.dom b.nLeaves b.tree
    cases h2 : NativeKernel.VoronoiK3.validatePartitionTree b.dom b.nLeaves b.tree with
    | none => rw [h2] at hv; simp only [Option.map_none] at hv; rw [← hv]
    | some obs => rw [h2] at hv; simp only [Option.map_some] at hv; rw [← hv]; dsimp only; exact nk_checkAllEmptyLeaves_eq b.dom b.skels obs

theorem nk_checkPartitionTreePayload_eq (payload : Payload) :
    (match payload.decode with
     | some arr => NativeKernel.VoronoiK3.checkPartitionTreeBundleFromArray arr
     | none => false) = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPartitionTreeBundleFromPayload payload := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPartitionTreeBundleFromPayload
  cases payload.decode with
  | none => rfl
  | some arr => exact nk_checkPartitionTreeBundleFromArray_eq arr

theorem nk_checkPartitionTreePayload_sound (payload : Payload)
    (h : (match payload.decode with
          | some arr => NativeKernel.VoronoiK3.checkPartitionTreeBundleFromArray arr
          | none => false) = true) :
    ∃ b obs,
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePartitionTreeBundleFromPayload payload = some b ∧
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree b.dom b.nLeaves b.tree = some obs ∧
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkAllEmptyLeaves b.dom b.skels obs = true := by
  rw [nk_checkPartitionTreePayload_eq] at h
  exact DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPartitionTreeBundleFromPayload_sound payload h

/-! ### 4.2 Physical-Price Leaf Bundle Bridge (`14/14`) -/

def ofNKPhysEncMode : NativeKernel.VoronoiK3.PhysEncMode → DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PhysEncMode
  | .sparseDelta => .sparseDelta
  | .colDelta => .colDelta

def ofNKPhysWordTri (tri : NativeKernel.VoronoiK3.PhysWordTri) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PhysWordTri :=
  { sid := tri.sid, word := tri.word, nVerts := tri.nVerts, B := tri.B, nEdges := tri.nEdges,
    faces := tri.faces, bndEdges := tri.bndEdges,
    faceBoundIdxs := tri.faceBoundIdxs, bndBoundIdxs := tri.bndBoundIdxs }

def ofNKPhysLeafCert (c : NativeKernel.VoronoiK3.PhysLeafCert) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PhysLeafCert :=
  { nTarget := c.nTarget, B := c.B, K := c.K, d := c.d, den := c.den,
    encMode := ofNKPhysEncMode c.encMode, basePhysVecs := c.basePhysVecs,
    sparseDeltas := c.sparseDeltas, colDeltas := c.colDeltas,
    words := c.words.map ofNKPhysWordTri,
    faceBounds := c.faceBounds, bndBounds := c.bndBounds }

private theorem nk_applySparseDeltaAux_eq :
    ∀ (seen : List Nat) (cur : Array Int) (ds : List (Nat × Int)),
      NativeKernel.VoronoiK3.applySparseDeltaAux seen cur ds = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.applySparseDeltaAux seen cur ds
  | _, _, [] => rfl
  | seen, cur, (idx, dv) :: rest => by
    unfold NativeKernel.VoronoiK3.applySparseDeltaAux DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.applySparseDeltaAux
    split_ifs
    · rfl
    · exact nk_applySparseDeltaAux_eq (idx :: seen) _ rest

private theorem nk_prefixSumsAux_eq :
    ∀ (acc : Int) (xs : List Int), NativeKernel.VoronoiK3.prefixSumsAux acc xs = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.prefixSumsAux acc xs
  | _, [] => rfl
  | acc, dv :: rest => by
    unfold NativeKernel.VoronoiK3.prefixSumsAux DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.prefixSumsAux
    dsimp only
    rw [nk_prefixSumsAux_eq (acc + dv) rest]

private theorem nk_decodeColDeltas_eq (nSlots nWords : Nat) (colDeltas : Array (Array Int)) :
    NativeKernel.VoronoiK3.decodeColDeltas nSlots nWords colDeltas =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeColDeltasFast nSlots nWords colDeltas := by
  unfold NativeKernel.VoronoiK3.decodeColDeltas DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeColDeltasFast
  rw [nk_allArray_eq_aux]
  split_ifs
  · rfl
  · rfl
  · have hps : (fun c : Array Int => (NativeKernel.VoronoiK3.prefixSumsAux 0 c.toList).toArray) =
        (fun c : Array Int => (DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.prefixSumsAux 0 c.toList).toArray) := by
      funext c; rw [nk_prefixSumsAux_eq]
    rw [hps]

private theorem nk_checkPhysEdgeBalance_eq (tri : NativeKernel.VoronoiK3.PhysWordTri) (lx le : Array Int) :
    NativeKernel.VoronoiK3.checkPhysEdgeBalance tri lx le =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPhysEdgeBalanceFast (ofNKPhysWordTri tri) lx le := by
  unfold NativeKernel.VoronoiK3.checkPhysEdgeBalance DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPhysEdgeBalanceFast
  dsimp only [ofNKPhysWordTri]
  rw [nk_allArray_eq_aux, nk_allArray_eq_aux]; rfl

private theorem nk_decodePhysVecs_go_eq (cert : NativeKernel.VoronoiK3.PhysLeafCert) :
    ∀ i : Nat,
      NativeKernel.VoronoiK3.decodePhysVecs.go cert i = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePhysVecsFast.go (ofNKPhysLeafCert cert) i
  | 0 => rfl
  | i + 1 => by
    unfold NativeKernel.VoronoiK3.decodePhysVecs.go DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePhysVecsFast.go
    rw [nk_decodePhysVecs_go_eq cert i]
    dsimp only [ofNKPhysLeafCert]
    have hsp : NativeKernel.VoronoiK3.applySparseDelta (cert.basePhysVecs.getD i #[]) (cert.sparseDeltas.getD i []) =
        DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.applySparseDelta (cert.basePhysVecs.getD i #[]) (cert.sparseDeltas.getD i []) :=
      nk_applySparseDeltaAux_eq [] _ _
    rw [hsp]; rfl

private theorem nk_decodePhysVecs_eq (cert : NativeKernel.VoronoiK3.PhysLeafCert) :
    NativeKernel.VoronoiK3.decodePhysVecs cert = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePhysVecsFast (ofNKPhysLeafCert cert) := by
  rcases cert with ⟨nTarget, B, K, d, den, encMode, basePhysVecs, sparseDeltas, colDeltas, words, faceBounds, bndBounds⟩
  unfold NativeKernel.VoronoiK3.decodePhysVecs DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePhysVecsFast
  dsimp only [ofNKPhysLeafCert]
  have hcap : NativeKernel.VoronoiK3.checkPhysSlotCap = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPhysSlotCap := rfl
  simp only [Array.size_map, nk_allArray_eq_aux, hcap]
  by_cases hbad : (words.size == 0 || !DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPhysSlotCap nTarget (7 * nTarget - 5) ||
      basePhysVecs.size != words.size ||
      !DiskCovering.N30.Lower.Residual.Bridges.AuxNative.allArray basePhysVecs fun bv => bv.size == 7 * nTarget - 5) = true
  · simp only [hbad, ↓reduceIte]
  · rw [Bool.eq_false_iff.mpr hbad]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases encMode with
    | sparseDelta =>
      dsimp only [ofNKPhysEncMode]
      split_ifs
      · rfl
      · exact congrArg (Option.map List.toArray)
          (nk_decodePhysVecs_go_eq ⟨nTarget, B, K, d, den, .sparseDelta, basePhysVecs, sparseDeltas, colDeltas, words, faceBounds, bndBounds⟩ words.size)
    | colDelta =>
      dsimp only [ofNKPhysEncMode]
      rw [nk_decodeColDeltas_eq]; rfl

private theorem nk_sumIntSliceAux_eq (arr : Array Int) (base len i : Nat) (acc : Int) :
    NativeKernel.VoronoiK3.sumIntSliceAux arr base len i acc = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumIntSliceAux arr base len i acc := by
  unfold NativeKernel.VoronoiK3.sumIntSliceAux DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumIntSliceAux
  split_ifs
  · exact nk_sumIntSliceAux_eq arr base len (i + 1) _
  · rfl
termination_by len - i

private theorem nk_checkPhysWord_eq (cert : NativeKernel.VoronoiK3.PhysLeafCert) (tri : NativeKernel.VoronoiK3.PhysWordTri)
    (pvec : Array Int) :
    NativeKernel.VoronoiK3.checkPhysWord cert tri pvec =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPhysWordFast (ofNKPhysLeafCert cert) (ofNKPhysWordTri tri) pvec := by
  unfold NativeKernel.VoronoiK3.checkPhysWord DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPhysWordFast
  dsimp only [ofNKPhysLeafCert, ofNKPhysWordTri]
  rw [nk_sumIntSliceAux_eq, nk_checkPhysEdgeBalance_eq,
      nk_sumBoundIdxsArr_eq_aux, nk_sumBoundIdxsArr_eq_aux]
  congr 1
  cases DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumBoundIdxsArr cert.faceBounds tri.faceBoundIdxs with
  | none => rfl
  | some fSum =>
    cases DiskCovering.N30.Lower.Residual.Bridges.AuxNative.sumBoundIdxsArr cert.bndBounds tri.bndBoundIdxs with
    | none => rfl
    | some bSum =>
      dsimp only; rw [nk_upperPiRat_eq]; rfl

private theorem nk_noDupWordPairsAux_eq :
    ∀ (seen : List (Nat × List Nat)) (ws : List NativeKernel.VoronoiK3.PhysWordTri),
      NativeKernel.VoronoiK3.noDupWordPairsAux seen ws = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.noDupWordPairsAux seen (ws.map ofNKPhysWordTri)
  | _, [] => rfl
  | seen, tri :: rest => by
    unfold NativeKernel.VoronoiK3.noDupWordPairsAux DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.noDupWordPairsAux
    simp only [List.map_cons, ofNKPhysWordTri]
    rw [nk_noDupWordPairsAux_eq ((tri.sid, tri.word) :: seen) rest]

theorem nk_checkPhysLeaf_eq (cert : NativeKernel.VoronoiK3.PhysLeafCert) :
    NativeKernel.VoronoiK3.checkPhysLeaf cert = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPhysLeafFast (ofNKPhysLeafCert cert) := by
  unfold NativeKernel.VoronoiK3.checkPhysLeaf DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPhysLeafFast
  rw [nk_decodePhysVecs_eq, nk_noDupWordPairsAux_eq]
  cases DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePhysVecsFast (ofNKPhysLeafCert cert) with
  | none =>
    dsimp only [ofNKPhysLeafCert]
    rw [Array.toList_map]; rfl
  | some pvecs =>
    dsimp only [ofNKPhysLeafCert]
    rw [Array.toList_map]
    simp only [Array.size_map, nk_allIdx_eq_aux]
    congr 1; congr 1; congr 1; funext wi
    have hget : ofNKPhysWordTri (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩) =
        (cert.words.map ofNKPhysWordTri).getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩ := by
      simp only [Array.getD, Array.size_map]
      split_ifs with h
      · simp
      · rfl
    rw [nk_checkPhysWord_eq, hget]; rfl

private theorem nk_decodePhysWordTri_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiK3.decodePhysWordTri data pos).map (fun x => (ofNKPhysWordTri x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePhysWordTri data pos := by
  unfold NativeKernel.VoronoiK3.decodePhysWordTri DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePhysWordTri
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readList_eq_aux NativeKernel.IntStream.readNat DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNat data p (fun _ => rfl)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readArray_eq_aux _ _ data p (fun p0 => nk_readArray_eq_aux NativeKernel.IntStream.readNatNatInt DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNatNatInt data p0 (fun _ => rfl))) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readArray_eq_aux NativeKernel.IntStream.readNatTriple DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNatTriple data p (fun _ => rfl)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readNatArray_eq_aux data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readNatArray_eq_aux data p) fun ⟨_, _⟩ => rfl

theorem nk_decodePhysLeafCert_eq (data : Array Int) :
    (NativeKernel.VoronoiK3.decodePhysLeafCert data).map ofNKPhysLeafCert = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePhysLeafCert data := by
  unfold NativeKernel.VoronoiK3.decodePhysLeafCert DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePhysLeafCert
  refine option_bind_congr_eq_map rfl fun ⟨nTarget, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨B, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨K, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨d, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨den, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨encTag, p⟩ => ?_
  dsimp only
  have hbody : ∀ m : NativeKernel.VoronoiK3.PhysEncMode,
      (do
        let (basePhysVecs, p) ← NativeKernel.IntStream.readArray NativeKernel.IntStream.readIntArray data p
        let (sparseDeltas, p) ← NativeKernel.IntStream.readArray (NativeKernel.IntStream.readList NativeKernel.IntStream.readNatIntPair) data p
        let (colDeltas, p) ← NativeKernel.IntStream.readArray NativeKernel.IntStream.readIntArray data p
        let (words, p) ← NativeKernel.IntStream.readArray NativeKernel.VoronoiK3.decodePhysWordTri data p
        let (faceBounds, p) ← NativeKernel.IntStream.readIntArray data p
        let (bndBounds, p) ← NativeKernel.IntStream.readIntArray data p
        if p == data.size then
          some ({ nTarget, B, K, d, den, encMode := m, basePhysVecs, sparseDeltas, colDeltas, words, faceBounds, bndBounds } : NativeKernel.VoronoiK3.PhysLeafCert)
        else none).map ofNKPhysLeafCert =
      (do
        let (basePhysVecs, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readIntArray data p
        let (sparseDeltas, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArray (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readList DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNatIntPair) data p
        let (colDeltas, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readIntArray data p
        let (words, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePhysWordTri data p
        let (faceBounds, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readIntArray data p
        let (bndBounds, p) ← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readIntArray data p
        if p == data.size then
          some ({ nTarget, B, K, d, den, encMode := ofNKPhysEncMode m, basePhysVecs, sparseDeltas, colDeltas, words, faceBounds, bndBounds } : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PhysLeafCert)
        else none) := fun m => by
    refine option_bind_congr_eq_map (nk_readArray_eq_aux NativeKernel.IntStream.readIntArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readIntArray data p (nk_readIntArray_eq_aux data)) fun ⟨_, p⟩ => ?_
    refine option_bind_congr_eq_map (nk_readArray_eq_aux _ _ data p (fun p0 => nk_readList_eq_aux NativeKernel.IntStream.readNatIntPair DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readNatIntPair data p0 (fun _ => rfl))) fun ⟨_, p⟩ => ?_
    refine option_bind_congr_eq_map (nk_readArray_eq_aux NativeKernel.IntStream.readIntArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.readIntArray data p (nk_readIntArray_eq_aux data)) fun ⟨_, p⟩ => ?_
    refine option_bind_congr_map (nk_readArray_map_aux ofNKPhysWordTri NativeKernel.VoronoiK3.decodePhysWordTri DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePhysWordTri data p (nk_decodePhysWordTri_eq data)) fun ⟨_, p⟩ => ?_
    refine option_bind_congr_eq_map (nk_readIntArray_eq_aux data p) fun ⟨_, p⟩ => ?_
    refine option_bind_congr_eq_map (nk_readIntArray_eq_aux data p) fun ⟨_, p⟩ => ?_
    dsimp only; split_ifs <;> rfl
  split_ifs
  · exact hbody .sparseDelta
  · exact hbody .colDelta
  · rfl

theorem nk_checkPhysLeafFromArray_eq (data : Array Int) :
    NativeKernel.VoronoiK3.checkPhysLeafFromArray data = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPhysLeafFromArray data := by
  unfold NativeKernel.VoronoiK3.checkPhysLeafFromArray DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPhysLeafFromArray
  have h := nk_decodePhysLeafCert_eq data
  cases h1 : NativeKernel.VoronoiK3.decodePhysLeafCert data with
  | none => rw [h1] at h; simp only [Option.map_none] at h; rw [← h]
  | some cert => rw [h1] at h; simp only [Option.map_some] at h; rw [← h]; dsimp only; exact nk_checkPhysLeaf_eq cert

theorem nk_checkPhysLeafPayload_eq (payload : Payload) :
    (match payload.decode with
     | some arr => NativeKernel.VoronoiK3.checkPhysLeafFromArray arr
     | none => false) = DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPhysLeafFromPayload payload := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPhysLeafFromPayload
  cases payload.decode with
  | none => rfl
  | some arr => exact nk_checkPhysLeafFromArray_eq arr

theorem nk_checkPhysLeafPayload_sound (payload : Payload)
    (h : (match payload.decode with
          | some arr => NativeKernel.VoronoiK3.checkPhysLeafFromArray arr
          | none => false) = true) :
    ∃ cert : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PhysLeafCert,
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePhysLeafCertFromPayload payload = some cert ∧
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPhysLeaf cert = true := by
  rw [nk_checkPhysLeafPayload_eq] at h
  exact DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPhysLeafFromPayload_sound payload h

/-! ## Section 5: Bank 2 — `VoronoiK5` (`GlobalOracle`, 17 Herm + 3 Schur) Bridge -/

/-! ### 5.1 K5 Hermitian Obstruction Bridge (`17/17`) -/

def ofNKDBMEdge (e : NativeKernel.VoronoiK5.DBMEdge) : DiskCovering.Exact.Root.IntegerDifferenceClosure.Edge :=
  { source := e.source, target := e.target, weight := e.weight }

def ofNKDelCut (dc : NativeKernel.VoronoiK5.DelCut) : DiskCovering.N30.Lower.Energy.HermitianObstruction.DelCut :=
  { faceIdx := dc.faceIdx, center := dc.center, weight := dc.weight }

def ofNKAvorCut (ac : NativeKernel.VoronoiK5.AvorCut) : DiskCovering.N30.Lower.Energy.HermitianObstruction.AvorCut :=
  { anchor := ac.anchor, center := ac.center, weight := ac.weight }

def ofNKFootprintTangent (tg : NativeKernel.VoronoiK5.FootprintTangent) : DiskCovering.N30.Lower.Energy.HermitianObstruction.FootprintTangent :=
  { node := tg.node, owner := tg.owner, hops := tg.hops, t := tg.t, R := tg.R,
    weight := tg.weight, cFloor := tg.cFloor }

def ofNKArcRow (r : NativeKernel.VoronoiK5.ArcRow) : DiskCovering.N30.Lower.Energy.HermitianObstruction.ArcRow :=
  { i := r.i, j := r.j, a := r.a, b := r.b, m := r.m }

def ofNKArcFlow (fl : NativeKernel.VoronoiK5.ArcFlow) : DiskCovering.N30.Lower.Energy.HermitianObstruction.ArcFlow :=
  { i := fl.i, j := fl.j, weight := fl.weight }

def ofNKHermitianLeaf (lf : NativeKernel.VoronoiK5.HermitianLeaf) : DiskCovering.N30.Lower.Energy.HermitianObstruction.HermitianLeaf :=
  { den := lf.den, chordPrice := lf.chordPrice, ancRodW := lf.ancRodW,
    faceRodW := lf.faceRodW, ancDiag := lf.ancDiag, muO := lf.muO, nuS := lf.nuS,
    orientW := lf.orientW, capWW := lf.capWW, capCW := lf.capCW,
    tangents := lf.tangents.map ofNKFootprintTangent,
    delCuts := lf.delCuts.map ofNKDelCut,
    avorCuts := lf.avorCuts.map ofNKAvorCut,
    arcScale := lf.arcScale,
    arcRows := lf.arcRows.map ofNKArcRow,
    arcFlows := lf.arcFlows.map ofNKArcFlow }

def ofNKHermitianTree : NativeKernel.VoronoiK5.HermitianTree → DiskCovering.N30.Lower.Energy.HermitianObstruction.HermitianTree
  | .empty => .empty
  | .leaf lf => .leaf (ofNKHermitianLeaf lf)
  | .split a b cut l r => .split a b cut (ofNKHermitianTree l) (ofNKHermitianTree r)

def ofNKHermitianCert (c : NativeKernel.VoronoiK5.HermitianCert) : DiskCovering.N30.Lower.Energy.HermitianObstruction.HermitianCert :=
  { n := c.n, B := c.B, K := c.K, d := c.d, U := c.U, capTurn := c.capTurn,
    faces := c.faces, word := c.word, k1Faces := c.k1Faces,
    isoShift := c.isoShift, isoMirror := c.isoMirror, isoMap := c.isoMap,
    isoInv := c.isoInv, tree := ofNKHermitianTree c.tree }

private theorem nk_dbmEdgeFold_eq (i j : Nat) :
    ∀ (es : List NativeKernel.VoronoiK5.DBMEdge) (acc : Int),
      NativeKernel.VoronoiK5.dbmEdgeFold i j es acc = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.dbmEdgeFold i j (es.map ofNKDBMEdge) acc
  | [], _ => rfl
  | e :: es, acc => by
    unfold NativeKernel.VoronoiK5.dbmEdgeFold DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.dbmEdgeFold
    simp only [List.map_cons, ofNKDBMEdge]
    exact nk_dbmEdgeFold_eq i j es _

private theorem nk_dbmCloseAux_eq (B : Nat) (top : Int) (k : Nat) (M : Array (Array Int)) :
    NativeKernel.VoronoiK5.dbmCloseAux B top k M = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.dbmCloseAux B top k M := by
  unfold NativeKernel.VoronoiK5.dbmCloseAux DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.dbmCloseAux
  split_ifs
  · exact nk_dbmCloseAux_eq B top (k + 1) _
  · rfl
termination_by B - k

private theorem nk_closeDBM_eq (B : Nat) (edges : List NativeKernel.VoronoiK5.DBMEdge) :
    NativeKernel.VoronoiK5.closeDBM B edges = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.closeDBM B (edges.map ofNKDBMEdge) := by
  unfold NativeKernel.VoronoiK5.closeDBM DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.closeDBM
  rw [nk_dbmCloseAux_eq]
  congr 1; apply congrArg Array.ofFn; funext i; apply congrArg Array.ofFn; funext j
  exact nk_dbmEdgeFold_eq i.val j.val edges _

private theorem nk_dbmInfeasible_eq (B : Nat) (dbm : Array (Array Int)) :
    NativeKernel.VoronoiK5.dbmInfeasible B dbm = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.dbmInfeasible B dbm :=
  nk_anyIdx_eq_k5 B _

private theorem nk_auditPlanarTriangulation_eq (n B K : Nat) (faces : Array NativeKernel.VoronoiK5.TriFace) :
    NativeKernel.VoronoiK5.auditPlanarTriangulation n B K faces = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.auditPlanarTriangulation n B K faces := by
  unfold NativeKernel.VoronoiK5.auditPlanarTriangulation DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.auditPlanarTriangulation
  dsimp only
  simp only [nk_allIdx_eq_k5]
  rfl

private theorem nk_checkWordMatchesFaces_eq (B K : Nat) (word : Array Nat)
    (faces : Array NativeKernel.VoronoiK5.TriFace) :
    NativeKernel.VoronoiK5.checkWordMatchesFaces B K word faces = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkWordMatchesFaces B K word faces := by
  unfold NativeKernel.VoronoiK5.checkWordMatchesFaces DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkWordMatchesFaces
  simp only [nk_allIdx_eq_k5]

private theorem nk_checkK1FaceIso_eq (n B : Nat) (k1Faces entryFaces : Array NativeKernel.VoronoiK5.TriFace)
    (shift : Nat) (mirror : Bool) (isoMap isoInv : Array Nat) :
    NativeKernel.VoronoiK5.checkK1FaceIso n B k1Faces entryFaces shift mirror isoMap isoInv =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkK1FaceIso n B k1Faces entryFaces shift mirror isoMap isoInv := by
  unfold NativeKernel.VoronoiK5.checkK1FaceIso DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkK1FaceIso
  simp only [nk_allIdx_eq_k5]
  rfl

private theorem nk_chordCapInt_eq (U : Rat) (m : Nat) :
    NativeKernel.VoronoiK5.chordCapInt U m = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.chordCapInt nkIvOps U m := by
  unfold NativeKernel.VoronoiK5.chordCapInt DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.chordCapInt nkIvOps
  dsimp only
  have hrat : toNKIv (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratOfNat m * U * mkRat 1 2)) =
      NativeKernel.VoronoiK2.FixedIv.ofRat (NativeKernel.VoronoiK5.ratOfNat m * U * mkRat 1 2) := by
    rw [← ofNKIv_ofRat, toNKIv_ofNKIv]; rfl
  rw [hrat]
  cases NativeKernel.VoronoiK2.FixedIv.asin (NativeKernel.VoronoiK2.FixedIv.ofRat (NativeKernel.VoronoiK5.ratOfNat m * U * mkRat 1 2)) with
  | none => rfl
  | some iv => rfl

private theorem nk_baseDBMEdges_eq (nNodes B : Nat) (U : Rat) (capRadInt : Int)
    (rods : List (Nat × Nat)) :
    (NativeKernel.VoronoiK5.baseDBMEdges nNodes B U capRadInt rods).map ofNKDBMEdge =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.baseDBMEdges nkIvOps nNodes B U capRadInt rods := by
  unfold NativeKernel.VoronoiK5.baseDBMEdges DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.baseDBMEdges NativeKernel.VoronoiK5.anchorPathEdges DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.anchorPathEdges
  simp only [List.map_append, List.map_flatMap]
  have h1 : ((List.range (B - 1)).flatMap fun j =>
      ([⟨j, j + 1, capRadInt⟩, ⟨j + 1, j, 0⟩] : List NativeKernel.VoronoiK5.DBMEdge).map ofNKDBMEdge) =
      (List.range (B - 1)).flatMap fun j => [⟨j, j + 1, capRadInt⟩, ⟨j + 1, j, 0⟩] := rfl
  have h2 : (if 0 < B then ([⟨B - 1, 0, capRadInt - NativeKernel.VoronoiK5.tauLo⟩, ⟨0, B - 1, NativeKernel.VoronoiK5.tauHi⟩] : List NativeKernel.VoronoiK5.DBMEdge) else []).map ofNKDBMEdge =
      (if 0 < B then [⟨B - 1, 0, capRadInt - DiskCovering.N30.Lower.Energy.HermitianObstruction.tauLo⟩, ⟨0, B - 1, DiskCovering.N30.Lower.Energy.HermitianObstruction.tauHi⟩] else []) := by
    split_ifs <;> rfl
  rw [h1, h2]; congr 1; congr 1; funext j
  congr 1; funext k
  have hdist : NativeKernel.VoronoiK5.computeHopDists nNodes j 8 rods = DiskCovering.N30.Lower.Energy.HermitianObstruction.computeHopDists nNodes j 8 rods := rfl
  rw [hdist]
  split_ifs with hjk hm
  · rw [nk_chordCapInt_eq U]
    cases DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.chordCapInt nkIvOps U ((DiskCovering.N30.Lower.Energy.HermitianObstruction.computeHopDists nNodes j 8 rods).getD k 99) with
    | none => rfl
    | some bnd =>
      have htauLo : NativeKernel.VoronoiK5.tauLo = DiskCovering.N30.Lower.Energy.HermitianObstruction.tauLo := rfl
      rw [htauLo]
      simp only [List.map_append]
      congr 1 <;> (split_ifs <;> rfl)
  · rfl
  · rfl

private theorem nk_buildTrigTableAux_eq (stepRad : NativeKernel.VoronoiK2.FixedIv) :
    ∀ (rem : Nat) (curC curS : NativeKernel.VoronoiK2.FixedIv) (acc : Array (Int × Int × Int × Int)),
      NativeKernel.VoronoiK5.buildTrigTableAux stepRad rem curC curS acc =
        DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.buildTrigTableAux nkIvOps (ofNKIv stepRad) rem (ofNKIv curC) (ofNKIv curS) acc
  | 0, _, _, _ => rfl
  | r + 1, curC, curS, acc => by
    unfold NativeKernel.VoronoiK5.buildTrigTableAux DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.buildTrigTableAux
    rw [nk_buildTrigTableAux_eq stepRad r]
    simp only [nkIvOps, ofNKIv_sub, ofNKIv_add, toNKIv_ofNKIv]
    rfl

private theorem nk_buildTrigTable_eq (hiMax : Int) :
    NativeKernel.VoronoiK5.buildTrigTable hiMax = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.buildTrigTable nkIvOps hiMax := by
  unfold NativeKernel.VoronoiK5.buildTrigTable DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.buildTrigTable
  rw [nk_buildTrigTableAux_eq]
  simp only [ofNKIv_ofFrac, ofNKIv_one, ofNKIv_zero]
  rfl

private theorem nk_evalArcPoint_eq (a b m xInt : Int) :
    ofNKIv (NativeKernel.VoronoiK5.evalArcPoint a b m xInt) = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.evalArcPoint nkIvOps a b m xInt := by
  unfold NativeKernel.VoronoiK5.evalArcPoint DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.evalArcPoint nkIvOps
  simp only [ofNKIv_sub, ofNKIv_add, ofNKIv_scaleInt, ofNKIv_ofFrac]
  have hf : toNKIv (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofFrac xInt DiskCovering.N30.Lower.Energy.HermitianObstruction.angleScale) =
      NativeKernel.VoronoiK2.FixedIv.ofFrac xInt NativeKernel.VoronoiK5.angleScale := by
    rw [← ofNKIv_ofFrac, toNKIv_ofNKIv]; rfl
  rw [hf]; rfl

private theorem nk_minArcGridAux_eq (a b m hi : Int) :
    ∀ (fuel : Nat) (cur acc : Int),
      NativeKernel.VoronoiK5.minArcGridAux a b m hi fuel cur acc =
        DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.minArcGridAux nkIvOps a b m hi fuel cur acc
  | 0, _, acc => by
    unfold NativeKernel.VoronoiK5.minArcGridAux DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.minArcGridAux
    have h := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.lo (nk_evalArcPoint_eq a b m hi)
    simp only [ofNKIv] at h; rw [h]
  | fuel + 1, cur, acc => by
    unfold NativeKernel.VoronoiK5.minArcGridAux DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.minArcGridAux
    have h := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.lo (nk_evalArcPoint_eq a b m cur)
    simp only [ofNKIv] at h; rw [h]
    split_ifs
    · rfl
    · exact nk_minArcGridAux_eq a b m hi fuel _ _

private theorem nk_lowerArcTermQ_eq (a b m lo hi : Int) :
    NativeKernel.VoronoiK5.lowerArcTermQ a b m lo hi = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.lowerArcTermQ nkIvOps a b m lo hi := by
  unfold NativeKernel.VoronoiK5.lowerArcTermQ DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.lowerArcTermQ
  have h := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.lo (nk_evalArcPoint_eq a b m lo)
  simp only [ofNKIv] at h
  dsimp only
  have harc : NativeKernel.VoronoiK5.arcStep = DiskCovering.N30.Lower.Energy.HermitianObstruction.arcStep := rfl
  rw [h, harc, nk_minArcGridAux_eq]; rfl

private theorem nk_angularFormCredit_eq (B : Nat) (dbm : Array (Array Int))
    (rows : List NativeKernel.VoronoiK5.ArcRow) (flows : List NativeKernel.VoronoiK5.ArcFlow) :
    NativeKernel.VoronoiK5.angularFormCredit B dbm rows flows =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.angularFormCredit nkIvOps B dbm (rows.map ofNKArcRow) (flows.map ofNKArcFlow) := by
  unfold NativeKernel.VoronoiK5.angularFormCredit DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.angularFormCredit
  rw [nk_dbmInfeasible_eq]
  by_cases hinf : DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.dbmInfeasible B dbm = true
  · simp only [hinf, ↓reduceIte]
  · rw [Bool.eq_false_iff.mpr hinf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hok : (rows.all fun r => r.i < r.j && r.j < B) =
        ((rows.map ofNKArcRow).all fun r => r.i < r.j && r.j < B) := by
      rw [List.all_map]; rfl
    have hfl : (flows.all fun fl => fl.i < B && fl.j < B && 0 ≤ fl.weight) =
        ((flows.map ofNKArcFlow).all fun fl => fl.i < B && fl.j < B && 0 ≤ fl.weight) := by
      rw [List.all_map]; rfl
    rw [hok, hfl]
    by_cases hokAll : (!(((rows.map ofNKArcRow).all fun r => r.i < r.j && r.j < B) &&
        ((flows.map ofNKArcFlow).all fun fl => fl.i < B && fl.j < B && 0 ≤ fl.weight))) = true
    · simp only [hokAll, ↓reduceIte]
    · rw [Bool.eq_false_iff.mpr hokAll]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : rows.isEmpty = (rows.map ofNKArcRow).isEmpty := by cases rows <;> rfl
      have htau : NativeKernel.VoronoiK5.tauHi = DiskCovering.N30.Lower.Energy.HermitianObstruction.tauHi := rfl
      rw [hne, htau, nk_buildTrigTable_eq]
      simp only [List.foldl_map]
      have hrc : (fun (acc : Rat) (r : NativeKernel.VoronoiK5.ArcRow) =>
          let lo := -NativeKernel.VoronoiK5.dbmGet (10 * NativeKernel.VoronoiK5.angleScale) dbm r.j r.i
          let hiB := NativeKernel.VoronoiK5.dbmGet (10 * NativeKernel.VoronoiK5.angleScale) dbm r.i r.j
          let term :=
            if 0 ≤ lo && lo ≤ hiB && hiB ≤ DiskCovering.N30.Lower.Energy.HermitianObstruction.tauHi then
              NativeKernel.VoronoiK5.lowerArcTermTbl (if (rows.map ofNKArcRow).isEmpty then #[] else DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.buildTrigTable nkIvOps DiskCovering.N30.Lower.Energy.HermitianObstruction.tauHi)
                r.a r.b r.m lo hiB
            else NativeKernel.VoronoiK5.lowerArcTermQ r.a r.b r.m lo hiB
          acc + term) =
        (fun (acc : Rat) (r : NativeKernel.VoronoiK5.ArcRow) =>
          let lo := -DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.dbmGet (10 * DiskCovering.N30.Lower.Energy.HermitianObstruction.angleScale) dbm (ofNKArcRow r).j (ofNKArcRow r).i
          let hiB := DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.dbmGet (10 * DiskCovering.N30.Lower.Energy.HermitianObstruction.angleScale) dbm (ofNKArcRow r).i (ofNKArcRow r).j
          let term :=
            if 0 ≤ lo && lo ≤ hiB && hiB ≤ DiskCovering.N30.Lower.Energy.HermitianObstruction.tauHi then
              DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.lowerArcTermTbl (if (rows.map ofNKArcRow).isEmpty then #[] else DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.buildTrigTable nkIvOps DiskCovering.N30.Lower.Energy.HermitianObstruction.tauHi)
                (ofNKArcRow r).a (ofNKArcRow r).b (ofNKArcRow r).m lo hiB
            else DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.lowerArcTermQ nkIvOps (ofNKArcRow r).a (ofNKArcRow r).b (ofNKArcRow r).m lo hiB
          acc + term) := by
        funext acc r
        dsimp only [ofNKArcRow]
        rw [nk_lowerArcTermQ_eq]
        rfl
      rw [hrc]; rfl

private theorem nk_areaLowerQ_eq (capTurn : Rat) :
    NativeKernel.VoronoiK5.areaLowerQ capTurn = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.areaLowerQ nkIvOps capTurn := by
  unfold NativeKernel.VoronoiK5.areaLowerQ DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.areaLowerQ nkIvOps
  split_ifs with h1
  · have hmul : ∀ q : Rat,
        toNKIv (ofNKIv (NativeKernel.VoronoiK2.FixedIv.mul (toNKIv DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.twoPi) (toNKIv (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat q)))) =
          NativeKernel.VoronoiK2.FixedIv.mul NativeKernel.VoronoiK2.FixedIv.twoPi (NativeKernel.VoronoiK2.FixedIv.ofRat q) := fun q => by
      rw [toNKIv_ofNKIv, ← ofNKIv_ofRat, toNKIv_ofNKIv]; rfl
    dsimp only
    rw [hmul, hmul]; rfl
  · rfl

private theorem nk_convexWindingLowerQ_eq (B : Nat) (capTurn chordPrice : Rat) :
    NativeKernel.VoronoiK5.convexWindingLowerQ B capTurn chordPrice =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.convexWindingLowerQ nkIvOps B capTurn chordPrice := by
  unfold NativeKernel.VoronoiK5.convexWindingLowerQ DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.convexWindingLowerQ nkIvOps
  split_ifs with h1
  · have hcap : toNKIv (ofNKIv (NativeKernel.VoronoiK2.FixedIv.mul (toNKIv DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.twoPi)
        (toNKIv (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat capTurn)))) = NativeKernel.VoronoiK2.FixedIv.mul NativeKernel.VoronoiK2.FixedIv.twoPi (NativeKernel.VoronoiK2.FixedIv.ofRat capTurn) := by
      rw [toNKIv_ofNKIv, ← ofNKIv_ofRat, toNKIv_ofNKIv]; rfl
    have havg : toNKIv (ofNKIv (NativeKernel.VoronoiK2.FixedIv.mul (toNKIv DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.twoPi)
        (toNKIv (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofFrac 1 (Int.ofNat B))))) =
        NativeKernel.VoronoiK2.FixedIv.mul NativeKernel.VoronoiK2.FixedIv.twoPi (NativeKernel.VoronoiK2.FixedIv.ofFrac 1 (Int.ofNat B)) := by
      rw [toNKIv_ofNKIv, ← ofNKIv_ofFrac, toNKIv_ofNKIv]; rfl
    have hlo : ∀ iv : NativeKernel.VoronoiK2.FixedIv, NativeKernel.VoronoiK5.fixedLoQ iv = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.fixedLoQ (ofNKIv iv) := fun _ => rfl
    have hhi : ∀ iv : NativeKernel.VoronoiK2.FixedIv, NativeKernel.VoronoiK5.fixedHiQ iv = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.fixedHiQ (ofNKIv iv) := fun _ => rfl
    dsimp only
    rw [hcap, havg, hlo, hhi]
    dsimp only [ofNKIv]
    split_ifs <;> first | rfl | contradiction
  · rfl

private theorem nk_targetLowerQ_eq (B : Nat) (capTurn chordPrice : Rat) :
    NativeKernel.VoronoiK5.targetLowerQ B capTurn chordPrice = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.targetLowerQ nkIvOps B capTurn chordPrice := by
  unfold NativeKernel.VoronoiK5.targetLowerQ DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.targetLowerQ
  rw [nk_areaLowerQ_eq, nk_convexWindingLowerQ_eq]

private theorem nk_buildLeafTerms_eq (n B K : Nat) (faces : Array NativeKernel.VoronoiK5.TriFace)
    (leaf : NativeKernel.VoronoiK5.HermitianLeaf) :
    NativeKernel.VoronoiK5.buildLeafTerms n B K faces leaf =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.buildLeafTerms n B K faces (ofNKHermitianLeaf leaf) := by
  unfold NativeKernel.VoronoiK5.buildLeafTerms DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.buildLeafTerms
  dsimp only [ofNKHermitianLeaf]
  simp only [List.flatMap_map]
  rfl

private theorem nk_checkLeafGuard_eq (n B : Nat) (U : Rat) (faces : Array NativeKernel.VoronoiK5.TriFace)
    (rods : List (Nat × Nat)) (leaf : NativeKernel.VoronoiK5.HermitianLeaf) :
    NativeKernel.VoronoiK5.checkLeafGuard n B U faces rods leaf =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkLeafGuard n B U faces rods (ofNKHermitianLeaf leaf) := by
  unfold NativeKernel.VoronoiK5.checkLeafGuard DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkLeafGuard
  dsimp only [ofNKHermitianLeaf]
  simp only [nk_allArray_eq_k5, nk_allIdx_eq_k5, List.all_map]
  rfl

private theorem nk_checkHermitianLeaf_eq (checkTermsFn : Nat → List NativeKernel.VoronoiK5.HTerm → Bool)
    (n B K : Nat) (U capTurn : Rat) (faces : Array NativeKernel.VoronoiK5.TriFace)
    (rods : List (Nat × Nat)) (dbm : Array (Array Int)) (leaf : NativeKernel.VoronoiK5.HermitianLeaf) :
    NativeKernel.VoronoiK5.checkHermitianLeaf checkTermsFn n B K U capTurn faces rods dbm leaf =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianLeaf nkIvOps checkTermsFn n B K U capTurn faces rods dbm
        (ofNKHermitianLeaf leaf) := by
  unfold NativeKernel.VoronoiK5.checkHermitianLeaf DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianLeaf
  rw [nk_checkLeafGuard_eq]
  split_ifs with hguard
  · rfl
  · rw [nk_targetLowerQ_eq, nk_angularFormCredit_eq]
    dsimp only [ofNKHermitianLeaf]
    cases DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.targetLowerQ nkIvOps B capTurn leaf.chordPrice with
    | none => rfl
    | some targetLo =>
      cases DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.angularFormCredit nkIvOps B dbm (leaf.arcRows.map ofNKArcRow)
          (leaf.arcFlows.map ofNKArcFlow) with
      | none => rfl
      | some arcCred =>
        dsimp only
        rw [List.foldl_map, nk_buildLeafTerms_eq]
        rfl

private theorem nk_checkHermitianTree_eq (checkTermsFn : Nat → List NativeKernel.VoronoiK5.HTerm → Bool)
    (n B K : Nat) (U capTurn : Rat) (faces : Array NativeKernel.VoronoiK5.TriFace)
    (rods : List (Nat × Nat)) :
    ∀ (t : NativeKernel.VoronoiK5.HermitianTree) (edges : List NativeKernel.VoronoiK5.DBMEdge),
      NativeKernel.VoronoiK5.checkHermitianTree checkTermsFn n B K U capTurn faces rods edges t =
        DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianTree nkIvOps checkTermsFn n B K U capTurn faces rods
          (edges.map ofNKDBMEdge) (ofNKHermitianTree t)
  | .empty, edges => by
    unfold NativeKernel.VoronoiK5.checkHermitianTree DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianTree
    dsimp only [ofNKHermitianTree]
    rw [nk_closeDBM_eq, nk_dbmInfeasible_eq]
  | .leaf data, edges => by
    unfold NativeKernel.VoronoiK5.checkHermitianTree DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianTree
    dsimp only [ofNKHermitianTree]
    rw [nk_closeDBM_eq, nk_dbmInfeasible_eq]
    split_ifs
    · rfl
    · exact nk_checkHermitianLeaf_eq checkTermsFn n B K U capTurn faces rods _ data
  | .split a b cut l r, edges => by
    unfold NativeKernel.VoronoiK5.checkHermitianTree DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianTree
    dsimp only [ofNKHermitianTree]
    rw [nk_closeDBM_eq, nk_dbmInfeasible_eq]
    split_ifs
    · rfl
    · have hL := nk_checkHermitianTree_eq checkTermsFn n B K U capTurn faces rods l (⟨a, b, cut⟩ :: edges)
      have hR := nk_checkHermitianTree_eq checkTermsFn n B K U capTurn faces rods r (⟨b, a, -cut⟩ :: edges)
      simp only [List.map_cons, ofNKDBMEdge] at hL hR
      rw [hL, hR]

private theorem nk_checkHermitianHeaderGuard_eq (cert : NativeKernel.VoronoiK5.HermitianCert) :
    NativeKernel.VoronoiK5.checkHermitianHeaderGuard cert =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianHeaderGuard nkIvOps (ofNKHermitianCert cert) := by
  unfold NativeKernel.VoronoiK5.checkHermitianHeaderGuard DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianHeaderGuard nkIvOps
  dsimp only [ofNKHermitianCert]
  have h1 : toNKIv (ofNKIv (NativeKernel.VoronoiK2.FixedIv.mul (toNKIv DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.pi)
      (toNKIv (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat cert.capTurn)))) =
      NativeKernel.VoronoiK2.FixedIv.mul NativeKernel.VoronoiK2.FixedIv.pi (NativeKernel.VoronoiK2.FixedIv.ofRat cert.capTurn) := by
    rw [toNKIv_ofNKIv, ← ofNKIv_ofRat, toNKIv_ofNKIv]; rfl
  have h2 := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.hi (ofNKIv_ofRat cert.U)
  simp only [ofNKIv] at h2
  rw [h1, h2, nk_auditPlanarTriangulation_eq, nk_checkWordMatchesFaces_eq, nk_checkK1FaceIso_eq]
  rfl

theorem nk_checkHermitianCert_eq (checkTermsFn : Nat → List NativeKernel.VoronoiK5.HTerm → Bool)
    (cert : NativeKernel.VoronoiK5.HermitianCert) :
    NativeKernel.VoronoiK5.checkHermitianCert checkTermsFn cert =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianCert nkIvOps checkTermsFn (ofNKHermitianCert cert) := by
  unfold NativeKernel.VoronoiK5.checkHermitianCert DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianCert
  rw [nk_checkHermitianHeaderGuard_eq]
  split_ifs with hguard
  · rfl
  · dsimp only [ofNKHermitianCert, nkIvOps]
    have hrat : toNKIv (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat cert.U) = NativeKernel.VoronoiK2.FixedIv.ofRat cert.U := by
      rw [← ofNKIv_ofRat, toNKIv_ofNKIv]
    rw [hrat]
    cases NativeKernel.VoronoiK2.FixedIv.asin (NativeKernel.VoronoiK2.FixedIv.ofRat cert.U) with
    | none => rfl
    | some aIv =>
      dsimp only [ofNKIv]
      rw [nk_checkHermitianTree_eq, nk_baseDBMEdges_eq]; rfl

private theorem nk_decodeDelCut_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiK5.decodeDelCut data pos).map (fun x => (ofNKDelCut x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeDelCut data pos := by
  unfold NativeKernel.VoronoiK5.decodeDelCut DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeDelCut
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, _⟩ => rfl

private theorem nk_decodeAvorCut_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiK5.decodeAvorCut data pos).map (fun x => (ofNKAvorCut x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeAvorCut data pos := by
  unfold NativeKernel.VoronoiK5.decodeAvorCut DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeAvorCut
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, _⟩ => rfl

private theorem nk_decodeFootprintTangent_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiK5.decodeFootprintTangent data pos).map (fun x => (ofNKFootprintTangent x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeFootprintTangent data pos := by
  unfold NativeKernel.VoronoiK5.decodeFootprintTangent DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeFootprintTangent
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, _⟩ => rfl

private theorem nk_decodeArcRow_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiK5.decodeArcRow data pos).map (fun x => (ofNKArcRow x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeArcRow data pos := by
  unfold NativeKernel.VoronoiK5.decodeArcRow DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeArcRow
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, _⟩ => rfl

private theorem nk_decodeArcFlow_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiK5.decodeArcFlow data pos).map (fun x => (ofNKArcFlow x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeArcFlow data pos := by
  unfold NativeKernel.VoronoiK5.decodeArcFlow DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeArcFlow
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, _⟩ => rfl

private theorem nk_decodeHermitianLeaf_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiK5.decodeHermitianLeaf data pos).map (fun x => (ofNKHermitianLeaf x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHermitianLeaf data pos := by
  unfold NativeKernel.VoronoiK5.decodeHermitianLeaf DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHermitianLeaf
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readIntArray_eq_k5 data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readIntArray_eq_k5 data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readIntArray_eq_k5 data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readIntArray_eq_k5 data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readIntArray_eq_k5 data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readIntArray_eq_k5 data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_map (nk_readList_map_k5 ofNKFootprintTangent NativeKernel.VoronoiK5.decodeFootprintTangent DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeFootprintTangent data p (nk_decodeFootprintTangent_eq data)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_map (nk_readList_map_k5 ofNKDelCut NativeKernel.VoronoiK5.decodeDelCut DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeDelCut data p (nk_decodeDelCut_eq data)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_map (nk_readList_map_k5 ofNKAvorCut NativeKernel.VoronoiK5.decodeAvorCut DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeAvorCut data p (nk_decodeAvorCut_eq data)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_map (nk_readList_map_k5 ofNKArcRow NativeKernel.VoronoiK5.decodeArcRow DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeArcRow data p (nk_decodeArcRow_eq data)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_map (nk_readList_map_k5 ofNKArcFlow NativeKernel.VoronoiK5.decodeArcFlow DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeArcFlow data p (nk_decodeArcFlow_eq data)) fun ⟨_, _⟩ => rfl

private theorem nk_decodeHermitianTreeFuel_eq (data : Array Int) :
    ∀ (fuel pos : Nat),
      (NativeKernel.VoronoiK5.decodeHermitianTreeFuel data fuel pos).map (fun x => (ofNKHermitianTree x.1, x.2)) =
        DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHermitianTreeFuel data fuel pos
  | 0, _ => rfl
  | fuel + 1, pos => by
    unfold NativeKernel.VoronoiK5.decodeHermitianTreeFuel DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHermitianTreeFuel
    refine option_bind_congr_eq_map rfl fun ⟨tag, p⟩ => ?_
    match tag with
    | 0 => rfl
    | 1 =>
      refine option_bind_congr_map (nk_decodeHermitianLeaf_eq data p) fun ⟨_, _⟩ => rfl
    | 2 =>
      refine option_bind_congr_eq_map rfl fun ⟨_, p1⟩ => ?_
      refine option_bind_congr_eq_map rfl fun ⟨_, p2⟩ => ?_
      refine option_bind_congr_eq_map rfl fun ⟨_, p3⟩ => ?_
      refine option_bind_congr_map (nk_decodeHermitianTreeFuel_eq data fuel p3) fun ⟨_, p4⟩ => ?_
      refine option_bind_congr_map (nk_decodeHermitianTreeFuel_eq data fuel p4) fun ⟨_, _⟩ => rfl
    | _ + 3 => rfl

private theorem nk_decodeHermitianCert_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiK5.decodeHermitianCert data pos).map (fun x => (ofNKHermitianCert x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHermitianCert data pos := by
  unfold NativeKernel.VoronoiK5.decodeHermitianCert DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHermitianCert
  refine option_bind_congr_eq_map rfl fun ⟨n, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨B, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨K, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨d, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨U, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨capTurn, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readArray_eq_k5 NativeKernel.IntStream.readNatTriple DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readNatTriple data p (fun _ => rfl)) fun ⟨faces, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readNatArray_eq_k5 data p) fun ⟨word, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨isoIsId, p⟩ => ?_
  dsimp only
  have htail : ∀ (k1Faces : Array NativeKernel.VoronoiK5.TriFace) (isoShift : Nat) (isoMirror : Bool)
      (isoMap isoInv : Array Nat) (p0 : Nat),
      (do
        let (tree, p) ← NativeKernel.VoronoiK5.decodeHermitianTreeFuel data (data.size + 1) p0
        some (({ n, B, K, d, U, capTurn, faces, word, k1Faces, isoShift, isoMirror, isoMap, isoInv, tree } : NativeKernel.VoronoiK5.HermitianCert), p)).map
        (fun (x : NativeKernel.VoronoiK5.HermitianCert × Nat) => (ofNKHermitianCert x.1, x.2)) =
      (do
        let (tree, p) ← DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHermitianTreeFuel data (data.size + 1) p0
        some (({ n, B, K, d, U, capTurn, faces, word, k1Faces, isoShift, isoMirror, isoMap, isoInv, tree } : DiskCovering.N30.Lower.Energy.HermitianObstruction.HermitianCert), p)) := by
    intro k1Faces isoShift isoMirror isoMap isoInv p0
    refine option_bind_congr_map (nk_decodeHermitianTreeFuel_eq data (data.size + 1) p0) fun ⟨_, _⟩ => rfl
  cases isoIsId with
  | true =>
    simp only [↓reduceIte]
    exact htail faces 0 false (Array.ofFn fun i : Fin n => i.val) (Array.ofFn fun i : Fin n => i.val) p
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine option_bind_congr_eq_map (nk_readArray_eq_k5 NativeKernel.IntStream.readNatTriple DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readNatTriple data p (fun _ => rfl)) fun ⟨k1Faces, p⟩ => ?_
    refine option_bind_congr_eq_map rfl fun ⟨isoShift, p⟩ => ?_
    refine option_bind_congr_eq_map rfl fun ⟨isoMirror, p⟩ => ?_
    refine option_bind_congr_eq_map (nk_readNatArray_eq_k5 data p) fun ⟨isoMap, p⟩ => ?_
    refine option_bind_congr_eq_map (nk_readNatArray_eq_k5 data p) fun ⟨isoInv, p⟩ => ?_
    exact htail k1Faces isoShift isoMirror isoMap isoInv p

theorem nk_decodeHermitianBundle_eq (data : Array Int) :
    (NativeKernel.VoronoiK5.decodeHermitianBundle data).map (Array.map ofNKHermitianCert) =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHermitianBundle data := by
  unfold NativeKernel.VoronoiK5.decodeHermitianBundle DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHermitianBundle
  have h := nk_readArray_map_k5 ofNKHermitianCert NativeKernel.VoronoiK5.decodeHermitianCert
    DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHermitianCert data 0 (nk_decodeHermitianCert_eq data)
  cases h1 : NativeKernel.IntStream.readArray NativeKernel.VoronoiK5.decodeHermitianCert data 0 with
  | none => rw [h1] at h; simp only [Option.map_none] at h; rw [← h]; rfl
  | some cp =>
    rcases cp with ⟨certs, pos⟩
    rw [h1] at h; simp only [Option.map_some] at h; rw [← h]
    dsimp only; split_ifs <;> rfl

theorem nk_checkHermitianBundleFromArray_eq (checkTermsFn : Nat → List NativeKernel.VoronoiK5.HTerm → Bool)
    (data : Array Int) :
    NativeKernel.VoronoiK5.checkHermitianBundleFromArray checkTermsFn data =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianBundleFromArray nkIvOps checkTermsFn data := by
  unfold NativeKernel.VoronoiK5.checkHermitianBundleFromArray DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianBundleFromArray
  have h := nk_decodeHermitianBundle_eq data
  cases h1 : NativeKernel.VoronoiK5.decodeHermitianBundle data with
  | none => rw [h1] at h; simp only [Option.map_none] at h; rw [← h]
  | some certs =>
    rw [h1] at h; simp only [Option.map_some] at h; rw [← h]; dsimp only
    have hne : certs.isEmpty = (certs.map ofNKHermitianCert).isEmpty := by simp [Array.isEmpty]
    rw [hne, Array.size_map, nk_allArray_map_k5 ofNKHermitianCert certs _ _ (nk_checkHermitianCert_eq checkTermsFn)]

theorem nk_checkHermitianPayload_eq (payload : Payload) :
    (match payload.decode with
     | some arr => (NativeKernel.VoronoiK5.checkHermitianBundleFromArray HermitianSchurNative.checkTerms arr).isSome
     | none => false) = (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianPayload nkIvOps payload).isSome := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianPayload
  cases payload.decode with
  | none => rfl
  | some arr =>
    dsimp only
    rw [nk_checkHermitianBundleFromArray_eq]

theorem nk_hermitian_payload_sound (payload : Payload)
    (h : (match payload.decode with
          | some arr => (NativeKernel.VoronoiK5.checkHermitianBundleFromArray HermitianSchurNative.checkTerms arr).isSome
          | none => false) = true) :
    ∃ (certs : Array DiskCovering.N30.Lower.Energy.HermitianObstruction.HermitianCert) (cnt : Nat),
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHermitianPayload payload = some certs ∧
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianPayload nkIvOps payload = some cnt ∧
      certs.size = cnt ∧ 0 < cnt ∧
      ∀ cert ∈ certs.toList,
        DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianCert nkIvOps HermitianSchurNative.checkTerms cert = true := by
  rw [nk_checkHermitianPayload_eq] at h
  cases hchk : DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianPayload nkIvOps payload with
  | none => simp [hchk] at h
  | some cnt =>
    unfold DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHermitianPayload
    unfold DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianPayload at hchk
    cases hpay : payload.decode with
    | none => simp [hpay] at hchk
    | some data =>
      simp only [hpay] at hchk ⊢
      obtain ⟨certs, hdec, hsz, hpos, hall⟩ :=
        DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianBundleFromArray_exists nkIvOps data cnt hchk
      exact ⟨certs, cnt, hdec, rfl, hsz, hpos, hall⟩

theorem nk_hermitian_payload_excluded (payload : Payload)
    (h : (match payload.decode with
          | some arr => (NativeKernel.VoronoiK5.checkHermitianBundleFromArray HermitianSchurNative.checkTerms arr).isSome
          | none => false) = true)
    (certs : Array DiskCovering.N30.Lower.Energy.HermitianObstruction.HermitianCert)
    (hdec : DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHermitianPayload payload = some certs)
    (D : RadialStrictVoronoiCover 30 radius)
    (hMatch : ∃ cert ∈ certs.toList,
      D.rho ≤ (cert.U : ℝ) ∧
      Nonempty (DiskCovering.N30.Lower.Residual.CyclicDP.GlobalOracleRealization.PhysicalK1TriangulationMatch D cert.n cert.B cert.k1Faces)) :
    False := by
  obtain ⟨_, cnt, _, hchk, _, _, _⟩ := nk_hermitian_payload_sound payload h
  exact DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.hermitian_payload_excluded nkIvOps nkIvOps_sound payload certs cnt hdec hchk D hMatch

theorem nk_hermitian_payload_excluded_of_upperRadius (payload : Payload)
    (h : (match payload.decode with
          | some arr => (NativeKernel.VoronoiK5.checkHermitianBundleFromArray HermitianSchurNative.checkTerms arr).isSome
          | none => false) = true)
    (certs : Array DiskCovering.N30.Lower.Energy.HermitianObstruction.HermitianCert)
    (hdec : DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHermitianPayload payload = some certs)
    (D : RadialStrictVoronoiCover 30 radius)
    (hMatch : ∃ cert ∈ certs.toList,
      upperRadius ≤ (cert.U : ℝ) ∧
      Nonempty (DiskCovering.N30.Lower.Residual.CyclicDP.GlobalOracleRealization.PhysicalK1TriangulationMatch D cert.n cert.B cert.k1Faces)) :
    False := by
  obtain ⟨_, cnt, _, hchk, _, _, _⟩ := nk_hermitian_payload_sound payload h
  exact DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.hermitian_payload_excluded_of_upperRadius nkIvOps nkIvOps_sound payload certs cnt
    hdec hchk D hMatch

/-! ### 5.2 K5 Schur-RLT Bridge (`3/3`) -/

def ofNKDihedralElem (g : NativeKernel.VoronoiK5.DihedralElem) : DiskCovering.N30.Lower.Energy.SchurRLT.DihedralElem :=
  { reverse := g.reverse, param := g.param }

def ofNKRLTTriple (t : NativeKernel.VoronoiK5.RLTTriple) : DiskCovering.N30.Lower.Energy.SchurRLT.RLTTriple :=
  { a := t.a, b := t.b, weight := t.weight }

def ofNKCurvatureMode : NativeKernel.VoronoiK5.CurvatureMode → DiskCovering.N30.Lower.Energy.SchurRLT.CurvatureMode
  | .signedTangent => .signedTangent
  | .eq20 => .eq20

def ofNKRLTLeaf (B : Nat) (lf : NativeKernel.VoronoiK5.RLTLeaf) : DiskCovering.N30.Lower.Energy.SchurRLT.RLTLeaf B :=
  { mode := ofNKCurvatureMode lf.mode
    u0Nums := lf.u0Nums
    u0Den := lf.u0Den
    rltDen := lf.rltDen
    rltTriples := lf.rltTriples.map ofNKRLTTriple
    qScale := lf.qScale }

def ofNKHyperplaneTree (B : Nat) : NativeKernel.VoronoiK5.HyperplaneTree → DiskCovering.N30.Lower.Energy.SchurRLT.HyperplaneTree B
  | .leaf lf => .leaf (ofNKRLTLeaf B lf)
  | .split v tNum tDen l r =>
    .split v tNum tDen (ofNKHyperplaneTree B l) (ofNKHyperplaneTree B r)

def ofNKSchurRLTCert (c : NativeKernel.VoronoiK5.SchurRLTCert) : DiskCovering.N30.Lower.Energy.SchurRLT.SchurRLTCert :=
  { n := c.n, B := c.B, K := c.K, U := c.U, H := c.H, faces := c.faces,
    denY := c.denY, denK := c.denK, privMargin := c.privMargin,
    ancRodW := c.ancRodW, faceRodW := c.faceRodW, kTri := c.kTri,
    symGroup := c.symGroup.map ofNKDihedralElem,
    symC0 := c.symC0,
    tree := ofNKHyperplaneTree c.B c.tree }

private theorem nk_checkSchurBlock_eq (checkTermsFn : Nat → List NativeKernel.VoronoiK5.HTerm → Bool)
    (cert : NativeKernel.VoronoiK5.SchurRLTCert) :
    NativeKernel.VoronoiK5.checkSchurBlock checkTermsFn cert =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurBlock checkTermsFn (ofNKSchurRLTCert cert) := rfl

private theorem nk_checkDihedralGroup_eq (B : Nat) (kTri : Array Int)
    (symGroup : List NativeKernel.VoronoiK5.DihedralElem) (symC0 : Array Int) :
    NativeKernel.VoronoiK5.checkDihedralGroup B kTri symGroup symC0 =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkDihedralGroup B kTri (symGroup.map ofNKDihedralElem) symC0 := by
  unfold NativeKernel.VoronoiK5.checkDihedralGroup DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkDihedralGroup
  simp only [List.isEmpty_map, List.all_map, List.map_map, nk_allIdx_eq_k5]
  rfl

private theorem nk_qCosQuotientIv_eq (alpha xi : Rat) :
    (NativeKernel.VoronoiK5.qCosQuotientIv alpha xi).map ofNKIv = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.qCosQuotientIv nkIvOps alpha xi := by
  unfold NativeKernel.VoronoiK5.qCosQuotientIv DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.qCosQuotientIv nkIvOps
  dsimp only
  have habs : NativeKernel.VoronoiK5.ratAbs = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratAbs := rfl
  have htp : toNKIv DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.twoPi = NativeKernel.VoronoiK2.FixedIv.twoPi := rfl
  have hof : ∀ q : Rat, toNKIv (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat q) = NativeKernel.VoronoiK2.FixedIv.ofRat q := fun q => by
    rw [← ofNKIv_ofRat, toNKIv_ofNKIv]
  have hdivp : ∀ (a : NativeKernel.VoronoiK2.FixedIv) (d : Int), toNKIv ((ofNKIv a).divPosInt d) = a.divPosInt d := fun a d => by
    rw [← ofNKIv_divPosInt, toNKIv_ofNKIv]
  have hnegdiv : ∀ (a : NativeKernel.VoronoiK2.FixedIv) (d : Int), toNKIv ((ofNKIv a).neg.divPosInt d) = a.neg.divPosInt d := fun a d => by
    rw [← ofNKIv_neg, ← ofNKIv_divPosInt, toNKIv_ofNKIv]
  rw [habs]
  split_ifs with hdiff
  · dsimp only [Option.map_some]
    simp only [htp, hof, hdivp, hnegdiv, toNKIv_ofNKIv, ofNKIv_add, ofNKIv_neg]
    have hhi : ∀ q : Rat, (NativeKernel.VoronoiK2.FixedIv.ofRat q).hi = (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat q).hi := fun q =>
      congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.hi (ofNKIv_ofRat q)
    have hr7 : NativeKernel.VoronoiK5.ratOfInt = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratOfInt := rfl
    rw [hr7]; dsimp only [ofNKIv]; rw [hhi]
  · simp only [htp, hof, toNKIv_ofNKIv]
    rfl

private theorem nk_pairCurvatureLowerQ_eq (mode : NativeKernel.VoronoiK5.CurvatureMode) (w alpha xiLo xiHi : Rat) :
    NativeKernel.VoronoiK5.pairCurvatureLowerQ mode w alpha xiLo xiHi =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.pairCurvatureLowerQ nkIvOps (ofNKCurvatureMode mode) w alpha xiLo xiHi := by
  unfold NativeKernel.VoronoiK5.pairCurvatureLowerQ DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.pairCurvatureLowerQ
  by_cases h1 : (!(mkRat 0 1 ≤ xiLo && xiLo ≤ alpha && alpha ≤ xiHi && xiHi ≤ mkRat 1 1)) = true
  · simp only [h1, ↓reduceIte]
  · rw [Bool.eq_false_iff.mpr h1]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (w == mkRat 0 1) = true
    · simp only [h2, ↓reduceIte]
    · rw [Bool.eq_false_iff.mpr h2]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases mode with
      | signedTangent =>
        dsimp only [ofNKCurvatureMode, nkIvOps]
        have hcos : ∀ q : Rat,
            NativeKernel.VoronoiK5.fixedLoQ (NativeKernel.VoronoiK2.FixedIv.cos (NativeKernel.VoronoiK2.FixedIv.mul NativeKernel.VoronoiK2.FixedIv.twoPi (NativeKernel.VoronoiK2.FixedIv.ofRat q))) =
              DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.fixedLoQ (ofNKIv (NativeKernel.VoronoiK2.FixedIv.cos (toNKIv (ofNKIv (NativeKernel.VoronoiK2.FixedIv.mul (toNKIv DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.twoPi)
                (toNKIv (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat q))))))) ∧
            NativeKernel.VoronoiK5.fixedHiQ (NativeKernel.VoronoiK2.FixedIv.cos (NativeKernel.VoronoiK2.FixedIv.mul NativeKernel.VoronoiK2.FixedIv.twoPi (NativeKernel.VoronoiK2.FixedIv.ofRat q))) =
              DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.fixedHiQ (ofNKIv (NativeKernel.VoronoiK2.FixedIv.cos (toNKIv (ofNKIv (NativeKernel.VoronoiK2.FixedIv.mul (toNKIv DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.twoPi)
                (toNKIv (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat q))))))) := fun q => by
          rw [toNKIv_ofNKIv, ← ofNKIv_ofRat, toNKIv_ofNKIv]; exact ⟨rfl, rfl⟩
        simp only [(hcos xiLo).1, (hcos xiLo).2, (hcos xiHi).1, (hcos xiHi).2]
        rfl
      | eq20 =>
        dsimp only [ofNKCurvatureMode]
        split_ifs with hxi
        · have hq := nk_qCosQuotientIv_eq alpha (min (max (mkRat 1 1 - alpha) xiLo) xiHi)
          cases h1 : NativeKernel.VoronoiK5.qCosQuotientIv alpha (min (max (mkRat 1 1 - alpha) xiLo) xiHi) with
          | none => rw [h1] at hq; simp only [Option.map_none] at hq; rw [← hq]
          | some qIv => rw [h1] at hq; simp only [Option.map_some] at hq; rw [← hq]; rfl
        · have hq1 := nk_qCosQuotientIv_eq alpha xiLo
          have hq2 := nk_qCosQuotientIv_eq alpha xiHi
          cases h1 : NativeKernel.VoronoiK5.qCosQuotientIv alpha xiLo with
          | none => rw [h1] at hq1; simp only [Option.map_none] at hq1; rw [← hq1]
          | some qLo =>
            rw [h1] at hq1; simp only [Option.map_some] at hq1; rw [← hq1]
            cases h2 : NativeKernel.VoronoiK5.qCosQuotientIv alpha xiHi with
            | none => rw [h2] at hq2; simp only [Option.map_none] at hq2; rw [← hq2]
            | some qHi => rw [h2] at hq2; simp only [Option.map_some] at hq2; rw [← hq2]; rfl

private theorem nk_buildRLTMat_eq (B : Nat) (linVecs : Array (Array Rat)) (rltDen : Int)
    (triples : List NativeKernel.VoronoiK5.RLTTriple) :
    NativeKernel.VoronoiK5.buildRLTMat B linVecs rltDen triples =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.buildRLTMat B linVecs rltDen (triples.map ofNKRLTTriple) := by
  unfold NativeKernel.VoronoiK5.buildRLTMat DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.buildRLTMat
  rw [List.foldl_map]; rfl

private theorem nk_rltMat_eq (checkSymFn : Nat → Array (Array Int) → Bool)
    (B : Nat) (qScale : Int)
    (tIv1 : Nat → Nat → NativeKernel.VoronoiK2.FixedIv)
    (tIv2 : Nat → Nat → DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv)
    (ht : ∀ i j : Nat, ofNKIv (tIv1 i j) = tIv2 i j) :
    (let qS := NativeKernel.VoronoiK5.ratOfInt qScale
     let s0Sym (i j : Nat) : Int :=
       let iv := if i ≤ j then tIv1 i j else tIv1 j i
       NativeKernel.VoronoiK2.fdivPos ((iv.lo + iv.hi) / 2 * qScale + NativeKernel.VoronoiK2.S / 2) NativeKernel.VoronoiK2.S
     let mat := Array.ofFn fun i : Fin B =>
       let rowErr : Rat := (List.range B).foldl (fun acc j =>
         let iv := tIv1 i.val j
         let sF := NativeKernel.VoronoiK5.ratOfInt (NativeKernel.VoronoiK2.fdivPos ((iv.lo + iv.hi) / 2 * qScale + NativeKernel.VoronoiK2.S / 2) NativeKernel.VoronoiK2.S)
         acc + max (NativeKernel.VoronoiK5.ratAbs (sF - NativeKernel.VoronoiK5.fixedLoQ iv * qS))
                   (NativeKernel.VoronoiK5.ratAbs (NativeKernel.VoronoiK5.fixedHiQ iv * qS - sF))) (mkRat 0 1)
       let deb : Int := NativeKernel.VoronoiK2.cdivPos rowErr.num (Int.ofNat rowErr.den) + 1
       Array.ofFn fun j : Fin B =>
         let base := s0Sym i.val j.val
         if i.val == j.val then base - deb else base
     checkSymFn B mat) =
    (let qS := DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratOfInt qScale
     let s0Sym (i j : Nat) : Int :=
       let iv := if i ≤ j then tIv2 i j else tIv2 j i
       DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S
     let mat := Array.ofFn fun i : Fin B =>
       let rowErr : Rat := (List.range B).foldl (fun acc j =>
         let iv := tIv2 i.val j
         let sF := DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratOfInt (DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S)
         acc + max (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratAbs (sF - DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.fixedLoQ iv * qS))
                   (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratAbs (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.fixedHiQ iv * qS - sF))) (mkRat 0 1)
       let deb : Int := DiskCovering.N30.Lower.Exact.FixedInterval.cdivPos rowErr.num (Int.ofNat rowErr.den) + 1
       Array.ofFn fun j : Fin B =>
         let base := s0Sym i.val j.val
         if i.val == j.val then base - deb else base
     checkSymFn B mat) := by
  have hlo : ∀ i j : Nat, (tIv1 i j).lo = (tIv2 i j).lo := fun i j => congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.lo (ht i j)
  have hhi : ∀ i j : Nat, (tIv1 i j).hi = (tIv2 i j).hi := fun i j => congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.hi (ht i j)
  have hfl : ∀ iv : NativeKernel.VoronoiK2.FixedIv, NativeKernel.VoronoiK5.fixedLoQ iv = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.fixedLoQ (ofNKIv iv) := fun _ => rfl
  have hfh : ∀ iv : NativeKernel.VoronoiK2.FixedIv, NativeKernel.VoronoiK5.fixedHiQ iv = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.fixedHiQ (ofNKIv iv) := fun _ => rfl
  apply congrArg (checkSymFn B)
  apply congrArg Array.ofFn; funext i
  have hrow : (List.range B).foldl (fun acc j =>
      let iv := tIv1 i.val j
      let sF := NativeKernel.VoronoiK5.ratOfInt (NativeKernel.VoronoiK2.fdivPos ((iv.lo + iv.hi) / 2 * qScale + NativeKernel.VoronoiK2.S / 2) NativeKernel.VoronoiK2.S)
      acc + max (NativeKernel.VoronoiK5.ratAbs (sF - NativeKernel.VoronoiK5.fixedLoQ iv * NativeKernel.VoronoiK5.ratOfInt qScale))
                (NativeKernel.VoronoiK5.ratAbs (NativeKernel.VoronoiK5.fixedHiQ iv * NativeKernel.VoronoiK5.ratOfInt qScale - sF))) (mkRat 0 1) =
    (List.range B).foldl (fun acc j =>
      let iv := tIv2 i.val j
      let sF := DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratOfInt (DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S)
      acc + max (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratAbs (sF - DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.fixedLoQ iv * DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratOfInt qScale))
                (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratAbs (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.fixedHiQ iv * DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratOfInt qScale - sF))) (mkRat 0 1) := by
    congr 1; funext acc j
    dsimp only
    rw [hfl, hfh, ht, hlo, hhi]; rfl
  dsimp only
  rw [hrow]
  apply congrArg Array.ofFn; funext j
  by_cases hij : i.val ≤ j.val
  · simp only [hij, ↓reduceIte, hlo i.val j.val, hhi i.val j.val]; rfl
  · simp only [hij, ↓reduceIte, hlo j.val i.val, hhi j.val i.val]; rfl

private theorem nk_rltMat_step_eq (checkSymFn : Nat → Array (Array Int) → Bool)
    (B : Nat) (qScale : Int) (rhsTarget : Rat)
    (twoPiSq1 cConstIv1 : NativeKernel.VoronoiK2.FixedIv)
    (gLinArr1 : Array NativeKernel.VoronoiK2.FixedIv)
    (gRaw1 rMat1 : Array (Array Rat))
    (twoPiSq2 cConstIv2 : DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv)
    (gLinArr2 : Array DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv)
    (gRaw2 rMat2 : Array (Array Rat))
    (h2pi : ofNKIv twoPiSq1 = twoPiSq2)
    (hcc : ofNKIv cConstIv1 = cConstIv2)
    (hgl : gLinArr1.map ofNKIv = gLinArr2)
    (hgr : gRaw1 = gRaw2)
    (hrm : rMat1 = rMat2) :
    (let qS := NativeKernel.VoronoiK5.ratOfInt qScale
     let tIv (i j : Nat) : NativeKernel.VoronoiK2.FixedIv :=
       let rIJ := (rMat1.getD i #[]).getD j (mkRat 0 1)
       let halfG := NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.add (gLinArr1.getD i NativeKernel.VoronoiK2.FixedIv.zero) (gLinArr1.getD j NativeKernel.VoronoiK2.FixedIv.zero)) 2
       let halfQ := NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.ofRat ((gRaw1.getD i #[]).getD j (mkRat 0 1) * mkRat 1 2)) twoPiSq1
       NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add cConstIv1 halfG) halfQ) (NativeKernel.VoronoiK2.FixedIv.ofRat (rhsTarget + rIJ))
     let s0Sym (i j : Nat) : Int :=
       let iv := if i ≤ j then tIv i j else tIv j i
       NativeKernel.VoronoiK2.fdivPos ((iv.lo + iv.hi) / 2 * qScale + NativeKernel.VoronoiK2.S / 2) NativeKernel.VoronoiK2.S
     let mat := Array.ofFn fun i : Fin B =>
       let rowErr : Rat := (List.range B).foldl (fun acc j =>
         let iv := tIv i.val j
         let sF := NativeKernel.VoronoiK5.ratOfInt (NativeKernel.VoronoiK2.fdivPos ((iv.lo + iv.hi) / 2 * qScale + NativeKernel.VoronoiK2.S / 2) NativeKernel.VoronoiK2.S)
         acc + max (NativeKernel.VoronoiK5.ratAbs (sF - NativeKernel.VoronoiK5.fixedLoQ iv * qS)) (NativeKernel.VoronoiK5.ratAbs (NativeKernel.VoronoiK5.fixedHiQ iv * qS - sF))) (mkRat 0 1)
       let deb : Int := NativeKernel.VoronoiK2.cdivPos rowErr.num (Int.ofNat rowErr.den) + 1
       Array.ofFn fun j : Fin B =>
         let base := s0Sym i.val j.val
         if i.val == j.val then base - deb else base
     checkSymFn B mat) =
    (let qS := DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratOfInt qScale
     let tIv (i j : Nat) : DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv :=
       let rIJ := (rMat2.getD i #[]).getD j (mkRat 0 1)
       let halfG := DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.divPosInt (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.add (gLinArr2.getD i DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.zero) (gLinArr2.getD j DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.zero)) 2
       let halfQ := nkIvOps.mul (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat ((gRaw2.getD i #[]).getD j (mkRat 0 1) * mkRat 1 2)) twoPiSq2
       DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.sub (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.add (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.add cConstIv2 halfG) halfQ) (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat (rhsTarget + rIJ))
     let s0Sym (i j : Nat) : Int :=
       let iv := if i ≤ j then tIv i j else tIv j i
       DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S
     let mat := Array.ofFn fun i : Fin B =>
       let rowErr : Rat := (List.range B).foldl (fun acc j =>
         let iv := tIv i.val j
         let sF := DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratOfInt (DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S)
         acc + max (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratAbs (sF - DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.fixedLoQ iv * qS)) (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratAbs (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.fixedHiQ iv * qS - sF))) (mkRat 0 1)
       let deb : Int := DiskCovering.N30.Lower.Exact.FixedInterval.cdivPos rowErr.num (Int.ofNat rowErr.den) + 1
       Array.ofFn fun j : Fin B =>
         let base := s0Sym i.val j.val
         if i.val == j.val then base - deb else base
     checkSymFn B mat) := by
  subst hgr; subst hrm; subst hgl; subst hcc; subst h2pi
  let tIv1 (i j : Nat) : NativeKernel.VoronoiK2.FixedIv :=
    let rIJ := (rMat1.getD i #[]).getD j (mkRat 0 1)
    let halfG := NativeKernel.VoronoiK2.FixedIv.divPosInt (NativeKernel.VoronoiK2.FixedIv.add (gLinArr1.getD i NativeKernel.VoronoiK2.FixedIv.zero) (gLinArr1.getD j NativeKernel.VoronoiK2.FixedIv.zero)) 2
    let halfQ := NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.ofRat ((gRaw1.getD i #[]).getD j (mkRat 0 1) * mkRat 1 2)) twoPiSq1
    NativeKernel.VoronoiK2.FixedIv.sub (NativeKernel.VoronoiK2.FixedIv.add (NativeKernel.VoronoiK2.FixedIv.add cConstIv1 halfG) halfQ) (NativeKernel.VoronoiK2.FixedIv.ofRat (rhsTarget + rIJ))
  let tIv2 (i j : Nat) : DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv :=
    let rIJ := (rMat1.getD i #[]).getD j (mkRat 0 1)
    let halfG := DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.divPosInt (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.add ((gLinArr1.map ofNKIv).getD i DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.zero) ((gLinArr1.map ofNKIv).getD j DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.zero)) 2
    let halfQ := nkIvOps.mul (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat ((gRaw1.getD i #[]).getD j (mkRat 0 1) * mkRat 1 2)) (ofNKIv twoPiSq1)
    DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.sub (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.add (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.add (ofNKIv cConstIv1) halfG) halfQ) (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat (rhsTarget + rIJ))
  have ht : ∀ i j : Nat, ofNKIv (tIv1 i j) = tIv2 i j := by
    intro i j
    have hgGet : ∀ (arr : Array NativeKernel.VoronoiK2.FixedIv) (k : Nat),
        ofNKIv (arr.getD k NativeKernel.VoronoiK2.FixedIv.zero) = (arr.map ofNKIv).getD k DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.zero := by
      intro arr k; simp only [Array.getD, Array.size_map]
      split_ifs
      · simp
      · rfl
    dsimp only [tIv1, tIv2, nkIvOps]
    rw [ofNKIv_sub, ofNKIv_add, ofNKIv_add, ofNKIv_divPosInt, ofNKIv_add, ofNKIv_ofRat,
        hgGet _ i, hgGet _ j, ← ofNKIv_ofRat ((gRaw1.getD i #[]).getD j (mkRat 0 1) * mkRat 1 2)]
    simp only [toNKIv_ofNKIv]
  exact nk_rltMat_eq checkSymFn B qScale tIv1 tIv2 ht

private theorem ite_bool_eq {b1 b2 t1 t2 : Bool} (hb : b1 = b2) (ht : t1 = t2) :
    (if b1 = true then false else t1) = (if b2 = true then false else t2) := by
  rw [hb, ht]

private theorem option_elim_congr {α : Type}
    {m1 m2 : Option α → (Unit → Bool) → (α → Bool) → Bool}
    (hm1 : ∀ o f, m1 o (fun _ => false) f = match o with | none => false | some x => f x)
    (hm2 : ∀ o f, m2 o (fun _ => false) f = match o with | none => false | some x => f x)
    {o1 o2 : Option α} {f1 f2 : α → Bool}
    (ho : o1 = o2) (hf : ∀ x, f1 x = f2 x) :
    m1 o1 (fun _ => false) f1 = m2 o2 (fun _ => false) f2 := by
  rw [hm1, hm2, ho]; cases o2 with | none => rfl | some x => exact hf x

private theorem nk_checkRLTLeaf_eq (checkSymFn : Nat → Array (Array Int) → Bool)
    (B denK : Nat) (kTri : Array Int) (H rhsTarget : Rat)
    (extraCuts : List (Array Rat)) (leaf : NativeKernel.VoronoiK5.RLTLeaf) :
    NativeKernel.VoronoiK5.checkRLTLeaf checkSymFn B denK kTri H rhsTarget extraCuts leaf =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkRLTLeaf nkIvOps checkSymFn B denK kTri H rhsTarget extraCuts
        (ofNKRLTLeaf B leaf) := by
  rcases leaf with ⟨mode, u0Nums, u0Den, rltDen, rltTriples, qScale⟩
  unfold NativeKernel.VoronoiK5.checkRLTLeaf DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkRLTLeaf
  have hlv : NativeKernel.VoronoiK5.leafLinVecs B H extraCuts = DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.leafLinVecs B H extraCuts := rfl
  refine ite_bool_eq rfl ?_
  refine ite_bool_eq ?_ ?_
  · change (!((NativeKernel.IntStream.allArray u0Nums (0 ≤ ·) && u0Nums.toList.sum == u0Den) &&
        NativeKernel.IntStream.allArray (u0Nums.map fun x => mkRat x u0Den.toNat) (· ≤ H) &&
        rltTriples.all (fun tr => tr.a ≤ tr.b && tr.b < (NativeKernel.VoronoiK5.leafLinVecs B H extraCuts).size && 0 ≤ tr.weight))) =
      (!((DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.allArray u0Nums (0 ≤ ·) && u0Nums.toList.sum == u0Den) &&
        DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.allArray (u0Nums.map fun x => mkRat x u0Den.toNat) (· ≤ H) &&
        (rltTriples.map ofNKRLTTriple).all (fun tr => tr.a ≤ tr.b && tr.b < (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.leafLinVecs B H extraCuts).size && 0 ≤ tr.weight)))
    simp only [nk_allArray_eq_k5, List.all_map, show (NativeKernel.VoronoiK5.leafLinVecs B H extraCuts).size = (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.leafLinVecs B H extraCuts).size from congrArg Array.size hlv]
    rfl
  · have hcurv : ∀ (pref : Array Rat) (ps : List (Nat × Nat)) (acc : List (Nat × Nat × Rat × Rat × Rat)),
        ps.foldlM (fun acc (j, k) =>
          let w := NativeKernel.VoronoiK5.ratOfInt 2 * NativeKernel.VoronoiK5.kEntryQ B denK kTri j k
          if w == mkRat 0 1 then some acc
          else
            let m := k - j
            let xiLo := max (mkRat 0 1) (mkRat 1 1 - NativeKernel.VoronoiK5.ratOfNat (B - m) * H)
            let xiHi := min (NativeKernel.VoronoiK5.ratOfNat m * H) (mkRat 1 1)
            let alpha := pref.getD k (mkRat 0 1) - pref.getD j (mkRat 0 1)
            match NativeKernel.VoronoiK5.pairCurvatureLowerQ mode w alpha xiLo xiHi with
            | none => none
            | some cLo => some ((j, k, w, alpha, cLo) :: acc)) acc =
        ps.foldlM (fun acc (j, k) =>
          let w := DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratOfInt 2 * DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.kEntryQNative B denK kTri j k
          if w == mkRat 0 1 then some acc
          else
            let m := k - j
            let xiLo := max (mkRat 0 1) (mkRat 1 1 - DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratOfNat (B - m) * H)
            let xiHi := min (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratOfNat m * H) (mkRat 1 1)
            let alpha := pref.getD k (mkRat 0 1) - pref.getD j (mkRat 0 1)
            match DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.pairCurvatureLowerQ nkIvOps (ofNKCurvatureMode mode) w alpha xiLo xiHi with
            | none => none
            | some cLo => some ((j, k, w, alpha, cLo) :: acc)) acc := by
      intro pref ps
      induction ps with
      | nil => intro acc; rfl
      | cons jk rest ih =>
        intro acc
        rcases jk with ⟨j, k⟩
        simp only [List.foldlM_cons]
        have hw : NativeKernel.VoronoiK5.ratOfInt 2 * NativeKernel.VoronoiK5.kEntryQ B denK kTri j k =
            DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratOfInt 2 * DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.kEntryQNative B denK kTri j k := rfl
        have hxiLo : max (mkRat 0 1) (mkRat 1 1 - NativeKernel.VoronoiK5.ratOfNat (B - (k - j)) * H) =
            max (mkRat 0 1) (mkRat 1 1 - DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratOfNat (B - (k - j)) * H) := rfl
        have hxiHi : min (NativeKernel.VoronoiK5.ratOfNat (k - j) * H) (mkRat 1 1) =
            min (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.ratOfNat (k - j) * H) (mkRat 1 1) := rfl
        rw [hw, hxiLo, hxiHi, nk_pairCurvatureLowerQ_eq mode]
        refine option_bind_congr_same ?_ fun a => ih a
        split_ifs
        · rfl
        · cases DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.pairCurvatureLowerQ nkIvOps (ofNKCurvatureMode mode) _ _ _ _ <;> rfl
    have hcurvEq := hcurv
      (Array.ofFn fun k : Fin (B + 1) =>
        (List.range k.val).foldl (fun acc i => acc + (u0Nums.map fun x => mkRat x u0Den.toNat).getD i (mkRat 0 1)) (mkRat 0 1))
      ((List.range B).flatMap fun j => (List.range B).filterMap fun k => if j < k then some (j, k) else none)
      []
    refine option_elim_congr
      (fun o f => by cases o <;> rfl) (fun o f => by cases o <;> rfl) hcurvEq fun pList => ?_
    have hf0 : ∀ (ps : List (Nat × Nat × Rat × Rat × Rat)) (acc : NativeKernel.VoronoiK2.FixedIv),
        ofNKIv (ps.foldl (fun acc (_, _, w, alpha, _) =>
          NativeKernel.VoronoiK2.FixedIv.add acc (NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.ofRat w)
            (NativeKernel.VoronoiK2.FixedIv.cos (NativeKernel.VoronoiK2.FixedIv.mul NativeKernel.VoronoiK2.FixedIv.twoPi (NativeKernel.VoronoiK2.FixedIv.ofRat alpha))))) acc) =
        ps.foldl (fun acc (_, _, w, alpha, _) =>
          DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.add acc (nkIvOps.mul (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat w)
            (nkIvOps.cos (nkIvOps.mul DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.twoPi (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat alpha))))) (ofNKIv acc) := by
      intro ps; induction ps with
      | nil => intro acc; rfl
      | cons x xs ih =>
        intro acc; rcases x with ⟨_, _, w, alpha, _⟩
        simp only [List.foldl_cons]; rw [ih]; congr 1
        dsimp only [nkIvOps]; rw [ofNKIv_add, ← ofNKIv_ofRat w, ← ofNKIv_ofRat alpha]
        simp only [toNKIv_ofNKIv]; rfl
    have hgIv : ∀ (t : Nat) (ps : List (Nat × Nat × Rat × Rat × Rat)) (acc : NativeKernel.VoronoiK2.FixedIv),
        ofNKIv (ps.foldl (fun acc (ja, ka, w, alpha, _) =>
          if ja ≤ t && t < ka then
            let dphi := NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.ofRat (-w))
              (NativeKernel.VoronoiK2.FixedIv.sin (NativeKernel.VoronoiK2.FixedIv.mul NativeKernel.VoronoiK2.FixedIv.twoPi (NativeKernel.VoronoiK2.FixedIv.ofRat alpha)))
            NativeKernel.VoronoiK2.FixedIv.add acc (NativeKernel.VoronoiK2.FixedIv.mul NativeKernel.VoronoiK2.FixedIv.twoPi dphi)
          else acc) acc) =
        ps.foldl (fun acc (ja, ka, w, alpha, _) =>
          if ja ≤ t && t < ka then
            let dphi := nkIvOps.mul (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat (-w))
              (nkIvOps.sin (nkIvOps.mul DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.twoPi (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat alpha)))
            DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.add acc (nkIvOps.mul DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.twoPi dphi)
          else acc) (ofNKIv acc) := by
      intro t ps; induction ps with
      | nil => intro acc; rfl
      | cons x xs ih =>
        intro acc; rcases x with ⟨ja, ka, w, alpha, _⟩
        simp only [List.foldl_cons]; rw [ih]
        split_ifs
        · congr 1; dsimp only [nkIvOps]; rw [ofNKIv_add, ← ofNKIv_ofRat (-w), ← ofNKIv_ofRat alpha]
          simp only [toNKIv_ofNKIv]; rfl
        · rfl
    have hgGet : ∀ (arr : Array NativeKernel.VoronoiK2.FixedIv) (k : Nat),
        ofNKIv (arr.getD k NativeKernel.VoronoiK2.FixedIv.zero) = (arr.map ofNKIv).getD k DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.zero := by
      intro arr k; simp only [Array.getD, Array.size_map]
      split_ifs
      · simp
      · rfl
    have hgDot : ∀ (ks : List Nat) (acc : NativeKernel.VoronoiK2.FixedIv) (arr : Array NativeKernel.VoronoiK2.FixedIv) (u0 : Array Rat),
        ofNKIv (ks.foldl (fun acc k =>
          NativeKernel.VoronoiK2.FixedIv.add acc (NativeKernel.VoronoiK2.FixedIv.mul (arr.getD k NativeKernel.VoronoiK2.FixedIv.zero)
            (NativeKernel.VoronoiK2.FixedIv.ofRat (u0.getD k (mkRat 0 1))))) acc) =
        ks.foldl (fun acc k =>
          DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.add acc (nkIvOps.mul ((arr.map ofNKIv).getD k DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.zero)
            (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat (u0.getD k (mkRat 0 1))))) (ofNKIv acc) := by
      intro ks; induction ks with
      | nil => intro acc arr u0; rfl
      | cons k rest ih =>
        intro acc arr u0; simp only [List.foldl_cons]; rw [ih]; congr 1
        dsimp only [nkIvOps]; rw [ofNKIv_add, ← hgGet arr k, ← ofNKIv_ofRat]; simp only [toNKIv_ofNKIv]
    have hgArr : (Array.ofFn fun t : Fin B =>
        pList.foldl (fun acc (ja, ka, w, alpha, _) =>
          if ja ≤ t.val && t.val < ka then
            let dphi := NativeKernel.VoronoiK2.FixedIv.mul (NativeKernel.VoronoiK2.FixedIv.ofRat (-w))
              (NativeKernel.VoronoiK2.FixedIv.sin (NativeKernel.VoronoiK2.FixedIv.mul NativeKernel.VoronoiK2.FixedIv.twoPi (NativeKernel.VoronoiK2.FixedIv.ofRat alpha)))
            NativeKernel.VoronoiK2.FixedIv.add acc (NativeKernel.VoronoiK2.FixedIv.mul NativeKernel.VoronoiK2.FixedIv.twoPi dphi)
          else acc) NativeKernel.VoronoiK2.FixedIv.zero).map ofNKIv =
        Array.ofFn fun t : Fin B =>
          pList.foldl (fun acc (ja, ka, w, alpha, _) =>
            if ja ≤ t.val && t.val < ka then
              let dphi := nkIvOps.mul (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat (-w))
                (nkIvOps.sin (nkIvOps.mul DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.twoPi (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat alpha)))
              DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.add acc (nkIvOps.mul DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.twoPi dphi)
            else acc) DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.zero := by
      rw [Array.map_ofFn]; apply congrArg Array.ofFn; funext t; exact hgIv t.val pList NativeKernel.VoronoiK2.FixedIv.zero
    refine nk_rltMat_step_eq checkSymFn B qScale rhsTarget _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ rfl ?_
    · rfl
    · rw [ofNKIv_add, ofNKIv_sub, hf0, hgDot, hgArr, ofNKIv_ofRat, ofNKIv_zero]
      congr 1
      dsimp only [nkIvOps]; rw [← ofNKIv_ofRat]; simp only [toNKIv_ofNKIv]; rfl
    · rw [Array.map_ofFn]; apply congrArg Array.ofFn; funext k
      dsimp only [Function.comp_apply]
      rw [ofNKIv_sub, hgGet, hgArr]; dsimp only [nkIvOps]; rw [← ofNKIv_ofRat]; simp only [toNKIv_ofNKIv]; rfl
    · exact nk_buildRLTMat_eq B (NativeKernel.VoronoiK5.leafLinVecs B H extraCuts) rltDen rltTriples

private theorem nk_checkHyperplaneTree_eq (checkSymFn : Nat → Array (Array Int) → Bool)
    (B denK : Nat) (kTri : Array Int) (H rhsTarget : Rat) :
    ∀ (t : NativeKernel.VoronoiK5.HyperplaneTree) (cuts : List (Array Rat)),
      NativeKernel.VoronoiK5.checkHyperplaneTree checkSymFn B denK kTri H rhsTarget cuts t =
        DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHyperplaneTree nkIvOps checkSymFn B denK kTri H rhsTarget cuts
          (ofNKHyperplaneTree B t)
  | .leaf data, cuts =>
    nk_checkRLTLeaf_eq checkSymFn B denK kTri H rhsTarget cuts data
  | .split v tNum tDen l r, cuts => by
    unfold NativeKernel.VoronoiK5.checkHyperplaneTree DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHyperplaneTree
    dsimp only [ofNKHyperplaneTree]
    rw [nk_checkHyperplaneTree_eq checkSymFn B denK kTri H rhsTarget l,
        nk_checkHyperplaneTree_eq checkSymFn B denK kTri H rhsTarget r]
    rfl

private theorem nk_checkSchurHeaderGuard_eq (cert : NativeKernel.VoronoiK5.SchurRLTCert) :
    NativeKernel.VoronoiK5.checkSchurHeaderGuard cert =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurHeaderGuard nkIvOps (ofNKSchurRLTCert cert) := by
  unfold NativeKernel.VoronoiK5.checkSchurHeaderGuard DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurHeaderGuard nkIvOps
  have h1 : toNKIv (ofNKIv (NativeKernel.VoronoiK2.FixedIv.mul (toNKIv DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.pi)
      (toNKIv (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofRat cert.H)))) =
      NativeKernel.VoronoiK2.FixedIv.mul NativeKernel.VoronoiK2.FixedIv.pi (NativeKernel.VoronoiK2.FixedIv.ofRat cert.H) := by
    rw [toNKIv_ofNKIv, ← ofNKIv_ofRat, toNKIv_ofNKIv]; rfl
  have h2 := congrArg DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.hi (ofNKIv_ofRat cert.U)
  simp only [ofNKIv] at h2
  simp only [ofNKSchurRLTCert, h1, h2, nk_allArray_eq_k5, nk_allIdx_eq_k5]
  rfl

theorem nk_checkSchurRLTCert_eq (checkTermsFn : Nat → List NativeKernel.VoronoiK5.HTerm → Bool)
    (checkSymFn : Nat → Array (Array Int) → Bool) (cert : NativeKernel.VoronoiK5.SchurRLTCert) :
    NativeKernel.VoronoiK5.checkSchurRLTCert checkTermsFn checkSymFn cert =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurRLTCert nkIvOps checkTermsFn checkSymFn (ofNKSchurRLTCert cert) := by
  unfold NativeKernel.VoronoiK5.checkSchurRLTCert DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurRLTCert
  rw [nk_checkSchurHeaderGuard_eq]
  split_ifs with hguard
  · rfl
  · dsimp only [ofNKSchurRLTCert]
    rw [nk_checkDihedralGroup_eq]
    cases DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkDihedralGroup cert.B cert.kTri (cert.symGroup.map ofNKDihedralElem) cert.symC0 with
    | none => rfl
    | some symCuts =>
      dsimp only
      rw [nk_checkSchurBlock_eq, nk_checkHyperplaneTree_eq]; rfl

private theorem nk_decodeDihedralElem_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiK5.decodeDihedralElem data pos).map (fun x => (ofNKDihedralElem x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeDihedralElem data pos := by
  unfold NativeKernel.VoronoiK5.decodeDihedralElem DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeDihedralElem
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, _⟩ => rfl

private theorem nk_decodeRLTTriple_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiK5.decodeRLTTriple data pos).map (fun x => (ofNKRLTTriple x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeRLTTriple data pos := by
  unfold NativeKernel.VoronoiK5.decodeRLTTriple DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeRLTTriple
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, _⟩ => rfl

private theorem nk_decodeRLTLeaf_eq (B : Nat) (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiK5.decodeRLTLeaf data pos).map (fun x => (ofNKRLTLeaf B x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeRLTLeaf B data pos := by
  unfold NativeKernel.VoronoiK5.decodeRLTLeaf DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeRLTLeaf
  refine option_bind_congr_eq_map rfl fun ⟨mTag, p⟩ => ?_
  dsimp only
  have hbody : ∀ m : NativeKernel.VoronoiK5.CurvatureMode,
      (do
        let (u0Nums, p) ← NativeKernel.IntStream.readIntArray data p
        let (u0Den, p) ← NativeKernel.IntStream.readInt data p
        let (rltDen, p) ← NativeKernel.IntStream.readInt data p
        let (rltTriples, p) ← NativeKernel.IntStream.readList NativeKernel.VoronoiK5.decodeRLTTriple data p
        let (qScale, p) ← NativeKernel.IntStream.readInt data p
        some (({ mode := m, u0Nums, u0Den, rltDen, rltTriples, qScale } : NativeKernel.VoronoiK5.RLTLeaf), p)).map (fun (x : NativeKernel.VoronoiK5.RLTLeaf × Nat) => (ofNKRLTLeaf B x.1, x.2)) =
      (do
        let (u0Nums, p) ← DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readIntArray data p
        let (u0Den, p) ← DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readInt data p
        let (rltDen, p) ← DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readInt data p
        let (rltTriples, p) ← DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readList DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeRLTTriple data p
        let (qScale, p) ← DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readInt data p
        some (({ mode := ofNKCurvatureMode m, u0Nums, u0Den, rltDen, rltTriples, qScale } : DiskCovering.N30.Lower.Energy.SchurRLT.RLTLeaf B), p)) := fun m => by
    refine option_bind_congr_eq_map (nk_readIntArray_eq_k5 data p) fun ⟨_, p⟩ => ?_
    refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
    refine option_bind_congr_map (nk_readList_map_k5 ofNKRLTTriple NativeKernel.VoronoiK5.decodeRLTTriple DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeRLTTriple data p (nk_decodeRLTTriple_eq data)) fun ⟨_, p⟩ => ?_
    refine option_bind_congr_eq_map rfl fun ⟨_, _⟩ => rfl
  split_ifs
  · exact hbody .signedTangent
  · exact hbody .eq20
  · rfl

private theorem nk_decodeHyperplaneTreeFuel_eq (B : Nat) (data : Array Int) :
    ∀ (fuel pos : Nat),
      (NativeKernel.VoronoiK5.decodeHyperplaneTreeFuel data fuel pos).map (fun x => (ofNKHyperplaneTree B x.1, x.2)) =
        DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHyperplaneTreeFuel B data fuel pos
  | 0, _ => rfl
  | fuel + 1, pos => by
    unfold NativeKernel.VoronoiK5.decodeHyperplaneTreeFuel DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHyperplaneTreeFuel
    refine option_bind_congr_eq_map rfl fun ⟨tag, p⟩ => ?_
    match tag with
    | 0 =>
      refine option_bind_congr_map (nk_decodeRLTLeaf_eq B data p) fun ⟨_, _⟩ => rfl
    | 1 =>
      refine option_bind_congr_eq_map (nk_readIntArray_eq_k5 data p) fun ⟨_, p1⟩ => ?_
      refine option_bind_congr_eq_map rfl fun ⟨_, p2⟩ => ?_
      refine option_bind_congr_eq_map rfl fun ⟨_, p3⟩ => ?_
      refine option_bind_congr_map (nk_decodeHyperplaneTreeFuel_eq B data fuel p3) fun ⟨_, p4⟩ => ?_
      refine option_bind_congr_map (nk_decodeHyperplaneTreeFuel_eq B data fuel p4) fun ⟨_, _⟩ => rfl
    | _ + 2 => rfl

private theorem nk_decodeSchurRLTCert_eq (data : Array Int) (pos : Nat) :
    (NativeKernel.VoronoiK5.decodeSchurRLTCert data pos).map (fun x => (ofNKSchurRLTCert x.1, x.2)) =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeSchurRLTCert data pos := by
  unfold NativeKernel.VoronoiK5.decodeSchurRLTCert DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeSchurRLTCert
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨B, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readArray_eq_k5 NativeKernel.IntStream.readNatTriple DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.readNatTriple data p (fun _ => rfl)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map rfl fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readIntArray_eq_k5 data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readIntArray_eq_k5 data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readIntArray_eq_k5 data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_map (nk_readList_map_k5 ofNKDihedralElem NativeKernel.VoronoiK5.decodeDihedralElem DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeDihedralElem data p (nk_decodeDihedralElem_eq data)) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_eq_map (nk_readIntArray_eq_k5 data p) fun ⟨_, p⟩ => ?_
  refine option_bind_congr_map (nk_decodeHyperplaneTreeFuel_eq B data (data.size + 1) p) fun ⟨_, _⟩ => rfl

theorem nk_decodeSchurBundle_eq (data : Array Int) :
    (NativeKernel.VoronoiK5.decodeSchurBundle data).map (Array.map ofNKSchurRLTCert) =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeSchurBundle data := by
  unfold NativeKernel.VoronoiK5.decodeSchurBundle DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeSchurBundle
  have h := nk_readArray_map_k5 ofNKSchurRLTCert NativeKernel.VoronoiK5.decodeSchurRLTCert
    DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeSchurRLTCert data 0 (nk_decodeSchurRLTCert_eq data)
  cases h1 : NativeKernel.IntStream.readArray NativeKernel.VoronoiK5.decodeSchurRLTCert data 0 with
  | none => rw [h1] at h; simp only [Option.map_none] at h; rw [← h]; rfl
  | some cp =>
    rcases cp with ⟨certs, pos⟩
    rw [h1] at h; simp only [Option.map_some] at h; rw [← h]
    dsimp only; split_ifs <;> rfl

theorem nk_checkSchurBundleFromArray_eq (checkTermsFn : Nat → List NativeKernel.VoronoiK5.HTerm → Bool)
    (checkSymFn : Nat → Array (Array Int) → Bool) (data : Array Int) :
    NativeKernel.VoronoiK5.checkSchurBundleFromArray checkTermsFn checkSymFn data =
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurBundleFromArray nkIvOps checkTermsFn checkSymFn data := by
  unfold NativeKernel.VoronoiK5.checkSchurBundleFromArray DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurBundleFromArray
  have h := nk_decodeSchurBundle_eq data
  cases h1 : NativeKernel.VoronoiK5.decodeSchurBundle data with
  | none => rw [h1] at h; simp only [Option.map_none] at h; rw [← h]
  | some certs =>
    rw [h1] at h; simp only [Option.map_some] at h; rw [← h]; dsimp only
    have hne : certs.isEmpty = (certs.map ofNKSchurRLTCert).isEmpty := by simp [Array.isEmpty]
    rw [hne, Array.size_map, nk_allArray_map_k5 ofNKSchurRLTCert certs _ _ (nk_checkSchurRLTCert_eq checkTermsFn checkSymFn)]

theorem nk_checkSchurPayload_eq (payload : Payload) :
    (match payload.decode with
     | some arr =>
       (NativeKernel.VoronoiK5.checkSchurBundleFromArray HermitianSchurNative.checkTerms
         HermitianSchurNative.checkSymmetricTable arr).isSome
     | none => false) = (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurPayload nkIvOps payload).isSome := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurPayload
  cases payload.decode with
  | none => rfl
  | some arr =>
    dsimp only
    rw [nk_checkSchurBundleFromArray_eq]

theorem nk_schur_payload_sound (payload : Payload)
    (h : (match payload.decode with
          | some arr =>
            (NativeKernel.VoronoiK5.checkSchurBundleFromArray HermitianSchurNative.checkTerms
              HermitianSchurNative.checkSymmetricTable arr).isSome
          | none => false) = true) :
    ∃ (certs : Array DiskCovering.N30.Lower.Energy.SchurRLT.SchurRLTCert) (cnt : Nat),
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeSchurPayload payload = some certs ∧
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurPayload nkIvOps payload = some cnt ∧
      certs.size = cnt ∧ 0 < cnt ∧
      ∀ cert ∈ certs.toList,
        DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurRLTCert nkIvOps HermitianSchurNative.checkTerms
          HermitianSchurNative.checkSymmetricTable cert = true := by
  rw [nk_checkSchurPayload_eq] at h
  cases hchk : DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurPayload nkIvOps payload with
  | none => simp [hchk] at h
  | some cnt =>
    unfold DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeSchurPayload
    unfold DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurPayload at hchk
    cases hpay : payload.decode with
    | none => simp [hpay] at hchk
    | some data =>
      simp only [hpay] at hchk ⊢
      obtain ⟨certs, hdec, hsz, hpos, hall⟩ :=
        DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurBundleFromArray_exists nkIvOps data cnt hchk
      exact ⟨certs, cnt, hdec, rfl, hsz, hpos, hall⟩

theorem nk_schur_payload_excluded (payload : Payload)
    (h : (match payload.decode with
          | some arr =>
            (NativeKernel.VoronoiK5.checkSchurBundleFromArray HermitianSchurNative.checkTerms
              HermitianSchurNative.checkSymmetricTable arr).isSome
          | none => false) = true)
    (certs : Array DiskCovering.N30.Lower.Energy.SchurRLT.SchurRLTCert)
    (hdec : DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeSchurPayload payload = some certs)
    (D : RadialStrictVoronoiCover 30 radius)
    (hMatch : ∃ cert ∈ certs.toList,
      Nonempty (DiskCovering.N30.Lower.Residual.CyclicDP.GlobalOracleRealization.PhysicalSchurTriangulationMatch D cert)) :
    False := by
  obtain ⟨_, cnt, _, hchk, _, _, _⟩ := nk_schur_payload_sound payload h
  exact DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.schur_payload_excluded nkIvOps nkIvOps_sound payload certs cnt hdec hchk D hMatch

theorem nk_schur_payload_k1_excluded (payload : Payload)
    (h : (match payload.decode with
          | some arr =>
            (NativeKernel.VoronoiK5.checkSchurBundleFromArray HermitianSchurNative.checkTerms
              HermitianSchurNative.checkSymmetricTable arr).isSome
          | none => false) = true)
    (certs : Array DiskCovering.N30.Lower.Energy.SchurRLT.SchurRLTCert)
    (hdec : DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeSchurPayload payload = some certs)
    (D : RadialStrictVoronoiCover 30 radius)
    (hMatch : ∃ cert ∈ certs.toList,
      D.rho ≤ (cert.U : ℝ) ∧
      ∃ (k1Faces : Array DiskCovering.N30.Lower.Energy.HermitianObstruction.TriFace) (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat),
        DiskCovering.N30.Lower.Energy.HermitianObstruction.checkK1FaceIso cert.n cert.B k1Faces cert.faces isoShift isoMirror isoMap isoInv = true ∧
        Nonempty (DiskCovering.N30.Lower.Residual.CyclicDP.GlobalOracleRealization.PhysicalK1TriangulationMatch D cert.n cert.B k1Faces)) :
    False := by
  obtain ⟨_, cnt, _, hchk, _, _, _⟩ := nk_schur_payload_sound payload h
  exact DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.schur_payload_k1_excluded nkIvOps nkIvOps_sound payload certs cnt hdec hchk D hMatch

/-! ## Section 6: non-unfolding Shard-Extraction Lemmas (`GlobalOracle`, `PartitionTree`, `Certificates/RingCover/Part00Online, Part01`) -/

/-- Extract the `i`-th element check from `arr.all f = true` in O(1) without
unfolding any irreducible payload literal inside `arr[i]`. -/
theorem extract_array_all {α : Type} {arr : Array α} {f : α → Bool}
    (h : arr.all f = true) (i : Nat) (hi : i < arr.size) :
    f arr[i] = true :=
  Array.all_eq_true.mp h i hi

/-- O(1) extraction matching a named payload constant `p` via a shallow wrapper
equality `heq: arr[i] = p` (proved by `rfl` without unfolding `p`). -/
theorem extract_array_all_eq {arr : Array Payload} {f : Payload → Bool}
    (h : arr.all f = true) (i : Nat) (hi : i < arr.size) {p : Payload}
    (heq : arr[i] = p) :
    f p = true := by
  simpa [heq] using extract_array_all h i hi

theorem and_left {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true a b).mp h |>.1

theorem and_right {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true a b).mp h |>.2

theorem extract_single_match {p : Payload} {chk : Array Int → Bool}
    (h : (match p.decode with | some arr => chk arr | none => false) = true) :
    ∃ arr : Array Int, p.decode = some arr ∧ chk arr = true := by
  cases hdec : p.decode with
  | none => simp [hdec] at h
  | some arr => simp [hdec] at h; exact ⟨arr, rfl, h⟩

/-- O(1) 9-way frontend conjunction container matching `RingCover.Part01.checkShard`. -/
structure Frontend9Checks (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Prop where
  deepStar : b0 = true
  gap2 : b1 = true
  ooo : b2 = true
  shortSep : b3 = true
  threeSpan16 : b4 = true
  m29DegCap : b5 = true
  m29No00 : b6 = true
  m29OpenChain203 : b7 = true
  openChainB18 : b8 = true

theorem extract_frontend9 {b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool}
    (h : (((((((((b0 && b1) && b2) && b3) && b4) && b5) && b6) && b7) && b8) = true)) :
    Frontend9Checks b0 b1 b2 b3 b4 b5 b6 b7 b8 := by
  have h8 := (Bool.and_eq_true _ _).mp h
  have h7 := (Bool.and_eq_true _ _).mp h8.1
  have h6 := (Bool.and_eq_true _ _).mp h7.1
  have h5 := (Bool.and_eq_true _ _).mp h6.1
  have h4 := (Bool.and_eq_true _ _).mp h5.1
  have h3 := (Bool.and_eq_true _ _).mp h4.1
  have h2 := (Bool.and_eq_true _ _).mp h3.1
  have h1 := (Bool.and_eq_true _ _).mp h2.1
  exact ⟨h1.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2⟩

/-- **One-line `Certificates.RingCover.Part00Online` extractor**: turns `Part00.checked` directly into
`Bridges.AuxNative.checkD1RingLeavesFromPayload q30Num q30Den p = true`. -/
theorem extract_ringCoverPart00_d1 {p : Payload}
    (h : (match p.decode with
          | some arr => NativeKernel.VoronoiD1.checkD1RingLeavesFromArray 1000000000 218039432 arr
          | none => false) = true) :
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1RingLeavesFromPayload q30Num q30Den p = true := by
  rwa [← nk_checkD1RingLeavesPayload_eq q30Num q30Den p]

/-- **One-line `RingCover.Part01` extractor**: turns `Part01.checked` directly into
`Bridges.AuxNative.checkFrontendSuiteFromPayloads ... = true`. -/
theorem extract_ringCoverPart01_frontend9
    {pDeepStar pGap2 pOOO pShortSep pThreeSpan16 pM29Deg pM29No00 pM29OC pOCB18 : Payload}
    (h : (checkNKBundle NativeKernel.VoronoiFrontend.checkDeepStarBundleFromArray pDeepStar &&
          checkNKBundle NativeKernel.VoronoiFrontend.checkGap2BundleFromArray pGap2 &&
          checkNKBundle NativeKernel.VoronoiFrontend.checkOOOBundleFromArray pOOO &&
          checkNKBundle NativeKernel.VoronoiFrontend.checkShortSepBundleFromArray pShortSep &&
          checkNKBundle NativeKernel.VoronoiFrontend.checkThreeSpan16BundleFromArray pThreeSpan16 &&
          checkNKBundle NativeKernel.VoronoiFrontend.checkM29DegCapBundleFromArray pM29Deg &&
          checkNKBundle NativeKernel.VoronoiFrontend.checkM29No00BundleFromArray pM29No00 &&
          checkNKBundle NativeKernel.VoronoiFrontend.checkM29OpenChain203FromArray pM29OC &&
          checkNKBundle NativeKernel.VoronoiFrontend.checkOpenChainB18FromArray pOCB18) = true) :
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkFrontendSuiteFromPayloads
      pDeepStar pGap2 pOOO pShortSep pThreeSpan16 pM29Deg pM29No00 pM29OC pOCB18 = true := by
  rwa [← nk_checkFrontendSuiteFromPayloads_eq]

/-- **One-line `PartitionTree` partition-tree extractor**: pulls any of the `64`
partition-tree bundles directly into `Bridges.AuxNative.checkPartitionTreeBundleFromPayload`. -/
theorem extract_partitionTree_ptree
    {ptreePayloads physLeafPayloads : Array Payload}
    (h : (ptreePayloads.all (fun p =>
            match p.decode with
            | some arr => NativeKernel.VoronoiK3.checkPartitionTreeBundleFromArray arr
            | none => false) &&
          physLeafPayloads.all (fun p =>
            match p.decode with
            | some arr => NativeKernel.VoronoiK3.checkPhysLeafFromArray arr
            | none => false)) = true)
    (i : Nat) (hi : i < ptreePayloads.size) {p : Payload} (heq : ptreePayloads[i] = p) :
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPartitionTreeBundleFromPayload p = true := by
  have hp := extract_array_all_eq (and_left h) i hi heq
  rwa [← nk_checkPartitionTreePayload_eq]

/-- **One-line `PartitionTree` physical-leaf extractor**: pulls any of the `14`
physical-leaf bundles directly into `Bridges.AuxNative.checkPhysLeafFromPayload`. -/
theorem extract_partitionTree_physLeaf
    {ptreePayloads physLeafPayloads : Array Payload}
    (h : (ptreePayloads.all (fun p =>
            match p.decode with
            | some arr => NativeKernel.VoronoiK3.checkPartitionTreeBundleFromArray arr
            | none => false) &&
          physLeafPayloads.all (fun p =>
            match p.decode with
            | some arr => NativeKernel.VoronoiK3.checkPhysLeafFromArray arr
            | none => false)) = true)
    (i : Nat) (hi : i < physLeafPayloads.size) {p : Payload} (heq : physLeafPayloads[i] = p) :
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPhysLeafFromPayload p = true := by
  have hp := extract_array_all_eq (and_right h) i hi heq
  rwa [← nk_checkPhysLeafPayload_eq]

/-- **One-line `GlobalOracle` Hermitian extractor**: pulls any of the `17`
Hermitian bundles directly into `Bridges.GlobalOracleNative.checkHermitianPayload nkIvOps`. -/
theorem extract_globalOracle_hermitian
    {hermArr schurArr cacheArr : Array Payload}
    {chkS chkC : Payload → Bool}
    (h : (hermArr.all (fun p =>
            match p.decode with
            | some arr => (NativeKernel.VoronoiK5.checkHermitianBundleFromArray HermitianSchurNative.checkTerms arr).isSome
            | none => false) &&
          schurArr.all chkS && cacheArr.all chkC) = true)
    (i : Nat) (hi : i < hermArr.size) {p : Payload} (heq : hermArr[i] = p) :
    ∃ cnt : Nat, DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianPayload nkIvOps p = some cnt := by
  have hp := extract_array_all_eq (and_left (and_left h)) i hi heq
  rw [nk_checkHermitianPayload_eq] at hp
  cases hchk : DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianPayload nkIvOps p with
  | none => simp [hchk] at hp
  | some cnt => exact ⟨cnt, rfl⟩

/-- **One-line `GlobalOracle` Schur-RLT extractor**: pulls any of the `3`
Schur-RLT bundles directly into `Bridges.GlobalOracleNative.checkSchurPayload nkIvOps`. -/
theorem extract_globalOracle_schur
    {hermArr schurArr cacheArr : Array Payload}
    {chkH chkC : Payload → Bool}
    (h : (hermArr.all chkH &&
          schurArr.all (fun p =>
            match p.decode with
            | some arr =>
              (NativeKernel.VoronoiK5.checkSchurBundleFromArray HermitianSchurNative.checkTerms
                HermitianSchurNative.checkSymmetricTable arr).isSome
            | none => false) &&
          cacheArr.all chkC) = true)
    (i : Nat) (hi : i < schurArr.size) {p : Payload} (heq : schurArr[i] = p) :
    ∃ cnt : Nat, DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurPayload nkIvOps p = some cnt := by
  have hp := extract_array_all_eq (and_right (and_left h)) i hi heq
  rw [nk_checkSchurPayload_eq] at hp
  cases hchk : DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurPayload nkIvOps p with
  | none => simp [hchk] at hp
  | some cnt => exact ⟨cnt, rfl⟩

/-- **One-line `GlobalOracle` oracle-cache extractor**. -/
theorem extract_globalOracle_cache
    {hermArr schurArr cacheArr : Array Payload}
    {chkH chkS chkC : Payload → Bool}
    (h : (hermArr.all chkH && schurArr.all chkS && cacheArr.all chkC) = true)
    (i : Nat) (hi : i < cacheArr.size) {p : Payload} (heq : cacheArr[i] = p) :
    chkC p = true :=
  extract_array_all_eq (and_right h) i hi heq

end DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal
