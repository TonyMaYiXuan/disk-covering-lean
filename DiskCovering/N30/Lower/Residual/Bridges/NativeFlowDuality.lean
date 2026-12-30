module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.NativeKernel
public import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
import Mathlib.Tactic

@[expose] public section

/-!
Direct kernel-proved soundness bridge connecting the precompiled native kernel
`DiskCovering.N30.Lower.NativeKernel.VoronoiK4.Online.checkK4OnlineShard`
(executed by all 20 `DiskCovering.N30.Lower.Certificates.FlowDuality.Part00..19`
certificate shards) to `DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline`.

Architecture:
1. **`VoronoiK2FastSound` & `nkK2Evaluator`**: clean 3-field soundness contract
   directly on `NativeKernel.VoronoiK2.{autoCheckFaceBudget, autoCheckBoundaryBudget,
   autoCheckPadBudget}`, instantiating `K2EvaluatorSpec` for the
   exact two-tier primary + retry budgets used by `verifyShardK2Hints`.
2. **Hash-Independent `FastMap` Semantics (`assocLookup`) & `Except String` Loop Toolkit**:
   proves that `buildSortedMap` in both `NativeKernel.VoronoiK4.Online` and
   `Bridges.FlowDualityOnline` implements the exact hash-independent finite partial map
   `assocLookup keys vals` (requiring zero unfolding of opaque `deriving Hashable`
   instances), plus `forIn` invariants for `List`, `Array`, and `Std.Legacy.Range`.
3. **Exact Data & Function Parity (`NativeKernel.VoronoiK4` ↔ `Bridges.FlowDualityOnline`)**:
   `LawfulBEq` instances for native key types, injective structural conversions,
   decoder parity (`decodeK2HintTable`, `decodeK4Pot`, `decodeK4RawBundle` +
   automatic `exclCore = #[]` for `kind ≠ 102`), and automaton helper parity.
4. **Shard K2-Hint Verification Soundness (`nk_verifyShardK2Hints_sound`)**:
   extracts a certified `K2VerifiedCache` agreeing pointwise with
   `nkCache` (with `tamperDelta = 0`) and `sl.pid < bun.donors.size` for every slice.
5. **Monolithic Slice Bridge (`checkK4OnlineSliceDiag` → `SliceEnvWF` + `checkK4OnlineSliceEnv`)**:
   constructs `env: SliceEnv`, proves `SliceEnvWF`, `FastMapWF` on
   `faceIdxMap`/`padIdxMap`/`bndIdxMap`, and `checkK4OnlineSliceEnv env = true`,
   then invokes `checkK4OnlineSliceEnv_checkK4Slice`,
   `checkK4OnlineSliceEnv_complete`, and
   `sliceCertifiedK2Oracle`.
6. **non-unfolding `CompactStream.Payload` Shard & Bundle Extractors**:
   all top-level theorems are parameterized over abstract `CompactStream.Payload`
   variables (never unfolding Base85 payloads in proof terms).
-/

namespace DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality

open DiskCovering.Exact.Certificate.CompactStream
open DiskCovering.N30.Lower.Residual.Interface (Q0)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec BoundaryDomain boundaryObj betaOfS)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec FaceDomain faceObj PadSpec PadDomain padObj)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (AtScaleU30)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter (CertifiedK2Oracle)
open DiskCovering.N30.Lower.Energy.FlowDuality
  (K4SliceCert checkK4Slice checkK4PsiBlock matGet)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization (checkK4SliceMatchesBox)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4AutomatonSchema OPCoreGraph opCoreCatalog)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition (DomainBox)
open DiskCovering.N30.Lower.NativeKernel
open DiskCovering.N30.Lower.NativeKernel.VoronoiK4 hiding matGet checkK4PsiBlock checkK4Slice K4SliceCert
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline hiding
  K4PotSlice buildPsiDAux buildPsiDInnerAux buildPsiFMAux buildPsiFMInnerAux
  decodeK4Pot decodeK4PotAux evalK4Fc6OutMax expandK4Pi02 fc6GetW fc6Idx
  fc6RelaxMax gScaleOfBits readArray reconstructK4PsiBlock scalePi02Aux unpackPsiMAux unpackPsiMRowAux

/-! ## Section 1: `VoronoiK2FastSound` Contract & `K2EvaluatorSpec` Instantiation -/

/-- Exact struct conversion from formal `FaceSpec` to `NativeKernel.VoronoiK2.FaceSpec`. -/
@[inline] def toNKFaceSpec (sp : FaceSpec) : VoronoiK2.FaceSpec :=
  { p0 := sp.p0, p1 := sp.p1, p2 := sp.p2,
    l0 := sp.l0, l1 := sp.l1, l2 := sp.l2,
    m0 := sp.m0, m1 := sp.m1, m2 := sp.m2,
    ordered := sp.ordered }

/-- Exact struct conversion from formal `BoundarySpec` to `VoronoiK2.BoundarySpec`. -/
@[inline] def toNKBoundarySpec (sp : BoundarySpec) : VoronoiK2.BoundarySpec :=
  { qNum := sp.qNum, qDen := sp.qDen,
    L := sp.L, pi := sp.pi, pj := sp.pj,
    lx := sp.lx, le := sp.le,
    p1i := sp.p1i, p1j := sp.p1j,
    p2i := sp.p2i, p2j := sp.p2j,
    wi := sp.wi, wj := sp.wj,
    enforceLo := sp.enforceLo, cutMult := sp.cutMult, lMaxSq := sp.lMaxSq }

/-- Exact struct conversion from formal `PadSpec` to `VoronoiK2.PadSpec`. -/
@[inline] def toNKPadSpec (sp : PadSpec) : VoronoiK2.PadSpec :=
  { pP := sp.pP, pA := sp.pA, pD := sp.pD,
    lxAD := sp.lxAD, leAD := sp.leAD,
    lxD := sp.lxD, leD := sp.leD,
    lxA := sp.lxA, leA := sp.leA,
    ccw := sp.ccw }

/-- Soundness contract directly on the precompiled `NativeKernel.VoronoiK2` hybrid
`Iv48` + `S = 2^64` evaluators (`autoCheckFaceBudget`, `autoCheckBoundaryBudget`,
`autoCheckPadBudget`), discharged in one line by `Oracles.FastOnlineSoundness`. -/
structure VoronoiK2FastSound : Prop where
  face_budget_sound : ∀ (sp : FaceSpec) (b : Int) (maxDepth maxBoxes : Nat),
    VoronoiK2.autoCheckFaceBudget (toNKFaceSpec sp) b maxDepth maxBoxes = true →
    ∀ {ρ t0 t1 t2 : ℝ}, FaceDomain sp.ordered ρ t0 t1 t2 →
      faceObj sp ρ t0 t1 t2 ≤ (b : ℝ) / (S : ℝ)
  bnd_budget_sound : ∀ (sp : BoundarySpec) (b : Int) (maxDepth maxBoxes : Nat),
    AtScaleU30 sp →
    VoronoiK2.autoCheckBoundaryBudget (toNKBoundarySpec sp) b maxDepth maxBoxes = true →
    ∀ {si sj d etaI : ℝ}, BoundaryDomain sp si sj d etaI →
      boundaryObj sp si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI ≤ (b : ℝ) / (S : ℝ)
  pad_budget_sound : ∀ (sp : PadSpec) (b : Int) (maxDepth maxBoxes : Nat),
    VoronoiK2.autoCheckPadBudget (toNKPadSpec sp) b maxDepth maxBoxes = true →
    ∀ {u v th thA : ℝ}, PadDomain u v th thA →
      padObj sp u v th thA ≤ (b : ℝ) / (S : ℝ)

theorem VoronoiK2FastSound.face_sound (hK2 : VoronoiK2FastSound)
    (sp : FaceSpec) (b : Int) (depth : Nat)
    (h : VoronoiK2.autoCheckFace (toNKFaceSpec sp) b depth = true) :
    ∀ {ρ t0 t1 t2 : ℝ}, FaceDomain sp.ordered ρ t0 t1 t2 →
      faceObj sp ρ t0 t1 t2 ≤ (b : ℝ) / (S : ℝ) :=
  hK2.face_budget_sound sp b _ _ h

theorem VoronoiK2FastSound.bnd_sound (hK2 : VoronoiK2FastSound)
    (sp : BoundarySpec) (b : Int) (depth : Nat) (hQ : AtScaleU30 sp)
    (h : VoronoiK2.autoCheckBoundary (toNKBoundarySpec sp) b depth = true) :
    ∀ {si sj d etaI : ℝ}, BoundaryDomain sp si sj d etaI →
      boundaryObj sp si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI ≤ (b : ℝ) / (S : ℝ) :=
  hK2.bnd_budget_sound sp b _ _ hQ h

theorem VoronoiK2FastSound.pad_sound (hK2 : VoronoiK2FastSound)
    (sp : PadSpec) (b : Int) (depth : Nat)
    (h : VoronoiK2.autoCheckPad (toNKPadSpec sp) b depth = true) :
    ∀ {u v th thA : ℝ}, PadDomain u v th thA →
      padObj sp u v th thA ≤ (b : ℝ) / (S : ℝ) :=
  hK2.pad_budget_sound sp b _ _ h

/-- Concrete `K2EvaluatorSpec` backed by `NativeKernel.VoronoiK2`'s
exact two-tier primary + retry budgets used in `verifyShardK2Hints`. -/
def nkK2Evaluator (hK2 : VoronoiK2FastSound) : K2EvaluatorSpec where
  evalFace sp b :=
    VoronoiK2.autoCheckFace (toNKFaceSpec sp) b 60 ||
    VoronoiK2.autoCheckFaceBudget (toNKFaceSpec sp) b 120 262144
  evalBnd sp b :=
    VoronoiK2.autoCheckBoundary (toNKBoundarySpec sp) b 60 ||
    VoronoiK2.autoCheckBoundaryBudget (toNKBoundarySpec sp) b 96 65536
  evalPad sp b :=
    VoronoiK2.autoCheckPad (toNKPadSpec sp) b 60 ||
    VoronoiK2.autoCheckPadBudget (toNKPadSpec sp) b 96 65536
  face_sound sp b h := by
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact hK2.face_sound sp b 60 h1
    · exact hK2.face_budget_sound sp b 120 262144 h2
  bnd_sound sp b hQ h := by
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact hK2.bnd_sound sp b 60 hQ h1
    · exact hK2.bnd_budget_sound sp b 96 65536 hQ h2
  pad_sound sp b h := by
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact hK2.pad_sound sp b 60 h1
    · exact hK2.pad_budget_sound sp b 96 65536 h2

/-! ## Section 2: Hash-Independent `FastMap` Semantics & `Except String` Loop Toolkit -/

/-- Pure hash-independent association lookup corresponding to inserting
`(keys[0], vals[0])..., (keys[n-1], vals[n-1])` in order. -/
def assocLookupPrefix {K : Type} [BEq K] [Inhabited K]
    (keys : Array K) (vals : Array Int) (n : Nat) (k : K) : Option Int :=
  (List.range n).foldl (init := none) fun acc i =>
    if keys.getD i default == k then some (vals.getD i 0) else acc

def assocLookup {K : Type} [BEq K] [Inhabited K]
    (keys : Array K) (vals : Array Int) (k : K) : Option Int :=
  assocLookupPrefix keys vals keys.size k

theorem assocLookupPrefix_zero {K : Type} [BEq K] [Inhabited K]
    (keys : Array K) (vals : Array Int) (k : K) :
    assocLookupPrefix keys vals 0 k = none := rfl

theorem assocLookupPrefix_succ {K : Type} [BEq K] [Inhabited K]
    (keys : Array K) (vals : Array Int) (n : Nat) (k : K) :
    assocLookupPrefix keys vals (n + 1) k =
      if keys.getD n default == k then some (vals.getD n 0)
      else assocLookupPrefix keys vals n k := by
  unfold assocLookupPrefix
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem assocLookup_map_eq {α β : Type} [BEq α] [LawfulBEq α] [Inhabited α]
    [BEq β] [LawfulBEq β] [Inhabited β]
    {f : α → β} (hf : Function.Injective f)
    (keys : Array α) (vals : Array Int) (k : α) :
    assocLookup (keys.map f) vals (f k) = assocLookup keys vals k := by
  unfold assocLookup
  rw [Array.size_map]
  have aux : ∀ n ≤ keys.size,
      assocLookupPrefix (keys.map f) vals n (f k) = assocLookupPrefix keys vals n k := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      rw [assocLookupPrefix_succ, assocLookupPrefix_succ, ih (by omega)]
      have hgi : (keys.map f).getD r default = f (keys.getD r default) := by
        simp [Array.getD, show r < keys.size by omega]
      rw [hgi]
      have hbeq : (f (keys.getD r default) == f k) = (keys.getD r default == k) := by
        rw [Bool.eq_iff_iff]; simp [hf.eq_iff]
      rw [hbeq]
  exact aux keys.size le_rfl
private theorem nat_and_pow2_sub_one_local (n p : Nat) : n &&& (2 ^ p - 1) = n % 2 ^ p := by
  simp [Nat.and_two_pow_sub_one_eq_mod]

private theorem nextPow2Aux_eq (fuel target cur : Nat) :
    Online.nextPow2Aux fuel target cur =
      nextPow2Aux fuel target cur := by
  induction fuel generalizing cur with
  | zero => rfl
  | succ f ih =>
    unfold Online.nextPow2Aux nextPow2Aux
    split_ifs <;> simp [ih]

private theorem nextPow2_eq (target : Nat) :
    Online.nextPow2 target = nextPow2 target := by
  unfold Online.nextPow2 nextPow2
  exact nextPow2Aux_eq _ _ _

private theorem nextPow2_spec {n : Nat} (hn : n < 2 ^ 65) :
    ∃ p : Nat, nextPow2 (n * 2 + 8) = 2 ^ p ∧ n * 2 + 8 ≤ 2 ^ p := by
  have haux : ∀ (fuel target cur p : Nat), cur = 2 ^ p → target ≤ cur * 2 ^ fuel →
      ∃ q, nextPow2Aux fuel target cur = 2 ^ q ∧ target ≤ 2 ^ q := by
    intro fuel
    induction fuel with
    | zero =>
      intro target cur p hc ht
      unfold nextPow2Aux
      rw [hc] at ht
      exact ⟨p, hc, by simpa using ht⟩
    | succ f ih =>
      intro target cur p hc ht
      unfold nextPow2Aux
      split_ifs with hle
      · exact ⟨p, hc, by omega⟩
      · refine ih target (cur * 2) (p + 1) (by rw [hc, Nat.pow_succ]) ?_
        have : cur * 2 * 2 ^ f = cur * 2 ^ (f + 1) := by rw [Nat.pow_succ]; ring
        omega
  have htBound : (if n * 2 + 8 < 8 then 8 else n * 2 + 8) ≤ 8 * 2 ^ 64 := by
    have : 2 ^ 66 + 8 ≤ 8 * 2 ^ 64 := by decide
    split_ifs <;> omega
  obtain ⟨q, hqEq, hqGe⟩ := haux 64 _ 8 3 (by decide) htBound
  refine ⟨q, ?_, ?_⟩
  · unfold nextPow2; exact hqEq
  · have : n * 2 + 8 ≤ (if n * 2 + 8 < 8 then 8 else n * 2 + 8) := by split_ifs <;> omega
    omega

/-- Generic open-addressing hash-table invariant parameterized over `probeSlotAux`
(applies identically to both `FastMap` and
`Online.FastMap`, with completely opaque `hash`). -/
private theorem kb_probeSlotAux_hits {K : Type} [BEq K] [LawfulBEq K]
    (keys : Array (Option K)) (p : Nat) (k : K) :
    ∀ (d fuel slot : Nat), d < fuel → slot < 2 ^ p →
      keys.getD ((slot + d) % 2 ^ p) none = none →
      let res := probeSlotAux keys (2 ^ p - 1) k fuel slot
      res < 2 ^ p ∧ (keys.getD res none = none ∨ keys.getD res none = some k) := by
  intro d
  induction d with
  | zero =>
    intro fuel slot hlt hslot hnone
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hslot] at hnone
      dsimp only; rw [probeSlotAux, hnone]
      exact ⟨hslot, Or.inl hnone⟩
  | succ d ih =>
    intro fuel slot hlt hslot hnone
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only; rw [probeSlotAux]
      cases hcur : keys.getD slot none with
      | none => exact ⟨hslot, Or.inl hcur⟩
      | some k' =>
        by_cases heq : (k' == k) = true
        · simp only [heq, ↓reduceIte]
          exact ⟨hslot, Or.inr (by rwa [eq_of_beq heq] at hcur)⟩
        · have hne : (k' == k) = false := Bool.eq_false_iff.mpr heq
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          rw [nat_and_pow2_sub_one_local]
          have hpos : 0 < 2 ^ p := Nat.pow_pos (by omega)
          have hmodEq : ((slot + 1) % 2 ^ p + d) % 2 ^ p = (slot + (d + 1)) % 2 ^ p := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show slot + 1 + d = slot + (d + 1) by omega]
          rw [← hmodEq] at hnone
          exact ih f ((slot + 1) % 2 ^ p) (by omega) (Nat.mod_lt _ hpos) hnone

private theorem kb_probeSlotAux_hit_some {K : Type} [BEq K] [LawfulBEq K]
    (keys : Array (Option K)) (mask : Nat) (k : K) :
    ∀ (fuel slot : Nat),
      keys.getD (probeSlotAux keys mask k fuel slot) none = some k →
      ∀ (j : Nat) (kNew : K), keys.getD j none = none →
      probeSlotAux (keys.set! j (some kNew)) mask k fuel slot =
        probeSlotAux keys mask k fuel slot := by
  intro fuel
  induction fuel with
  | zero => intro slot _ j kNew _; rfl
  | succ f ih =>
    intro slot hhit j kNew hjNone
    unfold probeSlotAux at hhit ⊢
    by_cases hjs : slot = j
    · subst hjs
      rw [hjNone] at hhit
      simp only at hhit
      rw [hjNone] at hhit; cases hhit
    · have hne : j ≠ slot := Ne.symm hjs
      have hget : (keys.set! j (some kNew)).getD slot none = keys.getD slot none := by
        by_cases hlt : slot < keys.size
        · simp [Array.getD, hlt, Array.set!, hne]
        · simp [Array.getD, hlt, Array.set!]
      rw [hget]
      cases hcur : keys.getD slot none with
      | none => rw [hcur] at hhit
      | some k' =>
        rw [hcur] at hhit
        by_cases heq : (k' == k) = true
        · simp [heq]
        · have hneB : (k' == k) = false := Bool.eq_false_iff.mpr heq
          simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hhit ⊢
          exact ih ((slot + 1) &&& mask) hhit j kNew hjNone

private theorem kb_probeSlotAux_stops_at_none_then_hits {K : Type} [BEq K] [LawfulBEq K]
    (keys : Array (Option K)) (mask : Nat) (k : K) :
    ∀ (fuel slot : Nat),
      probeSlotAux keys mask k fuel slot < keys.size →
      keys.getD (probeSlotAux keys mask k fuel slot) none = none →
      probeSlotAux
        (keys.set! (probeSlotAux keys mask k fuel slot) (some k)) mask k fuel slot =
        probeSlotAux keys mask k fuel slot := by
  intro fuel
  induction fuel with
  | zero => intro slot _ _; rfl
  | succ f ih =>
    intro slot hlt hnone
    have hEqStep : probeSlotAux keys mask k (f + 1) slot =
        match keys.getD slot none with
        | none => slot
        | some k' =>
          if k' == k then slot
          else probeSlotAux keys mask k f ((slot + 1) &&& mask) := rfl
    cases hcur : keys.getD slot none with
    | none =>
      have hres : probeSlotAux keys mask k (f + 1) slot = slot := by
        rw [hEqStep, hcur]
      rw [hres] at hlt ⊢
      unfold probeSlotAux
      have hset : (keys.set! slot (some k)).getD slot none = some k := by
        simp [Array.getD, hlt, Array.set!]
      rw [hset]; simp
    | some k' =>
      by_cases heq : (k' == k) = true
      · have hres : probeSlotAux keys mask k (f + 1) slot = slot := by
          rw [hEqStep, hcur]; simp [heq]
        rw [hres, hcur] at hnone; cases hnone
      · have hneB : (k' == k) = false := Bool.eq_false_iff.mpr heq
        have hres : probeSlotAux keys mask k (f + 1) slot =
            probeSlotAux keys mask k f ((slot + 1) &&& mask) := by
          rw [hEqStep, hcur]; simp [hneB]
        rw [hres] at hlt hnone ⊢
        set res := probeSlotAux keys mask k f ((slot + 1) &&& mask)
        have hresNe : res ≠ slot := by
          intro heqS; rw [heqS, hcur] at hnone; cases hnone
        unfold probeSlotAux
        have hget : (keys.set! res (some k)).getD slot none = some k' := by
          by_cases hs : slot < keys.size
          · simp [Array.getD, hs, Array.set!, hresNe, ← hcur]
          · simp [Array.getD, hs] at hcur
        rw [hget]
        simp only [hneB, Bool.false_eq_true, ↓reduceIte]
        exact ih ((slot + 1) &&& mask) hlt hnone

private theorem exists_none_of_occ_lt {K : Type} (keys : Array (Option K))
    (hocc : occupiedCount keys < keys.size) :
    ∃ j < keys.size, keys.getD j none = none := by
  by_contra hall
  push Not at hall
  have hfull : ∀ n ≤ keys.size,
      (List.range n).countP (fun i => (keys.getD i none).isSome) = n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.countP_append, ih (by omega)]
      simp only [List.countP_cons, List.countP_nil]
      have hne := hall r (by omega)
      cases hm : keys.getD r none with
      | none => exact absurd hm hne
      | some _ => simp
  have := hfull keys.size le_rfl
  unfold occupiedCount at hocc
  omega

/-- Exact hash-independent specification of `FastMap.insertRaw`:
updates `k ↦ some v` and leaves `getOpt k'` untouched for all `k' ≠ k`. -/
theorem kb_insertRaw_getOpt {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    {m : FastMap K}
    (hwf : FastMapWF (fun (_ : K) (_ : Int) => True) m)
    {k : K} {v : Int} (hcap : m.count + 1 < m.keys.size)
    (hPresent : ∀ k' : K, (∃ i < m.keys.size, m.keys.getD i none = some k') →
      (m.getOpt k').isSome = true) :
    (∀ k' : K, (m.insertRaw k v).getOpt k' = if k == k' then some v else m.getOpt k') ∧
    (∀ k' : K, (∃ i < (m.insertRaw k v).keys.size, (m.insertRaw k v).keys.getD i none = some k') →
      ((m.insertRaw k v).getOpt k').isSome = true) := by
  obtain ⟨p, hsz, hmask⟩ := hwf.pow2
  have hocc : occupiedCount m.keys < m.keys.size := by
    rw [← hwf.count_eq]; exact hwf.has_space
  obtain ⟨j, hjLt, hjNone⟩ := exists_none_of_occ_lt m.keys hocc
  have hpos : 0 < 2 ^ p := Nat.pow_pos (by omega)
  have hprobeKey : ∀ x : K,
      let slot0 := (hash x).toNat &&& m.mask
      let res := probeSlotAux m.keys m.mask x m.keys.size slot0
      res < m.keys.size ∧ (m.keys.getD res none = none ∨ m.keys.getD res none = some x) := by
    intro x
    let slot0 := (hash x).toNat &&& m.mask
    have hslot0_lt : slot0 < 2 ^ p := by
      dsimp only [slot0]; rw [hmask, nat_and_pow2_sub_one_local]; exact Nat.mod_lt _ hpos
    let d := (j + 2 ^ p - slot0) % 2 ^ p
    have hd_lt : d < 2 ^ p := Nat.mod_lt _ hpos
    have hd_hit : (slot0 + d) % 2 ^ p = j := by
      have hjP : j < 2 ^ p := by omega
      have h1 : (slot0 + (j + 2 ^ p - slot0) % 2 ^ p) % 2 ^ p =
          (slot0 + (j + 2 ^ p - slot0)) % 2 ^ p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show slot0 + (j + 2 ^ p - slot0) = j + 2 ^ p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hjP]
    have h1 := kb_probeSlotAux_hits m.keys p x d m.keys.size slot0 (by omega) hslot0_lt
      (by rw [hd_hit]; exact hjNone)
    have hresEq : probeSlotAux m.keys m.mask x m.keys.size slot0 =
        probeSlotAux m.keys (2 ^ p - 1) x m.keys.size slot0 := by
      rw [hmask]
    dsimp only
    rw [hresEq]
    exact ⟨by omega, h1.2⟩
  set slot0 := (hash k).toNat &&& m.mask
  set res := probeSlotAux m.keys m.mask k m.keys.size slot0
  have hres := hprobeKey k
  have hresLt : res < m.keys.size := hres.1
  have hresValLt : res < m.vals.size := by rw [hwf.vals_size]; exact hresLt
  have hins : m.insertRaw k v =
      match m.keys.getD res none with
      | none => { m with keys := m.keys.set! res (some k), vals := m.vals.set! res v, count := m.count + 1 }
      | some _ => { m with vals := m.vals.set! res v } := rfl
  have hgetEq : ∀ k' : K, (m.insertRaw k v).getOpt k' = if k == k' then some v else m.getOpt k' := by
    intro k'
    rw [hins]
    rcases hres.2 with hnone | hsome
    · rw [hnone]
      by_cases hkk : k = k'
      · subst hkk
        simp only [beq_self_eq_true, ↓reduceIte]
        unfold FastMap.getOpt
        dsimp only
        have hszSet : (m.keys.set! res (some k)).size = m.keys.size := by simp
        rw [hszSet, kb_probeSlotAux_stops_at_none_then_hits m.keys m.mask k m.keys.size slot0 hresLt hnone]
        have hkRes : (m.keys.set! res (some k)).getD res none = some k := by
          simp [Array.getD, hresLt, Array.set!]
        have hvRes : (m.vals.set! res v).getD res 0 = v := by
          simp [Array.getD, hresValLt, Array.set!]
        rw [hkRes, hvRes]
      · have hneB : (k == k') = false := beq_false_of_ne hkk
        simp only [hneB, Bool.false_eq_true, ↓reduceIte]
        unfold FastMap.getOpt
        dsimp only
        have hszSet : (m.keys.set! res (some k)).size = m.keys.size := by simp
        rw [hszSet]
        set slot0' := (hash k').toNat &&& m.mask
        set r' := probeSlotAux m.keys m.mask k' m.keys.size slot0'
        have hr' := hprobeKey k'
        rcases hr'.2 with hnone' | hsome'
        · rw [hnone']
          have hnotIn : ∀ i < m.keys.size, m.keys.getD i none ≠ some k' := by
            intro i hi hki
            have hp := hPresent k' ⟨i, hi, hki⟩
            unfold FastMap.getOpt at hp
            change (match m.keys.getD r' none with | none => none | some _ => some (m.vals.getD r' 0)).isSome = true at hp
            rw [hnone'] at hp; cases hp
          have hwf' := hwf.insertRaw_wf (k := k) (v := v) trivial hcap
          have hm'_keys : (m.insertRaw k v).keys = m.keys.set! res (some k) := by
            rw [hins, hnone]
          have hocc' : occupiedCount (m.keys.set! res (some k)) <
              (m.keys.set! res (some k)).size := by
            rw [← hm'_keys, ← hwf'.1.count_eq]; exact hwf'.1.has_space
          obtain ⟨j', hj'Lt, hj'None⟩ := exists_none_of_occ_lt _ hocc'
          have hslot0'_lt : slot0' < 2 ^ p := by
            dsimp only [slot0']; rw [hmask, nat_and_pow2_sub_one_local]; exact Nat.mod_lt _ hpos
          let d' := (j' + 2 ^ p - slot0') % 2 ^ p
          have hd'_hit : (slot0' + d') % 2 ^ p = j' := by
            have hj'P : j' < 2 ^ p := by simp [hsz] at hj'Lt; omega
            have h1 : (slot0' + (j' + 2 ^ p - slot0') % 2 ^ p) % 2 ^ p =
                (slot0' + (j' + 2 ^ p - slot0')) % 2 ^ p := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [h1, show slot0' + (j' + 2 ^ p - slot0') = j' + 2 ^ p by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj'P]
          have hhit' := kb_probeSlotAux_hits (m.keys.set! res (some k)) p k' d' m.keys.size slot0'
            (by have : d' < 2 ^ p := Nat.mod_lt _ hpos; omega) hslot0'_lt
            (by rw [hd'_hit]; exact hj'None)
          have hr2Eq : probeSlotAux (m.keys.set! res (some k)) m.mask k' m.keys.size slot0' =
              probeSlotAux (m.keys.set! res (some k)) (2 ^ p - 1) k' m.keys.size slot0' := by
            rw [hmask]
          rw [hr2Eq]
          rcases hhit'.2 with hno2 | hso2
          · rw [hno2]
          · exfalso
            set r2 := probeSlotAux (m.keys.set! res (some k)) (2 ^ p - 1) k' m.keys.size slot0'
            by_cases hr2 : r2 = res
            · rw [hr2] at hso2
              simp [Array.getD, hresLt, Array.set!] at hso2
              exact hkk hso2
            · have hr2Lt : r2 < m.keys.size := by omega
              have hneR : res ≠ r2 := Ne.symm hr2
              have hso2' : m.keys.getD r2 none = some k' := by
                simpa [Array.getD, hr2Lt, Array.set!, hneR] using hso2
              exact hnotIn r2 hr2Lt hso2'
        · have hstep := kb_probeSlotAux_hit_some m.keys m.mask k' m.keys.size slot0' hsome' res k hnone
          rw [hstep]
          have hneR : res ≠ r' := by
            intro heq
            change m.keys.getD res none = none at hnone
            change m.keys.getD r' none = some k' at hsome'
            rw [heq, hsome'] at hnone; cases hnone
          have hgetK : (m.keys.set! res (some k)).getD r' none = some k' := by
            change m.keys.getD r' none = some k' at hsome'
            have hlt : r' < m.keys.size := hr'.1
            rw [← hsome']
            simp [Array.getD, hlt, Array.set!, hneR]
          have hgetV : (m.vals.set! res v).getD r' 0 = m.vals.getD r' 0 := by
            have hr'V : r' < m.vals.size := by rw [hwf.vals_size]; exact hr'.1
            simp [Array.getD, hr'V, Array.set!, hneR]
          change (match (m.keys.set! res (some k)).getD r' none with
            | none => none | some _ => some ((m.vals.set! res v).getD r' 0)) =
            match m.keys.getD r' none with
            | none => none | some _ => some (m.vals.getD r' 0)
          rw [hgetK, hsome', hgetV]
    · rw [hsome]
      by_cases hkk : k = k'
      · subst hkk
        simp only [beq_self_eq_true, ↓reduceIte]
        unfold FastMap.getOpt
        dsimp only
        change (match m.keys.getD res none with | none => none | some _ => some ((m.vals.set! res v).getD res 0)) = some v
        rw [hsome]
        have hvRes : (m.vals.set! res v).getD res 0 = v := by
          simp [Array.getD, hresValLt, Array.set!]
        rw [hvRes]
      · have hneB : (k == k') = false := beq_false_of_ne hkk
        simp only [hneB, Bool.false_eq_true, ↓reduceIte]
        unfold FastMap.getOpt
        dsimp only
        set slot0' := (hash k').toNat &&& m.mask
        set r' := probeSlotAux m.keys m.mask k' m.keys.size slot0'
        have hr' := hprobeKey k'
        change (match m.keys.getD r' none with | none => none | some _ => some ((m.vals.set! res v).getD r' 0)) =
          match m.keys.getD r' none with | none => none | some _ => some (m.vals.getD r' 0)
        rcases hr'.2 with hnone' | hsome'
        · rw [hnone']
        · rw [hsome']
          have hneR : res ≠ r' := by
            intro heq
            change m.keys.getD res none = some k at hsome
            change m.keys.getD r' none = some k' at hsome'
            rw [heq, hsome'] at hsome; cases hsome; exact hkk rfl
          have hr'V : r' < m.vals.size := by rw [hwf.vals_size]; exact hr'.1
          have hvR' : (m.vals.set! res v).getD r' 0 = m.vals.getD r' 0 := by
            simp [Array.getD, hr'V, Array.set!, hneR]
          rw [hvR']
  refine ⟨hgetEq, fun k' hex => ?_⟩
  rw [hgetEq k']
  by_cases hkk : k = k'
  · subst hkk; simp
  · have hneB : (k == k') = false := beq_false_of_ne hkk
    simp only [hneB, Bool.false_eq_true, ↓reduceIte]
    rcases hex with ⟨i, hi, hki⟩
    rw [hins] at hi hki
    rcases hres.2 with hnone | hsome
    · rw [hnone] at hi hki
      dsimp only at hi hki
      have hi0 : i < m.keys.size := by simpa using hi
      by_cases hir : i = res
      · subst hir
        simp [Array.getD, hresLt, Array.set!] at hki
        exact absurd hki hkk
      · have hneR : res ≠ i := Ne.symm hir
        have hki' : m.keys.getD i none = some k' := by
          simpa [Array.getD, hi0, Array.set!, hneR] using hki
        exact hPresent k' ⟨i, hi0, hki'⟩
    · rw [hsome] at hi hki
      exact hPresent k' ⟨i, hi, hki⟩

/-- Exact hash-independent lookup theorem for `buildSortedMap`:
works for ANY `Hashable K` without ever unfolding `hash`. -/
theorem kb_buildSortedMap_getOpt_eq {K : Type} [BEq K] [LawfulBEq K] [Hashable K] [Inhabited K]
    {keys : Array K} {vals : Array Int} {m : FastMap K}
    (hCap : keys.size < 2 ^ 65)
    (hBuild : buildSortedMap keys vals = some m) (k : K) :
    m.getOpt k = assocLookup keys vals k := by
  unfold buildSortedMap at hBuild
  by_cases hne : (keys.size != vals.size) = true
  · simp [hne] at hBuild
  · simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hBuild
    rw [← hBuild]
    obtain ⟨p, hpEq, hpGe⟩ := nextPow2_spec hCap
    have hEmptyWF : FastMapWF (fun (_ : K) (_ : Int) => True)
        (FastMap.empty keys.size) := {
      vals_size := by unfold FastMap.empty; simp
      pow2 := ⟨p, by unfold FastMap.empty; simp [hpEq],
        by unfold FastMap.empty; simp [hpEq]⟩
      count_eq := by
        unfold FastMap.empty occupiedCount
        simp only [Array.size_replicate]
        have h0 : ∀ n, (List.range n).countP
            (fun j => ((Array.replicate (nextPow2 (keys.size * 2 + 8)) (none : Option K)).getD j none).isSome) = 0 := by
          intro n; induction n with
          | zero => rfl
          | succ r ih => rw [List.range_succ, List.countP_append, ih]; simp [Array.getD]
        exact (h0 _).symm
      has_space := by
        unfold FastMap.empty; simp only [Array.size_replicate, hpEq]; omega
      entry_valid := fun j _ k' hk' => by
        have : (FastMap.empty (K := K) keys.size).keys.getD j none = none := by
          unfold FastMap.empty; simp [Array.getD]
        rw [this] at hk'; cases hk'
    }
    have hEmptySz : (FastMap.empty (K := K) keys.size).keys.size = 2 ^ p := by
      unfold FastMap.empty; simp [hpEq]
    have hstep : ∀ n ≤ keys.size,
        let cur := (List.range n).foldl (init := FastMap.empty keys.size) fun acc i =>
          acc.insertRaw (keys.getD i default) (vals.getD i 0)
        FastMapWF (fun _ _ => True) cur ∧
        cur.count ≤ n ∧ cur.keys.size = 2 ^ p ∧
        (∀ x : K, cur.getOpt x = assocLookupPrefix keys vals n x) ∧
        (∀ x : K, (∃ i < cur.keys.size, cur.keys.getD i none = some x) → (cur.getOpt x).isSome = true) := by
      intro n
      induction n with
      | zero =>
        intro _
        refine ⟨hEmptyWF, Nat.le_refl 0, hEmptySz, fun x => ?_, fun x hex => ?_⟩
        · unfold FastMap.getOpt FastMap.empty
          simp [Array.getD, assocLookupPrefix_zero]
        · rcases hex with ⟨i, _, hki⟩
          unfold FastMap.empty at hki
          simp [Array.getD] at hki
      | succ r ih =>
        intro hr
        obtain ⟨hwfR, hcntR, hszR, hgetR, hpresR⟩ := ih (by omega)
        dsimp only
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cur := (List.range r).foldl (init := FastMap.empty keys.size) fun acc i =>
          acc.insertRaw (keys.getD i default) (vals.getD i 0)
        have hcapR : cur.count + 1 < cur.keys.size := by omega
        obtain ⟨hwf', hcnt'⟩ := hwfR.insertRaw_wf (k := keys.getD r default) (v := vals.getD r 0) trivial hcapR
        obtain ⟨hget', hpres'⟩ := kb_insertRaw_getOpt hwfR (k := keys.getD r default) (v := vals.getD r 0) hcapR hpresR
        have hsz' : (cur.insertRaw (keys.getD r default) (vals.getD r 0)).keys.size = cur.keys.size := by
          unfold FastMap.insertRaw
          dsimp only
          split <;> simp
        refine ⟨hwf', by omega, by omega, fun x => ?_, hpres'⟩
        rw [hget' x, hgetR x, assocLookupPrefix_succ]
    exact (hstep keys.size le_rfl).2.2.2.1 k

/-- Direct conversion between `Online.FastMap K` and
`FastMap K` on the SAME key type `K`. -/
def nkFastMapToKB {K : Type} (m : Online.FastMap K) :
    FastMap K :=
  ⟨m.keys, m.vals, m.mask, m.count⟩

private theorem nk_probeSlotAux_eq {K : Type} [BEq K]
    (keys : Array (Option K)) (mask : Nat) (k : K) (fuel slot : Nat) :
    Online.probeSlotAux keys mask k fuel slot =
      probeSlotAux keys mask k fuel slot := by
  induction fuel generalizing slot with
  | zero => rfl
  | succ f ih =>
    unfold Online.probeSlotAux probeSlotAux
    cases keys.getD slot none with
    | none => rfl
    | some k' =>
      by_cases heq : (k' == k) = true
      · simp [heq]
      · have hne : (k' == k) = false := Bool.eq_false_iff.mpr heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ih _

theorem nkFastMapToKB_getOpt {K : Type} [BEq K] [Hashable K]
    (m : Online.FastMap K) (k : K) :
    (nkFastMapToKB m).getOpt k = m.getOpt k := by
  unfold FastMap.getOpt Online.FastMap.getOpt nkFastMapToKB
  dsimp only
  simp only [nk_probeSlotAux_eq]
  rfl

private theorem nkFastMapToKB_empty {K : Type} (n : Nat) :
    nkFastMapToKB (Online.FastMap.empty (K := K) n) =
      FastMap.empty n := by
  unfold nkFastMapToKB Online.FastMap.empty FastMap.empty
  simp [nextPow2_eq]

private theorem nkFastMapToKB_insertRaw {K : Type} [BEq K] [Hashable K]
    (m : Online.FastMap K) (k : K) (v : Int) :
    nkFastMapToKB (m.insertRaw k v) = (nkFastMapToKB m).insertRaw k v := by
  unfold nkFastMapToKB Online.FastMap.insertRaw FastMap.insertRaw
  dsimp only
  rw [nk_probeSlotAux_eq]
  cases m.keys.getD _ none <;> rfl

/-- Exact hash-independent specification of `Online.buildSortedMap`. -/
theorem nk_buildSortedMap_spec {K : Type} [BEq K] [LawfulBEq K] [Hashable K] [Inhabited K]
    {keys : Array K} {vals : Array Int} {m : Online.FastMap K}
    (h : Online.buildSortedMap keys vals = some m) :
    keys.size = vals.size ∧ keys.size < 2 ^ 65 ∧
      ∀ k : K, m.getOpt k = assocLookup keys vals k := by
  unfold Online.buildSortedMap at h
  by_cases hbad : (keys.size != vals.size || !decide (keys.size < 2 ^ 65)) = true
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hbad hn)] at h; cases h
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hbad)] at h
    injection h with hm
    have hsz : keys.size = vals.size := by
      cases heq : keys.size == vals.size <;> simp_all
    have hcap : keys.size < 2 ^ 65 := by
      by_contra hc
      have : decide (keys.size < 2 ^ 65) = false := decide_eq_false hc
      simp_all
    refine ⟨hsz, hcap, fun k => ?_⟩
    have hKB : buildSortedMap keys vals = some (nkFastMapToKB m) := by
      unfold buildSortedMap
      have hne : ¬((keys.size != vals.size) = true) := by simp [hsz]
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp hne), ← hm]
      have hfold : ∀ (l : List Nat) (acc : Online.FastMap K),
          nkFastMapToKB (l.foldl (fun acc i => acc.insertRaw (keys.getD i default) (vals.getD i 0)) acc) =
          l.foldl (fun acc i => acc.insertRaw (keys.getD i default) (vals.getD i 0)) (nkFastMapToKB acc) := by
        intro l
        induction l with
        | nil => intro acc; rfl
        | cons i rest ih =>
          intro acc
          simp only [List.foldl_cons, ih, nkFastMapToKB_insertRaw]
      rw [hfold, nkFastMapToKB_empty]
    rw [← nkFastMapToKB_getOpt]
    exact kb_buildSortedMap_getOpt_eq hcap hKB k

/-- Hash-independent transport between `NKO.buildSortedMap` and `KB.buildSortedMap`
along ANY injective map `f: α → β` (never unfolds `hash`). -/
theorem buildSortedMap_transport
    {α β : Type} [BEq α] [LawfulBEq α] [Hashable α] [Inhabited α]
    [BEq β] [LawfulBEq β] [Hashable β] [Inhabited β]
    {f : α → β} (hf : Function.Injective f)
    {keys : Array α} {vals : Array Int} {mNK : Online.FastMap α}
    (hNK : Online.buildSortedMap keys vals = some mNK) :
    ∃ mKB : FastMap β,
      buildSortedMap (keys.map f) vals = some mKB ∧
      keys.size = vals.size ∧ keys.size < 2 ^ 65 ∧
      ∀ k : α, mKB.getOpt (f k) = mNK.getOpt k := by
  obtain ⟨hsz, hcap, hspec⟩ := nk_buildSortedMap_spec hNK
  have hne : ¬(((keys.map f).size != vals.size) = true) := by simp [hsz]
  cases hKB : buildSortedMap (keys.map f) vals with
  | none =>
    unfold buildSortedMap at hKB
    rw [ite_eq_right_iff.mpr (fun hp => absurd hp hne)] at hKB; cases hKB
  | some mKB =>
    refine ⟨mKB, rfl, hsz, hcap, fun k => ?_⟩
    rw [kb_buildSortedMap_getOpt_eq (by simpa using hcap) hKB (f k),
        assocLookup_map_eq hf, hspec k]

/-! ### `Except String` `forIn` Loop Invariants (`List`, `Array`, `Std.Legacy.Range`) -/

/-- General invariant lemma for `forIn` over a `List` in `Except String`. -/
theorem forIn_list_except_ok {α σ : Type} {l : List α} {s0 s1 : σ}
    {f : α → σ → Except String (ForInStep σ)}
    (P : List α → σ → Prop)
    (hinit : P [] s0)
    (hstep : ∀ (pref : List α) (x : α) (rest : List α) (s : σ),
      l = pref ++ x :: rest → P pref s →
      match f x s with
      | .error _ => True
      | .ok (.yield s') => P (pref ++ [x]) s'
      | .ok (.done s') => P l s')
    (hok : forIn l s0 f = .ok s1) :
    P l s1 := by
  have aux : ∀ (pref suf : List α) (s : σ),
      l = pref ++ suf → P pref s →
      forIn suf s f = .ok s1 → P l s1 := by
    intro pref suf
    induction suf generalizing pref with
    | nil =>
      intro s heq hp h
      simp only [List.append_nil] at heq
      subst heq
      have hs : s = s1 := by
        simpa [forIn, List.forIn_nil, Pure.pure, Except.pure] using h
      subst hs; exact hp
    | cons x rest ih =>
      intro s heq hp h
      have hcons : forIn (x :: rest) s f =
          (match f x s with
           | .error e => .error e
           | .ok (.done s') => .ok s'
           | .ok (.yield s') => forIn rest s' f) := by
        rw [List.forIn_cons]
        cases f x s with
        | error _ => rfl
        | ok st => cases st <;> rfl
      rw [hcons] at h
      have hs := hstep pref x rest s heq hp
      cases hfx : f x s with
      | error e => rw [hfx] at h; cases h
      | ok st =>
        rw [hfx] at h hs
        cases st with
        | done s' => cases h; exact hs
        | yield s' =>
          exact ih (pref ++ [x]) s' (by simpa [List.append_assoc] using heq) hs h
  exact aux [] l s0 rfl hinit hok

/-- Stateless (`yield`-only) elementwise extraction from `forIn` over a `List`
in `Except String`. -/
theorem forIn_list_except_forall {α σ : Type} {l : List α} {s0 s1 : σ}
    {f : α → σ → Except String (ForInStep σ)}
    {I : σ → Prop} {Q : α → Prop}
    (hinit : I s0)
    (hstep : ∀ x ∈ l, ∀ s : σ, I s →
      match f x s with
      | .error _ => True
      | .ok (.yield s') => I s' ∧ Q x
      | .ok (.done _) => False)
    (hok : forIn l s0 f = .ok s1) :
    I s1 ∧ ∀ x ∈ l, Q x := by
  exact forIn_list_except_ok (l := l) (s0 := s0) (s1 := s1) (f := f)
    (fun pref s => I s ∧ ∀ x ∈ pref, Q x)
    ⟨hinit, fun _ h => by cases h⟩
    (fun pref x rest s heq ⟨hI, hQ⟩ => by
      have hx : x ∈ l := by rw [heq]; simp
      have hs := hstep x hx s hI
      cases hfx : f x s with
      | error _ => trivial
      | ok st =>
        rw [hfx] at hs
        cases st with
        | done _ => exact False.elim hs
        | yield s' =>
          refine ⟨hs.1, fun y hy => ?_⟩
          rcases List.mem_append.mp hy with h1 | h2
          · exact hQ y h1
          · simp only [List.mem_singleton] at h2; subst h2; exact hs.2)
    hok

/-- `Array` specialization of `forIn_list_except_forall`. -/
theorem forIn_array_except_forall {α σ : Type} {xs : Array α} {s0 s1 : σ}
    {f : α → σ → Except String (ForInStep σ)}
    {I : σ → Prop} {Q : α → Prop}
    (hinit : I s0)
    (hstep : ∀ x ∈ xs.toList, ∀ s : σ, I s →
      match f x s with
      | .error _ => True
      | .ok (.yield s') => I s' ∧ Q x
      | .ok (.done _) => False)
    (hok : forIn xs s0 f = .ok s1) :
    I s1 ∧ ∀ x ∈ xs.toList, Q x := by
  rw [← Array.forIn_toList] at hok
  exact forIn_list_except_forall hinit hstep hok

/-- `Std.Legacy.Range` (`[lo:hi]`) specialization of `forIn_list_except_forall`. -/
theorem forIn_range_except_forall {lo hi : Nat} {σ : Type} {s0 s1 : σ}
    {f : Nat → σ → Except String (ForInStep σ)}
    {I : σ → Prop} {Q : Nat → Prop}
    (hinit : I s0)
    (hstep : ∀ i : Nat, lo ≤ i → i < hi → ∀ s : σ, I s →
      match f i s with
      | .error _ => True
      | .ok (.yield s') => I s' ∧ Q i
      | .ok (.done _) => False)
    (hok : forIn [lo:hi] s0 f = .ok s1) :
    I s1 ∧ ∀ i : Nat, lo ≤ i → i < hi → Q i := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hok
  have hres := forIn_list_except_forall (I := I) (Q := Q) hinit
    (fun i hiMem s hI => by
      have hbounds : lo ≤ i ∧ i < hi := by
        simp only [Std.Legacy.Range.size, List.mem_range'] at hiMem
        rcases hiMem with ⟨k, hk, rfl⟩
        omega
      exact hstep i hbounds.1 hbounds.2 s hI)
    hok
  refine ⟨hres.1, fun i hlo hhi => hres.2 i ?_⟩
  simp only [Std.Legacy.Range.size, List.mem_range']
  exact ⟨i - lo, by omega, by omega⟩

/-- `0`-based `[0:hi]` specialization of `forIn_range_except_forall`. -/
theorem forIn_range0_except_forall {hi : Nat} {σ : Type} {s0 s1 : σ}
    {f : Nat → σ → Except String (ForInStep σ)}
    {I : σ → Prop} {Q : Nat → Prop}
    (hinit : I s0)
    (hstep : ∀ i : Nat, i < hi → ∀ s : σ, I s →
      match f i s with
      | .error _ => True
      | .ok (.yield s') => I s' ∧ Q i
      | .ok (.done _) => False)
    (hok : forIn [0:hi] s0 f = .ok s1) :
    I s1 ∧ ∀ i : Nat, i < hi → Q i := by
  have h := forIn_range_except_forall (I := I) (Q := Q) hinit (fun i _ hi' s hI => hstep i hi' s hI) hok
  exact ⟨h.1, fun i hi' => h.2 i (Nat.zero_le _) hi'⟩

/-- Exact accumulator-tracking lemma for `for i in [0:n] do` in `Except String`
carrying `(arr: Array α, aux: ρ)` and pushing `g i` into `arr` on every step. -/
theorem forIn_range_zero_push_aux_except {α ρ : Type} {n : Nat}
    {f : Nat → Array α × ρ → Except String (ForInStep (Array α × ρ))}
    {g : Nat → α} {P : Nat → Prop} {init out : Array α × ρ}
    (hinit : init.1.size = 0)
    (hstep : ∀ i : Nat, i < n → ∀ st : Array α × ρ, st.1.size = i →
      match f i st with
      | .error _ => True
      | .ok (.yield st') => st'.1 = st.1.push (g i) ∧ P i
      | .ok (.done _) => False)
    (hok : forIn [0:n] init f = .ok out) :
    out.1 = Array.ofFn (fun i : Fin n => g i.val) ∧ ∀ i < n, P i := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hok
  have hrange : List.range' ([0:n] : Std.Legacy.Range).start
      ([0:n] : Std.Legacy.Range).size ([0:n] : Std.Legacy.Range).step = List.range n := by
    simp [Std.Legacy.Range.size, List.range'_eq_map_range]
  rw [hrange] at hok
  have hP := forIn_list_except_ok (l := List.range n) (s0 := init) (s1 := out) (f := f)
    (fun pref st =>
      ∃ hsz : st.1.size = pref.length,
        (∀ k (hk : k < pref.length), st.1[k]'(by omega) = g k) ∧
        (∀ k ∈ pref, P k))
    ⟨by simpa using hinit, (fun k hk => by cases hk), (fun _ h => by cases h)⟩
    (fun pref x rest st heq ⟨hsz, hget, hPs⟩ => by
      have hx : x = pref.length ∧ pref.length < n := by
        have hlen := congrArg List.length heq
        simp only [List.length_range, List.length_append, List.length_cons] at hlen
        have hltN : pref.length < n := by omega
        have hix : (List.range n)[pref.length]'(by simp [hltN]) = x := by
          simp [heq]
        rw [List.getElem_range] at hix
        exact ⟨hix.symm, hltN⟩
      have hst := hstep x (by omega) st (by omega)
      cases hfx : f x st with
      | error _ => trivial
      | ok s =>
        rw [hfx] at hst
        cases s with
        | done _ => exact False.elim hst
        | yield st' =>
          rcases hst with ⟨hpush, hPx⟩
          refine ⟨by rw [hpush]; simp [hsz], ?_, ?_⟩
          · intro k hk
            simp only [List.length_append, List.length_singleton] at hk
            by_cases hlt : k < pref.length
            · have hkSt : k < st.1.size := by omega
              have h1 : st'.1[k]'(by rw [hpush]; simp; omega) = st.1[k]'hkSt := by
                simp only [hpush, Array.getElem_push_lt hkSt]
              rw [h1]
              exact hget k hlt
            · have hkeq : k = pref.length := by omega
              subst hkeq
              have h1 : st'.1[pref.length]'(by rw [hpush]; simp; omega) = g x := by
                simp only [hpush, ← hsz, Array.getElem_push_eq]
              rw [h1, hx.1]
          · intro k hk
            rcases List.mem_append.mp hk with h1 | h2
            · exact hPs k h1
            · simp only [List.mem_singleton] at h2; subst h2; exact hPx)
    hok
  rcases hP with ⟨hsz, hget, hPs⟩
  refine ⟨?_, fun i hi => hPs i (List.mem_range.mpr hi)⟩
  apply Array.ext
  · simp [hsz]
  · intro k hk1 hk2
    have hkn : k < n := by simpa using hk2
    have h1 := hget k (by simpa using hkn)
    simpa [Array.getElem_ofFn] using h1

/-! ## Section 3: `LawfulBEq` Instances, Data Conversions & Decoder Parity -/

local instance : LawfulBEq Online.VKey where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp [BEq.beq, Online.instBEqVKey.beq] at h
    simp [h]
  rfl {a} := by
    cases a
    simp [BEq.beq, Online.instBEqVKey.beq]

local instance : LawfulBEq Online.EAtom where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;>
      simp [BEq.beq, Online.instBEqEAtom.beq] at h
    · exact congrArg _ h
    · exact congrArg _ h
    · exact congrArg _ (eq_of_beq (α := Online.VKey) h)
  rfl {a} := by
    cases a <;> simp [BEq.beq, Online.instBEqEAtom.beq]
    exact beq_self_eq_true (α := Online.VKey) _

local instance : LawfulBEq Online.EKey where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp only [BEq.beq, Online.instBEqEKey.beq, Bool.and_eq_true] at h
    rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
    have e0 := of_decide_eq_true h0
    have e1 := eq_of_beq (α := Option Online.EAtom) h1
    have e2 := eq_of_beq (α := Option Online.EAtom) h2
    have e3 := eq_of_beq (α := Option Online.EAtom) h3
    have e4 := eq_of_beq (α := Option Online.EAtom) h4
    have e5 := eq_of_beq (α := Option Online.EAtom) h5
    simp [e0, e1, e2, e3, e4, e5]
  rfl {a} := by
    cases a
    simp only [BEq.beq, Online.instBEqEKey.beq, Bool.and_eq_true]
    exact ⟨decide_eq_true trivial,
      beq_self_eq_true (α := Option Online.EAtom) _,
      beq_self_eq_true (α := Option Online.EAtom) _,
      beq_self_eq_true (α := Option Online.EAtom) _,
      beq_self_eq_true (α := Option Online.EAtom) _,
      beq_self_eq_true (α := Option Online.EAtom) _⟩

local instance : LawfulBEq Online.FCorner where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp only [BEq.beq, Online.instBEqFCorner.beq, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2, h3⟩
    have hv := eq_of_beq (α := Online.VKey) h1
    have h2' := eq_of_beq (α := Option Online.EKey) h2
    have h3' := of_decide_eq_true h3
    simp [hv, h2', h3']
  rfl {a} := by
    cases a
    simp only [BEq.beq, Online.instBEqFCorner.beq, Bool.and_eq_true]
    exact ⟨beq_self_eq_true (α := Online.VKey) _,
      beq_self_eq_true (α := Option Online.EKey) _,
      decide_eq_true trivial⟩

local instance : LawfulBEq Online.FKey where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp only [BEq.beq, Online.instBEqFKey.beq, Bool.and_eq_true] at h
    rcases h with ⟨h0, h1, h2, h3⟩
    have h0' := of_decide_eq_true h0
    have hc0 := eq_of_beq (α := Online.FCorner) h1
    have hc1 := eq_of_beq (α := Online.FCorner) h2
    have hc2 := eq_of_beq (α := Online.FCorner) h3
    simp [h0', hc0, hc1, hc2]
  rfl {a} := by
    cases a
    simp only [BEq.beq, Online.instBEqFKey.beq, Bool.and_eq_true]
    exact ⟨decide_eq_true trivial,
      beq_self_eq_true (α := Online.FCorner) _,
      beq_self_eq_true (α := Online.FCorner) _,
      beq_self_eq_true (α := Online.FCorner) _⟩

local instance : LawfulBEq Online.BBase where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp only [BEq.beq, Online.instBEqBBase.beq, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2, h3, h4, h5⟩
    have hou := eq_of_beq (α := Online.VKey) h1
    have hov := eq_of_beq (α := Online.VKey) h2
    have hek := eq_of_beq (α := Online.EKey) h3
    have h4' := of_decide_eq_true h4
    have h5' := of_decide_eq_true h5
    simp [hou, hov, hek, h4', h5']
  rfl {a} := by
    cases a
    simp only [BEq.beq, Online.instBEqBBase.beq, Bool.and_eq_true]
    exact ⟨beq_self_eq_true (α := Online.VKey) _,
      beq_self_eq_true (α := Online.VKey) _,
      beq_self_eq_true (α := Online.EKey) _,
      decide_eq_true trivial, decide_eq_true trivial⟩

local instance : LawfulBEq Online.BSpec where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp only [BEq.beq, Online.instBEqBSpec.beq, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2, h3, h4⟩
    have hbs := eq_of_beq (α := Online.BBase) h1
    have h2' := of_decide_eq_true h2
    have h3' := of_decide_eq_true h3
    have h4' := of_decide_eq_true h4
    simp [hbs, h2', h3', h4']
  rfl {a} := by
    cases a
    simp only [BEq.beq, Online.instBEqBSpec.beq, Bool.and_eq_true]
    exact ⟨beq_self_eq_true (α := Online.BBase) _,
      decide_eq_true trivial, decide_eq_true trivial, decide_eq_true trivial⟩

local instance : LawfulBEq Online.DPState where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp [BEq.beq, Online.instBEqDPState.beq] at h
    simp [h]
  rfl {a} := by
    cases a
    simp [BEq.beq, Online.instBEqDPState.beq]

local instance : LawfulBEq Online.K2FaceKey where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp [BEq.beq, Online.instBEqK2FaceKey.beq] at h
    simp [h]
  rfl {a} := by
    cases a
    simp [BEq.beq, Online.instBEqK2FaceKey.beq]

local instance : LawfulBEq Online.K2PadKey where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp [BEq.beq, Online.instBEqK2PadKey.beq] at h
    simp [h]
  rfl {a} := by
    cases a
    simp [BEq.beq, Online.instBEqK2PadKey.beq]

local instance : LawfulBEq Online.K2BndKey where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp [BEq.beq, Online.instBEqK2BndKey.beq] at h
    simp [h]
  rfl {a} := by
    cases a
    simp [BEq.beq, Online.instBEqK2BndKey.beq]

def toKBVKey (x : Online.VKey) : VKey :=
  ⟨x.tag, x.arity, x.a0, x.a1⟩

theorem toKBVKey_inj : Function.Injective toKBVKey := by
  intro a b h; cases a; cases b; cases h; rfl

def toKBEAtom : Online.EAtom → EAtom
  | .int v => .int v
  | .tag t => .tag t
  | .vtx v => .vtx (toKBVKey v)

theorem toKBEAtom_inj : Function.Injective toKBEAtom := by
  intro a b h
  cases a <;> cases b <;> unfold toKBEAtom at h <;> try cases h
  · rfl
  · rfl
  · rename_i v1 v2
    have hv : toKBVKey v1 = toKBVKey v2 := by simpa using h
    exact congrArg _ (toKBVKey_inj hv)

def toKBEKey (x : Online.EKey) : EKey :=
  ⟨x.tag, x.a0.map toKBEAtom, x.a1.map toKBEAtom, x.a2.map toKBEAtom,
   x.a3.map toKBEAtom, x.a4.map toKBEAtom⟩

theorem toKBEKey_inj : Function.Injective toKBEKey := by
  intro a b h
  cases a; cases b
  unfold toKBEKey at h
  simp only [EKey.mk.injEq] at h
  have hi := Option.map_injective toKBEAtom_inj
  simp [h.1, hi h.2.1, hi h.2.2.1, hi h.2.2.2.1, hi h.2.2.2.2.1, hi h.2.2.2.2.2]

def toKBFCorner (x : Online.FCorner) : FCorner :=
  ⟨toKBVKey x.v, x.e.map toKBEKey, x.sgn⟩

theorem toKBFCorner_inj : Function.Injective toKBFCorner := by
  intro a b h
  cases a; cases b
  unfold toKBFCorner at h
  simp only [FCorner.mk.injEq] at h
  simp [toKBVKey_inj h.1, Option.map_injective toKBEKey_inj h.2.1, h.2.2]

def toKBFKey (x : Online.FKey) : FKey :=
  ⟨x.tag, toKBFCorner x.c0, toKBFCorner x.c1, toKBFCorner x.c2⟩

theorem toKBFKey_inj : Function.Injective toKBFKey := by
  intro a b h
  cases a; cases b
  unfold toKBFKey at h
  simp only [FKey.mk.injEq] at h
  simp [h.1, toKBFCorner_inj h.2.1, toKBFCorner_inj h.2.2.1, toKBFCorner_inj h.2.2.2]

def toKBBBase (x : Online.BBase) : BBase :=
  ⟨toKBVKey x.ou, toKBVKey x.ov, toKBEKey x.ek, x.hasLeaf, x.isLeaf⟩

theorem toKBBBase_inj : Function.Injective toKBBBase := by
  intro a b h
  cases a; cases b
  unfold toKBBBase at h
  simp only [BBase.mk.injEq] at h
  simp [toKBVKey_inj h.1, toKBVKey_inj h.2.1, toKBEKey_inj h.2.2.1, h.2.2.2.1, h.2.2.2.2]

def toKBBSpec (x : Online.BSpec) : BSpec :=
  ⟨toKBBBase x.bs, x.ck, x.ci, x.cj⟩

theorem toKBBSpec_inj : Function.Injective toKBBSpec := by
  intro a b h
  cases a; cases b
  unfold toKBBSpec at h
  simp only [BSpec.mk.injEq] at h
  simp [toKBBBase_inj h.1, h.2.1, h.2.2.1, h.2.2.2]

def toKBDPState (x : Online.DPState) : DPState :=
  ⟨x.isLp, x.xb, x.g, x.gL, x.gR⟩

theorem toKBDPState_inj : Function.Injective toKBDPState := by
  intro a b h; cases a; cases b; cases h; rfl

def toKBQBKey (x : Online.DPState × Online.VKey × Nat) :
    DPState × VKey × Nat :=
  (toKBDPState x.1, toKBVKey x.2.1, x.2.2)
def toKBFaceKey (x : Online.K2FaceKey) : K2FaceKey :=
  ⟨x.den, x.p0, x.l0, x.m0, x.p1, x.l1, x.m1, x.p2, x.l2, x.m2⟩

theorem toKBFaceKey_inj : Function.Injective toKBFaceKey := by
  intro a b h; cases a; cases b; cases h; rfl

def toKBPadKey (x : Online.K2PadKey) : K2PadKey :=
  ⟨x.den, x.p0, x.p1, x.p2, x.lx0, x.lx1, x.lx2, x.le0, x.le1, x.le2⟩

theorem toKBPadKey_inj : Function.Injective toKBPadKey := by
  intro a b h; cases a; cases b; cases h; rfl

def toKBBndKey (x : Online.K2BndKey) : K2BndKey :=
  ⟨x.uNum, x.uDen, x.den, x.flag, x.L, x.pi, x.pj, x.lx, x.le,
   x.p1i, x.p1j, x.p2i, x.p2j, x.wi, x.wj⟩

theorem toKBBndKey_inj : Function.Injective toKBBndKey := by
  intro a b h; cases a; cases b; cases h; rfl

def toKBDonorSpec (x : Online.K4DonorSpec) : K4DonorSpec :=
  { ptMode := x.ptMode, B := x.B, K := x.K, d := x.d, e1 := x.e1, a := x.a, e2 := x.e2,
    gMax := x.gMax, gLpMax := x.gLpMax, s1gMax := x.s1gMax, degCap := x.degCap,
    fHi := x.fHi, degDMin := x.degDMin, degDMax := x.degDMax, maxD4 := x.maxD4,
    twoD4AdjGe8 := x.twoD4AdjGe8, maxC2 := x.maxC2, maxMp := x.maxMp,
    etp := x.etp, ees := x.ees, e2tp := x.e2tp, e2es := x.e2es,
    useIc := x.useIc, kOff := x.kOff, icLe := x.icLe, ooCutSep := x.ooCutSep,
    no00 := x.no00, mTauMode := x.mTauMode, gThrPrice := x.gThrPrice,
    factoredC6 := x.factoredC6, allowS1 := x.allowS1, L := x.L, cp := x.cp,
    pArr := x.pArr, lxArr := x.lxArr, leArr := x.leArr, p1Arr := x.p1Arr, p2Arr := x.p2Arr }

def toKBRawSlice (x : Online.K4RawSlice) : K4RawSlice :=
  { pid := x.pid, B := x.B, K := x.K, d := x.d, e1 := x.e1, a := x.a, e2 := x.e2,
    gMax := x.gMax, gLpMax := x.gLpMax, s1gMax := x.s1gMax, degCap := x.degCap,
    degDMin := x.degDMin, degDMax := x.degDMax, maxD4 := x.maxD4,
    twoD4AdjGe8 := x.twoD4AdjGe8, reg := x.reg, allowS1 := x.allowS1, sMin := x.sMin,
    exactS := x.exactS, maxC2 := x.maxC2, maxMp := x.maxMp, exactC2 := x.exactC2,
    fLo := x.fLo, fHi := x.fHi, brGuard := x.brGuard, useN3 := x.useN3,
    etp := x.etp, ees := x.ees, e2tp := x.e2tp, e2es := x.e2es,
    useIc := x.useIc, kOff := x.kOff, icLe := x.icLe, ooCutSep := x.ooCutSep,
    no00 := x.no00, mTauMode := x.mTauMode, gThrPrice := x.gThrPrice,
    factoredC6 := x.factoredC6, A := x.A, Bp := x.Bp, Cs := x.Cs, Fd := x.Fd, Dd := x.Dd,
    dCoreArr := x.dCoreArr, M := x.M, mAlphaArr := x.mAlphaArr, Leaf := x.Leaf,
    Me2 := x.Me2, M2 := x.M2, lamEar := x.lamEar, lamG := x.lamG,
    mu2Lo := x.mu2Lo, mu2Hi := x.mu2Hi, mu3Lo := x.mu3Lo, mu3Hi := x.mu3Hi,
    nu := x.nu, X := x.X, Y := x.Y, Z := x.Z, exclCore := x.exclCore }

def toKBRawBundle (x : Online.K4RawBundle) : K4RawBundle :=
  { kind := x.kind, nTarget := x.nTarget, uNum := x.uNum, uDen := x.uDen,
    den := x.den, denF := x.denF,
    donors := x.donors.map toKBDonorSpec,
    slices := x.slices.map toKBRawSlice }

def toKBAutoParams (x : Online.AutoParams) : AutoParams :=
  { B := x.B, K := x.K, d := x.d, e1 := x.e1, a := x.a, e2 := x.e2,
    gMax := x.gMax, gLpMax := x.gLpMax, s1gMax := x.s1gMax, degCap := x.degCap,
    reg := x.reg, allowS1 := x.allowS1, fLo := x.fLo, fHi := x.fHi,
    degDMin := x.degDMin, degDMax := x.degDMax, maxD4 := x.maxD4,
    twoD4AdjGe8 := x.twoD4AdjGe8, maxC2 := x.maxC2, maxMp := x.maxMp,
    etp := x.etp, ees := x.ees, e2tp := x.e2tp, e2es := x.e2es,
    useIc := x.useIc, kOff := x.kOff, icLe := x.icLe, ooCutSep := x.ooCutSep,
    no00 := x.no00, mTauMode := x.mTauMode, gThrPrice := x.gThrPrice,
    factoredC6 := x.factoredC6, exclCore := x.exclCore, pruneD1 := x.pruneD1 }

def toKBCutPat (x : Online.CutPat) : CutPat :=
  ⟨x.pL, x.pR, x.nc1, x.nc2, x.specs⟩

def toKBICRow (x : Online.ICRow) : ICRow :=
  ⟨x.fv, x.gIdx, x.tVec, x.bVec, x.mVec, x.taus.map toKBVKey, x.dddFs.map toKBFKey⟩

def toKBEar1Shape (x : Online.Ear1Shape) : Ear1Shape :=
  ⟨toKBVKey x.svT, x.fsBase.map toKBFKey, x.bsBase.map toKBBBase, x.gbT, toKBEKey x.ekSS⟩

def toKBEar2Shape (x : Online.Ear2Shape) : Ear2Shape :=
  ⟨toKBVKey x.svT, toKBVKey x.svM, x.fsBase.map toKBFKey, x.bsBase.map toKBBBase,
   x.ga1, x.gb2, toKBEKey x.ekRoot⟩

def toKBHintTable (x : Online.K2HintTable) : K2HintTable :=
  ⟨x.shift, x.faceHints, x.padHints, x.bndHints⟩

def toKBPotSlice (x : VoronoiK4.K4PotSlice) : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K4PotSlice :=
  ⟨x.sid, x.nPB, x.nQ, x.nT, x.nBlk, x.gBits, x.sent, x.pi02, x.psiMnd⟩

def toFDPsiBlock (x : VoronoiK4.K4PsiBlock) : DiskCovering.N30.Lower.Energy.FlowDuality.K4PsiBlock :=
  ⟨x.nT, x.halfNeg, x.firstEdges, x.midEdges, x.lastEdges, x.matM, x.matFM, x.matD⟩

def toKBSliceCtx (c : Online.SliceCtx) (icLe : Bool) :
    SliceCtx :=
  { kind := c.kind, nTarget := c.nTarget, den := c.den, L := c.L,
    B := c.B, BFull := c.BFull, K := c.K, d := c.d, e1 := c.e1, a := c.a, e2 := c.e2,
    sMin := c.sMin, exactS := c.exactS, allowS1 := c.allowS1, maxC2 := c.maxC2,
    fLo := c.fLo, fHi := c.fHi, useN3 := c.useN3, useIc := c.useIc,
    kOff := c.kOff, icLe := icLe, no00 := c.no00, mTau := c.mTau,
    gThr := c.gThr, mOrig := c.mOrig, A := c.A, Bp := c.Bp, Cs := c.Cs,
    Fd := c.Fd, Dd := c.Dd, dCore := c.dCore, M := c.M, mAlpha := c.mAlpha,
    Leaf := c.Leaf, Me2 := c.Me2, M2 := c.M2, lamEar := c.lamEar, lamG := c.lamG,
    mu2Lo := c.mu2Lo, mu2Hi := c.mu2Hi, mu3Lo := c.mu3Lo, mu3Hi := c.mu3Hi,
    X := c.X, Y := c.Y, Z := c.Z, halfNeg := c.halfNeg, negInf := c.negInf,
    nPB := c.nPB, nQ := c.nQ, nT := c.nT, nP := c.nP, pairs := c.pairs }

/-! ### Exact Spec, Stream & Decoder Parity -/

theorem toFaceSpec_eq (k : Online.K2FaceKey) :
    toNKFaceSpec (toFaceSpec (toKBFaceKey k)) =
      Online.toFaceSpec k := by
  cases k; rfl

theorem toPadSpec_eq (k : Online.K2PadKey) (ccw : Bool) :
    toNKPadSpec (toPadSpec (toKBPadKey k) ccw) =
      Online.toPadSpec k ccw := by
  cases k; cases ccw <;> rfl

theorem toBoundarySpec_eq (k : Online.K2BndKey) :
    toNKBoundarySpec (toBoundarySpec (toKBBndKey k)) =
      Online.toBoundarySpec k := by
  cases k
  unfold toNKBoundarySpec toBoundarySpec
    Online.toBoundarySpec toKBBndKey
  split_ifs <;> rfl

private theorem fdivS_eq (a : Int) :
    VoronoiK2.fdivS a = DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos a S := by
  unfold VoronoiK2.fdivS DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos
  have hS : (S : Int) = Int.ofNat (2 ^ 64) := by decide
  rw [hS]
  by_cases ha : 0 ≤ a
  · simp only [ha, ↓reduceIte, Nat.shiftRight_eq_div_pow]
    have hnat : a = Int.ofNat a.toNat := (Int.toNat_of_nonneg ha).symm
    conv_rhs => rw [hnat]
    rfl
  · simp only [ha, ↓reduceIte, Nat.shiftRight_eq_div_pow]
    have hpos : 0 < -a := by omega
    have hnat : -a = Int.ofNat (-a).toNat := (Int.toNat_of_nonneg (by omega)).symm
    set m : Nat := (-a).toNat
    have hmPos : 0 < m := by omega
    have haEq : a = -(m : Int) := by omega
    rw [haEq]
    have hdiv : -(m : Int) / (Int.ofNat (2 ^ 64)) = -Int.ofNat ((m - 1) / 2 ^ 64 + 1) := by
      have h2 : (m - 1) = 2 ^ 64 * ((m - 1) / 2 ^ 64) + (m - 1) % 2 ^ 64 := (Nat.div_add_mod _ _).symm
      have h3 : (m - 1) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
      have h4 : (-(m : Int)) = (Int.ofNat (2 ^ 64)) * (-Int.ofNat ((m - 1) / 2 ^ 64 + 1)) +
          Int.ofNat (2 ^ 64 - 1 - (m - 1) % 2 ^ 64) := by
        have h2i : ((m - 1 : Nat) : Int) = (2 ^ 64 : Int) * (((m - 1) / 2 ^ 64 : Nat) : Int) +
            (((m - 1) % 2 ^ 64 : Nat) : Int) := by exact_mod_cast h2
        have h3i : (((m - 1) % 2 ^ 64 : Nat) : Int) < (2 ^ 64 : Int) := by exact_mod_cast h3
        have hsub : ((2 ^ 64 - 1 - (m - 1) % 2 ^ 64 : Nat) : Int) =
            (2 ^ 64 : Int) - 1 - (((m - 1) % 2 ^ 64 : Nat) : Int) := by omega
        have hm1 : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
        have hadd : (((m - 1) / 2 ^ 64 + 1 : Nat) : Int) = (((m - 1) / 2 ^ 64 : Nat) : Int) + 1 := by omega
        change -(m : Int) = (2 ^ 64 : Int) * -(((m - 1) / 2 ^ 64 + 1 : Nat) : Int) +
          ((2 ^ 64 - 1 - (m - 1) % 2 ^ 64 : Nat) : Int)
        linarith
      have h5 : 0 ≤ ((2 ^ 64 - 1 - (m - 1) % 2 ^ 64 : Nat) : Int) ∧
          ((2 ^ 64 - 1 - (m - 1) % 2 ^ 64 : Nat) : Int) < (2 ^ 64 : Int) := by
        have h3i : (m - 1) % 2 ^ 64 < 2 ^ 64 := h3
        omega
      have h6 := Int.mul_ediv_add_emod (-(m : Int)) (2 ^ 64 : Int)
      have h7 := Int.emod_nonneg (-(m : Int)) (by decide : (2 ^ 64 : Int) ≠ 0)
      have h8 := Int.emod_lt_of_pos (-(m : Int)) (by decide : (0 : Int) < (2 ^ 64 : Int))
      change -(m : Int) / (2 ^ 64 : Int) = -(((m - 1) / 2 ^ 64 + 1 : Nat) : Int)
      change -(m : Int) = (2 ^ 64 : Int) * -(((m - 1) / 2 ^ 64 + 1 : Nat) : Int) +
        ((2 ^ 64 - 1 - (m - 1) % 2 ^ 64 : Nat) : Int) at h4
      omega
    exact hdiv.symm

private theorem cdivS_eq (a : Int) :
    VoronoiK2.cdivS a = DiskCovering.N30.Lower.Exact.FixedInterval.cdivPos a S := by
  unfold VoronoiK2.cdivS DiskCovering.N30.Lower.Exact.FixedInterval.cdivPos
  rw [fdivS_eq]; rfl

theorem upperPiRat_eq (num den : Int) :
    VoronoiK2.upperPiRat num den = DiskCovering.N30.Lower.Energy.FlowDuality.upperPiRat num den := by
  unfold VoronoiK2.upperPiRat DiskCovering.N30.Lower.Energy.FlowDuality.upperPiRat
  have hof : (VoronoiK2.FixedIv.ofFrac num den).lo =
      (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofFrac num den).lo ∧
      (VoronoiK2.FixedIv.ofFrac num den).hi =
      (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofFrac num den).hi ∧
      (VoronoiK2.FixedIv.ofFrac num den).lo ≤
      (VoronoiK2.FixedIv.ofFrac num den).hi := by
    unfold VoronoiK2.FixedIv.ofFrac DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofFrac
      VoronoiK2.fdivPos VoronoiK2.cdivPos
      DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos DiskCovering.N30.Lower.Exact.FixedInterval.cdivPos
    split_ifs with h1 h2
    · refine ⟨rfl, rfl, ?_⟩
      have hS : (VoronoiK2.S : Int) = S := rfl
      rw [hS]
      have h1a := Int.ediv_mul_le (num * S) (by omega : den ≠ 0)
      have h2a := Int.ediv_mul_le (-(num * S)) (by omega : den ≠ 0)
      nlinarith
    · refine ⟨rfl, rfl, ?_⟩
      have hS : (VoronoiK2.S : Int) = S := rfl
      rw [hS]
      have h1a := Int.ediv_mul_le ((-num) * S) (by omega : -den ≠ 0)
      have h2a := Int.ediv_mul_le (-((-num) * S)) (by omega : -den ≠ 0)
      nlinarith
    · exact ⟨rfl, rfl, le_rfl⟩
  set a := VoronoiK2.FixedIv.ofFrac num den
  rcases hof with ⟨hlo, hhi, hle⟩
  unfold VoronoiK2.FixedIv.mul DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.mul
  dsimp only
  have hpiLo : VoronoiK2.FixedIv.pi.lo = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.pi.lo := rfl
  have hpiHi : VoronoiK2.FixedIv.pi.hi = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.pi.hi := rfl
  have hp0 : 0 ≤ VoronoiK2.FixedIv.pi.lo := by decide
  have hple : VoronoiK2.FixedIv.pi.lo ≤ VoronoiK2.FixedIv.pi.hi := by decide
  have hphi : 0 ≤ VoronoiK2.FixedIv.pi.hi := le_trans hp0 hple
  by_cases ha0 : 0 ≤ a.lo
  · simp only [ha0, ↓reduceIte, hphi, cdivS_eq, ← hlo, ← hhi, ← hpiLo, ← hpiHi]
    congr 1
    have h1 : a.lo * VoronoiK2.FixedIv.pi.lo ≤ a.hi * VoronoiK2.FixedIv.pi.hi := by nlinarith
    have h2 : a.lo * VoronoiK2.FixedIv.pi.hi ≤ a.hi * VoronoiK2.FixedIv.pi.hi := by nlinarith
    have h3 : a.hi * VoronoiK2.FixedIv.pi.lo ≤ a.hi * VoronoiK2.FixedIv.pi.hi := by nlinarith
    omega
  · by_cases hahi : a.hi ≤ 0
    · simp only [ha0, hahi, ↓reduceIte, hp0, cdivS_eq, ← hlo, ← hhi, ← hpiLo, ← hpiHi]
      congr 1
      have h1 : a.lo * VoronoiK2.FixedIv.pi.lo ≤ a.hi * VoronoiK2.FixedIv.pi.lo := by nlinarith
      have h2 : a.lo * VoronoiK2.FixedIv.pi.hi ≤ a.hi * VoronoiK2.FixedIv.pi.lo := by nlinarith
      have h3 : a.hi * VoronoiK2.FixedIv.pi.hi ≤ a.hi * VoronoiK2.FixedIv.pi.lo := by nlinarith
      omega
    · simp only [ha0, hahi, ↓reduceIte, hp0, cdivS_eq, ← hlo, ← hhi, ← hpiLo, ← hpiHi]
      congr 1
      have h1 : a.lo * VoronoiK2.FixedIv.pi.lo ≤ a.hi * VoronoiK2.FixedIv.pi.hi := by nlinarith
      have h2 : a.lo * VoronoiK2.FixedIv.pi.hi ≤ a.hi * VoronoiK2.FixedIv.pi.hi := by nlinarith
      have h3 : a.hi * VoronoiK2.FixedIv.pi.lo ≤ a.hi * VoronoiK2.FixedIv.pi.hi := by nlinarith
      omega
private theorem allIdxAux_eq (n : Nat) (f : Nat → Bool) (i : Nat) :
    IntStream.allIdxAux n i f = allIdxAux n i f := by
  unfold IntStream.allIdxAux allIdxAux
  by_cases h1 : i < n
  · simp only [h1, ↓reduceIte]
    by_cases h2 : f i = true
    · simp only [h2, ↓reduceIte]; exact allIdxAux_eq n f (i + 1)
    · have h2f : f i = false := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
termination_by n - i

theorem allIdx_eq (n : Nat) (f : Nat → Bool) :
    IntStream.allIdx n f = allIdx n f :=
  allIdxAux_eq n f 0

theorem readInt_eq (data : Array Int) (pos : Nat) :
    IntStream.readInt data pos = readInt data pos := rfl

theorem readNat_eq (data : Array Int) (pos : Nat) :
    IntStream.readNat data pos = readNat data pos := rfl

theorem readIntArray_eq (data : Array Int) (pos : Nat) :
    IntStream.readIntArray data pos = readIntArray data pos := by
  unfold IntStream.readIntArray IntStream.readArray
    readIntArray DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.readArray
  rw [readNat_eq]
  cases readNat data pos with
  | none => rfl
  | some p =>
    rcases p with ⟨n, p1⟩
    have haux : ∀ (rem pos0 : Nat) (acc : Array Int),
        IntStream.readArrayAux IntStream.readInt data rem pos0 acc =
          readArrayAux readInt data rem pos0 acc := by
      intro rem
      induction rem with
      | zero => intro _ _; rfl
      | succ r ih =>
        intro pos0 acc
        unfold IntStream.readArrayAux readArrayAux
        rw [readInt_eq]
        cases readInt data pos0 with
        | none => rfl
        | some pr => exact ih pr.2 (acc.push pr.1)
    exact haux n p1 _

theorem decodeK2HintTable_eq (data : Array Int) :
    (Online.decodeK2HintTable data).map toKBHintTable =
      decodeK2HintTable data := by
  unfold Online.decodeK2HintTable decodeK2HintTable
  simp only [readNat_eq, readIntArray_eq, Bind.bind, Option.bind]
  cases readNat data 0 with
  | none => rfl
  | some p0 =>
    rcases p0 with ⟨sh, pos0⟩
    dsimp only
    by_cases hsh : sh > 48
    · simp [hsh]
    · simp only [hsh, ↓reduceIte]
      cases readIntArray data pos0 with
      | none => rfl
      | some p1 =>
        dsimp only
        cases readIntArray data p1.2 with
        | none => rfl
        | some p2 =>
          dsimp only
          cases readIntArray data p2.2 with
          | none => rfl
          | some p3 =>
            dsimp only
            by_cases hne : (p3.2 != data.size) = true
            · simp only [hne, ↓reduceIte]; rfl
            · have hneF : (p3.2 != data.size) = false := Bool.eq_false_iff.mpr hne
              simp only [hneF, Bool.false_eq_true, ↓reduceIte]; rfl

theorem decodeK4Pot_eq (data : Array Int) :
    (VoronoiK4.decodeK4Pot data).map (Array.map toKBPotSlice) =
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4Pot data := by
  unfold VoronoiK4.decodeK4Pot DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4Pot
  rw [readNat_eq]
  cases readNat data 0 with
  | none => rfl
  | some p0 =>
    have haux : ∀ (rem pos : Nat) (out : Array VoronoiK4.K4PotSlice),
        (VoronoiK4.decodeK4PotAux data rem pos out).map (Array.map toKBPotSlice) =
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4PotAux data rem pos (out.map toKBPotSlice) := by
      intro rem
      induction rem with
      | zero =>
        intro pos out
        unfold VoronoiK4.decodeK4PotAux DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4PotAux
        by_cases heq : (pos == data.size) = true
        · simp [heq]
        · have heqF : (pos == data.size) = false := Bool.eq_false_iff.mpr heq
          simp [heqF]
      | succ r ih =>
        intro pos out
        unfold VoronoiK4.decodeK4PotAux DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4PotAux
        simp only [readNat_eq, readInt_eq]
        by_cases h1 : pos + 7 > data.size
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          cases readNat data pos with | none => rfl | some s0 =>
          cases readNat data (pos + 1) with | none => rfl | some s1 =>
          cases readNat data (pos + 2) with | none => rfl | some s2 =>
          cases readNat data (pos + 3) with | none => rfl | some s3 =>
          cases readNat data (pos + 4) with | none => rfl | some s4 =>
          cases readNat data (pos + 5) with | none => rfl | some s5 =>
          cases readInt data (pos + 6) with | none => rfl | some s6 =>
            by_cases h2 : s6.2 + s1.1 * 2 * s2.1 +
                (if s3.1 > 1 then s4.1 * s3.1 * (s3.1 - 1) else 0) > data.size
            · simp [h2]
            · simp only [h2, ↓reduceIte]
              have hp := ih (s6.2 + s1.1 * 2 * s2.1 +
                (if s3.1 > 1 then s4.1 * s3.1 * (s3.1 - 1) else 0))
                (out.push ⟨s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1,
                  data.extract s6.2 (s6.2 + s1.1 * 2 * s2.1),
                  data.extract (s6.2 + s1.1 * 2 * s2.1)
                    (s6.2 + s1.1 * 2 * s2.1 + (if s3.1 > 1 then s4.1 * s3.1 * (s3.1 - 1) else 0))⟩)
              rw [Array.map_push] at hp
              exact hp
    simpa using haux p0.1 p0.2 (Array.emptyWithCapacity p0.1)

def toKBJVal : Online.JVal → JVal
  | .num v => .num v
  | .arr xs => .arr (xs.attach.map fun ⟨x, _⟩ => toKBJVal x)

theorem toKBJVal_arr (xs : Array Online.JVal) :
    toKBJVal (.arr xs) = .arr (xs.map toKBJVal) := by
  unfold toKBJVal
  congr 1
  apply Array.ext
  · simp
  · intro i h1 h2; simp

private theorem parseJValFuel_eq (a : Array Int) (fuel : Nat) :
    (∀ pos, (Online.parseJValFuel a fuel pos).map
        (fun p => (toKBJVal p.1, p.2)) =
      parseJValFuel a fuel pos) ∧
    (∀ rem pos acc,
      (Online.parseJValFuel.parseJArrFuel a fuel rem pos acc).map
          (fun p => (toKBJVal p.1, p.2)) =
        parseJValFuel.parseJArrFuel a fuel rem pos (acc.map toKBJVal)) := by
  induction fuel with
  | zero =>
    constructor
    · intro pos; rfl
    · intro rem pos acc
      cases rem with
      | zero =>
        unfold Online.parseJValFuel.parseJArrFuel
          parseJValFuel.parseJArrFuel
        simp [toKBJVal_arr]
      | succ _ => rfl
  | succ f ih =>
    constructor
    · intro pos
      unfold Online.parseJValFuel parseJValFuel
      by_cases h1 : pos < a.size
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : (a[pos] == 0) = true
        · simp only [h2, ↓reduceIte]
          by_cases h3 : pos + 1 < a.size
          · simp [h3, toKBJVal]
          · simp [h3]
        · have h2f : (a[pos] == 0) = false := Bool.eq_false_iff.mpr h2
          simp only [h2f, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : a[pos] < 0
          · simp [h4]
          · simp only [h4, ↓reduceIte]
            simpa using ih.2 (a[pos] - 1).toNat (pos + 1)
              (Array.emptyWithCapacity (a[pos] - 1).toNat)
      · simp [h1]
    · intro rem
      induction rem with
      | zero =>
        intro pos acc
        unfold Online.parseJValFuel.parseJArrFuel
          parseJValFuel.parseJArrFuel
        simp [toKBJVal_arr]
      | succ r ihr =>
        intro pos acc
        unfold Online.parseJValFuel.parseJArrFuel
          parseJValFuel.parseJArrFuel
        dsimp only
        have h1 := ih.1 pos
        cases hp : Online.parseJValFuel a f pos with
        | none =>
          rw [hp] at h1; simp only [Option.map_none] at h1
          rw [← h1]; rfl
        | some pr =>
          rw [hp] at h1; simp only [Option.map_some] at h1
          rw [← h1]
          have h2 := ih.2 r pr.2 (acc.push pr.1)
          rw [Array.map_push] at h2
          exact h2

private theorem toKBJVal_num (v : Int) : toKBJVal (.num v) = .num v := by
  unfold toKBJVal; rfl

private theorem jAsInt_eq (jv : Online.JVal) :
    jAsInt (toKBJVal jv) = Online.jAsInt jv := by
  cases jv with | num _ => rw [toKBJVal_num]; rfl | arr xs => rw [toKBJVal_arr]; rfl

private theorem jAsNat_eq (jv : Online.JVal) :
    jAsNat (toKBJVal jv) = Online.jAsNat jv := by
  unfold jAsNat Online.jAsNat; rw [jAsInt_eq]; rfl

private theorem jAsArr_eq (jv : Online.JVal) :
    jAsArr (toKBJVal jv) =
      (Online.jAsArr jv).map (Array.map toKBJVal) := by
  cases jv with | num _ => rw [toKBJVal_num]; rfl | arr xs => rw [toKBJVal_arr]; rfl

private theorem array_mapM_map_eq {α β γ : Type} (f : α → β) (g : β → Option γ) (xs : Array α) :
    (xs.map f).mapM g = xs.mapM (fun x => g (f x)) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList, Array.toList_map]
  have aux : ∀ l : List α, (l.map f).mapM g = l.mapM (fun x => g (f x)) := by
    intro l; induction l with
    | nil => rfl
    | cons x rest ih => simp only [List.map_cons, List.mapM_cons, ih]
  rw [aux]

private theorem jAsIntArr_eq (jv : Online.JVal) :
    jAsIntArr (toKBJVal jv) = Online.jAsIntArr jv := by
  unfold jAsIntArr Online.jAsIntArr
  simp only [Bind.bind, Option.bind]
  rw [jAsArr_eq]
  cases Online.jAsArr jv with
  | none => rfl
  | some xs =>
    simp only [Option.map_some]
    rw [array_mapM_map_eq]
    congr 1; funext x; exact jAsInt_eq x

private theorem jAsNatArr_eq (jv : Online.JVal) :
    jAsNatArr (toKBJVal jv) = Online.jAsNatArr jv := by
  unfold jAsNatArr Online.jAsNatArr
  simp only [Bind.bind, Option.bind]
  rw [jAsArr_eq]
  cases Online.jAsArr jv with
  | none => rfl
  | some xs =>
    simp only [Option.map_some]
    rw [array_mapM_map_eq]
    congr 1; funext x; exact jAsNat_eq x

private theorem getBang_map_jval (xs : Array Online.JVal) (i : Nat) :
    (xs.map toKBJVal)[i]! = toKBJVal xs[i]! := by
  by_cases h : i < xs.size
  · simp [h]
  · have h1 : ¬ i < (xs.map toKBJVal).size := by simpa using h
    rw [getElem!_neg (c := xs) (i := i) h, getElem!_neg (c := xs.map toKBJVal) (i := i) h1]
    exact (toKBJVal_num 0).symm

private theorem decodeDonorSpec_eq (jv : Online.JVal) :
    decodeDonorSpec (toKBJVal jv) =
      (Online.decodeDonorSpec jv).map toKBDonorSpec := by
  unfold decodeDonorSpec Online.decodeDonorSpec
  simp only [Bind.bind, Option.bind]
  rw [jAsArr_eq]
  cases Online.jAsArr jv with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, Array.size_map]
    by_cases hlt : xs.size < 10
    · simp only [hlt, ↓reduceIte]; rfl
    · simp only [hlt, ↓reduceIte, getBang_map_jval, jAsNat_eq, jAsInt_eq, jAsIntArr_eq]
      cases Online.jAsNat xs[0]! with | none => rfl | some _ =>
      cases Online.jAsIntArr xs[1]! with | none => rfl | some ds =>
      by_cases hds : (ds.size != 30) = true
      · simp only [hds, ↓reduceIte]; rfl
      · have hdsF : (ds.size != 30) = false := Bool.eq_false_iff.mpr hds
        simp only [hdsF, Bool.false_eq_true, ↓reduceIte]
        cases Online.jAsInt xs[2]! with | none => rfl | some _ =>
        cases Online.jAsInt xs[3]! with | none => rfl | some _ =>
        cases Online.jAsIntArr xs[5]! with | none => rfl | some _ =>
        cases Online.jAsIntArr xs[6]! with | none => rfl | some _ =>
        cases Online.jAsIntArr xs[7]! with | none => rfl | some _ =>
        cases Online.jAsIntArr xs[8]! with | none => rfl | some _ =>
        cases Online.jAsIntArr xs[9]! with | none => rfl | some _ => rfl

private theorem option_map_bind_step {α β γ : Type} (o : Option α) (f : α → Option β) (g : β → γ) :
    Option.map g (o >>= f) = (o >>= fun a => Option.map g (f a)) := by
  cases o <;> rfl

private theorem option_bind_congr {α β : Type} {o1 o2 : Option α} {f1 f2 : α → Option β}
    (ho : o1 = o2) (hf : ∀ a, f1 a = f2 a) : (o1 >>= f1) = (o2 >>= f2) := by
  subst ho; cases o1 <;> [rfl; exact hf _]

private theorem decodeRawSlice_eq (kind : Nat) (jv : Online.JVal) :
    decodeRawSlice kind (toKBJVal jv) =
      (Online.decodeRawSlice kind jv).map toKBRawSlice := by
  unfold decodeRawSlice Online.decodeRawSlice
  rw [option_map_bind_step, jAsArr_eq]
  cases Online.jAsArr jv with
  | none => rfl
  | some xs =>
    change (if (xs.map toKBJVal).size < 39 then none else _) =
      Option.map toKBRawSlice (if xs.size < 39 then none else _)
    rw [Array.size_map]
    by_cases hlt : xs.size < 39
    · simp only [hlt, ↓reduceIte]; rfl
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt), ite_eq_right_iff.mpr (fun h => absurd h hlt)]
      by_cases h1 : (kind == 102) = true
      on_goal 1 =>
        rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_left_iff.mpr (fun h => absurd h1 h)]
        by_cases h2 : xs.size < 40
        · rw [ite_eq_left_iff.mpr (fun h => absurd h2 h), ite_eq_left_iff.mpr (fun h => absurd h2 h)]; rfl
        rw [ite_eq_right_iff.mpr (fun h => absurd h h2), ite_eq_right_iff.mpr (fun h => absurd h h2)]
        rw [option_map_bind_step, getBang_map_jval, jAsArr_eq]
        cases Online.jAsArr xs[39]!; · rfl
        rename_i ec
        change ((ec.map toKBJVal).mapM jAsNatArr >>= _) = Option.map toKBRawSlice (ec.mapM Online.jAsNatArr >>= _)
        rw [array_mapM_map_eq, option_map_bind_step]
        refine option_bind_congr (by congr 1; funext x; exact jAsNatArr_eq x) fun exclCore => ?_
      on_goal 2 =>
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h1)]
      all_goals (
        rw [option_map_bind_step, getBang_map_jval, jAsArr_eq]
        cases Online.jAsArr xs[38]!; · rfl
        rename_i fl
        change (if ((fl.map toKBJVal).size != 21) = true then none else _) =
          Option.map toKBRawSlice (if (fl.size != 21) = true then none else _)
        rw [Array.size_map]
        by_cases hfl : (fl.size != 21) = true
        · rw [ite_eq_left_iff.mpr (fun h => absurd hfl h), ite_eq_left_iff.mpr (fun h => absurd hfl h)]; rfl
        rw [ite_eq_right_iff.mpr (fun h => absurd h hfl), ite_eq_right_iff.mpr (fun h => absurd h hfl)]
        repeat (first | rfl | (rw [option_map_bind_step]; refine option_bind_congr (by rw [getBang_map_jval]; first | exact jAsIntArr_eq _ | exact jAsNat_eq _ | exact jAsInt_eq _) fun _ => ?_)))

private theorem array_mapM_option_map {α β γ : Type} (f : α → Option β) (g : β → γ)
    (xs : Array α) :
    xs.mapM (fun x => (f x).map g) = (xs.mapM f).map (Array.map g) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList]
  have aux : ∀ l : List α,
      l.mapM (fun x => (f x).map g) = (l.mapM f).map (List.map g) := by
    intro l
    induction l with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.mapM_cons]
      cases f x with
      | none => rfl
      | some y =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ih]
        cases rest.mapM f with
        | none => rfl
        | some ys => rfl
  rw [aux]
  cases xs.toList.mapM f with
  | none => rfl
  | some ys => simp

theorem decodeK4RawBundle_eq (data : Array Int) :
    (Online.decodeK4RawBundle data).map toKBRawBundle =
      decodeK4RawBundle data := by
  unfold Online.decodeK4RawBundle decodeK4RawBundle
  have hp := (parseJValFuel_eq data (data.size + 1)).1 0
  cases hparse : Online.parseJValFuel data (data.size + 1) 0 with
  | none =>
    rw [hparse] at hp; simp only [Option.map_none] at hp; rw [← hp]; rfl
  | some pr =>
    rw [hparse] at hp; simp only [Option.map_some] at hp; rw [← hp]
    simp only [Bind.bind, Option.bind]
    by_cases hpos : (pr.2 != data.size) = true
    · simp [hpos]
    · have hposF : (pr.2 != data.size) = false := Bool.eq_false_iff.mpr hpos
      simp only [hposF, Bool.false_eq_true, ↓reduceIte, jAsArr_eq]
      cases Online.jAsArr pr.1 with
      | none => rfl
      | some xs =>
        simp only [Option.map_some, Array.size_map]
        by_cases hsz : (xs.size != 8) = true
        · simp [hsz]
        · have hszF : (xs.size != 8) = false := Bool.eq_false_iff.mpr hsz
          simp only [hszF, Bool.false_eq_true, ↓reduceIte,
            getBang_map_jval, jAsNat_eq, jAsInt_eq, jAsArr_eq]
          cases Online.jAsNat xs[0]! with | none => rfl | some kind =>
          cases Online.jAsNat xs[1]! with | none => rfl | some nTarget =>
          cases Online.jAsInt xs[2]! with | none => rfl | some uNum =>
          cases Online.jAsInt xs[3]! with | none => rfl | some uDen =>
          cases Online.jAsInt xs[4]! with | none => rfl | some den =>
          cases Online.jAsInt xs[5]! with | none => rfl | some denF =>
          cases Online.jAsArr xs[6]! with | none => rfl | some ptsJ =>
          cases Online.jAsArr xs[7]! with | none => rfl | some slsJ =>
          simp only [Option.map_some]
          rw [array_mapM_map_eq, array_mapM_map_eq]
          have hd : ptsJ.mapM (fun x => decodeDonorSpec (toKBJVal x)) =
              (ptsJ.mapM Online.decodeDonorSpec).map
                (Array.map toKBDonorSpec) := by
            simpa [decodeDonorSpec_eq] using
              array_mapM_option_map Online.decodeDonorSpec toKBDonorSpec ptsJ
          have hs : slsJ.mapM (fun x => decodeRawSlice kind (toKBJVal x)) =
              (slsJ.mapM (Online.decodeRawSlice kind)).map
                (Array.map toKBRawSlice) := by
            simpa [decodeRawSlice_eq] using
              array_mapM_option_map (Online.decodeRawSlice kind)
                toKBRawSlice slsJ
          rw [hd, hs]
          cases ptsJ.mapM Online.decodeDonorSpec with
          | none => rfl
          | some donors =>
            cases slsJ.mapM (Online.decodeRawSlice kind) with
            | none => rfl
            | some slices => rfl

/-- Helper: `Array.mapM` succeeds implies size equality and pointwise success. -/
theorem array_mapM_some_opt {α β : Type} [Inhabited α] [Inhabited β]
    {f : α → Option β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = some ys) :
    ys.size = xs.size ∧ ∀ i < xs.size, f (xs.getD i default) = some (ys.getD i default) := by
  have hL : xs.toList.mapM f = some ys.toList := by
    rw [Array.mapM_eq_mapM_toList] at h
    cases hm : xs.toList.mapM f with
    | none => simp [hm] at h
    | some l =>
      simp only [hm, Option.map_eq_map, Option.map, Option.some.injEq] at h
      subst h; simp
  have hgo : ∀ (l : List α) (r : List β), l.mapM f = some r →
      r.length = l.length ∧ ∀ i < l.length, f (l.getD i default) = some (r.getD i default) := by
    intro l
    induction l with
    | nil =>
      intro r hr
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hr
      subst hr; exact ⟨rfl, fun _ h => by cases h⟩
    | cons a rest ih =>
      intro r hr
      simp only [List.mapM_cons, Option.bind_eq_bind] at hr
      cases hfa : f a with
      | none => simp [hfa] at hr
      | some b =>
        simp only [hfa, Option.bind] at hr
        cases hrest : rest.mapM f with
        | none => simp [hrest] at hr
        | some rs =>
          simp only [hrest, Option.pure_def, Option.some.injEq] at hr
          subst hr
          obtain ⟨hlen, hpt⟩ := ih rs hrest
          refine ⟨by simp [hlen], fun i hi => ?_⟩
          cases i with
          | zero => simpa using hfa
          | succ k => exact hpt k (by simpa using hi)
  obtain ⟨hlen, hpt⟩ := hgo xs.toList ys.toList hL
  have hszEq : ys.size = xs.size := by
    rw [← Array.length_toList, hlen, Array.length_toList]
  refine ⟨hszEq, fun i hi => ?_⟩
  have h1 := hpt i (by simpa using hi)
  have hx : xs.toList.getD i default = xs.getD i default := by
    rw [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?,
      List.getElem?_eq_getElem (by simpa using hi), Array.getElem?_eq_getElem hi]; rfl
  have hy : ys.toList.getD i default = ys.getD i default := by
    have hyi : i < ys.size := by rw [hszEq]; exact hi
    rw [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?,
      List.getElem?_eq_getElem (by simpa using hyi), Array.getElem?_eq_getElem hyi]; rfl
  rwa [hx, hy] at h1

/-- Automatic `exclCore = #[]` invariant for every slice decoded by `decodeK4RawBundle`
when `bun.kind ≠ 102`. -/
theorem decodeK4RawBundle_excl_non102 {data : Array Int}
    {bun : Online.K4RawBundle}
    (hdec : Online.decodeK4RawBundle data = some bun)
    (hne : bun.kind ≠ 102) :
    ∀ si < bun.slices.size, (bun.slices.getD si default).exclCore = #[] := by
  unfold Online.decodeK4RawBundle at hdec
  cases hparse : Online.parseJValFuel data (data.size + 1) 0 with
  | none => rw [hparse] at hdec; cases hdec
  | some pr =>
    rw [hparse] at hdec; simp only [Bind.bind, Option.bind] at hdec
    by_cases hpos : (pr.2 != data.size) = true
    · simp only [hpos, ↓reduceIte] at hdec; cases hdec
    · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hdec
      cases hxs : Online.jAsArr pr.1 with
      | none => rw [hxs] at hdec; cases hdec
      | some xs =>
        rw [hxs] at hdec; dsimp only at hdec
        by_cases hsz : (xs.size != 8) = true
        · simp only [hsz, ↓reduceIte] at hdec; cases hdec
        · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hdec
          cases h0 : Online.jAsNat xs[0]! with | none => rw [h0] at hdec; cases hdec | some kind =>
          cases h1 : Online.jAsNat xs[1]! with | none => rw [h0, h1] at hdec; cases hdec | some nTarget =>
          cases h2 : Online.jAsInt xs[2]! with | none => rw [h0, h1, h2] at hdec; cases hdec | some uNum =>
          cases h3 : Online.jAsInt xs[3]! with | none => rw [h0, h1, h2, h3] at hdec; cases hdec | some uDen =>
          cases h4 : Online.jAsInt xs[4]! with | none => rw [h0, h1, h2, h3, h4] at hdec; cases hdec | some den =>
          cases h5 : Online.jAsInt xs[5]! with | none => rw [h0, h1, h2, h3, h4, h5] at hdec; cases hdec | some denF =>
          cases h6 : Online.jAsArr xs[6]! with | none => rw [h0, h1, h2, h3, h4, h5, h6] at hdec; cases hdec | some ptsJ =>
          cases h7 : Online.jAsArr xs[7]! with | none => rw [h0, h1, h2, h3, h4, h5, h6, h7] at hdec; cases hdec | some slsJ =>
          rw [h0, h1, h2, h3, h4, h5, h6, h7] at hdec; dsimp only at hdec
          cases hdon : ptsJ.mapM Online.decodeDonorSpec with
          | none => rw [hdon] at hdec; cases hdec
          | some donors =>
            cases hsls : slsJ.mapM (Online.decodeRawSlice kind) with
            | none => rw [hdon, hsls] at hdec; cases hdec
            | some slices =>
              rw [hdon, hsls] at hdec; simp only [Option.some.injEq] at hdec
              subst hdec
              intro si hsi
              dsimp only at hsi hne
              have hpt := array_mapM_some_opt hsls
              have hsl := hpt.2 si (by omega)
              unfold Online.decodeRawSlice at hsl
              have hbindEx : ∀ {α β : Type} {o : Option α} {f : α → Option β} {y : β},
                  (o >>= f) = some y → ∃ x, f x = some y := by
                intro _ _ o f y h; cases o with | none => cases h | some x => exact ⟨x, h⟩
              obtain ⟨sxs, hsl⟩ := hbindEx hsl
              by_cases hlt39 : sxs.size < 39
              · simp only [hlt39, ↓reduceIte] at hsl; cases hsl
              · simp only [hlt39, ↓reduceIte] at hsl
                have hkF : (kind == 102) = false := beq_false_of_ne hne
                simp only [hkF, Bool.false_eq_true, ↓reduceIte] at hsl
                change (some #[] >>= _) = _ at hsl
                dsimp only [Bind.bind, Option.bind] at hsl
                obtain ⟨fl, hsl⟩ := hbindEx hsl
                by_cases hflSz : (fl.size != 21) = true
                · simp only [hflSz, ↓reduceIte] at hsl; cases hsl
                · simp only [hflSz, Bool.false_eq_true, ↓reduceIte] at hsl
                  repeat (
                    first
                    | (simp only [Option.some.injEq] at hsl; rw [← hsl])
                    | (obtain ⟨_, hsl⟩ := hbindEx hsl))

/-! ## Section 4: Shard K2-Hint Verification Soundness (`verifyShardK2Hints`) -/

/-- Exact `Online.verifyShardK2Hints` soundness:
constructs a certified `kbCache: K2VerifiedCache` agreeing
pointwise with `nkCache`, proves `nkCache.tamperDelta = 0`, and extracts
`sl.pid < bun.donors.size` for every slice of every bundle in `buns`. -/
theorem nk_verifyShardK2Hints_sound (hK2 : VoronoiK2FastSound)
    {buns : Array Online.K4RawBundle}
    {hints : Online.K2HintTable}
    {nkCache : Online.K2VerifiedCache}
    (hver : Online.verifyShardK2Hints buns hints = .ok nkCache) :
    ∃ kbCache : K2VerifiedCache,
      K2CacheVerified (nkK2Evaluator hK2) kbCache ∧
      nkCache.tamperDelta = 0 ∧
      (∀ k, kbCache.faceMap.getOpt (toKBFaceKey k) = nkCache.faceMap.getOpt k) ∧
      (∀ k, kbCache.padMap.getOpt (toKBPadKey k) = nkCache.padMap.getOpt k) ∧
      (∀ k, kbCache.bndMap.getOpt (toKBBndKey k) = nkCache.bndMap.getOpt k) ∧
      ∀ bi < buns.size, ∀ si < (buns.getD bi default).slices.size,
        ((buns.getD bi default).slices.getD si default).pid < (buns.getD bi default).donors.size := by
  unfold Online.verifyShardK2Hints at hver
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at hver
  by_cases hsh : hints.shift > 48
  · simp only [hsh, ↓reduceIte] at hver; cases hver
  · simp only [hsh, ↓reduceIte] at hver
    cases hcol : Online.collectShardK2Keys buns with
    | error e => rw [hcol] at hver; cases hver
    | ok keys =>
      rcases keys with ⟨fKeys, pKeys, bKeys⟩
      rw [hcol] at hver; dsimp only at hver
      have hpid : ∀ bi < buns.size, ∀ si < (buns.getD bi default).slices.size,
          ((buns.getD bi default).slices.getD si default).pid < (buns.getD bi default).donors.size := by
        unfold Online.collectShardK2Keys at hcol
        simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hcol
        split at hcol
        · cases hcol
        · rename_i sOut hfor
          have houter := forIn_array_except_forall
            (I := fun _ => True)
            (Q := fun (bun : Online.K4RawBundle) =>
              ∀ si < bun.slices.size, (bun.slices.getD si default).pid < bun.donors.size)
            trivial
            (fun bun _ s _ => by
              cases hdms : bun.donors.mapM Online.buildDonorMapsDiag with
              | error _ => trivial
              | ok dms =>
                have hdmsSz : dms.size = bun.donors.size := by
                  have aux : ∀ (l : List Online.K4DonorSpec)
                      (r : List Online.DonorMaps),
                      l.mapM Online.buildDonorMapsDiag = .ok r →
                      r.length = l.length := by
                    intro l; induction l with
                    | nil => intro r hr; cases hr; rfl
                    | cons x xs ih =>
                      intro r hr
                      simp only [List.mapM_cons, Bind.bind, Except.bind] at hr
                      cases h1 : Online.buildDonorMapsDiag x with
                      | error _ => rw [h1] at hr; cases hr
                      | ok y =>
                        rw [h1] at hr
                        cases h2 : xs.mapM Online.buildDonorMapsDiag with
                        | error _ => rw [h2] at hr; cases hr
                        | ok ys =>
                          rw [h2] at hr; cases hr; simp [ih ys h2]
                  rw [Array.mapM_eq_mapM_toList] at hdms
                  cases hm : bun.donors.toList.mapM Online.buildDonorMapsDiag with
                  | error _ => simp [hm] at hdms
                  | ok r =>
                    simp only [hm, Functor.map, Except.map, Except.ok.injEq] at hdms
                    subst hdms; simpa using aux bun.donors.toList r hm
                dsimp only
                split
                · trivial
                · rename_i s' h1
                  split at h1
                  · cases h1
                  · rename_i s'' hinner
                    refine ⟨trivial, ?_⟩
                    have hIn := forIn_array_except_forall
                      (I := fun _ => True)
                      (Q := fun (sl : Online.K4RawSlice) => sl.pid < bun.donors.size)
                      trivial
                      (fun sl _ s0 _ => by
                        by_cases hlt : sl.pid < dms.size
                        · simp only [hlt, ↓reduceDIte]
                          split
                          · trivial
                          · exact ⟨trivial, by omega⟩
                          · rename_i _ heq
                            split at heq
                            · cases heq
                            · split at heq <;> cases heq
                        · simp only [hlt, ↓reduceDIte, throw, throwThe, MonadExceptOf.throw])
                      hinner
                    intro si hsi
                    have hmem : bun.slices.getD si default ∈ bun.slices.toList := by
                      simp [Array.getD, hsi]
                    exact hIn.2 _ hmem
                · rename_i s' h1
                  split at h1 <;> cases h1)
            hfor
          intro bi hbi si hsi
          have hmem : buns.getD bi default ∈ buns.toList := by
            simp [Array.getD, hbi]
          exact houter.2 _ hmem si hsi
      by_cases hszBad : (fKeys.size != hints.faceHints.size || pKeys.size != hints.padHints.size ||
          bKeys.size != hints.bndHints.size) = true
      · simp only [hszBad, ↓reduceIte] at hver; cases hver
      · simp only [hszBad, Bool.false_eq_true, ↓reduceIte] at hver
        set sh := hints.shift
        set mult : Int := (1 : Int) <<< sh
        split at hver
        · cases hver
        · rename_i fPair hFLoop
          split at hver
          · cases hver
          · rename_i pPair hPLoop
            split at hver
            · cases hver
            · rename_i bPair hBLoop
              cases hmF : Online.buildSortedMap fKeys fPair.1 with
              | none => rw [hmF] at hver; cases hver
              | some faceMap =>
                cases hmP : Online.buildSortedMap pKeys pPair.1 with
                | none => rw [hmF, hmP] at hver; cases hver
                | some padMap =>
                  cases hmB : Online.buildSortedMap bKeys bPair.1 with
                  | none => rw [hmF, hmP, hmB] at hver; cases hver
                  | some bndMap =>
                    rw [hmF, hmP, hmB] at hver; dsimp only at hver
                    cases hver
                    have hgetD : ∀ {α : Type} (a : Array α) (i : Nat) (d : α) (h : i < a.size),
                        a.getD i d = a[i] := fun a i d h => by
                      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]; rfl
                    have hFL := forIn_range_zero_push_aux_except
                      (g := fun i => hints.faceHints[i]! * mult)
                      (P := fun i => i < fKeys.size →
                        (nkK2Evaluator hK2).evalFace
                          (toFaceSpec (toKBFaceKey (fKeys.getD i default)))
                          (hints.faceHints[i]! * mult) = true)
                      (by simp)
                      (fun i hi st _ => by
                        simp only [hi, ↓reduceDIte]
                        by_cases h1 : VoronoiK2.autoCheckFace
                            (Online.toFaceSpec fKeys[i])
                            (hints.faceHints[i]! * mult) 60 = true
                        · simp only [h1, ↓reduceIte]
                          refine ⟨trivial, fun _ => ?_⟩
                          rw [hgetD _ _ _ hi]
                          simp only [nkK2Evaluator, toFaceSpec_eq, h1, Bool.true_or]
                        · simp only [h1]
                          by_cases h2 : VoronoiK2.autoCheckFaceBudget
                              (Online.toFaceSpec fKeys[i])
                              (hints.faceHints[i]! * mult) 120 262144 = true
                          · simp only [h2, ↓reduceIte]
                            refine ⟨rfl, fun _ => ?_⟩
                            rw [hgetD _ _ _ hi]
                            simp only [nkK2Evaluator, toFaceSpec_eq, h2, Bool.or_true]
                          · simp only [h2]; trivial)
                      hFLoop
                    have hPL := forIn_range_zero_push_aux_except
                      (g := fun i => hints.padHints[i]! * mult)
                      (P := fun i => i < pKeys.size →
                        (nkK2Evaluator hK2).evalPad
                          (toPadSpec (toKBPadKey (pKeys.getD i default)) true)
                          (hints.padHints[i]! * mult) = true ∧
                        (nkK2Evaluator hK2).evalPad
                          (toPadSpec (toKBPadKey (pKeys.getD i default)) false)
                          (hints.padHints[i]! * mult) = true)
                      (by simp)
                      (fun i hi st _ => by
                        simp only [hi, ↓reduceDIte]
                        by_cases h1 : (VoronoiK2.autoCheckPad
                            (Online.toPadSpec pKeys[i] true)
                            (hints.padHints[i]! * mult) 60 &&
                          VoronoiK2.autoCheckPad
                            (Online.toPadSpec pKeys[i] false)
                            (hints.padHints[i]! * mult) 60) = true
                        · simp only [h1, ↓reduceIte]
                          simp only [Bool.and_eq_true] at h1
                          refine ⟨trivial, fun _ => ⟨?_, ?_⟩⟩
                          · rw [hgetD _ _ _ hi]
                            simp only [nkK2Evaluator, toPadSpec_eq, h1.1, Bool.true_or]
                          · rw [hgetD _ _ _ hi]
                            simp only [nkK2Evaluator, toPadSpec_eq, h1.2, Bool.true_or]
                        · simp only [h1]
                          by_cases h2 : (VoronoiK2.autoCheckPadBudget
                              (Online.toPadSpec pKeys[i] true)
                              (hints.padHints[i]! * mult) 96 65536 &&
                            VoronoiK2.autoCheckPadBudget
                              (Online.toPadSpec pKeys[i] false)
                              (hints.padHints[i]! * mult) 96 65536) = true
                          · simp only [h2, ↓reduceIte]
                            simp only [Bool.and_eq_true] at h2
                            refine ⟨rfl, fun _ => ⟨?_, ?_⟩⟩
                            · rw [hgetD _ _ _ hi]
                              simp only [nkK2Evaluator, toPadSpec_eq, h2.1, Bool.or_true]
                            · rw [hgetD _ _ _ hi]
                              simp only [nkK2Evaluator, toPadSpec_eq, h2.2, Bool.or_true]
                          · simp only [h2]; trivial)
                      hPLoop
                    have hBL := forIn_range_zero_push_aux_except
                      (g := fun i => hints.bndHints[i]! * mult)
                      (P := fun i => i < bKeys.size →
                        (nkK2Evaluator hK2).evalBnd
                          (toBoundarySpec (toKBBndKey (bKeys.getD i default)))
                          (hints.bndHints[i]! * mult) = true)
                      (by simp)
                      (fun i hi st _ => by
                        simp only [hi, ↓reduceDIte]
                        by_cases h1 : VoronoiK2.autoCheckBoundary
                            (Online.toBoundarySpec bKeys[i])
                            (hints.bndHints[i]! * mult) 60 = true
                        · simp only [h1, ↓reduceIte]
                          refine ⟨trivial, fun _ => ?_⟩
                          rw [hgetD _ _ _ hi]
                          simp only [nkK2Evaluator, toBoundarySpec_eq, h1, Bool.true_or]
                        · simp only [h1]
                          by_cases h2 : VoronoiK2.autoCheckBoundaryBudget
                              (Online.toBoundarySpec bKeys[i])
                              (hints.bndHints[i]! * mult) 96 65536 = true
                          · simp only [h2, ↓reduceIte]
                            refine ⟨rfl, fun _ => ?_⟩
                            rw [hgetD _ _ _ hi]
                            simp only [nkK2Evaluator, toBoundarySpec_eq, h2, Bool.or_true]
                          · simp only [h2]; trivial)
                      hBLoop
                    obtain ⟨kbF, hfBuild, _, hfCap, hfEq⟩ := buildSortedMap_transport toKBFaceKey_inj hmF
                    obtain ⟨kbP, hpBuild, _, hpCap, hpEq⟩ := buildSortedMap_transport toKBPadKey_inj hmP
                    obtain ⟨kbB, hbBuild, _, hbCap, hbEq⟩ := buildSortedMap_transport toKBBndKey_inj hmB
                    refine ⟨⟨kbF, kbP, kbB, sh⟩, ⟨?_, ?_, ?_⟩, rfl, hfEq, hpEq, hbEq, hpid⟩
                    · refine buildSortedMap_wf (by simpa using hfCap) (fun i hi => ?_) hfBuild
                      have hi' : i < fKeys.size := by simpa using hi
                      have hvi : fPair.1.getD i 0 = hints.faceHints[i]! * mult := by
                        rw [hFL.1]; simp [Array.getD, hi']
                      rw [hvi]; simpa [Array.getD, hi'] using hFL.2 i hi' hi'
                    · refine buildSortedMap_wf (by simpa using hpCap) (fun i hi => ?_) hpBuild
                      have hi' : i < pKeys.size := by simpa using hi
                      have hvi : pPair.1.getD i 0 = hints.padHints[i]! * mult := by
                        rw [hPL.1]; simp [Array.getD, hi']
                      rw [hvi]; simpa [Array.getD, hi'] using hPL.2 i hi' hi'
                    · refine buildSortedMap_wf (by simpa using hbCap) (fun i hi => ?_) hbBuild
                      have hi' : i < bKeys.size := by simpa using hi
                      have hvi : bPair.1.getD i 0 = hints.bndHints[i]! * mult := by
                        rw [hBL.1]; simp [Array.getD, hi']
                      rw [hvi]; simpa [Array.getD, hi'] using hBL.2 i hi' hi'

/-! ## Section 4B: Automaton Helper, Donor, Lookup, Psi, & Factored-`C6` Parity -/

private theorem cmpVKey_eq (x y : Online.VKey) :
    cmpVKey (toKBVKey x) (toKBVKey y) =
      Online.cmpVKey x y := rfl

private theorem cmpEAtom_eq (x y : Online.EAtom) :
    cmpEAtom (toKBEAtom x) (toKBEAtom y) =
      Online.cmpEAtom x y := by
  cases x <;> cases y <;> rfl

private theorem cmpOptAtom_eq (x y : Option Online.EAtom) :
    cmpOptAtom (x.map toKBEAtom) (y.map toKBEAtom) =
      Online.cmpOptAtom x y := by
  cases x <;> cases y <;> simp [cmpOptAtom,
    Online.cmpOptAtom, cmpEAtom_eq]

private theorem cmpEKey_eq (x y : Online.EKey) :
    cmpEKey (toKBEKey x) (toKBEKey y) =
      Online.cmpEKey x y := by
  unfold cmpEKey Online.cmpEKey toKBEKey
  simp only [cmpOptAtom_eq]; rfl

private theorem cmpOptEKey_eq (x y : Option Online.EKey) :
    cmpOptEKey (x.map toKBEKey) (y.map toKBEKey) =
      Online.cmpOptEKey x y := by
  cases x <;> cases y <;> simp [cmpOptEKey,
    Online.cmpOptEKey, cmpEKey_eq]

private theorem cmpFCorner_eq (x y : Online.FCorner) :
    cmpFCorner (toKBFCorner x) (toKBFCorner y) =
      Online.cmpFCorner x y := by
  unfold cmpFCorner Online.cmpFCorner toKBFCorner
  simp only [cmpVKey_eq, cmpOptEKey_eq]; rfl

private theorem canonFKey_eq (tag : Nat) (a b c : Online.FCorner) :
    canonFKey tag (toKBFCorner a) (toKBFCorner b) (toKBFCorner c) =
      toKBFKey (Online.canonFKey tag a b c) := by
  unfold canonFKey Online.canonFKey
  dsimp only
  rw [cmpFCorner_eq]
  by_cases h1 : (Online.cmpFCorner b a == .lt) = true
  · simp only [h1, ↓reduceIte, cmpFCorner_eq]
    by_cases h2 : (Online.cmpFCorner c a == .lt) = true
    · simp only [h2, ↓reduceIte, cmpFCorner_eq]
      split_ifs <;> rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, cmpFCorner_eq]
      split_ifs <;> rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, cmpFCorner_eq]
    by_cases h2 : (Online.cmpFCorner c b == .lt) = true
    · simp only [h2, ↓reduceIte, cmpFCorner_eq]
      split_ifs <;> rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, cmpFCorner_eq]
      split_ifs; rfl

private theorem canonFKey_mk_some_eq (tag : Nat)
    (v0 v1 v2 : Online.VKey)
    (e0 e1 e2 : Online.EKey) (s0 s1 s2 : Int) :
    canonFKey tag
      ⟨toKBVKey v0, some (toKBEKey e0), s0⟩
      ⟨toKBVKey v1, some (toKBEKey e1), s1⟩
      ⟨toKBVKey v2, some (toKBEKey e2), s2⟩ =
      toKBFKey (Online.canonFKey tag
        ⟨v0, some e0, s0⟩ ⟨v1, some e1, s1⟩ ⟨v2, some e2, s2⟩) :=
  canonFKey_eq tag ⟨v0, some e0, s0⟩ ⟨v1, some e1, s1⟩ ⟨v2, some e2, s2⟩

private theorem canonFKey_mk_none_eq (tag : Nat)
    (v0 v1 v2 : Online.VKey) (s0 s1 s2 : Int) :
    canonFKey tag
      ⟨toKBVKey v0, none, s0⟩ ⟨toKBVKey v1, none, s1⟩ ⟨toKBVKey v2, none, s2⟩ =
      toKBFKey (Online.canonFKey tag
        ⟨v0, none, s0⟩ ⟨v1, none, s1⟩ ⟨v2, none, s2⟩) :=
  canonFKey_eq tag ⟨v0, none, s0⟩ ⟨v1, none, s1⟩ ⟨v2, none, s2⟩

private theorem nk_canonFKey_tag (tag : Nat) (a b c : Online.FCorner) :
    (Online.canonFKey tag a b c).tag = tag := rfl

private theorem dpState_sv_eq (s : Online.DPState) :
    (toKBDPState s).sv = toKBVKey s.sv := by
  unfold DPState.sv Online.DPState.sv toKBDPState
  split_ifs <;> rfl

private theorem dpState_svStd_eq (s : Online.DPState) :
    (toKBDPState s).svStd = toKBVKey s.svStd := rfl

private theorem dpState_gbL_eq (s : Online.DPState) :
    (toKBDPState s).gbL = s.gbL := rfl

private theorem dpState_gbR_eq (s : Online.DPState) :
    (toKBDPState s).gbR = s.gbR := rfl

private theorem dpState_gbStd_eq (s : Online.DPState) :
    (toKBDPState s).gbStd = s.gbStd := rfl

private theorem oSharedLp_eq (a b : Nat) :
    oSharedLp a b = toKBVKey (Online.oSharedLp a b) := by
  unfold oSharedLp Online.oSharedLp
  split_ifs <;> rfl

private theorem oSharedStd_eq (a b : Nat) :
    oSharedStd a b = toKBVKey (Online.oSharedStd a b) := by
  unfold oSharedStd Online.oSharedStd
  split_ifs <;> rfl

private theorem o3Std_eq (g pos : Nat) :
    o3Std g pos = toKBVKey (Online.o3Std g pos) := by
  unfold o3Std Online.o3Std
  split_ifs <;> rfl

private theorem ssKeyStd_eq (s1 s2 : Online.DPState) :
    ssKeyStd (toKBDPState s1) (toKBDPState s2) =
      toKBEKey (Online.ssKeyStd s1 s2) := rfl

private theorem ssKeyLp_eq (s1 s2 : Online.DPState) :
    ssKeyLp (toKBDPState s1) (toKBDPState s2) =
      toKBEKey (Online.ssKeyLp s1 s2) := by
  unfold ssKeyLp Online.ssKeyLp toKBDPState
  split_ifs <;> rfl

private theorem sdKeyStd_eq (tag : Nat) (t : Online.VKey) :
    sdKeyStd tag (toKBVKey t) =
      toKBEKey (Online.sdKeyStd tag t) := rfl

private theorem sdKeyLp_eq (s : Online.DPState)
    (t : Online.VKey) :
    sdKeyLp (toKBDPState s) (toKBVKey t) =
      toKBEKey (Online.sdKeyLp s t) := by
  unfold sdKeyLp Online.sdKeyLp toKBDPState
  split_ifs <;> rfl

private theorem soKeyStd_eq (tag g : Nat) (ol : Online.VKey) :
    soKeyStd tag g (toKBVKey ol) =
      toKBEKey (Online.soKeyStd tag g ol) := rfl

private theorem soKeyLp_eq (s : Online.DPState) (isR : Bool)
    (ol : Online.VKey) :
    soKeyLp (toKBDPState s) isR (toKBVKey ol) =
      toKBEKey (Online.soKeyLp s isR ol) := by
  unfold soKeyLp Online.soKeyLp toKBDPState
  split_ifs <;> rfl

private theorem mkOO_eq (a b : Online.VKey) :
    mkOO (toKBVKey a) (toKBVKey b) =
      toKBEKey (Online.mkOO a b) := rfl

private theorem newOOEk_eq (old : Online.EKey) (ck ooCutSep : Nat)
    (ci cj : Int) :
    newOOEk (toKBEKey old) ck ooCutSep ci cj =
      toKBEKey (Online.newOOEk old ck ooCutSep ci cj) := by
  unfold newOOEk Online.newOOEk toKBEKey
  have ht0 : tOO = Online.tOO := rfl
  have ht1 : tOO_CUT = Online.tOO_CUT := rfl
  have ht2 : tOO_CUT2 = Online.tOO_CUT2 := rfl
  have ht3 : tOO_ADJ = Online.tOO_ADJ := rfl
  rw [ht0, ht1, ht2, ht3]
  split_ifs <;> rfl

private theorem renameOOInSOO_eq (fk : Online.FKey)
    (old newE : Online.EKey) :
    renameOOInSOO (toKBFKey fk) (toKBEKey old) (toKBEKey newE) =
      toKBFKey (Online.renameOOInSOO fk old newE) := by
  have hrc : ∀ c : Online.FCorner,
      (if (toKBFCorner c).e == some (toKBEKey old) then { toKBFCorner c with e := some (toKBEKey newE) }
       else toKBFCorner c) =
      toKBFCorner (if c.e == some old then { c with e := some newE } else c) := by
    intro c
    have hbeq : ((toKBFCorner c).e == some (toKBEKey old)) = (c.e == some old) := by
      cases hc : c.e with
      | none => simp only [toKBFCorner, hc, Option.map_none]; rfl
      | some e =>
        simp only [toKBFCorner, hc, Option.map_some]
        by_cases he : e = old
        · subst he; simp
        · have hne : toKBEKey e ≠ toKBEKey old := fun h => he (toKBEKey_inj h)
          simp [beq_false_of_ne he, beq_false_of_ne hne]
    rw [hbeq]
    by_cases hc : (c.e == some old) = true
    · simp only [hc, ↓reduceIte]; rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
  unfold renameOOInSOO Online.renameOOInSOO
  dsimp only [toKBFKey]
  rw [hrc fk.c0, hrc fk.c1, hrc fk.c2, canonFKey_eq]; rfl

private theorem getPairs_eq (e1 e2 a : Nat) :
    getPairs e1 e2 a = Online.getPairs e1 e2 a := rfl

private theorem pairIdxOf_go_eq (pairs : Array (Nat × Nat)) (p : Nat × Nat) (i : Nat) :
    pairIdxOfAux pairs p i =
      Online.pairIdxOf.go pairs p i := by
  unfold pairIdxOfAux Online.pairIdxOf.go
  split_ifs with h1 h2
  · rfl
  · exact pairIdxOf_go_eq pairs p (i + 1)
  · rfl
termination_by pairs.size - i

private theorem pairIdxOf_eq (pairs : Array (Nat × Nat)) (p : Nat × Nat) :
    pairIdxOf pairs p = Online.pairIdxOf pairs p :=
  pairIdxOf_go_eq pairs p 0

private theorem array_map_toArray {α β : Type} (f : α → β) (l : List α) :
    l.toArray.map f = (l.map f).toArray := by simp

private theorem expandNormPatsAux_eq (g e1 e2 : Nat) (sm pl : Bool) (idx c1 c2 : Nat)
    (chosen : Array Nat) (acc : Array Online.CutPat) :
    expandNormPatsAux g e1 e2 sm pl idx c1 c2 chosen (acc.map toKBCutPat) =
      (Online.expandNormPatsAux g e1 e2 sm pl idx c1 c2 chosen acc).map toKBCutPat := by
  unfold expandNormPatsAux Online.expandNormPatsAux
  by_cases hlt : idx < g
  · simp only [hlt, ↓reduceIte]
    rw [expandNormPatsAux_eq g e1 e2 sm pl (idx + 1) c1 c2 (chosen.push 0) acc]
    by_cases h1 : (!pl && decide (c1 < e1)) = true
    · simp only [h1, ↓reduceIte]
      rw [expandNormPatsAux_eq g e1 e2 sm pl (idx + 1) (c1 + 1) c2 (chosen.push 1)]
      by_cases h2 : (!pl && decide (c2 < e2)) = true
      · simp only [h2, ↓reduceIte]
        rw [expandNormPatsAux_eq g e1 e2 sm pl (idx + 1) c1 (c2 + 1) (chosen.push 2)]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (!pl && decide (c2 < e2)) = true
      · simp only [h2, ↓reduceIte]
        rw [expandNormPatsAux_eq g e1 e2 sm pl (idx + 1) c1 (c2 + 1) (chosen.push 2)]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    have hfold : ∀ (l : List Nat) (a : Array Online.CutPat)
        (f : Array Online.CutPat → Nat → Array Online.CutPat)
        (g' : Array CutPat → Nat → Array CutPat),
        (∀ x n, g' (x.map toKBCutPat) n = (f x n).map toKBCutPat) →
        l.foldl g' (a.map toKBCutPat) = (l.foldl f a).map toKBCutPat := by
      intro l; induction l with
      | nil => intro _ _ _ _; rfl
      | cons x rest ih => intro a f g' hfg; simp only [List.foldl_cons, hfg]; exact ih _ f g' hfg
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    refine hfold _ acc _ _ fun x bp => ?_
    split_ifs
    · rfl
    · rw [← Array.foldl_toList, ← Array.foldl_toList]
      refine hfold _ x _ _ fun y bn => ?_
      split_ifs
      · rfl
      · rfl
      · rw [Array.map_push]; rfl
termination_by g - idx

private theorem expandNormPats_eq (g e1 e2 a : Nat) :
    expandNormPats g e1 e2 a =
      (Online.expandNormPats g e1 e2 a).map toKBCutPat := by
  unfold expandNormPats Online.expandNormPats
  by_cases h1 : (g == 0) = true
  · simp only [h1, ↓reduceIte, Array.map_map]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (e1 == 0 && e2 == 0 && a == 0) = true
    · simp only [h2, ↓reduceIte, array_map_toArray, List.map_cons, List.map_nil]; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have h0 : (#[] : Array CutPat) = (#[] : Array Online.CutPat).map toKBCutPat := by simp
      rw [h0]; exact expandNormPatsAux_eq g e1 e2 (e1 + e2 == 1 && a == 0) (e1 == 0 && e2 == 0) 0 0 0 #[] #[]

private theorem expandLpPatsAux_eq (gL gR e1 e2 : Nat) (idx c1 c2 : Nat)
    (chosen : Array Nat) (acc : Array Online.CutPat) :
    expandLpPatsAux gL gR e1 e2 idx c1 c2 chosen (acc.map toKBCutPat) =
      (Online.expandLpPatsAux gL gR e1 e2 idx c1 c2 chosen acc).map toKBCutPat := by
  unfold expandLpPatsAux Online.expandLpPatsAux
  by_cases hlt : idx < gL + gR
  · simp only [hlt, ↓reduceIte]
    rw [expandLpPatsAux_eq gL gR e1 e2 (idx + 1) c1 c2 (chosen.push 0) acc]
    by_cases h1 : c1 < e1
    · simp only [h1, ↓reduceIte]
      rw [expandLpPatsAux_eq gL gR e1 e2 (idx + 1) (c1 + 1) c2 (chosen.push 1)]
      by_cases h2 : c2 < e2
      · simp only [h2, ↓reduceIte]
        rw [expandLpPatsAux_eq gL gR e1 e2 (idx + 1) c1 (c2 + 1) (chosen.push 2)]
      · simp only [h2, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : c2 < e2
      · simp only [h2, ↓reduceIte]
        rw [expandLpPatsAux_eq gL gR e1 e2 (idx + 1) c1 (c2 + 1) (chosen.push 2)]
      · simp only [h2, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    have hfold : ∀ (l : List Nat) (a : Array Online.CutPat)
        (f : Array Online.CutPat → Nat → Array Online.CutPat)
        (g' : Array CutPat → Nat → Array CutPat),
        (∀ x n, g' (x.map toKBCutPat) n = (f x n).map toKBCutPat) →
        l.foldl g' (a.map toKBCutPat) = (l.foldl f a).map toKBCutPat := by
      intro l; induction l with
      | nil => intro _ _ _ _; rfl
      | cons x rest ih => intro a f g' hfg; simp only [List.foldl_cons, hfg]; exact ih _ f g' hfg
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    refine hfold _ acc _ _ fun x bp => ?_
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    refine hfold _ x _ _ fun y bn => ?_
    rw [Array.map_push]; rfl
termination_by gL + gR - idx

private theorem expandLpPats_eq (gL gR e1 e2 : Nat) :
    expandLpPats gL gR e1 e2 =
      (Online.expandLpPats gL gR e1 e2).map toKBCutPat := by
  unfold expandLpPats Online.expandLpPats
  by_cases h1 : (e1 == 0 && e2 == 0 && gL == 0 && gR == 0) = true
  · simp only [h1, ↓reduceIte, array_map_toArray, List.map_cons, List.map_nil]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have h0 : (#[] : Array CutPat) = (#[] : Array Online.CutPat).map toKBCutPat := by simp
    rw [h0]; exact expandLpPatsAux_eq gL gR e1 e2 0 0 0 #[] #[]

private theorem buildSigmas_eq (p : Online.AutoParams) :
    buildSigmas (toKBAutoParams p) =
      (Online.buildSigmas p).map toKBDPState := by
  have hpush : ∀ (l : List Nat) (f : Nat → Online.DPState)
      (init : Array Online.DPState),
      l.foldl (init := init.map toKBDPState) (fun a x => a.push (toKBDPState (f x))) =
        (l.foldl (init := init) (fun a x => a.push (f x))).map toKBDPState := by
    intro l f; induction l with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro init; simp only [List.foldl_cons, ← Array.map_push]; exact ih _
  have hfold_map : ∀ {α : Type} (l : List α)
      (f : Array Online.DPState → α → Array Online.DPState)
      (g : Array DPState → α → Array DPState)
      (hf : ∀ a x, g (a.map toKBDPState) x = (f a x).map toKBDPState)
      (init : Array Online.DPState),
      l.foldl g (init.map toKBDPState) = (l.foldl f init).map toKBDPState := by
    intro α l f g hf; induction l with
    | nil => intro _; rfl
    | cons x rest ih => intro init; simp only [List.foldl_cons, hf]; exact ih _
  have haFold : ∀ {α : Type} (arr : Array α)
      (f : Array Online.DPState → α → Array Online.DPState)
      (g : Array DPState → α → Array DPState)
      (hf : ∀ a x, g (a.map toKBDPState) x = (f a x).map toKBDPState)
      (init : Array Online.DPState),
      arr.foldl g (init.map toKBDPState) = (arr.foldl f init).map toKBDPState := by
    intro α arr f g hf init
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    exact hfold_map arr.toList f g hf init
  unfold buildSigmas Online.buildSigmas toKBAutoParams
  dsimp only
  set xbs : Array Nat := if p.a == 1 && p.d == 2 then #[0, 1] else #[0, 1, 2]
  have hn0 : xbs.foldl (init := (#[] : Array DPState))
      (fun acc1 xb => (List.range (p.gMax + 1)).foldl (init := acc1) fun acc2 g =>
        acc2.push ⟨false, xb, g, 0, 0⟩) =
      (xbs.foldl (init := #[]) fun acc1 xb =>
        (List.range (p.gMax + 1)).foldl (init := acc1) fun acc2 g =>
          acc2.push ⟨false, xb, g, 0, 0⟩).map toKBDPState := by
    have h0 : (#[] : Array DPState) = (#[] : Array Online.DPState).map toKBDPState := by simp
    rw [h0]
    exact haFold xbs _ _ (fun acc1 xb => hpush _ (fun g => ⟨false, xb, g, 0, 0⟩) acc1) #[]
  by_cases ha : (p.a == 0) = true
  · simp only [ha, ↓reduceIte]; exact hn0
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    rw [hn0]
    refine haFold xbs _ _ (fun acc1 xb => ?_) _
    refine hfold_map (List.range (p.gLpMax + 1)) _ _ (fun acc2 gL => ?_) acc1
    exact hpush (List.range (p.gLpMax + 1 - gL)) (fun gR => ⟨true, xb, 0, gL, gR⟩) acc2

private theorem array_getBang_map {α β : Type} [Inhabited α] [Inhabited β]
    (f : α → β) (hdef : f default = default) (xs : Array α) (i : Nat) :
    (xs.map f)[i]! = f xs[i]! := by
  by_cases h : i < xs.size
  · simp [h]
  · have h1 : ¬ i < (xs.map f).size := by simpa using h
    rw [getElem!_neg (c := xs) (i := i) h, getElem!_neg (c := xs.map f) (i := i) h1]
    exact hdef.symm

private theorem array_getD_eq_getBang {α : Type} [Inhabited α] (xs : Array α) (i : Nat) :
    xs.getD i default = xs[i]! := by
  by_cases h : i < xs.size
  · simp [Array.getD, h]
  · rw [getElem!_neg (c := xs) (i := i) h]; simp [Array.getD, h]

private theorem sooFanStd_eq (sv : Online.VKey)
    (sig : Online.DPState) (gbP gbN : Nat)
    (ekL ekR : Online.EKey)
    (inFn : Online.VKey → Online.EKey)
    (inFnKB : VKey → EKey)
    (hin : ∀ v, inFnKB (toKBVKey v) = toKBEKey (inFn v)) :
    let r := Online.sooFanStd sv sig gbP gbN ekL ekR inFn
    sooFanStd (toKBVKey sv) (toKBDPState sig) gbP gbN
      (toKBEKey ekL) (toKBEKey ekR) inFnKB =
      (r.1.map toKBFKey, r.2.map toKBBBase) := by
  unfold sooFanStd Online.sooFanStd toKBDPState
  dsimp only
  by_cases hg : (sig.g == 0) = true
  · simp [hg]
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    have hoSeq : (#[oSharedStd gbP (min sig.g 2)] ++
        (List.range (sig.g - 1)).toArray.map (o3Std sig.g)).push
        (oSharedStd (min sig.g 2) gbN) =
        ((#[Online.oSharedStd gbP (min sig.g 2)] ++
          (List.range (sig.g - 1)).toArray.map (Online.o3Std sig.g)).push
          (Online.oSharedStd (min sig.g 2) gbN)).map toKBVKey := by
      simp only [Array.map_push, Array.map_append, Array.map_map, oSharedStd_eq]
      congr 1; congr 1
      · simp [Array.map]
      · congr 1; funext pos; exact o3Std_eq sig.g pos
    rw [hoSeq]
    generalize ((#[Online.oSharedStd gbP (min sig.g 2)] ++
        (List.range (sig.g - 1)).toArray.map (Online.o3Std sig.g)).push
        (Online.oSharedStd (min sig.g 2) gbN)) = oSeqNK
    have hdefV : toKBVKey default = default := rfl
    refine Prod.ext ?_ ?_
    · apply Array.ext
      · simp
      · intro i hi1 _
        simp only [Array.getElem_ofFn, Array.getElem_map, array_getD_eq_getBang,
          array_getBang_map toKBVKey hdefV]
        have h1 : (if (i == 0) = true then toKBEKey ekL else inFnKB (toKBVKey oSeqNK[i]!)) =
            toKBEKey (if (i == 0) = true then ekL else inFn oSeqNK[i]!) := by
          split_ifs <;> simp [hin]
        have h2 : (if (i + 1 == sig.g) = true then toKBEKey ekR else inFnKB (toKBVKey oSeqNK[i + 1]!)) =
            toKBEKey (if (i + 1 == sig.g) = true then ekR else inFn oSeqNK[i + 1]!) := by
          split_ifs <;> simp [hin]
        rw [h1, h2, mkOO_eq]
        exact canonFKey_mk_some_eq _ _ _ _ _ _ _ _ _ _
    · apply Array.ext
      · simp
      · intro i _ _
        simp only [Array.getElem_ofFn, Array.getElem_map, array_getD_eq_getBang,
          array_getBang_map toKBVKey hdefV, mkOO_eq]
        rfl

private theorem sooFanLp_left_eq (sig : Online.DPState) (gbP : Nat)
    (oA : Online.VKey) :
    (if (sig.gL == 0) = true then ((#[] : Array FKey), (#[] : Array BBase))
     else
       let oSeqL := (#[oSharedLp gbP 1] ++
         Array.replicate (sig.gL - 1) (mkV0 tO3)).push (toKBVKey oA)
       (Array.ofFn fun i : Fin sig.gL =>
          let oa := oSeqL.getD i.val default; let ob := oSeqL.getD (i.val + 1) default
          let eka := mkE1 (if i.val == 0 then tSO_L else tSO_in) (.vtx oa)
          let ekb := if i.val + 1 == sig.gL then mkE1 tSO_LP_A (.vtx (toKBVKey oA))
            else mkE1 tSO_in (.vtx ob)
          canonFKey tSOO ⟨toKBVKey sig.sv, some (mkOO oa ob), 1⟩
            ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩,
        Array.ofFn fun i : Fin sig.gL =>
          let oa := oSeqL.getD i.val default; let ob := oSeqL.getD (i.val + 1) default
          ⟨oa, ob, mkOO oa ob, true, 0⟩)) =
    (let r :=
      if (sig.gL == 0) = true then (#[], #[])
      else
        let oSeqL := (#[Online.oSharedLp gbP 1] ++
          Array.replicate (sig.gL - 1) (Online.mkV0 Online.tO3)).push oA
        (Array.ofFn fun i : Fin sig.gL =>
           let oa := oSeqL[i.val]!; let ob := oSeqL[i.val + 1]!
           let eka := Online.mkE1
             (if i.val == 0 then Online.tSO_L else Online.tSO_in) (.vtx oa)
           let ekb := if i.val + 1 == sig.gL then
             Online.mkE1 Online.tSO_LP_A (.vtx oA)
             else Online.mkE1 Online.tSO_in (.vtx ob)
           Online.canonFKey Online.tSOO
             ⟨sig.sv, some (Online.mkOO oa ob), 1⟩
             ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩,
         Array.ofFn fun i : Fin sig.gL =>
           let oa := oSeqL[i.val]!; let ob := oSeqL[i.val + 1]!
           ⟨oa, ob, Online.mkOO oa ob, true, 0⟩)
     (r.1.map toKBFKey, r.2.map toKBBBase)) := by
  have hdefV : toKBVKey default = default := rfl
  by_cases hgL : (sig.gL == 0) = true
  · simp [hgL]
  · simp only [hgL, Bool.false_eq_true, ↓reduceIte]
    have hoS : (#[oSharedLp gbP 1] ++
        Array.replicate (sig.gL - 1) (mkV0 tO3)).push (toKBVKey oA) =
        ((#[Online.oSharedLp gbP 1] ++
          Array.replicate (sig.gL - 1) (Online.mkV0 Online.tO3)).push oA).map toKBVKey := by
      simp only [Array.map_push, Array.map_append, Array.map_replicate, oSharedLp_eq, array_map_toArray,
        List.map_cons, List.map_nil]; rfl
    rw [hoS]
    generalize ((#[Online.oSharedLp gbP 1] ++
      Array.replicate (sig.gL - 1) (Online.mkV0 Online.tO3)).push oA) = oSeqNK
    refine Prod.ext ?_ ?_
    · apply Array.ext
      · simp
      · intro i _ _
        simp only [Array.getElem_ofFn, Array.getElem_map, array_getD_eq_getBang,
          array_getBang_map toKBVKey hdefV, mkOO_eq]
        have he1 : mkE1 (if (i == 0) = true then tSO_L else tSO_in)
            (.vtx (toKBVKey oSeqNK[i]!)) =
            toKBEKey (Online.mkE1
              (if (i == 0) = true then Online.tSO_L else Online.tSO_in)
              (.vtx oSeqNK[i]!)) := by
          by_cases h1 : (i == 0) = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] <;> rfl
        have he2 : (if (i + 1 == sig.gL) = true then mkE1 tSO_LP_A (.vtx (toKBVKey oA))
            else mkE1 tSO_in (.vtx (toKBVKey oSeqNK[i + 1]!))) =
            toKBEKey (if (i + 1 == sig.gL) = true then
              Online.mkE1 Online.tSO_LP_A (.vtx oA)
              else Online.mkE1 Online.tSO_in (.vtx oSeqNK[i + 1]!)) := by
          by_cases h1 : (i + 1 == sig.gL) = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] <;> rfl
        rw [he1, he2]; exact canonFKey_mk_some_eq _ _ _ _ _ _ _ _ _ _
    · apply Array.ext
      · simp
      · intro i _ _
        simp only [Array.getElem_ofFn, Array.getElem_map, array_getD_eq_getBang,
          array_getBang_map toKBVKey hdefV, mkOO_eq]; rfl

private theorem sooFanLp_right_eq (sig : Online.DPState) (gbN : Nat)
    (oD : Online.VKey) :
    (if (sig.gR == 0) = true then ((#[] : Array FKey), (#[] : Array BBase))
     else
       let oSeqR := (#[toKBVKey oD] ++
         Array.replicate (sig.gR - 1) (mkV0 tO3)).push (oSharedLp 1 gbN)
       (Array.ofFn fun i : Fin sig.gR =>
          let oa := oSeqR.getD i.val default; let ob := oSeqR.getD (i.val + 1) default
          let eka := if i.val == 0 then mkE1 tSO_LP_D (.vtx (toKBVKey oD))
            else mkE1 tSO_in (.vtx oa)
          let ekb := mkE1 (if i.val + 1 == sig.gR then tSO_R else tSO_in) (.vtx ob)
          canonFKey tSOO ⟨toKBVKey sig.sv, some (mkOO oa ob), 1⟩
            ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩,
        Array.ofFn fun i : Fin sig.gR =>
          let oa := oSeqR.getD i.val default; let ob := oSeqR.getD (i.val + 1) default
          ⟨oa, ob, mkOO oa ob, true, 0⟩)) =
    (let r :=
      if (sig.gR == 0) = true then (#[], #[])
      else
        let oSeqR := (#[oD] ++
          Array.replicate (sig.gR - 1) (Online.mkV0 Online.tO3)).push
          (Online.oSharedLp 1 gbN)
        (Array.ofFn fun i : Fin sig.gR =>
           let oa := oSeqR[i.val]!; let ob := oSeqR[i.val + 1]!
           let eka := if i.val == 0 then
             Online.mkE1 Online.tSO_LP_D (.vtx oD)
             else Online.mkE1 Online.tSO_in (.vtx oa)
           let ekb := Online.mkE1
             (if i.val + 1 == sig.gR then Online.tSO_R else Online.tSO_in) (.vtx ob)
           Online.canonFKey Online.tSOO
             ⟨sig.sv, some (Online.mkOO oa ob), 1⟩
             ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩,
         Array.ofFn fun i : Fin sig.gR =>
           let oa := oSeqR[i.val]!; let ob := oSeqR[i.val + 1]!
           ⟨oa, ob, Online.mkOO oa ob, true, 0⟩)
     (r.1.map toKBFKey, r.2.map toKBBBase)) := by
  have hdefV : toKBVKey default = default := rfl
  by_cases hgR : (sig.gR == 0) = true
  · simp [hgR]
  · simp only [hgR, Bool.false_eq_true, ↓reduceIte]
    have hoS : (#[toKBVKey oD] ++
        Array.replicate (sig.gR - 1) (mkV0 tO3)).push
        (oSharedLp 1 gbN) =
        ((#[oD] ++
          Array.replicate (sig.gR - 1) (Online.mkV0 Online.tO3)).push
          (Online.oSharedLp 1 gbN)).map toKBVKey := by
      simp only [Array.map_push, Array.map_append, Array.map_replicate, oSharedLp_eq, array_map_toArray,
        List.map_cons, List.map_nil]; rfl
    rw [hoS]
    generalize ((#[oD] ++
      Array.replicate (sig.gR - 1) (Online.mkV0 Online.tO3)).push
      (Online.oSharedLp 1 gbN)) = oSeqNK
    refine Prod.ext ?_ ?_
    · apply Array.ext
      · simp
      · intro i _ _
        simp only [Array.getElem_ofFn, Array.getElem_map, array_getD_eq_getBang,
          array_getBang_map toKBVKey hdefV, mkOO_eq]
        have he1 : (if (i == 0) = true then mkE1 tSO_LP_D (.vtx (toKBVKey oD))
            else mkE1 tSO_in (.vtx (toKBVKey oSeqNK[i]!))) =
            toKBEKey (if (i == 0) = true then
              Online.mkE1 Online.tSO_LP_D (.vtx oD)
              else Online.mkE1 Online.tSO_in (.vtx oSeqNK[i]!)) := by
          by_cases h1 : (i == 0) = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] <;> rfl
        have he2 : mkE1 (if (i + 1 == sig.gR) = true then tSO_R else tSO_in)
            (.vtx (toKBVKey oSeqNK[i + 1]!)) =
            toKBEKey (Online.mkE1
              (if (i + 1 == sig.gR) = true then Online.tSO_R else Online.tSO_in)
              (.vtx oSeqNK[i + 1]!)) := by
          by_cases h1 : (i + 1 == sig.gR) = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] <;> rfl
        rw [he1, he2]; exact canonFKey_mk_some_eq _ _ _ _ _ _ _ _ _ _
    · apply Array.ext
      · simp
      · intro i _ _
        simp only [Array.getElem_ofFn, Array.getElem_map, array_getD_eq_getBang,
          array_getBang_map toKBVKey hdefV, mkOO_eq]; rfl

private theorem sooFanLp_eq (sig : Online.DPState) (gbP gbN : Nat) :
    let r := Online.sooFanLp sig gbP gbN
    sooFanLp (toKBDPState sig) gbP gbN =
      (r.1.map toKBFKey, r.2.1.map toKBBBase, r.2.2.1.map toKBBBase, r.2.2.2.map toKBBBase) := by
  have hdefV : toKBVKey default = default := rfl
  unfold sooFanLp Online.sooFanLp
  rw [dpState_sv_eq]
  cases hlp : sig.isLp with
  | false =>
    simp only [toKBDPState, hlp, Bool.not_false, ↓reduceIte]
    by_cases hg : (sig.g == 0) = true
    · simp [hg]
    · simp only [hg, Bool.false_eq_true, ↓reduceIte]
      have hoSeq : (#[oSharedLp gbP 1] ++
          Array.replicate (sig.g - 1) (mkV0 tO3)).push
          (oSharedLp 1 gbN) =
          ((#[Online.oSharedLp gbP 1] ++
            Array.replicate (sig.g - 1) (Online.mkV0 Online.tO3)).push
            (Online.oSharedLp 1 gbN)).map toKBVKey := by
        simp only [Array.map_push, Array.map_append, Array.map_replicate, oSharedLp_eq, array_map_toArray,
          List.map_cons, List.map_nil]; rfl
      rw [hoSeq]
      generalize ((#[Online.oSharedLp gbP 1] ++
          Array.replicate (sig.g - 1) (Online.mkV0 Online.tO3)).push
          (Online.oSharedLp 1 gbN)) = oSeqNK
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (by simp)))
      · apply Array.ext <;> [simp; intro i _ _]
        simp only [Array.getElem_ofFn, Array.getElem_map, array_getD_eq_getBang,
          array_getBang_map toKBVKey hdefV, mkOO_eq]
        have he1 : mkE1 (if (i == 0) = true then tSO_L else tSO_in)
            (.vtx (toKBVKey oSeqNK[i]!)) =
            toKBEKey (Online.mkE1
              (if (i == 0) = true then Online.tSO_L else Online.tSO_in)
              (.vtx oSeqNK[i]!)) := by
          by_cases h1 : (i == 0) = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] <;> rfl
        have he2 : mkE1 (if (i + 1 == sig.g) = true then tSO_R else tSO_in)
            (.vtx (toKBVKey oSeqNK[i + 1]!)) =
            toKBEKey (Online.mkE1
              (if (i + 1 == sig.g) = true then Online.tSO_R else Online.tSO_in)
              (.vtx oSeqNK[i + 1]!)) := by
          by_cases h1 : (i + 1 == sig.g) = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] <;> rfl
        rw [he1, he2]; exact canonFKey_mk_some_eq _ _ _ _ _ _ _ _ _ _
      · apply Array.ext <;> [simp; intro i _ _]
        simp only [Array.getElem_ofFn, Array.getElem_map, array_getD_eq_getBang,
          array_getBang_map toKBVKey hdefV, mkOO_eq]; rfl
  | true =>
    simp only [toKBDPState, hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hoA : (if (sig.gL == 0) = true then oSharedLp gbP 3
        else mkV0 tO_LA) =
        toKBVKey (if (sig.gL == 0) = true then Online.oSharedLp gbP 3
        else Online.mkV0 Online.tO_LA) := by
      split_ifs <;> [exact oSharedLp_eq gbP 3; rfl]
    have hoD : (if (sig.gR == 0) = true then oSharedLp 3 gbN
        else mkV0 tO_LD) =
        toKBVKey (if (sig.gR == 0) = true then Online.oSharedLp 3 gbN
        else Online.mkV0 Online.tO_LD) := by
      split_ifs <;> [exact oSharedLp_eq 3 gbN; rfl]
    rw [hoA, hoD]
    generalize (if (sig.gL == 0) = true then Online.oSharedLp gbP 3
      else Online.mkV0 Online.tO_LA) = oA
    generalize (if (sig.gR == 0) = true then Online.oSharedLp 3 gbN
      else Online.mkV0 Online.tO_LD) = oD
    rw [sooFanLp_left_eq sig gbP oA, sooFanLp_right_eq sig gbN oD]
    refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl rfl))
    rw [Array.map_append, Array.map_push]
    exact congrArg (· ++ _) (congrArg (Array.push _) rfl)

private theorem mkSDDFace_eq (p : Online.AutoParams)
    (sig : Online.DPState)
    (tL tR : Online.VKey) (tagL tagR : Nat) :
    mkSDDFace (toKBAutoParams p) (toKBDPState sig) (toKBVKey tL) (toKBVKey tR) tagL tagR =
      toKBFKey (Online.mkSDDFace p sig tL tR tagL tagR) := by
  unfold mkSDDFace Online.mkSDDFace toKBAutoParams
  dsimp only
  by_cases ha : (p.a == 1) = true
  · simp only [ha, ↓reduceIte, dpState_sv_eq, sdKeyLp_eq]
    have hlo : (if (cmpVKey (toKBVKey tL) (toKBVKey tR) == .gt) = true then toKBVKey tR else toKBVKey tL) =
        toKBVKey (if (Online.cmpVKey tL tR == .gt) = true then tR else tL) := by
      rw [cmpVKey_eq]; by_cases h : (Online.cmpVKey tL tR == .gt) = true <;> simp [h]
    have hhi : (if (cmpVKey (toKBVKey tL) (toKBVKey tR) == .gt) = true then toKBVKey tL else toKBVKey tR) =
        toKBVKey (if (Online.cmpVKey tL tR == .gt) = true then tL else tR) := by
      rw [cmpVKey_eq]; by_cases h : (Online.cmpVKey tL tR == .gt) = true <;> simp [h]
    have hsgn : (if (toKBVKey tL == toKBVKey tR) = true then (0 : Int)
        else if (cmpVKey (toKBVKey tL) (toKBVKey tR) == .lt) = true then 1 else -1) =
        (if (tL == tR) = true then (0 : Int)
        else if (Online.cmpVKey tL tR == .lt) = true then 1 else -1) := by
      rw [cmpVKey_eq]
      by_cases h : tL = tR
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne (fun he => h (toKBVKey_inj he))]
    have hdd : ∀ x y : Online.VKey,
        mkE2 tDD (.vtx (toKBVKey x)) (.vtx (toKBVKey y)) =
        toKBEKey (Online.mkE2 Online.tDD (.vtx x) (.vtx y)) :=
      fun _ _ => rfl
    rw [hlo, hhi, hsgn, hdd]
    exact canonFKey_mk_some_eq _ _ _ _ _ _ _ _ _ _
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, dpState_svStd_eq, sdKeyStd_eq]
    exact canonFKey_eq _
      ⟨sig.svStd, none, 0⟩
      ⟨tR, some (Online.sdKeyStd tagL tL), -1⟩
      ⟨tL, some (Online.sdKeyStd tagR tR), 1⟩

private theorem mkSSOFace_eq (p : Online.AutoParams)
    (s1 s2 : Online.DPState) (gb1R gb2L : Nat) :
    mkSSOFace (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) gb1R gb2L =
      toKBFKey (Online.mkSSOFace p s1 s2 gb1R gb2L) := by
  unfold mkSSOFace Online.mkSSOFace toKBAutoParams
  dsimp only
  by_cases ha : (p.a == 1) = true
  · simp only [ha, ↓reduceIte, oSharedLp_eq, ssKeyLp_eq, dpState_sv_eq, soKeyLp_eq]
    exact canonFKey_mk_some_eq _ _ _ _ _ _ _ _ _ _
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, oSharedStd_eq, ssKeyStd_eq, dpState_svStd_eq]
    have h1 : soKeyStd (if (toKBDPState s1).g == 0 then tSO_ss else tSO_R)
        (toKBDPState s1).g (toKBVKey (Online.oSharedStd gb1R gb2L)) =
        toKBEKey (Online.soKeyStd
          (if s1.g == 0 then Online.tSO_ss else Online.tSO_R) s1.g
          (Online.oSharedStd gb1R gb2L)) := by
      dsimp only [toKBDPState]
      by_cases hg : (s1.g == 0) = true <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] <;> rfl
    have h2 : soKeyStd (if (toKBDPState s2).g == 0 then tSO_ss else tSO_L)
        (toKBDPState s2).g (toKBVKey (Online.oSharedStd gb1R gb2L)) =
        toKBEKey (Online.soKeyStd
          (if s2.g == 0 then Online.tSO_ss else Online.tSO_L) s2.g
          (Online.oSharedStd gb1R gb2L)) := by
      dsimp only [toKBDPState]
      by_cases hg : (s2.g == 0) = true <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] <;> rfl
    rw [h1, h2]
    exact canonFKey_mk_some_eq _ _ _ _ _ _ _ _ _ _

private theorem mkDSSFace_eq (p : Online.AutoParams)
    (s1 s2 : Online.DPState)
    (tau : Online.VKey) (ekSS : Online.EKey) :
    mkDSSFace (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2)
      (toKBVKey tau) (toKBEKey ekSS) =
      toKBFKey (Online.mkDSSFace p s1 s2 tau ekSS) := by
  unfold mkDSSFace Online.mkDSSFace toKBAutoParams
  dsimp only
  by_cases ha : (p.a == 1) = true
  · simp only [ha, ↓reduceIte, dpState_sv_eq, sdKeyLp_eq]
    exact canonFKey_mk_some_eq _ _ _ _ _ _ _ _ _ _
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, dpState_svStd_eq]
    have h1 : sdKeyStd (if (toKBDPState s1).xb == 0 then tSD_0 else tSD_R) (toKBVKey tau) =
        toKBEKey (Online.sdKeyStd
          (if s1.xb == 0 then Online.tSD_0 else Online.tSD_R) tau) := by
      dsimp only [toKBDPState]
      by_cases hx : (s1.xb == 0) = true <;> simp only [hx, Bool.false_eq_true, ↓reduceIte] <;> rfl
    have h2 : sdKeyStd (if (toKBDPState s2).xb == 0 then tSD_0 else tSD_L) (toKBVKey tau) =
        toKBEKey (Online.sdKeyStd
          (if s2.xb == 0 then Online.tSD_0 else Online.tSD_L) tau) := by
      dsimp only [toKBDPState]
      by_cases hx : (s2.xb == 0) = true <;> simp only [hx, Bool.false_eq_true, ↓reduceIte] <;> rfl
    rw [h1, h2]
    exact canonFKey_mk_some_eq _ _ _ _ _ _ _ _ _ _

private theorem mkDDDFace_eq (a : Nat) (t0 t1 t2 : Online.VKey) :
    mkDDDFace a (toKBVKey t0) (toKBVKey t1) (toKBVKey t2) =
      toKBFKey (if a == 1 then
        let mkDD (x y : Online.VKey) :=
          let lo := if Online.cmpVKey x y == .gt then y else x
          let hi := if Online.cmpVKey x y == .gt then x else y
          (some (Online.mkE2 Online.tDD (.vtx lo) (.vtx hi)),
            if x == y then (0 : Int) else if Online.cmpVKey x y == .lt then 1 else -1)
        let (e0, s0) := mkDD t1 t2; let (e1, s1) := mkDD t2 t0; let (e2, s2) := mkDD t0 t1
        Online.canonFKey Online.tDDD
          ⟨t0, e0, s0⟩ ⟨t1, e1, s1⟩ ⟨t2, e2, s2⟩
      else
        Online.canonFKey Online.tDDD
          ⟨t0, none, 0⟩ ⟨t1, none, 0⟩ ⟨t2, none, 0⟩) := by
  unfold mkDDDFace
  by_cases ha : (a == 1) = true
  · simp only [ha, ↓reduceIte]
    have hlo : ∀ x y : Online.VKey,
        (if (cmpVKey (toKBVKey x) (toKBVKey y) == .gt) = true then toKBVKey y else toKBVKey x) =
        toKBVKey (if (Online.cmpVKey x y == .gt) = true then y else x) := by
      intro x y; rw [cmpVKey_eq]
      by_cases h : (Online.cmpVKey x y == .gt) = true <;> simp [h]
    have hhi : ∀ x y : Online.VKey,
        (if (cmpVKey (toKBVKey x) (toKBVKey y) == .gt) = true then toKBVKey x else toKBVKey y) =
        toKBVKey (if (Online.cmpVKey x y == .gt) = true then x else y) := by
      intro x y; rw [cmpVKey_eq]
      by_cases h : (Online.cmpVKey x y == .gt) = true <;> simp [h]
    have hsgn : ∀ x y : Online.VKey,
        (if (toKBVKey x == toKBVKey y) = true then (0 : Int)
         else if (cmpVKey (toKBVKey x) (toKBVKey y) == .lt) = true then 1 else -1) =
        (if (x == y) = true then (0 : Int)
         else if (Online.cmpVKey x y == .lt) = true then 1 else -1) := by
      intro x y; rw [cmpVKey_eq]
      by_cases h : x = y
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne (fun he => h (toKBVKey_inj he))]
    have hdd : ∀ x y : Online.VKey,
        mkE2 tDD (.vtx (toKBVKey x)) (.vtx (toKBVKey y)) =
        toKBEKey (Online.mkE2 Online.tDD (.vtx x) (.vtx y)) :=
      fun _ _ => rfl
    rw [hlo t1 t2, hhi t1 t2, hsgn t1 t2, hlo t2 t0, hhi t2 t0, hsgn t2 t0,
        hlo t0 t1, hhi t0 t1, hsgn t0 t1, hdd, hdd, hdd]
    exact canonFKey_mk_some_eq _ _ _ _ _ _ _ _ _ _
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    exact canonFKey_mk_none_eq _ _ _ _ _ _ _

private theorem buildEar1StdShape_eq (p : Online.AutoParams)
    (s1 s2 : Online.DPState) (gT : Nat) :
    buildEar1StdShape (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) gT =
      toKBEar1Shape (Online.buildEar1StdShape p s1 s2 gT) := by
  unfold buildEar1StdShape Online.buildEar1StdShape
    DPState.gbStd Online.DPState.gbStd
    toKBAutoParams toKBEar1Shape toKBDPState
  dsimp only
  have hsvT : (if (p.etp == 1) = true then mkV1 tS_EAR gT
      else DPState.svStd ⟨false, 0, gT, 0, 0⟩) =
      toKBVKey (if (p.etp == 1) = true then Online.mkV1 Online.tS_EAR gT
      else Online.DPState.svStd ⟨false, 0, gT, 0, 0⟩) := by split_ifs <;> rfl
  have hekSS : (if (p.ees == 1) = true then mkE3 tSS_EAR_ROOT (.int gT) (.int (min s1.xb 1)) (.int (min s2.xb 1))
      else ssKeyStd ⟨s1.isLp, s1.xb, s1.g, s1.gL, s1.gR⟩ ⟨s2.isLp, s2.xb, s2.g, s2.gL, s2.gR⟩) =
      toKBEKey (if (p.ees == 1) = true then Online.mkE3 Online.tSS_EAR_ROOT (.int gT) (.int (min s1.xb 1)) (.int (min s2.xb 1))
      else Online.ssKeyStd s1 s2) := by split_ifs <;> rfl
  have hekL : (if (p.ees == 1) = true then mkE2 tSS_EAR_L (.int gT) (.int (min s1.xb 1))
      else ssKeyStd ⟨s1.isLp, s1.xb, s1.g, s1.gL, s1.gR⟩ ⟨false, 0, gT, 0, 0⟩) =
      toKBEKey (if (p.ees == 1) = true then Online.mkE2 Online.tSS_EAR_L (.int gT) (.int (min s1.xb 1))
      else Online.ssKeyStd s1 ⟨false, 0, gT, 0, 0⟩) := by split_ifs <;> rfl
  have hekR : (if (p.ees == 1) = true then mkE2 tSS_EAR_R (.int gT) (.int (min s2.xb 1))
      else ssKeyStd ⟨false, 0, gT, 0, 0⟩ ⟨s2.isLp, s2.xb, s2.g, s2.gL, s2.gR⟩) =
      toKBEKey (if (p.ees == 1) = true then Online.mkE2 Online.tSS_EAR_R (.int gT) (.int (min s2.xb 1))
      else Online.ssKeyStd ⟨false, 0, gT, 0, 0⟩ s2) := by split_ifs <;> rfl
  have heTL : (if (p.ees == 1) = true then mkE2 tSO_EAR_TL (.int gT) (.vtx (oSharedStd (min s1.g 2) (min gT 2)))
      else soKeyStd (if gT == 0 then tSO_ss else tSO_L) gT (oSharedStd (min s1.g 2) (min gT 2))) =
      toKBEKey (if (p.ees == 1) = true then Online.mkE2 Online.tSO_EAR_TL (.int gT) (.vtx (Online.oSharedStd (min s1.g 2) (min gT 2)))
      else Online.soKeyStd (if gT == 0 then Online.tSO_ss else Online.tSO_L) gT (Online.oSharedStd (min s1.g 2) (min gT 2))) := by
    rw [oSharedStd_eq]
    by_cases h1 : (p.ees == 1) = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte]
    · rfl
    · by_cases h2 : (gT == 0) = true <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] <;> rfl
  have heTR : (if (p.ees == 1) = true then mkE2 (if gT == 0 then tSO_EAR_TL else tSO_EAR_TR) (.int gT) (.vtx (oSharedStd (min gT 2) (min s2.g 2)))
      else soKeyStd (if gT == 0 then tSO_ss else tSO_R) gT (oSharedStd (min gT 2) (min s2.g 2))) =
      toKBEKey (if (p.ees == 1) = true then Online.mkE2 (if gT == 0 then Online.tSO_EAR_TL else Online.tSO_EAR_TR) (.int gT) (.vtx (Online.oSharedStd (min gT 2) (min s2.g 2)))
      else Online.soKeyStd (if gT == 0 then Online.tSO_ss else Online.tSO_R) gT (Online.oSharedStd (min gT 2) (min s2.g 2))) := by
    rw [oSharedStd_eq]
    by_cases h1 : (p.ees == 1) = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte]
    · by_cases h2 : (gT == 0) = true <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] <;> rfl
    · by_cases h2 : (gT == 0) = true <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] <;> rfl
  have hin : ∀ v : Online.VKey,
      (if (p.ees == 1) = true then mkE2 tSO_EAR_IN (.int gT) (.vtx (toKBVKey v))
       else soKeyStd tSO_in gT (toKBVKey v)) =
      toKBEKey (if (p.ees == 1) = true then Online.mkE2 Online.tSO_EAR_IN (.int gT) (.vtx v)
       else Online.soKeyStd Online.tSO_in gT v) := by
    intro v; split_ifs <;> rfl
  have he1R : soKeyStd (if s1.g == 0 then tSO_ss else tSO_R) s1.g
      (oSharedStd (min s1.g 2) (min gT 2)) =
      toKBEKey (Online.soKeyStd
        (if s1.g == 0 then Online.tSO_ss else Online.tSO_R) s1.g
        (Online.oSharedStd (min s1.g 2) (min gT 2))) := by
    rw [oSharedStd_eq]
    by_cases h1 : (s1.g == 0) = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] <;> rfl
  have he2L : soKeyStd (if s2.g == 0 then tSO_ss else tSO_L) s2.g
      (oSharedStd (min gT 2) (min s2.g 2)) =
      toKBEKey (Online.soKeyStd
        (if s2.g == 0 then Online.tSO_ss else Online.tSO_L) s2.g
        (Online.oSharedStd (min gT 2) (min s2.g 2))) := by
    rw [oSharedStd_eq]
    by_cases h1 : (s2.g == 0) = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] <;> rfl
  have hfan' := sooFanStd_eq
    (if (p.etp == 1) = true then Online.mkV1 Online.tS_EAR gT
      else Online.DPState.svStd ⟨false, 0, gT, 0, 0⟩)
    ⟨false, 0, gT, 0, 0⟩ (min s1.g 2) (min s2.g 2)
    (if (p.ees == 1) = true then Online.mkE2 Online.tSO_EAR_TL (.int gT) (.vtx (Online.oSharedStd (min s1.g 2) (min gT 2)))
      else Online.soKeyStd (if gT == 0 then Online.tSO_ss else Online.tSO_L) gT (Online.oSharedStd (min s1.g 2) (min gT 2)))
    (if (p.ees == 1) = true then Online.mkE2 (if gT == 0 then Online.tSO_EAR_TL else Online.tSO_EAR_TR) (.int gT) (.vtx (Online.oSharedStd (min gT 2) (min s2.g 2)))
      else Online.soKeyStd (if gT == 0 then Online.tSO_ss else Online.tSO_R) gT (Online.oSharedStd (min gT 2) (min s2.g 2)))
    (fun ol => if (p.ees == 1) = true then Online.mkE2 Online.tSO_EAR_IN (.int gT) (.vtx ol)
      else Online.soKeyStd Online.tSO_in gT ol)
    (fun ol => if (p.ees == 1) = true then mkE2 tSO_EAR_IN (.int gT) (.vtx ol)
      else soKeyStd tSO_in gT ol)
    hin
  dsimp only [toKBDPState] at hfan'
  have hsv1 : DPState.svStd ⟨s1.isLp, s1.xb, s1.g, s1.gL, s1.gR⟩ = toKBVKey s1.svStd := rfl
  have hsv2 : DPState.svStd ⟨s2.isLp, s2.xb, s2.g, s2.gL, s2.gR⟩ = toKBVKey s2.svStd := rfl
  rw [hsvT, hekSS, hekL, hekR, heTL, heTR, he1R, he2L, hsv1, hsv2, hfan']
  simp only [oSharedStd_eq, Array.map_append, array_map_toArray, List.map_cons, List.map_nil,
    canonFKey_mk_some_eq]
  rfl

private theorem buildEar2Shape_eq (p : Online.AutoParams)
    (s1 s2 : Online.DPState) (kindTag gT gM : Nat) :
    buildEar2Shape (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) kindTag gT gM =
      toKBEar2Shape (Online.buildEar2Shape p s1 s2 kindTag gT gM) := by
  unfold buildEar2Shape Online.buildEar2Shape
    DPState.gbStd Online.DPState.gbStd
    toKBAutoParams toKBEar2Shape toKBDPState
  dsimp only
  have hsvT : (if (p.e2tp == 1) = true then mkV1 tS_EAR2_T gT
      else DPState.svStd ⟨false, 0, gT, 0, 0⟩) =
      toKBVKey (if (p.e2tp == 1) = true then Online.mkV1 Online.tS_EAR2_T gT
      else Online.DPState.svStd ⟨false, 0, gT, 0, 0⟩) := by split_ifs <;> rfl
  have hsvM : (if (p.e2tp == 1) = true then mkV1 tS_EAR2_M gM
      else DPState.svStd ⟨false, 0, gM, 0, 0⟩) =
      toKBVKey (if (p.e2tp == 1) = true then Online.mkV1 Online.tS_EAR2_M gM
      else Online.DPState.svStd ⟨false, 0, gM, 0, 0⟩) := by split_ifs <;> rfl
  have hekRoot : (if (p.e2es == 0) = true then ssKeyStd ⟨s1.isLp, s1.xb, s1.g, s1.gL, s1.gR⟩ ⟨s2.isLp, s2.xb, s2.g, s2.gL, s2.gR⟩
      else if (p.e2es == 1) = true then mkE0 tSS_EAR2_ROOT
      else mkE5 tSS_EAR2_ROOT (.int gT) (.int gM) (.tag kindTag) (.int (min s1.xb 1 : Nat)) (.int (min s2.xb 1 : Nat))) =
      toKBEKey (if (p.e2es == 0) = true then Online.ssKeyStd s1 s2
      else if (p.e2es == 1) = true then Online.mkE0 Online.tSS_EAR2_ROOT
      else Online.mkE5 Online.tSS_EAR2_ROOT (.int gT) (.int gM) (.tag kindTag) (.int (min s1.xb 1 : Nat)) (.int (min s2.xb 1 : Nat))) := by
    split_ifs <;> rfl
  have hekMid : (if (p.e2es == 0) = true then mkE1 tSS_p2 (.tag kindTag)
      else if (p.e2es == 1) = true then mkE0 tSS_EAR2_MID
      else mkE3 tSS_EAR2_MID (.int gT) (.int gM) (.tag kindTag)) =
      toKBEKey (if (p.e2es == 0) = true then Online.mkE1 Online.tSS_p2 (.tag kindTag)
      else if (p.e2es == 1) = true then Online.mkE0 Online.tSS_EAR2_MID
      else Online.mkE3 Online.tSS_EAR2_MID (.int gT) (.int gM) (.tag kindTag)) := by
    split_ifs <;> rfl
  have hinT : ∀ v : Online.VKey,
      (if (p.e2es == 0) = true then soKeyStd tSO_in gT (toKBVKey v)
       else if (p.e2es == 1) = true then mkE1 tSO_EAR2_TIN (.vtx (toKBVKey v))
       else mkE4 tSO_EAR2_TIN (.int gT) (.int gM) (.tag kindTag) (.vtx (toKBVKey v))) =
      toKBEKey (if (p.e2es == 0) = true then Online.soKeyStd Online.tSO_in gT v
       else if (p.e2es == 1) = true then Online.mkE1 Online.tSO_EAR2_TIN (.vtx v)
       else Online.mkE4 Online.tSO_EAR2_TIN (.int gT) (.int gM) (.tag kindTag) (.vtx v)) := by
    intro v; split_ifs <;> rfl
  have hinM : ∀ v : Online.VKey,
      (if (p.e2es == 0) = true then soKeyStd tSO_in gM (toKBVKey v)
       else if (p.e2es == 1) = true then mkE1 tSO_EAR2_MIN (.vtx (toKBVKey v))
       else mkE4 tSO_EAR2_MIN (.int gT) (.int gM) (.tag kindTag) (.vtx (toKBVKey v))) =
      toKBEKey (if (p.e2es == 0) = true then Online.soKeyStd Online.tSO_in gM v
       else if (p.e2es == 1) = true then Online.mkE1 Online.tSO_EAR2_MIN (.vtx v)
       else Online.mkE4 Online.tSO_EAR2_MIN (.int gT) (.int gM) (.tag kindTag) (.vtx v)) := by
    intro v; split_ifs <;> rfl
  have heTL : ∀ o : Online.VKey,
      (if (p.e2es == 0) = true then soKeyStd tSO_L gT (toKBVKey o)
       else if (p.e2es == 1) = true then mkE1 tSO_EAR2_TL (.vtx (toKBVKey o))
       else mkE4 tSO_EAR2_TL (.int gT) (.int gM) (.tag kindTag) (.vtx (toKBVKey o))) =
      toKBEKey (if (p.e2es == 0) = true then Online.soKeyStd Online.tSO_L gT o
       else if (p.e2es == 1) = true then Online.mkE1 Online.tSO_EAR2_TL (.vtx o)
       else Online.mkE4 Online.tSO_EAR2_TL (.int gT) (.int gM) (.tag kindTag) (.vtx o)) := by intro o; split_ifs <;> rfl
  have heTR : ∀ o : Online.VKey,
      (if (p.e2es == 0) = true then soKeyStd tSO_R gT (toKBVKey o)
       else if (p.e2es == 1) = true then mkE1 tSO_EAR2_TR (.vtx (toKBVKey o))
       else mkE4 tSO_EAR2_TR (.int gT) (.int gM) (.tag kindTag) (.vtx (toKBVKey o))) =
      toKBEKey (if (p.e2es == 0) = true then Online.soKeyStd Online.tSO_R gT o
       else if (p.e2es == 1) = true then Online.mkE1 Online.tSO_EAR2_TR (.vtx o)
       else Online.mkE4 Online.tSO_EAR2_TR (.int gT) (.int gM) (.tag kindTag) (.vtx o)) := by intro o; split_ifs <;> rfl
  have heML : ∀ o : Online.VKey,
      (if (p.e2es == 0) = true then soKeyStd (if gM == 0 then tSO_ss else tSO_L) gM (toKBVKey o)
       else if (p.e2es == 1) = true then mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.vtx (toKBVKey o))
       else mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.int gT) (.int gM) (.tag kindTag) (.vtx (toKBVKey o))) =
      toKBEKey (if (p.e2es == 0) = true then Online.soKeyStd (if gM == 0 then Online.tSO_ss else Online.tSO_L) gM o
       else if (p.e2es == 1) = true then Online.mkE1 (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_ML) (.vtx o)
       else Online.mkE4 (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_ML) (.int gT) (.int gM) (.tag kindTag) (.vtx o)) := by
    intro o; by_cases h0 : (p.e2es == 0) = true <;> simp only [h0, Bool.false_eq_true, ↓reduceIte]
    · by_cases hm : (gM == 0) = true <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] <;> rfl
    · by_cases h1 : (p.e2es == 1) = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] <;>
        (by_cases hm : (gM == 0) = true <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] <;> rfl)
  have heMR : ∀ o : Online.VKey,
      (if (p.e2es == 0) = true then soKeyStd (if gM == 0 then tSO_ss else tSO_R) gM (toKBVKey o)
       else if (p.e2es == 1) = true then mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.vtx (toKBVKey o))
       else mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.int gT) (.int gM) (.tag kindTag) (.vtx (toKBVKey o))) =
      toKBEKey (if (p.e2es == 0) = true then Online.soKeyStd (if gM == 0 then Online.tSO_ss else Online.tSO_R) gM o
       else if (p.e2es == 1) = true then Online.mkE1 (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_MR) (.vtx o)
       else Online.mkE4 (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_MR) (.int gT) (.int gM) (.tag kindTag) (.vtx o)) := by
    intro o; by_cases h0 : (p.e2es == 0) = true <;> simp only [h0, Bool.false_eq_true, ↓reduceIte]
    · by_cases hm : (gM == 0) = true <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] <;> rfl
    · by_cases h1 : (p.e2es == 1) = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] <;>
        (by_cases hm : (gM == 0) = true <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] <;> rfl)
  have he1R : ∀ o : Online.VKey,
      soKeyStd (if s1.g == 0 then tSO_ss else tSO_R) s1.g (toKBVKey o) =
      toKBEKey (Online.soKeyStd (if s1.g == 0 then Online.tSO_ss else Online.tSO_R) s1.g o) := by
    intro o; by_cases h : (s1.g == 0) = true <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> rfl
  have he2L : ∀ o : Online.VKey,
      soKeyStd (if s2.g == 0 then tSO_ss else tSO_L) s2.g (toKBVKey o) =
      toKBEKey (Online.soKeyStd (if s2.g == 0 then Online.tSO_ss else Online.tSO_L) s2.g o) := by
    intro o; by_cases h : (s2.g == 0) = true <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> rfl
  have hfan := @sooFanStd_eq
  dsimp only [toKBDPState] at hfan
  have hsv1 : DPState.svStd ⟨s1.isLp, s1.xb, s1.g, s1.gL, s1.gR⟩ = toKBVKey s1.svStd := rfl
  have hsv2 : DPState.svStd ⟨s2.isLp, s2.xb, s2.g, s2.gL, s2.gR⟩ = toKBVKey s2.svStd := rfl
  by_cases hk : (kindTag == Online.t2L) = true
  · have hk' : (kindTag == t2L) = true := hk
    simp only [hk, hk', ↓reduceIte, hsvT, hsvM, hekRoot, hekMid, oSharedStd_eq, hsv1, hsv2]
    have h1T : (if (p.e2es == 0) = true then ssKeyStd ⟨s1.isLp, s1.xb, s1.g, s1.gL, s1.gR⟩ ⟨false, 0, gT, 0, 0⟩
        else if (p.e2es == 1) = true then mkE1 tSS_EAR2_TW (.int (min s1.xb 1 : Nat))
        else mkE4 tSS_EAR2_1T (.int gT) (.int gM) (.tag kindTag) (.int (min s1.xb 1 : Nat))) =
        toKBEKey (if (p.e2es == 0) = true then Online.ssKeyStd s1 ⟨false, 0, gT, 0, 0⟩
        else if (p.e2es == 1) = true then Online.mkE1 Online.tSS_EAR2_TW (.int (min s1.xb 1 : Nat))
        else Online.mkE4 Online.tSS_EAR2_1T (.int gT) (.int gM) (.tag kindTag) (.int (min s1.xb 1 : Nat))) := by split_ifs <;> rfl
    have hTM : (if (p.e2es == 0) = true then ssKeyStd ⟨false, 0, gT, 0, 0⟩ ⟨false, 0, gM, 0, 0⟩
        else if (p.e2es == 1) = true then mkE0 tSS_EAR2_TM
        else mkE3 tSS_EAR2_TM (.int gT) (.int gM) (.tag kindTag)) =
        toKBEKey (if (p.e2es == 0) = true then Online.ssKeyStd ⟨false, 0, gT, 0, 0⟩ ⟨false, 0, gM, 0, 0⟩
        else if (p.e2es == 1) = true then Online.mkE0 Online.tSS_EAR2_TM
        else Online.mkE3 Online.tSS_EAR2_TM (.int gT) (.int gM) (.tag kindTag)) := by split_ifs <;> rfl
    have hM2 : (if (p.e2es == 0) = true then ssKeyStd ⟨false, 0, gM, 0, 0⟩ ⟨s2.isLp, s2.xb, s2.g, s2.gL, s2.gR⟩
        else if (p.e2es == 1) = true then mkE1 tSS_EAR2_MW (.int (min s2.xb 1 : Nat))
        else mkE4 tSS_EAR2_M2 (.int gT) (.int gM) (.tag kindTag) (.int (min s2.xb 1 : Nat))) =
        toKBEKey (if (p.e2es == 0) = true then Online.ssKeyStd ⟨false, 0, gM, 0, 0⟩ s2
        else if (p.e2es == 1) = true then Online.mkE1 Online.tSS_EAR2_MW (.int (min s2.xb 1 : Nat))
        else Online.mkE4 Online.tSS_EAR2_M2 (.int gT) (.int gM) (.tag kindTag) (.int (min s2.xb 1 : Nat))) := by split_ifs <;> rfl
    rw [h1T, hTM, hM2]
    simp only [heTL, heTR, heML, heMR, he1R, he2L]
    rw [hfan _ ⟨false, 0, gT, 0, 0⟩ (min s1.g 2) (min gM 2) _ _ _ _ hinT,
        hfan _ ⟨false, 0, gM, 0, 0⟩ (min gT 2) (min s2.g 2) _ _ _ _ hinM]
    simp only [canonFKey_mk_some_eq, Array.map_append, array_map_toArray, List.map_cons, List.map_nil]; rfl
  · have hk' : (kindTag == t2L) = false := Bool.eq_false_iff.mpr hk
    simp only [hk, hk', Bool.false_eq_true, ↓reduceIte, hsvT, hsvM, hekRoot, hekMid, oSharedStd_eq, hsv1, hsv2]
    have h1M : (if (p.e2es == 0) = true then ssKeyStd ⟨s1.isLp, s1.xb, s1.g, s1.gL, s1.gR⟩ ⟨false, 0, gM, 0, 0⟩
        else if (p.e2es == 1) = true then mkE1 tSS_EAR2_MW (.int (min s1.xb 1 : Nat))
        else mkE4 tSS_EAR2_1M (.int gT) (.int gM) (.tag kindTag) (.int (min s1.xb 1 : Nat))) =
        toKBEKey (if (p.e2es == 0) = true then Online.ssKeyStd s1 ⟨false, 0, gM, 0, 0⟩
        else if (p.e2es == 1) = true then Online.mkE1 Online.tSS_EAR2_MW (.int (min s1.xb 1 : Nat))
        else Online.mkE4 Online.tSS_EAR2_1M (.int gT) (.int gM) (.tag kindTag) (.int (min s1.xb 1 : Nat))) := by split_ifs <;> rfl
    have hMT : (if (p.e2es == 0) = true then ssKeyStd ⟨false, 0, gM, 0, 0⟩ ⟨false, 0, gT, 0, 0⟩
        else if (p.e2es == 1) = true then mkE0 tSS_EAR2_TM
        else mkE3 tSS_EAR2_MT (.int gT) (.int gM) (.tag kindTag)) =
        toKBEKey (if (p.e2es == 0) = true then Online.ssKeyStd ⟨false, 0, gM, 0, 0⟩ ⟨false, 0, gT, 0, 0⟩
        else if (p.e2es == 1) = true then Online.mkE0 Online.tSS_EAR2_TM
        else Online.mkE3 Online.tSS_EAR2_MT (.int gT) (.int gM) (.tag kindTag)) := by split_ifs <;> rfl
    have hT2 : (if (p.e2es == 0) = true then ssKeyStd ⟨false, 0, gT, 0, 0⟩ ⟨s2.isLp, s2.xb, s2.g, s2.gL, s2.gR⟩
        else if (p.e2es == 1) = true then mkE1 tSS_EAR2_TW (.int (min s2.xb 1 : Nat))
        else mkE4 tSS_EAR2_T2 (.int gT) (.int gM) (.tag kindTag) (.int (min s2.xb 1 : Nat))) =
        toKBEKey (if (p.e2es == 0) = true then Online.ssKeyStd ⟨false, 0, gT, 0, 0⟩ s2
        else if (p.e2es == 1) = true then Online.mkE1 Online.tSS_EAR2_TW (.int (min s2.xb 1 : Nat))
        else Online.mkE4 Online.tSS_EAR2_T2 (.int gT) (.int gM) (.tag kindTag) (.int (min s2.xb 1 : Nat))) := by split_ifs <;> rfl
    rw [h1M, hMT, hT2]
    simp only [heTL, heTR, heML, heMR, he1R, he2L]
    rw [hfan _ ⟨false, 0, gM, 0, 0⟩ (min s1.g 2) (min gT 2) _ _ _ _ hinM,
        hfan _ ⟨false, 0, gT, 0, 0⟩ (min gM 2) (min s2.g 2) _ _ _ _ hinT]
    simp only [canonFKey_mk_some_eq, Array.map_append, array_map_toArray, List.map_cons, List.map_nil]; rfl

private theorem canonFKey_tag (tag : Nat) (a b c : FCorner) :
    (canonFKey tag a b c).tag = tag := rfl

private theorem sooFanStd_no_pad (sv : VKey) (sig : DPState)
    (gbP gbN : Nat) (ekL ekR : EKey) (inFn : VKey → EKey) :
    ∀ f ∈ (sooFanStd sv sig gbP gbN ekL ekR inFn).1.toList, f.tag ≠ tPAD := by
  unfold sooFanStd
  by_cases hg : (sig.g == 0) = true
  · simp [hg]
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    intro f hf
    rw [Array.mem_toList_iff] at hf
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hf
    simp only [Array.getElem_ofFn, canonFKey_tag]
    decide

private theorem buildEar2Shape_no_pad (p : AutoParams)
    (s1 s2 : DPState) (kindTag gT gM : Nat) :
    ∀ f ∈ (buildEar2Shape p s1 s2 kindTag gT gM).fsBase.toList,
      f.tag ≠ tPAD := by
  unfold buildEar2Shape
  by_cases hk : (kindTag == t2L) = true
  · simp only [hk, ↓reduceIte]
    intro f hf
    simp only [Array.toList_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with ((rfl | rfl | rfl | rfl | rfl) | hT) | hM
    · rw [canonFKey_tag]; decide
    · rw [canonFKey_tag]; decide
    · rw [canonFKey_tag]; decide
    · rw [canonFKey_tag]; decide
    · rw [canonFKey_tag]; decide
    · exact sooFanStd_no_pad _ _ _ _ _ _ _ f hT
    · exact sooFanStd_no_pad _ _ _ _ _ _ _ f hM
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    intro f hf
    simp only [Array.toList_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with ((rfl | rfl | rfl | rfl | rfl) | hM) | hT
    · rw [canonFKey_tag]; decide
    · rw [canonFKey_tag]; decide
    · rw [canonFKey_tag]; decide
    · rw [canonFKey_tag]; decide
    · rw [canonFKey_tag]; decide
    · exact sooFanStd_no_pad _ _ _ _ _ _ _ f hM
    · exact sooFanStd_no_pad _ _ _ _ _ _ _ f hT
private theorem array_setBang_getElem_self {α : Type} (arr : Array α) (i : Nat) (v : α)
    (h : i < (arr.set! i v).size) : (arr.set! i v)[i]'h = v := by
  simp [Array.set!]

private theorem array_setBang_getElem_ne {α : Type} (arr : Array α) (i j : Nat) (v : α)
    (hne : i ≠ j) (h : j < (arr.set! i v).size) :
    (arr.set! i v)[j]'h = arr[j]'(by simpa [Array.set!] using h) := by
  simp only [Array.set!]
  rw [Array.getElem_setIfInBounds]
  · simp [hne]
  · simpa [Array.set!] using h

/-! ### `enumerateIC`, `legalTbrTuples`, `capTau`, `evalN23Term`, `scaleFla`, `checkHeaderGuards`, `checkBudget` Parity -/

private theorem nkFastMapToKB_rehash_go {K : Type} [BEq K] [Hashable K]
    (m : Online.FastMap K) (i : Nat)
    (acc : Online.FastMap K) :
    nkFastMapToKB (Online.FastMap.rehash.go m i acc) =
      FastMap.rehash.go (nkFastMapToKB m) i (nkFastMapToKB acc) := by
  unfold Online.FastMap.rehash.go FastMap.rehash.go
  by_cases hlt : i < m.keys.size
  · have hlt' : i < (nkFastMapToKB m).keys.size := hlt
    simp only [hlt, hlt', ↓reduceDIte]
    change nkFastMapToKB (match m.keys[i] with | none => _ | some k => _) =
      match m.keys[i] with | none => _ | some k => _
    cases hm : m.keys[i] with
    | none => exact nkFastMapToKB_rehash_go m (i + 1) acc
    | some k => rw [nkFastMapToKB_rehash_go m (i + 1), nkFastMapToKB_insertRaw]; rfl
  · have hlt' : ¬ i < (nkFastMapToKB m).keys.size := hlt
    simp only [hlt, hlt', ↓reduceDIte]
termination_by m.keys.size - i

private theorem nkFastMapToKB_rehash {K : Type} [BEq K] [Hashable K]
    (m : Online.FastMap K) (newCap : Nat) :
    nkFastMapToKB (m.rehash newCap) = (nkFastMapToKB m).rehash newCap :=
  nkFastMapToKB_rehash_go m 0 _

def nkFastSetToKB {K : Type} (s : Online.FastSet K) :
    FastSet K :=
  ⟨nkFastMapToKB s.map, s.items⟩

private theorem nkFastSetToKB_empty {K : Type} (n : Nat) :
    nkFastSetToKB (Online.FastSet.empty (K := K) n) =
      FastSet.empty n := by
  unfold nkFastSetToKB Online.FastSet.empty FastSet.empty
  simp [nkFastMapToKB_empty]

private theorem nkFastSetToKB_add {K : Type} [BEq K] [Hashable K]
    (s : Online.FastSet K) (k : K) :
    nkFastSetToKB (s.add k) = (nkFastSetToKB s).add k := by
  unfold nkFastSetToKB Online.FastSet.add FastSet.add
  dsimp only
  have hm : nkFastMapToKB (if (s.map.count + 1) * 2 > s.map.keys.size then s.map.rehash (s.map.keys.size * 2) else s.map) =
      (if ((nkFastMapToKB s.map).count + 1) * 2 > (nkFastMapToKB s.map).keys.size then
        (nkFastMapToKB s.map).rehash ((nkFastMapToKB s.map).keys.size * 2) else nkFastMapToKB s.map) := by
    have hiff : (((nkFastMapToKB s.map).count + 1) * 2 > (nkFastMapToKB s.map).keys.size) ↔
        ((s.map.count + 1) * 2 > s.map.keys.size) := Iff.rfl
    by_cases h : (s.map.count + 1) * 2 > s.map.keys.size
    · simp only [h, hiff.mpr h, ↓reduceIte]; exact nkFastMapToKB_rehash s.map (s.map.keys.size * 2)
    · simp only [h, mt hiff.mp h, ↓reduceIte]
  set mNK := if (s.map.count + 1) * 2 > s.map.keys.size then s.map.rehash (s.map.keys.size * 2) else s.map
  rw [← hm]
  dsimp only [nkFastMapToKB]
  rw [nk_probeSlotAux_eq]
  cases mNK.keys.getD _ none <;> rfl

private theorem cmpNatArrAux_eq (a b : Array Nat) (i : Nat) (ha : i ≤ a.size) (hb : i ≤ b.size) :
    DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArrAux a b i = Online.cmpNatArrAux a b i := by
  unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArrAux Online.cmpNatArrAux
  by_cases h1 : i < a.size
  · by_cases h2 : i < b.size
    · simp only [h1, h2, ↓reduceDIte]
      unfold Online.cmpThen Online.cmpNat
      by_cases hlt : a[i] < b[i]
      · simp only [hlt, ↓reduceIte]
      · by_cases hgt : b[i] < a[i]
        · simp only [hlt, hgt, ↓reduceIte]
        · simp only [hlt, hgt, ↓reduceIte]
          exact cmpNatArrAux_eq a b (i + 1) (by omega) (by omega)
    · simp only [h1, h2, ↓reduceDIte]
      unfold Online.cmpNat
      have hgt : a.size > b.size := by omega
      have hlt : ¬ a.size < b.size := by omega
      simp [hlt, hgt]
  · simp only [h1, ↓reduceDIte]
    unfold Online.cmpNat
    by_cases h2 : i < b.size
    · have hlt : a.size < b.size := by omega
      simp [h2, hlt]
    · have hlt : ¬ a.size < b.size := by omega
      have hgt : ¬ a.size > b.size := by omega
      simp [h2, hlt, hgt]
termination_by a.size - i

private theorem cmpNatArr_eq (a b : Array Nat) :
    DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArr a b = Online.cmpNatArr a b :=
  cmpNatArrAux_eq a b 0 (Nat.zero_le _) (Nat.zero_le _)

private theorem canonAutVec_eq (auts : Array (Array Nat)) (v : Array Nat) :
    DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.canonAutVec auts v = Online.canonAutVec auts v := by
  unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.canonAutVec Online.canonAutVec
  congr 1; funext best p; simp only [cmpNatArr_eq]

private theorem compositions_eq (n k : Nat) :
    compositions n k = Online.compositions n k := by
  induction k generalizing n with
  | zero =>
    unfold compositions Online.compositions; rfl
  | succ k' ih =>
    cases k' with
    | zero =>
      unfold compositions Online.compositions; rfl
    | succ k'' =>
      rw [compositions, Online.compositions]
      · have hf : (fun (acc : Array (Array Nat)) (x : Nat) =>
            (compositions (n - x) (k'' + 1)).foldl (init := acc) fun a s => a.push (#[x] ++ s)) =
          (fun (acc : Array (Array Nat)) (x : Nat) =>
            (Online.compositions (n - x) (k'' + 1)).foldl (init := acc) fun a s => a.push (#[x] ++ s)) := by
          funext acc x; rw [ih (n - x)]
        rw [hf]
      · omega
      · omega

private theorem opCatalog_to_opCoreCatalog (d : Nat) :
    (DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.opCoreCatalog d).size = (Online.opCatalog d).size ∧
    ∀ i < (Online.opCatalog d).size,
      let g1 := (DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.opCoreCatalog d).getD i default
      let g2 := (Online.opCatalog d)[i]!
      g1.d = g2.d ∧ g1.bVec = g2.bVec ∧ g1.jVec = g2.jVec ∧
      g1.ddd = g2.ddd ∧ g1.adj = g2.adj ∧ g1.auts = g2.auts := by
  match d with
  | 2 =>
    refine ⟨rfl, fun i hi => ?_⟩
    have hi' : i < 1 := hi
    interval_cases i; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 3 =>
    refine ⟨rfl, fun i hi => ?_⟩
    have hi' : i < 2 := hi
    interval_cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 4 =>
    refine ⟨rfl, fun i hi => ?_⟩
    have hi' : i < 4 := hi
    interval_cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 0 | 1 | _ + 5 => exact ⟨rfl, fun _ h => by cases h⟩

private theorem list_foldl_inv {α β : Type} (P : α → Prop) (f : α → β → α)
    (hstep : ∀ a b, P a → P (f a b)) (l : List β) (init : α) (h0 : P init) :
    P (l.foldl f init) := by
  induction l generalizing init with
  | nil => exact h0
  | cons b rest ih => exact ih (f init b) (hstep init b h0)

private theorem list_foldl_rel {α₁ α₂ β : Type} (R : α₁ → α₂ → Prop)
    (f₁ : α₁ → β → α₁) (f₂ : α₂ → β → α₂)
    (hstep : ∀ a₁ a₂ b, R a₁ a₂ → R (f₁ a₁ b) (f₂ a₂ b))
    (l : List β) (i₁ : α₁) (i₂ : α₂) (h0 : R i₁ i₂) :
    R (l.foldl f₁ i₁) (l.foldl f₂ i₂) := by
  induction l generalizing i₁ i₂ with
  | nil => exact h0
  | cons b rest ih => exact ih (f₁ i₁ b) (f₂ i₂ b) (hstep i₁ i₂ b h0)

private theorem foldl_d4Cnt_int_eq (xs : Array Nat) :
    xs.foldl (fun (c : Int) (m : Nat) => if m == 4 then c + 1 else c) 0 =
      Int.ofNat (xs.foldl (fun (c : Nat) (m : Nat) => if m == 4 then c + 1 else c) 0) := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  suffices ∀ (l : List Nat) (acc : Nat),
      l.foldl (fun (c : Int) (m : Nat) => if m == 4 then c + 1 else c) (Int.ofNat acc) =
        Int.ofNat (l.foldl (fun (c : Nat) (m : Nat) => if m == 4 then c + 1 else c) acc) from
    this xs.toList 0
  intro l; induction l with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons]
    by_cases h : (x == 4) = true
    · simp only [h, ↓reduceIte]; exact ih (acc + 1)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact ih acc

private theorem enumerateIC_inner_eq (p : Online.AutoParams)
    (fv gIdx : Nat) (g1 : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.OPCoreGraph) (g2 : Online.OPGraph)
    (hbV : g1.bVec = g2.bVec) (hjV : g1.jVec = g2.jVec) (hddd : g1.ddd = g2.ddd)
    (hadj : g1.adj = g2.adj) (hauts : g1.auts = g2.auts)
    (baseV minT : Array Nat) (deltas : Array (Array Nat))
    (init : Array Online.ICRow) :
    (deltas.foldl (init := (FastSet.empty (deltas.size + 4) (K := Array Nat), init.map toKBICRow))
      fun (seen, acc) delta =>
        let tVec := Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + delta.getD i.val 0
        let mRaw := Array.ofFn fun i : Fin p.d => tVec.getD i.val 0 + baseV.getD i.val 0
        let okMax := p.degDMax == 0 || mRaw.all (· ≤ p.degDMax)
        let d4Cnt : Int := mRaw.foldl (fun c m => if m == 4 then c + 1 else c) 0
        let okD4 := p.maxD4 < 0 || d4Cnt ≤ p.maxD4
        let okAdj := p.twoD4AdjGe8 == 0 || d4Cnt < 2 ||
          allIdx p.d fun i =>
            if mRaw.getD i 0 ≥ 8 then (g1.adj.getD i #[]).any fun j => mRaw.getD j 0 == 4 else true
        if !(okMax && okD4 && okAdj) then (seen, acc)
        else
          let canon := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.canonAutVec g1.auts tVec
          if seen.map.contains canon then (seen, acc)
          else
            let seen' := seen.add canon
            if p.exclCore.any (fun e => e.size == 1 + p.d && e.getD 0 999 == gIdx && e.extract 1 e.size == canon) then (seen', acc)
            else
              let mVec := Array.ofFn fun i : Fin p.d => canon.getD i.val 0 + baseV.getD i.val 0
              let taus := mVec.map fun mv => mkV1 tD (min mv p.degCap)
              let dddFs := g1.ddd.map fun (u, v, w) =>
                canonFKey tDDD
                  ⟨taus.getD u default, none, 0⟩ ⟨taus.getD v default, none, 0⟩ ⟨taus.getD w default, none, 0⟩
              (seen', acc.push ⟨fv, gIdx, canon, g1.bVec, mVec, taus, dddFs⟩)).2 =
    ((deltas.foldl (init := (Online.FastSet.empty (deltas.size + 4) (K := Array Nat), init))
      fun (seen, acc) delta =>
        let tVec := Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + delta.getD i.val 0
        let mRaw := Array.ofFn fun i : Fin p.d => tVec.getD i.val 0 + baseV.getD i.val 0
        let okMax := p.degDMax == 0 || mRaw.all (· ≤ p.degDMax)
        let d4Cnt := mRaw.foldl (fun c m => if m == 4 then c + 1 else c) 0
        let okD4 := p.maxD4 < 0 || Int.ofNat d4Cnt ≤ p.maxD4
        let okAdj := p.twoD4AdjGe8 == 0 || d4Cnt < 2 ||
          IntStream.allIdx p.d fun i =>
            if mRaw.getD i 0 ≥ 8 then (g2.adj.getD i #[]).any fun j => mRaw.getD j 0 == 4 else true
        if !(okMax && okD4 && okAdj) then (seen, acc)
        else
          let canon := Online.canonAutVec g2.auts tVec
          if seen.map.contains canon then (seen, acc)
          else
            let seen' := seen.add canon
            if p.exclCore.any (fun e => e.size == 1 + p.d && e.getD 0 999 == gIdx && e.extract 1 e.size == canon) then (seen', acc)
            else
              let mVec := Array.ofFn fun i : Fin p.d => canon.getD i.val 0 + baseV.getD i.val 0
              let taus := mVec.map fun mv => Online.mkV1 Online.tD (min mv p.degCap)
              let dddFs := g2.ddd.map fun (u, v, w) =>
                Online.canonFKey Online.tDDD
                  ⟨taus.getD u default, none, 0⟩ ⟨taus.getD v default, none, 0⟩ ⟨taus.getD w default, none, 0⟩
              (seen', acc.push ⟨fv, gIdx, canon, g2.bVec, mVec, taus, dddFs⟩)).2).map toKBICRow := by
  have _ := hjV
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  let R (x : FastSet (Array Nat) × Array ICRow)
        (y : Online.FastSet (Array Nat) × Array Online.ICRow) : Prop :=
    x.1 = nkFastSetToKB y.1 ∧ x.2 = y.2.map toKBICRow
  have hR_ite : ∀ (c : Bool)
      (a1 b1 : FastSet (Array Nat) × Array ICRow)
      (a2 b2 : Online.FastSet (Array Nat) × Array Online.ICRow),
      (c = true → R a1 a2) → (c = false → R b1 b2) →
      R (if c then a1 else b1) (if c then a2 else b2) := by
    intro c a1 b1 a2 b2 ht hf; cases c <;> simp_all
  refine (list_foldl_rel R _ _ (fun ⟨s1, a1⟩ ⟨s2, a2⟩ delta ⟨hs, ha⟩ => ?_)
    deltas.toList _ _ ⟨(nkFastSetToKB_empty _).symm, rfl⟩).2
  dsimp only [R] at hs ha
  subst hs; subst ha
  dsimp only
  rw [hadj, hauts, hddd, hbV, allIdx_eq, canonAutVec_eq, foldl_d4Cnt_int_eq]
  have hlt2 : ∀ n : Nat, decide (Int.ofNat n < 2) = decide (n < 2) := fun n => by
    by_cases h : n < 2 <;> simp [h] <;> omega
  rw [hlt2]
  apply hR_ite
  · intro _; exact ⟨rfl, rfl⟩
  · intro _
    dsimp only [R]
    generalize Online.canonAutVec g2.auts _ = canon
    have hcont : (nkFastSetToKB s2).map.contains canon = s2.map.contains canon := by
      unfold FastMap.contains Online.FastMap.contains nkFastSetToKB
      rw [nkFastMapToKB_getOpt]
    rw [hcont]
    by_cases hc : s2.map.contains canon = true
    · simp only [hc, ↓reduceIte]; exact ⟨trivial, trivial⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      by_cases hex : (p.exclCore.any fun e => e.size == 1 + p.d && e.getD 0 999 == gIdx && e.extract 1 e.size == canon) = true
      · simp only [hex, ↓reduceIte]; exact ⟨(nkFastSetToKB_add s2 canon).symm, trivial⟩
      · simp only [hex, Bool.false_eq_true, ↓reduceIte]
        refine ⟨(nkFastSetToKB_add s2 canon).symm, ?_⟩
        rw [Array.map_push]; congr 1
        generalize (Array.ofFn fun i : Fin p.d => canon.getD i.val 0 + baseV.getD i.val 0) = mVec
        unfold toKBICRow
        have htaus : (mVec.map fun mv => mkV1 tD (min mv p.degCap)) =
            (mVec.map fun mv => Online.mkV1 Online.tD (min mv p.degCap)).map toKBVKey := by
          rw [Array.map_map]; rfl
        have hdefV : toKBVKey default = default := rfl
        rw [htaus]
        generalize (mVec.map fun mv => Online.mkV1 Online.tD (min mv p.degCap)) = tausNK
        congr 1
        rw [Array.map_map]
        apply Array.ext
        · simp
        · intro j hj _
          simp only [Array.getElem_map, Function.comp_apply, array_getD_eq_getBang,
            array_getBang_map toKBVKey hdefV]
          exact canonFKey_mk_none_eq _ _ _ _ _ _ _

private theorem enumerateIC_eq (p : Online.AutoParams) (fv kCore : Nat) :
    enumerateIC (toKBAutoParams p) fv kCore =
      (Online.enumerateIC p fv kCore).map toKBICRow := by
  obtain ⟨hcatSz, hcatPt⟩ := opCatalog_to_opCoreCatalog p.d
  unfold enumerateIC Online.enumerateIC toKBAutoParams
  dsimp only
  rw [hcatSz]
  have h0 : (#[] : Array ICRow) = (#[] : Array Online.ICRow).map toKBICRow := by simp
  rw [h0]
  generalize hlEq : List.range (Online.opCatalog p.d).size = l
  have hl : ∀ gIdx ∈ l, gIdx < (Online.opCatalog p.d).size := fun _ h => List.mem_range.mp (hlEq ▸ h)
  clear hlEq
  generalize (#[] : Array Online.ICRow) = init
  induction l generalizing init with
  | nil => rfl
  | cons gIdx rest ih =>
    simp only [List.foldl_cons]
    have hgi := hl gIdx (List.mem_cons_self ..)
    obtain ⟨_, hbV, hjV, hddd, hadj, hauts⟩ := hcatPt gIdx hgi
    have hdddSz : ((DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.opCoreCatalog p.d).getD gIdx default).ddd.size =
        (Online.opCatalog p.d)[gIdx]!.ddd.size := by rw [hddd]
    rw [hdddSz]
    by_cases h1 : ((Online.opCatalog p.d)[gIdx]!.ddd.size != fv) = true
    · simp only [h1, ↓reduceIte]; exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) init
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hbaseV : (Array.ofFn fun i : Fin p.d => 2 * ((DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.opCoreCatalog p.d).getD gIdx default).bVec.getD i.val 0 + ((DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.opCoreCatalog p.d).getD gIdx default).jVec.getD i.val 0) =
          (Array.ofFn fun i : Fin p.d => 2 * (Online.opCatalog p.d)[gIdx]!.bVec.getD i.val 0 + (Online.opCatalog p.d)[gIdx]!.jVec.getD i.val 0) := by
        rw [hbV, hjV]
      rw [hbaseV]
      generalize (Array.ofFn fun i : Fin p.d => 2 * (Online.opCatalog p.d)[gIdx]!.bVec.getD i.val 0 + (Online.opCatalog p.d)[gIdx]!.jVec.getD i.val 0) = baseV
      generalize (Array.ofFn fun i : Fin p.d => p.degDMin - baseV.getD i.val 0) = minT
      by_cases h2 : ((decide (p.degDMax > 0) && (List.range p.d).any fun i => decide (baseV.getD i 0 > p.degDMax)) || decide (kCore < minT.foldl (· + ·) 0)) = true
      · simp only [h2, ↓reduceIte]; exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) init
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        have hcomp : compositions (kCore - minT.foldl (· + ·) 0) p.d =
            Online.compositions (kCore - minT.foldl (· + ·) 0) p.d := compositions_eq _ _
        have hstep := enumerateIC_inner_eq p fv gIdx _ _ hbV hjV hddd hadj hauts baseV minT
          (Online.compositions (kCore - minT.foldl (· + ·) 0) p.d) init
        rw [hcomp, hstep]
        exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _

private theorem enumerateIC_no_pad (p : Online.AutoParams) (fv kCore : Nat) :
    ∀ r ∈ (Online.enumerateIC p fv kCore).toList,
      ∀ f ∈ r.dddFs.toList, f.tag ≠ Online.tPAD := by
  unfold Online.enumerateIC
  let P (arr : Array Online.ICRow) : Prop :=
    ∀ r ∈ arr.toList, ∀ f ∈ r.dddFs.toList, f.tag ≠ Online.tPAD
  refine list_foldl_inv P _ (fun out gIdx hout => ?_) (List.range _) #[] (fun _ h => by cases h)
  dsimp only
  by_cases h1 : ((Online.opCatalog p.d)[gIdx]!.ddd.size != fv) = true
  · simp only [h1, ↓reduceIte]; exact hout
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    generalize (Array.ofFn fun i : Fin p.d => 2 * (Online.opCatalog p.d)[gIdx]!.bVec.getD i.val 0 + (Online.opCatalog p.d)[gIdx]!.jVec.getD i.val 0) = baseV
    generalize (Array.ofFn fun i : Fin p.d => p.degDMin - baseV.getD i.val 0) = minT
    by_cases h2 : ((decide (p.degDMax > 0) && (List.range p.d).any fun i => decide (baseV.getD i 0 > p.degDMax)) || decide (kCore < minT.foldl (· + ·) 0)) = true
    · simp only [h2, ↓reduceIte]; exact hout
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      refine list_foldl_inv
        (fun (st : Online.FastSet (Array Nat) × Array Online.ICRow) => P st.2)
        _ (fun ⟨seen, acc⟩ delta hst => ?_) _ _ hout
      dsimp only at hst ⊢
      generalize (Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + delta.getD i.val 0) = tVec
      generalize (Array.ofFn fun i : Fin p.d => tVec.getD i.val 0 + baseV.getD i.val 0) = mRaw
      by_cases h3 : (!((p.degDMax == 0 || mRaw.all (· ≤ p.degDMax)) &&
          (decide (p.maxD4 < 0) || decide (Int.ofNat (mRaw.foldl (fun c m => if m == 4 then c + 1 else c) 0) ≤ p.maxD4)) &&
          (p.twoD4AdjGe8 == 0 || decide (mRaw.foldl (fun c m => if m == 4 then c + 1 else c) 0 < 2) ||
            IntStream.allIdx p.d fun i =>
              if mRaw.getD i 0 ≥ 8 then ((Online.opCatalog p.d)[gIdx]!.adj.getD i #[]).any fun j => mRaw.getD j 0 == 4 else true))) = true
      · simp only [h3, ↓reduceIte]; exact hst
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        generalize Online.canonAutVec (Online.opCatalog p.d)[gIdx]!.auts tVec = canon
        by_cases h4 : seen.map.contains canon = true
        · simp only [h4, ↓reduceIte]; exact hst
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : (p.exclCore.any fun e => e.size == 1 + p.d && e.getD 0 999 == gIdx && e.extract 1 e.size == canon) = true
          · simp only [h5, ↓reduceIte]; exact hst
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            intro r hr
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hr
            rcases hr with hold | rfl
            · exact hst r hold
            · intro f hf
              rw [Array.mem_toList_iff] at hf
              obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hf
              simp only [Array.getElem_map, nk_canonFKey_tag]
              decide

private theorem legalTbrTuples_eq (d K degCap fHi : Nat) :
    legalTbrTuples d K degCap fHi =
      (Online.legalTbrTuples d K degCap fHi).map
        (fun x => (toKBVKey x.1, x.2.1, x.2.2.1, x.2.2.2)) := by
  let conv : Online.VKey × Nat × Nat × Nat →
      VKey × Nat × Nat × Nat := fun x => (toKBVKey x.1, x.2.1, x.2.2.1, x.2.2.2)
  have hfold : ∀ {α : Type} (l : List α)
      (f : Array (Online.VKey × Nat × Nat × Nat) → α →
           Array (Online.VKey × Nat × Nat × Nat))
      (g : Array (VKey × Nat × Nat × Nat) → α →
           Array (VKey × Nat × Nat × Nat))
      (hf : ∀ a x, g (a.map conv) x = (f a x).map conv)
      (init : Array (Online.VKey × Nat × Nat × Nat)),
      l.foldl g (init.map conv) = (l.foldl f init).map conv := by
    intro α l f g hf; induction l with
    | nil => intro _; rfl
    | cons x rest ih => intro init; simp only [List.foldl_cons, hf]; exact ih _
  unfold legalTbrTuples Online.legalTbrTuples
  have hout0 : (if fHi ≥ 4 then
      (List.range (if 4 < min d (fHi + 1) then min d (fHi + 1) - 4 else 0)).foldl (init := (#[] : Array _)) fun acc dr =>
        acc.push (mkV1 tDi (4 + dr), 0, 0, 4 + dr)
    else #[]) =
    (if fHi ≥ 4 then
      (List.range (if 4 < min d (fHi + 1) then min d (fHi + 1) - 4 else 0)).foldl (init := (#[] : Array _)) fun acc dr =>
        acc.push (Online.mkV1 Online.tDi (4 + dr), 0, 0, 4 + dr)
    else #[]).map conv := by
    by_cases hf : fHi ≥ 4
    · simp only [hf, ↓reduceIte]
      have h0 : (#[] : Array (VKey × Nat × Nat × Nat)) = (#[] : Array _).map conv := by simp
      rw [h0]
      exact hfold _ _ _ (fun a dr => by rw [Array.map_push]; rfl) #[]
    · simp only [hf, ↓reduceIte]; simp
  rw [hout0]
  refine hfold _ _ _ (fun a1 db => ?_) _
  refine hfold _ _ _ (fun a2 r => ?_) a1
  refine hfold _ _ _ (fun a3 t => ?_) a2
  by_cases hdeg : t + 2 * (1 + db) + r < 4
  · simp only [hdeg, ↓reduceIte]
  · simp only [hdeg, ↓reduceIte]; rw [Array.map_push]; rfl

private theorem capTau_eq (degCap : Nat) (t : Online.VKey) :
    capTau degCap (toKBVKey t) =
      toKBVKey (Online.capTau degCap t) := by
  unfold capTau Online.capTau toKBVKey
  have hdi : tDi = Online.tDi := rfl
  rw [hdi]
  split_ifs <;> rfl

private theorem evalN23Term_eq (mu2Lo mu2Hi mu3Lo mu3Hi : Int) (t b : Nat) :
    VoronoiK4.evalN23Term mu2Lo mu2Hi mu3Lo mu3Hi t b =
      DiskCovering.N30.Lower.Energy.FlowDuality.evalN23Term mu2Lo mu2Hi mu3Lo mu3Hi t b := by
  unfold VoronoiK4.evalN23Term DiskCovering.N30.Lower.Energy.FlowDuality.evalN23Term
    VoronoiK4.n23Bounds DiskCovering.N30.Lower.Energy.FlowDuality.n23Bounds
  rfl

private theorem mAlphaIndex_eq (p : Online.AutoParams)
    (tau : Online.VKey) (xb0 : Nat) :
    mAlphaIndex (toKBAutoParams p) (toKBVKey tau) xb0 =
      Online.mAlphaIndex p tau xb0 := rfl

private theorem mAlphaAdmissible_eq (degCap ai : Nat)
    (r : Online.ICRow) :
    mAlphaAdmissible degCap ai (toKBICRow r) =
      Online.mAlphaAdmissible degCap ai r := by
  unfold mAlphaAdmissible Online.mAlphaAdmissible toKBICRow
  simp only [Array.size_map]
  have hdefV : toKBVKey default = default := rfl
  congr 1; funext i
  simp only [array_getD_eq_getBang, array_getBang_map toKBVKey hdefV]
  rfl

private theorem checkHeaderGuards_eq (c : Online.SliceCtx) (icLe : Bool) :
    checkHeaderGuards (toKBSliceCtx c icLe) =
      Online.checkHeaderGuards c := rfl

private theorem checkBudget_eq (c : Online.SliceCtx) (icLe : Bool) :
    checkBudget (toKBSliceCtx c icLe) =
      Online.checkBudget c := by
  unfold checkBudget Online.checkBudget toKBSliceCtx
  dsimp only
  rw [allIdx_eq, upperPiRat_eq]
  rfl

private theorem fc6EdgeWNoUnderflow_eq (g : Nat) (halfNeg : Int)
    (edgeW : Array (Array (Array (Array Int)))) :
    fc6EdgeWNoUnderflow g halfNeg edgeW =
      Online.fc6EdgeWNoUnderflow g halfNeg edgeW := by
  unfold fc6EdgeWNoUnderflow Online.fc6EdgeWNoUnderflow
  simp only [allIdx_eq]
  rfl

/-! ### Donor Map Transport & K2 Lookup Parity -/

/-- Transport any accepted `Online.buildDonorMapsDiag` into a
`DonorMaps` agreeing pointwise on all 5 price maps (hash-independent!). -/
theorem buildDonorMapsDiag_to_kb {ds : Online.K4DonorSpec}
    {nkDm : Online.DonorMaps}
    (h : Online.buildDonorMapsDiag ds = .ok nkDm) :
    ∃ kbDm : DonorMaps,
      kbDm.L = nkDm.L ∧ kbDm.cp = nkDm.cp ∧ kbDm.ptMode = nkDm.ptMode ∧
      (∀ v, kbDm.pMap.getOpt (toKBVKey v) = nkDm.pMap.getOpt v) ∧
      (∀ e, kbDm.lxMap.getOpt (toKBEKey e) = nkDm.lxMap.getOpt e) ∧
      (∀ e, kbDm.leMap.getOpt (toKBEKey e) = nkDm.leMap.getOpt e) ∧
      (∀ v, kbDm.p1Map.getOpt (toKBVKey v) = nkDm.p1Map.getOpt v) ∧
      (∀ v, kbDm.p2Map.getOpt (toKBVKey v) = nkDm.p2Map.getOpt v) := by
  unfold Online.buildDonorMapsDiag at h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  generalize (Online.buildVEOSets _).1.toSorted Online.cmpVKey = vS at h
  generalize (Online.buildVEOSets _).2.1.toSorted Online.cmpEKey = eS at h
  generalize (Online.buildVEOSets _).2.2.toSorted Online.cmpVKey = oS at h
  cases hm1 : Online.buildSortedMap vS ds.pArr with
  | none => rw [hm1] at h; cases h
  | some pMap =>
    rw [hm1] at h
    cases hm2 : Online.buildSortedMap eS ds.lxArr with
    | none => rw [hm2] at h; cases h
    | some lxMap =>
      rw [hm2] at h
      cases hm3 : Online.buildSortedMap eS ds.leArr with
      | none => rw [hm3] at h; cases h
      | some leMap =>
        rw [hm3] at h
        cases hm4 : Online.buildSortedMap oS ds.p1Arr with
        | none => rw [hm4] at h; cases h
        | some p1Map =>
          rw [hm4] at h
          cases hm5 : Online.buildSortedMap oS ds.p2Arr with
          | none => rw [hm5] at h; cases h
          | some p2Map =>
            rw [hm5] at h; cases h
            obtain ⟨kp, _, _, _, hpEq⟩ := buildSortedMap_transport toKBVKey_inj hm1
            obtain ⟨klx, _, _, _, hlxEq⟩ := buildSortedMap_transport toKBEKey_inj hm2
            obtain ⟨kle, _, _, _, hleEq⟩ := buildSortedMap_transport toKBEKey_inj hm3
            obtain ⟨kp1, _, _, _, hp1Eq⟩ := buildSortedMap_transport toKBVKey_inj hm4
            obtain ⟨kp2, _, _, _, hp2Eq⟩ := buildSortedMap_transport toKBVKey_inj hm5
            exact ⟨⟨ds.L, ds.cp, ds.ptMode, kp, klx, kle, kp1, kp2⟩,
              rfl, rfl, rfl, hpEq, hlxEq, hleEq, hp1Eq, hp2Eq⟩

private theorem option_map_bind {α β γ : Type} (x : Option α) (g : α → Option β) (f : β → γ) :
    (x.bind g).map f = x.bind (fun a => (g a).map f) := by
  cases x <;> rfl

private theorem mkK2FaceKey_eq {nkDm : Online.DonorMaps}
    {kbDm : DonorMaps}
    (hp : ∀ v, kbDm.pMap.getOpt (toKBVKey v) = nkDm.pMap.getOpt v)
    (hlx : ∀ e, kbDm.lxMap.getOpt (toKBEKey e) = nkDm.lxMap.getOpt e)
    (hle : ∀ e, kbDm.leMap.getOpt (toKBEKey e) = nkDm.leMap.getOpt e)
    (den : Int) (fs : Online.FKey) :
    mkK2FaceKey kbDm den (toKBFKey fs) =
      (Online.mkK2FaceKey nkDm den fs).map
        (fun p => (p.1, toKBFaceKey p.2)) := by
  have hlm : ∀ c : Online.FCorner,
      cornerLM kbDm (toKBFCorner c) =
        (match c.e with
         | none => some (0, 0)
         | some ek =>
           if c.sgn == 0 then some (0, 0)
           else do let lx ← nkDm.lxMap.getOpt ek; let le ← nkDm.leMap.getOpt ek; some (c.sgn * lx, c.sgn * le)) := by
    intro c; unfold cornerLM toKBFCorner
    cases c.e with
    | none => rfl
    | some ek =>
      simp only [Option.map_some]
      by_cases hs : (c.sgn == 0) = true
      · simp [hs]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind, hlx, hle]
  have hpC : ∀ c : Online.FCorner,
      kbDm.pMap.getOpt (toKBFCorner c).v = nkDm.pMap.getOpt c.v := fun c => hp c.v
  unfold mkK2FaceKey Online.mkK2FaceKey
  dsimp only [toKBFKey]
  rw [hlm fs.c0, hlm fs.c1, hlm fs.c2]
  simp only [Bind.bind, hpC, option_map_bind, Option.map_some]
  rfl

private theorem mkK2PadKey_eq {nkDm : Online.DonorMaps}
    {kbDm : DonorMaps}
    (hp : ∀ v, kbDm.pMap.getOpt (toKBVKey v) = nkDm.pMap.getOpt v)
    (hlx : ∀ e, kbDm.lxMap.getOpt (toKBEKey e) = nkDm.lxMap.getOpt e)
    (hle : ∀ e, kbDm.leMap.getOpt (toKBEKey e) = nkDm.leMap.getOpt e)
    (den : Int) (fs : Online.FKey) :
    mkK2PadKey kbDm den (toKBFKey fs) =
      (Online.mkK2PadKey nkDm den fs).map toKBPadKey := by
  have hlm : ∀ c : Online.FCorner,
      cornerLM kbDm (toKBFCorner c) =
        (match c.e with
         | none => some (0, 0)
         | some ek =>
           if c.sgn == 0 then some (0, 0)
           else do let lx ← nkDm.lxMap.getOpt ek; let le ← nkDm.leMap.getOpt ek; some (c.sgn * lx, c.sgn * le)) := by
    intro c; unfold cornerLM toKBFCorner
    cases c.e with
    | none => rfl
    | some ek =>
      simp only [Option.map_some]
      by_cases hs : (c.sgn == 0) = true
      · simp [hs]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind, hlx, hle]
  have hpC : ∀ c : Online.FCorner,
      kbDm.pMap.getOpt (toKBFCorner c).v = nkDm.pMap.getOpt c.v := fun c => hp c.v
  unfold mkK2PadKey Online.mkK2PadKey
  dsimp only [toKBFKey]
  rw [hlm fs.c0, hlm fs.c1, hlm fs.c2]
  simp only [Bind.bind, hpC, option_map_bind, Option.map_some]
  rfl

private theorem mkK2BndKey_eq {nkDm : Online.DonorMaps}
    {kbDm : DonorMaps}
    (hL : kbDm.L = nkDm.L) (hcp : kbDm.cp = nkDm.cp) (hpt : kbDm.ptMode = nkDm.ptMode)
    (hp : ∀ v, kbDm.pMap.getOpt (toKBVKey v) = nkDm.pMap.getOpt v)
    (hlx : ∀ e, kbDm.lxMap.getOpt (toKBEKey e) = nkDm.lxMap.getOpt e)
    (hle : ∀ e, kbDm.leMap.getOpt (toKBEKey e) = nkDm.leMap.getOpt e)
    (hp1 : ∀ v, kbDm.p1Map.getOpt (toKBVKey v) = nkDm.p1Map.getOpt v)
    (hp2 : ∀ v, kbDm.p2Map.getOpt (toKBVKey v) = nkDm.p2Map.getOpt v)
    (bun : Online.K4RawBundle) (sp : Online.BSpec) :
    mkK2BndKey (toKBRawBundle bun) kbDm (toKBBSpec sp) =
      (Online.mkK2BndKey bun nkDm sp).map
        (fun p => (p.1, toKBBndKey p.2)) := by
  unfold mkK2BndKey Online.mkK2BndKey
    bndFlagOf toKBRawBundle toKBBSpec toKBBBase
  simp only [Bind.bind, Option.bind, hp, hlx, hle, hp1, hp2, hL, hcp, hpt]
  cases nkDm.pMap.getOpt sp.bs.ou with | none => rfl | some _ =>
  cases nkDm.pMap.getOpt sp.bs.ov with | none => rfl | some _ =>
  cases nkDm.lxMap.getOpt sp.bs.ek with | none => rfl | some _ =>
  cases nkDm.leMap.getOpt sp.bs.ek with | none => rfl | some _ =>
  cases nkDm.p1Map.getOpt sp.bs.ou with | none => rfl | some _ =>
  cases nkDm.p1Map.getOpt sp.bs.ov with | none => rfl | some _ =>
  cases nkDm.p2Map.getOpt sp.bs.ou with | none => rfl | some _ =>
  cases nkDm.p2Map.getOpt sp.bs.ov with | none => rfl | some _ =>
  rfl

private theorem lookupFaceVerified_to_kb {nkCache : Online.K2VerifiedCache}
    {kbCache : K2VerifiedCache}
    {nkDm : Online.DonorMaps} {kbDm : DonorMaps}
    (htamp : nkCache.tamperDelta = 0)
    (hF : ∀ k, kbCache.faceMap.getOpt (toKBFaceKey k) = nkCache.faceMap.getOpt k)
    (hP : ∀ k, kbCache.padMap.getOpt (toKBPadKey k) = nkCache.padMap.getOpt k)
    (hp : ∀ v, kbDm.pMap.getOpt (toKBVKey v) = nkDm.pMap.getOpt v)
    (hlx : ∀ e, kbDm.lxMap.getOpt (toKBEKey e) = nkDm.lxMap.getOpt e)
    (hle : ∀ e, kbDm.leMap.getOpt (toKBEKey e) = nkDm.leMap.getOpt e)
    {den : Int} {fs : Online.FKey} {val : Int}
    (h : Online.lookupFaceVerified nkCache nkDm den fs = .ok val) :
    lookupFaceVerified kbCache kbDm den (toKBFKey fs) = some val := by
  unfold Online.lookupFaceVerified at h
  unfold lookupFaceVerified
  by_cases hpad : (fs.tag == Online.tPAD) = true
  · have hpad' : ((toKBFKey fs).tag == tPAD) = true := hpad
    simp only [hpad, hpad', ↓reduceIte] at h ⊢
    rw [mkK2PadKey_eq hp hlx hle]
    cases hk : Online.mkK2PadKey nkDm den fs with
    | none => rw [hk] at h; cases h
    | some kp =>
      rw [hk] at h; dsimp only at h
      simp only [Option.map_some, Bind.bind, Option.bind, hP]
      cases hg : nkCache.padMap.getOpt kp with
      | none => rw [hg] at h; cases h
      | some raw =>
        rw [hg] at h; simp only [Pure.pure, Except.pure, Except.ok.injEq, htamp, add_zero] at h
        rw [← h]
  · have hpad' : ((toKBFKey fs).tag == tPAD) = false := Bool.eq_false_iff.mpr hpad
    simp only [hpad, hpad', Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [mkK2FaceKey_eq hp hlx hle]
    cases hk : Online.mkK2FaceKey nkDm den fs with
    | none => rw [hk] at h; cases h
    | some ck =>
      rcases ck with ⟨c, kf⟩
      rw [hk] at h; dsimp only at h
      simp only [Option.map_some, Bind.bind, Option.bind, hF]
      cases hg : nkCache.faceMap.getOpt kf with
      | none => rw [hg] at h; cases h
      | some raw =>
        rw [hg] at h
        simp only [Pure.pure, Except.pure, Except.ok.injEq, htamp, add_zero] at h
        rw [← h, upperPiRat_eq]

private theorem lookupBndVerified_to_kb {nkCache : Online.K2VerifiedCache}
    {kbCache : K2VerifiedCache}
    {nkDm : Online.DonorMaps} {kbDm : DonorMaps}
    (htamp : nkCache.tamperDelta = 0)
    (hB : ∀ k, kbCache.bndMap.getOpt (toKBBndKey k) = nkCache.bndMap.getOpt k)
    (hL : kbDm.L = nkDm.L) (hcp : kbDm.cp = nkDm.cp) (hpt : kbDm.ptMode = nkDm.ptMode)
    (hp : ∀ v, kbDm.pMap.getOpt (toKBVKey v) = nkDm.pMap.getOpt v)
    (hlx : ∀ e, kbDm.lxMap.getOpt (toKBEKey e) = nkDm.lxMap.getOpt e)
    (hle : ∀ e, kbDm.leMap.getOpt (toKBEKey e) = nkDm.leMap.getOpt e)
    (hp1 : ∀ v, kbDm.p1Map.getOpt (toKBVKey v) = nkDm.p1Map.getOpt v)
    (hp2 : ∀ v, kbDm.p2Map.getOpt (toKBVKey v) = nkDm.p2Map.getOpt v)
    {bun : Online.K4RawBundle}
    {sp : Online.BSpec} {val : Int}
    (h : Online.lookupBndVerified nkCache bun nkDm sp = .ok val) :
    lookupBndVerified kbCache (toKBRawBundle bun) kbDm (toKBBSpec sp) = some val := by
  unfold Online.lookupBndVerified at h
  unfold lookupBndVerified
  rw [mkK2BndKey_eq hL hcp hpt hp hlx hle hp1 hp2]
  cases hk : Online.mkK2BndKey bun nkDm sp with
  | none => rw [hk] at h; cases h
  | some ck =>
    rcases ck with ⟨c, kb⟩
    rw [hk] at h; dsimp only at h
    simp only [Option.map_some, Bind.bind, Option.bind, hB]
    cases hg : nkCache.bndMap.getOpt kb with
    | none => rw [hg] at h; cases h
    | some raw =>
      rw [hg] at h
      simp only [Pure.pure, Except.pure, Except.ok.injEq, htamp, add_zero] at h
      dsimp only [toKBRawBundle]
      rw [← h, upperPiRat_eq]

/-! ### `expandK4Pi02`, `reconstructK4PsiBlock`, `checkK4PsiBlock`, & `evalK4Fc6OutMax` Parity -/

private theorem scalePi02Aux_eq (pi02 : Array Int) (gScale : Int) (nPB nQ pb q : Nat)
    (pi0 pi2 : Array Int) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.scalePi02Aux pi02 gScale nPB nQ pb q pi0 pi2 =
      VoronoiK4.scalePi02Aux pi02 gScale nPB nQ pb q pi0 pi2 := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.scalePi02Aux VoronoiK4.scalePi02Aux
  split_ifs with h1 h2
  · exact scalePi02Aux_eq pi02 gScale nPB nQ pb (q + 1) _ _
  · exact scalePi02Aux_eq pi02 gScale nPB nQ (pb + 1) 0 _ _
  · rfl
termination_by (nPB - pb, nQ - q)

private theorem expandK4Pi02_eq (s : VoronoiK4.K4PotSlice) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandK4Pi02 (toKBPotSlice s) =
      VoronoiK4.expandK4Pi02 s := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandK4Pi02 VoronoiK4.expandK4Pi02 toKBPotSlice
  dsimp only
  split_ifs
  · rfl
  · exact congrArg some (scalePi02Aux_eq _ _ _ _ 0 0 _ _)

private theorem unpackPsiMRowAux_eq (nT : Nat) (negInf sent gScale : Int) (mnd : Array Int)
    (i j off : Nat) (row : Array Int) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.unpackPsiMRowAux nT negInf sent gScale mnd i j off row =
      VoronoiK4.unpackPsiMRowAux nT negInf sent gScale mnd i j off row := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.unpackPsiMRowAux VoronoiK4.unpackPsiMRowAux
  split_ifs
  · exact unpackPsiMRowAux_eq nT negInf sent gScale mnd i (j + 1) off _
  · exact unpackPsiMRowAux_eq nT negInf sent gScale mnd i (j + 1) (off + 1) _
  · rfl
termination_by nT - j

private theorem unpackPsiMAux_eq (nT : Nat) (negInf sent gScale : Int) (mnd : Array Int)
    (i off : Nat) (mat : Array (Array Int)) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.unpackPsiMAux nT negInf sent gScale mnd i off mat =
      VoronoiK4.unpackPsiMAux nT negInf sent gScale mnd i off mat := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.unpackPsiMAux VoronoiK4.unpackPsiMAux
  split_ifs
  · rw [unpackPsiMRowAux_eq]; exact unpackPsiMAux_eq nT negInf sent gScale mnd (i + 1) _ _
  · rfl
termination_by nT - i

private theorem buildPsiFMInnerAux_eq (nT : Nat) (halfNeg : Int) (rowM : Array Int)
    (w : Int) (v : Nat) (rowFM : Array Int) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiFMInnerAux nT halfNeg rowM w v rowFM =
      VoronoiK4.buildPsiFMInnerAux nT halfNeg rowM w v rowFM := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiFMInnerAux VoronoiK4.buildPsiFMInnerAux
  split_ifs
  · exact buildPsiFMInnerAux_eq nT halfNeg rowM w (v + 1) _
  · rfl
termination_by nT - v

private theorem buildPsiFMAux_eq (nT : Nat) (halfNeg : Int) (matM : Array (Array Int))
    (fe : Array (Nat × Nat × Int)) (i : Nat) (matFM : Array (Array Int)) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiFMAux nT halfNeg matM fe i matFM =
      VoronoiK4.buildPsiFMAux nT halfNeg matM fe i matFM := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiFMAux VoronoiK4.buildPsiFMAux
  by_cases h : i < fe.size
  · simp only [h, ↓reduceDIte]
    split_ifs
    · rfl
    · rw [buildPsiFMInnerAux_eq]; exact buildPsiFMAux_eq nT halfNeg matM fe (i + 1) _
  · simp only [h, ↓reduceDIte]
termination_by fe.size - i

private theorem buildPsiDInnerAux_eq (nT : Nat) (halfNeg : Int) (v b : Nat) (w : Int)
    (a : Nat) (matFM matD : Array (Array Int)) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiDInnerAux nT halfNeg v b w a matFM matD =
      VoronoiK4.buildPsiDInnerAux nT halfNeg v b w a matFM matD := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiDInnerAux VoronoiK4.buildPsiDInnerAux
  split_ifs
  · exact buildPsiDInnerAux_eq nT halfNeg v b w (a + 1) matFM _
  · rfl
termination_by nT - a

private theorem buildPsiDAux_eq (nT : Nat) (halfNeg : Int) (matFM : Array (Array Int))
    (le : Array (Nat × Nat × Int)) (i : Nat) (matD : Array (Array Int)) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiDAux nT halfNeg matFM le i matD =
      VoronoiK4.buildPsiDAux nT halfNeg matFM le i matD := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiDAux VoronoiK4.buildPsiDAux
  by_cases h : i < le.size
  · simp only [h, ↓reduceDIte]
    split_ifs
    · rfl
    · rw [buildPsiDInnerAux_eq]; exact buildPsiDAux_eq nT halfNeg matFM le (i + 1) _
  · simp only [h, ↓reduceDIte]
termination_by le.size - i

private theorem allArrayAux_eq {α : Type} (xs : Array α) (i : Nat) (p : α → Bool) :
    IntStream.allArrayAux xs i p = allArrayAux xs i p := by
  unfold IntStream.allArrayAux allArrayAux
  by_cases h : i < xs.size
  · simp only [h, ↓reduceDIte]
    by_cases hp : p xs[i] = true
    · simp only [hp, ↓reduceIte]; exact allArrayAux_eq xs (i + 1) p
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
  · simp only [h, ↓reduceDIte]
termination_by xs.size - i

private theorem allArray_eq {α : Type} (xs : Array α) (p : α → Bool) :
    IntStream.allArray xs p = allArray xs p :=
  allArrayAux_eq xs 0 p

private theorem checkK4PsiBlock_eq (blk : VoronoiK4.K4PsiBlock) :
    DiskCovering.N30.Lower.Energy.FlowDuality.checkK4PsiBlock (toFDPsiBlock blk) =
      VoronoiK4.checkK4PsiBlock blk := by
  rw [← checkK4PsiBlockFast_eq]
  unfold checkK4PsiBlockFast VoronoiK4.checkK4PsiBlock
    VoronoiK4.isSquareMat toFDPsiBlock
  simp only [allIdx_eq, allArray_eq]
  rfl

private theorem fc6Idx_eq (C1 C2 bp bc c1 c2 : Nat) :
    VoronoiK4.fc6Idx C1 C2 bp bc c1 c2 = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6Idx C1 C2 bp bc c1 c2 := rfl

private theorem fc6GetW_eq (edgeW : Array (Array (Array (Array Int)))) (i kd bp bn : Nat) (negInf : Int) :
    VoronoiK4.fc6GetW edgeW i kd bp bn negInf = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW edgeW i kd bp bn negInf := rfl

private theorem fc6RelaxMax_eq (arr : Array Int) (idx : Nat) (halfNeg nv : Int) :
    VoronoiK4.fc6RelaxMax arr idx halfNeg nv = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6RelaxMax arr idx halfNeg nv := rfl

private theorem fc6InitBnAux_eq (g e1Max e2Flag C1 C2 bPrev b0 kd0 dc1 dc2 : Nat)
    (sm : Bool) (halfNeg : Int) (edgeW : Array (Array (Array (Array Int))))
    (bn : Nat) (cur : Array Int)
    (hdc1 : dc1 = (if kd0 == 1 then 1 else 0)) (hdc2 : dc2 = (if kd0 == 2 then 1 else 0)) :
    VoronoiK4.fc6InitBnAux g e1Max e2Flag C1 C2 bPrev b0 kd0 dc1 dc2 sm halfNeg edgeW bn cur =
    ((List.range' bn (2 - bn)).filterMap fun bn' =>
      if fc6SkipInitBn g bPrev b0 kd0 bn' sm then none
      else
        let w0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW edgeW 0 kd0 bPrev bn' (halfNeg * 2)
        if halfNeg < w0 then some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6Idx C1 C2 b0 bn' dc1 dc2, w0) else none).foldl
      (init := cur) fun c (s, w0) => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6RelaxMax c s halfNeg w0 := by
  have hgo : ∀ m bn (_hm : bn + m = 2) (cur : Array Int),
      VoronoiK4.fc6InitBnAux g e1Max e2Flag C1 C2 bPrev b0 kd0 dc1 dc2 sm halfNeg edgeW bn cur =
      ((List.range' bn m).filterMap fun bn' =>
        if fc6SkipInitBn g bPrev b0 kd0 bn' sm then none
        else
          let w0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW edgeW 0 kd0 bPrev bn' (halfNeg * 2)
          if halfNeg < w0 then some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6Idx C1 C2 b0 bn' dc1 dc2, w0) else none).foldl
        (init := cur) fun c (s, w0) => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6RelaxMax c s halfNeg w0 := by
    intro m; induction m with
    | zero =>
      intro bn hm cur
      unfold VoronoiK4.fc6InitBnAux
      have hlt : ¬ bn < 2 := by omega
      simp [hlt]
    | succ r ih =>
      intro bn hm cur
      unfold VoronoiK4.fc6InitBnAux
      have hlt : bn < 2 := by omega
      simp only [hlt, ↓reduceIte, List.range'_succ, List.filterMap_cons, fc6Idx_eq, fc6GetW_eq, fc6RelaxMax_eq]
      have hskip : ((sm && ((b0 == 1 && bn == 1) || (bPrev == 1 && bn == 1))) ||
          (g == 1 && sm && bn == 1 && 1 ≤ dc1 + dc2)) =
          fc6SkipInitBn g bPrev b0 kd0 bn sm := by
        unfold fc6SkipInitBn; rw [hdc1, hdc2]
      rw [hskip]
      by_cases hs : fc6SkipInitBn g bPrev b0 kd0 bn sm = true
      · simp only [hs, ↓reduceIte]; exact ih (bn + 1) (by omega) cur
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        by_cases hw : halfNeg < DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW edgeW 0 kd0 bPrev bn (halfNeg * 2)
        · simp only [hw, ↓reduceIte, List.foldl_cons]
          exact ih (bn + 1) (by omega) _
        · simp only [hw, ↓reduceIte]; exact ih (bn + 1) (by omega) cur
  by_cases hle : bn ≤ 2
  · exact hgo (2 - bn) bn (by omega) cur
  · unfold VoronoiK4.fc6InitBnAux
    have h1 : ¬ bn < 2 := by omega
    have h2 : 2 - bn = 0 := by omega
    simp [h1, h2]

private theorem fc6InitKdAux_eq (g e1Max e2Flag C1 C2 bPrev b0 : Nat) (sm : Bool) (halfNeg : Int)
    (edgeW : Array (Array (Array (Array Int)))) (cur : Array Int) :
    VoronoiK4.fc6InitKdAux g e1Max e2Flag C1 C2 bPrev b0 sm halfNeg edgeW 0 cur =
    fc6RelaxInitList halfNeg
      (fc6InitEdges g e1Max e2Flag C1 C2 bPrev b0 sm halfNeg edgeW) cur := by
  have hgo : ∀ m kd0 (_hm : kd0 + m = 3) (cur : Array Int),
      VoronoiK4.fc6InitKdAux g e1Max e2Flag C1 C2 bPrev b0 sm halfNeg edgeW kd0 cur =
      ((List.range' kd0 m).flatMap fun k =>
        let dc1 := if k == 1 then 1 else 0
        let dc2 := if k == 2 then 1 else 0
        if fc6SkipKd e1Max e2Flag bPrev b0 0 0 k sm then []
        else (List.range 2).filterMap fun bn =>
          if fc6SkipInitBn g bPrev b0 k bn sm then none
          else
            let w0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW edgeW 0 k bPrev bn (halfNeg * 2)
            if halfNeg < w0 then some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6Idx C1 C2 b0 bn dc1 dc2, w0) else none).foldl
        (init := cur) fun c (s, w0) => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6RelaxMax c s halfNeg w0 := by
    intro m; induction m with
    | zero =>
      intro kd0 hm cur
      unfold VoronoiK4.fc6InitKdAux
      have hlt : ¬ kd0 < 3 := by omega
      simp [hlt]
    | succ r ih =>
      intro kd0 hm cur
      unfold VoronoiK4.fc6InitKdAux
      have hlt : kd0 < 3 := by omega
      simp only [hlt, ↓reduceIte, List.range'_succ, List.flatMap_cons, List.foldl_append]
      have hsk : ((if 0 < kd0 then 1 else 0) != b0 || e1Max < (if kd0 == 1 then 1 else 0) ||
          e2Flag < (if kd0 == 2 then 1 else 0) ||
          (sm && bPrev == 1 && 1 ≤ (if kd0 == 1 then 1 else 0) + (if kd0 == 2 then 1 else 0))) =
          fc6SkipKd e1Max e2Flag bPrev b0 0 0 kd0 sm := by
        unfold fc6SkipKd; simp
      rw [hsk]
      by_cases hs : fc6SkipKd e1Max e2Flag bPrev b0 0 0 kd0 sm = true
      · simp only [hs, ↓reduceIte, List.foldl_nil]; exact ih (kd0 + 1) (by omega) cur
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rw [fc6InitBnAux_eq g e1Max e2Flag C1 C2 bPrev b0 kd0 _ _ sm halfNeg edgeW 0 cur rfl rfl]
        have hr2 : List.range' 0 2 = List.range 2 := by decide
        rw [hr2]
        exact ih (kd0 + 1) (by omega) _
  have hr3 : List.range' 0 3 = List.range 3 := by decide
  simpa only [fc6RelaxInitList, fc6InitEdges, hr3] using
    hgo 3 0 rfl cur

private theorem fc6StepBnAux_eq (e1Max e2Flag C1 C2 bPrev stepIdx bp bc kd nc1 nc2 : Nat)
    (sm isLast : Bool) (halfNeg pv : Int) (edgeW : Array (Array (Array (Array Int))))
    (bn : Nat) (nxt : Array Int) :
    VoronoiK4.fc6StepBnAux e1Max e2Flag C1 C2 bPrev stepIdx bp bc kd nc1 nc2 sm isLast halfNeg pv edgeW bn nxt =
    ((List.range' bn (2 - bn)).filterMap fun bn' =>
      if (sm && bc == 1 && bn' == 1) || (isLast && sm && bn' == 1 && (bPrev == 1 || 1 ≤ nc1 + nc2)) then none
      else
        let wi := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW edgeW stepIdx kd bp bn' (halfNeg * 2)
        if halfNeg < wi then some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6Idx C1 C2 bc bn' nc1 nc2, wi) else none).foldl
      (init := nxt) fun a (v, wi) => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6RelaxMax a v halfNeg (pv + wi) := by
  have hgo : ∀ m bn (_hm : bn + m = 2) (nxt : Array Int),
      VoronoiK4.fc6StepBnAux e1Max e2Flag C1 C2 bPrev stepIdx bp bc kd nc1 nc2 sm isLast halfNeg pv edgeW bn nxt =
      ((List.range' bn m).filterMap fun bn' =>
        if (sm && bc == 1 && bn' == 1) || (isLast && sm && bn' == 1 && (bPrev == 1 || 1 ≤ nc1 + nc2)) then none
        else
          let wi := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW edgeW stepIdx kd bp bn' (halfNeg * 2)
          if halfNeg < wi then some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6Idx C1 C2 bc bn' nc1 nc2, wi) else none).foldl
        (init := nxt) fun a (v, wi) => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6RelaxMax a v halfNeg (pv + wi) := by
    intro m; induction m with
    | zero =>
      intro bn hm nxt; unfold VoronoiK4.fc6StepBnAux
      have hlt : ¬ bn < 2 := by omega
      simp only [hlt, ↓reduceIte, List.range'_zero, List.filterMap_nil, List.foldl_nil]
    | succ r ih =>
      intro bn hm nxt; unfold VoronoiK4.fc6StepBnAux
      have hlt : bn < 2 := by omega
      simp only [hlt, ↓reduceIte, List.range'_succ, List.filterMap_cons, fc6Idx_eq, fc6GetW_eq, fc6RelaxMax_eq]
      by_cases hs : ((sm && bc == 1 && bn == 1) || (isLast && sm && bn == 1 && (bPrev == 1 || decide (1 ≤ nc1 + nc2)))) = true
      · simp only [hs, ↓reduceIte]; exact ih (bn + 1) (by omega) nxt
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        by_cases hw : halfNeg < DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW edgeW stepIdx kd bp bn (halfNeg * 2)
        · simp only [hw, ↓reduceIte, List.foldl_cons]; exact ih (bn + 1) (by omega) _
        · simp only [hw, ↓reduceIte]; exact ih (bn + 1) (by omega) nxt
  by_cases hle : bn ≤ 2
  · exact hgo (2 - bn) bn (by omega) nxt
  · unfold VoronoiK4.fc6StepBnAux
    have h1 : ¬ bn < 2 := by omega
    have h2 : 2 - bn = 0 := by omega
    simp only [h1, h2, ↓reduceIte, List.range'_zero, List.filterMap_nil, List.foldl_nil]

private def fc6CellEdges (e1Max e2Flag C1 C2 bPrev stepIdx : Nat) (sm isLast : Bool)
    (halfNeg : Int) (edgeW : Array (Array (Array (Array Int))))
    (bp bc c1 c2 : Nat) : List (Nat × Nat × Int) :=
  let u := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6Idx C1 C2 bp bc c1 c2
  (List.range 3).flatMap fun kd =>
    let nc1 := c1 + (if kd == 1 then 1 else 0)
    let nc2 := c2 + (if kd == 2 then 1 else 0)
    if fc6SkipKd e1Max e2Flag bPrev bc c1 c2 kd sm then []
    else (List.range 2).filterMap fun bn =>
      if fc6SkipStepBn bPrev bc c1 c2 kd bn sm isLast then none
      else
        let wi := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW edgeW stepIdx kd bp bn (halfNeg * 2)
        if halfNeg < wi then some (u, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6Idx C1 C2 bc bn nc1 nc2, wi) else none

private theorem fc6StepKdAux_eq (e1Max e2Flag C1 C2 bPrev stepIdx bp bc c1 c2 : Nat)
    (sm isLast : Bool) (halfNeg : Int) (edgeW : Array (Array (Array (Array Int))))
    (cur nxt : Array Int) :
    let u := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6Idx C1 C2 bp bc c1 c2
    let pv := cur.getD u (halfNeg * 2)
    (if halfNeg < pv then
       VoronoiK4.fc6StepKdAux e1Max e2Flag C1 C2 bPrev stepIdx bp bc c1 c2 sm isLast halfNeg pv edgeW 0 nxt
     else nxt) =
    fc6RelaxStepList halfNeg cur
      (fc6CellEdges e1Max e2Flag C1 C2 bPrev stepIdx sm isLast halfNeg edgeW bp bc c1 c2) nxt := by
  dsimp only [fc6CellEdges]
  set u := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6Idx C1 C2 bp bc c1 c2
  set pv := cur.getD u (halfNeg * 2)
  by_cases hpv : halfNeg < pv
  · simp only [hpv, ↓reduceIte]
    have hgo : ∀ m kd (_hm : kd + m = 3) (nxt : Array Int),
        VoronoiK4.fc6StepKdAux e1Max e2Flag C1 C2 bPrev stepIdx bp bc c1 c2 sm isLast halfNeg pv edgeW kd nxt =
        fc6RelaxStepList halfNeg cur
          ((List.range' kd m).flatMap fun k =>
            let nc1 := c1 + (if k == 1 then 1 else 0)
            let nc2 := c2 + (if k == 2 then 1 else 0)
            if fc6SkipKd e1Max e2Flag bPrev bc c1 c2 k sm then []
            else (List.range 2).filterMap fun bn =>
              if fc6SkipStepBn bPrev bc c1 c2 k bn sm isLast then none
              else
                let wi := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW edgeW stepIdx k bp bn (halfNeg * 2)
                if halfNeg < wi then some (u, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6Idx C1 C2 bc bn nc1 nc2, wi) else none) nxt := by
      intro m; induction m with
      | zero =>
        intro kd hm nxt; unfold VoronoiK4.fc6StepKdAux fc6RelaxStepList
        have hlt : ¬ kd < 3 := by omega
        simp only [hlt, ↓reduceIte, List.range'_zero, List.flatMap_nil, List.foldl_nil]
      | succ r ih =>
        intro kd hm nxt; unfold VoronoiK4.fc6StepKdAux
        have hlt : kd < 3 := by omega
        simp only [hlt, ↓reduceIte, List.range'_succ, List.flatMap_cons]
        unfold fc6RelaxStepList
        rw [List.foldl_append]
        have hskEq : (((if 0 < kd then 1 else 0) != bc) ||
            decide (e1Max < c1 + (if kd == 1 then 1 else 0)) ||
            decide (e2Flag < c2 + (if kd == 2 then 1 else 0)) ||
            (sm && bPrev == 1 && decide (1 ≤ (c1 + (if kd == 1 then 1 else 0)) + (c2 + (if kd == 2 then 1 else 0))))) =
            fc6SkipKd e1Max e2Flag bPrev bc c1 c2 kd sm := rfl
        rw [hskEq]
        by_cases hsk : fc6SkipKd e1Max e2Flag bPrev bc c1 c2 kd sm = true
        · simp only [hsk, ↓reduceIte, List.foldl_nil]; exact ih (kd + 1) (by omega) nxt
        · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
          rw [fc6StepBnAux_eq]
          have hr2 : List.range' 0 2 = List.range 2 := by decide
          rw [hr2]
          have hconv : ∀ (l : List (Nat × Int)) (a : Array Int),
              l.foldl (init := a) (fun x (v, wi) => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6RelaxMax x v halfNeg (pv + wi)) =
              (l.map fun (v, wi) => (u, v, wi)).foldl (init := a) fun x (u', v, wi) =>
                let pv' := cur.getD u' (halfNeg * 2)
                if halfNeg < pv' then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6RelaxMax x v halfNeg (pv' + wi) else x := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons p rest ihl =>
              intro a; simp only [List.map_cons, List.foldl_cons, show cur.getD u (halfNeg * 2) = pv from rfl,
                hpv, ↓reduceIte]
              exact ihl _
          rw [hconv]
          have hfm : (List.filterMap (fun bn' =>
              if (sm && bc == 1 && bn' == 1) || (isLast && sm && bn' == 1 && (bPrev == 1 || 1 ≤ (c1 + if kd == 1 then 1 else 0) + (c2 + if kd == 2 then 1 else 0))) then none
              else let wi := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW edgeW stepIdx kd bp bn' (halfNeg * 2)
                if halfNeg < wi then some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6Idx C1 C2 bc bn' (c1 + if kd == 1 then 1 else 0) (c2 + if kd == 2 then 1 else 0), wi) else none)
              (List.range 2)).map (fun (v, wi) => (u, v, wi)) =
            (List.range 2).filterMap fun bn =>
              if fc6SkipStepBn bPrev bc c1 c2 kd bn sm isLast then none
              else let wi := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW edgeW stepIdx kd bp bn (halfNeg * 2)
                if halfNeg < wi then some (u, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6Idx C1 C2 bc bn (c1 + if kd == 1 then 1 else 0) (c2 + if kd == 2 then 1 else 0), wi) else none := by
            have aux : ∀ (l : List Nat),
                (l.filterMap fun bn' =>
                  if fc6SkipStepBn bPrev bc c1 c2 kd bn' sm isLast then none
                  else let wi := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW edgeW stepIdx kd bp bn' (halfNeg * 2)
                    if halfNeg < wi then some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6Idx C1 C2 bc bn' (c1 + if kd == 1 then 1 else 0) (c2 + if kd == 2 then 1 else 0), wi) else none).map
                  (fun (v, wi) => (u, v, wi)) =
                l.filterMap fun bn =>
                  if fc6SkipStepBn bPrev bc c1 c2 kd bn sm isLast then none
                  else let wi := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW edgeW stepIdx kd bp bn (halfNeg * 2)
                    if halfNeg < wi then some (u, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6Idx C1 C2 bc bn (c1 + if kd == 1 then 1 else 0) (c2 + if kd == 2 then 1 else 0), wi) else none := by
              intro l; induction l with
              | nil => rfl
              | cons x rest ihl =>
                simp only [List.filterMap_cons]
                by_cases h1 : fc6SkipStepBn bPrev bc c1 c2 kd x sm isLast = true
                · simp only [h1, ↓reduceIte, ihl]
                · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                  by_cases h2 : halfNeg < DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW edgeW stepIdx kd bp x (halfNeg * 2)
                  · simp only [h2, ↓reduceIte, List.map_cons, ihl]
                  · simp only [h2, ↓reduceIte, ihl]
            exact aux (List.range 2)
          rw [hfm]
          exact ih (kd + 1) (by omega) _
    have hr3 : List.range' 0 3 = List.range 3 := by decide
    simpa only [hr3] using hgo 3 0 rfl nxt
  · simp only [hpv, ↓reduceIte]
    have hnoop : ∀ (l : List (Nat × Nat × Int)), (∀ e ∈ l, e.1 = u) →
        fc6RelaxStepList halfNeg cur l nxt = nxt := by
      intro l; induction l generalizing nxt with
      | nil => intro _; rfl
      | cons e rest ihl =>
        intro hall
        unfold fc6RelaxStepList
        simp only [List.foldl_cons, hall e (List.mem_cons_self ..), show cur.getD u (halfNeg * 2) = pv from rfl,
          hpv, ↓reduceIte]
        exact ihl nxt (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    symm
    refine hnoop _ fun e he => ?_
    obtain ⟨kd, _, he1⟩ := List.mem_flatMap.mp he
    by_cases hsk : fc6SkipKd e1Max e2Flag bPrev bc c1 c2 kd sm = true
    · simp [hsk] at he1
    · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at he1
      obtain ⟨bn, _, he2⟩ := List.mem_filterMap.mp he1
      by_cases h1 : fc6SkipStepBn bPrev bc c1 c2 kd bn sm isLast = true
      · simp [h1] at he2
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at he2
        by_cases h2 : halfNeg < DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW edgeW stepIdx kd bp bn (halfNeg * 2)
        · simp only [h2, ↓reduceIte, Option.some.injEq] at he2
          rcases he2 with rfl; rfl
        · simp [h2] at he2

private theorem list_range_cons_of_pos {n : Nat} (h : 0 < n) :
    List.range n = 0 :: List.range' 1 (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [List.range_eq_range', List.range'_succ]
    simp

private def fc6TailEdges (e1Max e2Flag C1 C2 bPrev stepIdx : Nat) (sm isLast : Bool)
    (halfNeg : Int) (edgeW : Array (Array (Array (Array Int))))
    (bp bc c1 c2 : Nat) : List (Nat × Nat × Int) :=
  let cellE := fc6CellEdges e1Max e2Flag C1 C2 bPrev stepIdx sm isLast halfNeg edgeW
  if bp < 2 then
    if bc < 2 then
      if c1 < C1 then
        (List.range' c2 (C2 - c2)).flatMap (cellE bp bc c1) ++
        (List.range' (c1 + 1) (C1 - (c1 + 1))).flatMap (fun c1' => (List.range C2).flatMap (cellE bp bc c1')) ++
        (List.range' (bc + 1) (2 - (bc + 1))).flatMap (fun bc' => (List.range C1).flatMap fun c1' => (List.range C2).flatMap (cellE bp bc' c1')) ++
        (List.range' (bp + 1) (2 - (bp + 1))).flatMap (fun bp' => (List.range 2).flatMap fun bc' => (List.range C1).flatMap fun c1' => (List.range C2).flatMap (cellE bp' bc' c1'))
      else
        (List.range' (bc + 1) (2 - (bc + 1))).flatMap (fun bc' => (List.range C1).flatMap fun c1' => (List.range C2).flatMap (cellE bp bc' c1')) ++
        (List.range' (bp + 1) (2 - (bp + 1))).flatMap (fun bp' => (List.range 2).flatMap fun bc' => (List.range C1).flatMap fun c1' => (List.range C2).flatMap (cellE bp' bc' c1'))
    else
      (List.range' (bp + 1) (2 - (bp + 1))).flatMap (fun bp' => (List.range 2).flatMap fun bc' => (List.range C1).flatMap fun c1' => (List.range C2).flatMap (cellE bp' bc' c1'))
  else []

private theorem fc6StepStateAux_go_eq (e1Max e2Flag C1 C2 bPrev stepIdx : Nat)
    (sm isLast : Bool) (halfNeg : Int) (edgeW : Array (Array (Array (Array Int))))
    (cur : Array Int) (bp bc c1 c2 : Nat) (a : Array Int) :
    VoronoiK4.fc6StepStateAux e1Max e2Flag C1 C2 bPrev stepIdx sm isLast halfNeg edgeW cur bp bc c1 c2 a =
    fc6RelaxStepList halfNeg cur
      (fc6TailEdges e1Max e2Flag C1 C2 bPrev stepIdx sm isLast halfNeg edgeW bp bc c1 c2) a := by
  have hrelax_app : ∀ (l1 l2 : List (Nat × Nat × Int)) (x : Array Int),
      fc6RelaxStepList halfNeg cur (l1 ++ l2) x =
      fc6RelaxStepList halfNeg cur l2 (fc6RelaxStepList halfNeg cur l1 x) := by
    intro l1 l2 x; unfold fc6RelaxStepList; exact List.foldl_append
  unfold VoronoiK4.fc6StepStateAux
  by_cases hbp : bp < 2
  · simp only [hbp, ↓reduceIte]
    by_cases hbc : bc < 2
    · simp only [hbc, ↓reduceIte]
      by_cases hc1 : c1 < C1
      · simp only [hc1, ↓reduceIte]
        by_cases hc2 : c2 < C2
        · simp only [hc2, ↓reduceIte]
          rw [fc6StepStateAux_go_eq e1Max e2Flag C1 C2 bPrev stepIdx sm isLast halfNeg edgeW cur bp bc c1 (c2 + 1)]
          rw [fc6Idx_eq]
          have hstep := fc6StepKdAux_eq e1Max e2Flag C1 C2 bPrev stepIdx bp bc c1 c2 sm isLast halfNeg edgeW cur a
          dsimp only at hstep
          rw [hstep, ← hrelax_app]
          congr 1
          dsimp only [fc6TailEdges]
          simp only [hbp, hbc, hc1, ↓reduceIte]
          have hr : List.range' c2 (C2 - c2) = c2 :: List.range' (c2 + 1) (C2 - (c2 + 1)) := by
            have : C2 - c2 = (C2 - (c2 + 1)) + 1 := by omega
            rw [this, List.range'_succ]
          rw [hr, List.flatMap_cons]
          simp only [List.append_assoc]
        · simp only [hc2, ↓reduceIte]
          rw [fc6StepStateAux_go_eq e1Max e2Flag C1 C2 bPrev stepIdx sm isLast halfNeg edgeW cur bp bc (c1 + 1) 0]
          congr 1
          dsimp only [fc6TailEdges]
          simp only [hbp, hbc, hc1, ↓reduceIte]
          have h0 : C2 - c2 = 0 := by omega
          simp only [h0, List.range'_zero, List.flatMap_nil, List.nil_append]
          by_cases hc1' : c1 + 1 < C1
          · simp only [hc1', ↓reduceIte]
            have hr : List.range' (c1 + 1) (C1 - (c1 + 1)) = (c1 + 1) :: List.range' (c1 + 2) (C1 - (c1 + 2)) := by
              have : C1 - (c1 + 1) = (C1 - (c1 + 2)) + 1 := by omega
              rw [this, List.range'_succ]
            rw [hr, List.flatMap_cons, show List.range' 0 (C2 - 0) = List.range C2 by simp [List.range'_eq_map_range]]
          · simp only [hc1', ↓reduceIte]
            have h0' : C1 - (c1 + 1) = 0 := by omega
            simp only [h0', List.range'_zero, List.flatMap_nil, List.nil_append]
      · simp only [hc1, ↓reduceIte]
        rw [fc6StepStateAux_go_eq e1Max e2Flag C1 C2 bPrev stepIdx sm isLast halfNeg edgeW cur bp (bc + 1) 0 0]
        congr 1
        dsimp only [fc6TailEdges]
        simp only [hbp, hbc, hc1, ↓reduceIte]
        by_cases hbc' : bc + 1 < 2
        · simp only [hbc', ↓reduceIte]
          have hr : List.range' (bc + 1) (2 - (bc + 1)) = (bc + 1) :: List.range' (bc + 2) (2 - (bc + 2)) := by
            have : 2 - (bc + 1) = (2 - (bc + 2)) + 1 := by omega
            rw [this, List.range'_succ]
          rw [hr, List.flatMap_cons]
          by_cases hC1 : 0 < C1
          · simp only [hC1, ↓reduceIte]
            rw [list_range_cons_of_pos hC1, List.flatMap_cons,
              show List.range' 0 (C2 - 0) = List.range C2 by simp [List.range'_eq_map_range]]
          · have hC1z : C1 = 0 := by omega
            subst hC1z; simp
        · simp only [hbc', ↓reduceIte, show 2 - (bc + 1) = 0 by omega,
            List.range'_zero, List.flatMap_nil, List.nil_append]
    · simp only [hbc, ↓reduceIte]
      rw [fc6StepStateAux_go_eq e1Max e2Flag C1 C2 bPrev stepIdx sm isLast halfNeg edgeW cur (bp + 1) 0 0 0]
      congr 1
      dsimp only [fc6TailEdges]
      simp only [hbp, hbc, ↓reduceIte]
      by_cases hbp' : bp + 1 < 2
      · simp only [hbp', ↓reduceIte, show (0 : Nat) < 2 by decide]
        have hr : List.range' (bp + 1) (2 - (bp + 1)) = (bp + 1) :: List.range' (bp + 2) (2 - (bp + 2)) := by
          have : 2 - (bp + 1) = (2 - (bp + 2)) + 1 := by omega
          rw [this, List.range'_succ]
        rw [hr, List.flatMap_cons]
        have hr2 : List.range 2 = 0 :: List.range' 1 (2 - 1) := by decide
        rw [hr2, List.flatMap_cons]
        by_cases hC1 : 0 < C1
        · simp only [hC1, ↓reduceIte]
          rw [list_range_cons_of_pos hC1, List.flatMap_cons,
            show List.range' 0 (C2 - 0) = List.range C2 by simp [List.range'_eq_map_range]]
        · have hC1z : C1 = 0 := by omega
          subst hC1z; simp
      · simp only [hbp', ↓reduceIte, show 2 - (bp + 1) = 0 by omega,
          List.range'_zero, List.flatMap_nil]
  · simp only [hbp, ↓reduceIte]
    dsimp only [fc6TailEdges, fc6RelaxStepList]
    simp [hbp]
termination_by (2 - bp, 2 - bc, C1 - c1, C2 - c2)

private theorem fc6StepStateAux_eq (e1Max e2Flag C1 C2 bPrev stepIdx : Nat)
    (sm isLast : Bool) (halfNeg : Int) (edgeW : Array (Array (Array (Array Int))))
    (cur nxt : Array Int) :
    VoronoiK4.fc6StepStateAux e1Max e2Flag C1 C2 bPrev stepIdx sm isLast halfNeg edgeW cur 0 0 0 0 nxt =
    fc6RelaxStepList halfNeg cur
      (fc6StepEdges e1Max e2Flag C1 C2 bPrev stepIdx sm isLast halfNeg edgeW) nxt := by
  rw [fc6StepStateAux_go_eq]
  congr 1
  dsimp only [fc6TailEdges, fc6CellEdges, fc6StepEdges]
  have hr2 : List.range 2 = [0, 1] := by decide
  simp only [show (0 : Nat) < 2 by decide, ↓reduceIte, hr2, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  have hr1 : List.range' 1 1 = [1] := by decide
  simp only [show 2 - 1 = 1 by decide, hr1, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  by_cases hC1 : 0 < C1
  · simp only [hC1, ↓reduceIte]
    rw [list_range_cons_of_pos hC1]
    simp only [List.flatMap_cons, show List.range' 0 (C2 - 0) = List.range C2 by simp [List.range'_eq_map_range],
      Nat.zero_add, List.append_assoc]
    rfl
  · have hC1z : C1 = 0 := by omega
    subst hC1z; simp

private theorem fc6BuildLayersAux_size_pos (g e1Max e2Flag C1 C2 dpSz bPrev : Nat)
    (sm : Bool) (halfNeg : Int) (edgeW : Array (Array (Array (Array Int))))
    (k : Nat) (c0 : Array Int) (a0 : Array (Array Int)) (h0 : 0 < a0.size) :
    0 < (fc6BuildLayersAux g e1Max e2Flag C1 C2 dpSz bPrev sm halfNeg edgeW k c0 a0).size := by
  unfold fc6BuildLayersAux
  split_ifs
  · exact fc6BuildLayersAux_size_pos g e1Max e2Flag C1 C2 dpSz bPrev sm halfNeg edgeW (k + 1) _ _ (by simp)
  · exact h0
termination_by g - k

private theorem fc6RunStepsAux_eq (g e1Max e2Flag C1 C2 dpSz bPrev : Nat)
    (sm : Bool) (halfNeg : Int) (edgeW : Array (Array (Array (Array Int))))
    (i : Nat) (cur : Array Int) (acc : Array (Array Int))
    (hlast : acc.getD (acc.size - 1) cur = cur) :
    VoronoiK4.fc6RunStepsAux g e1Max e2Flag C1 C2 dpSz bPrev sm halfNeg edgeW i cur =
    (let layers := fc6BuildLayersAux g e1Max e2Flag C1 C2 dpSz bPrev sm halfNeg edgeW i cur acc
     layers.getD (layers.size - 1) cur) := by
  unfold VoronoiK4.fc6RunStepsAux fc6BuildLayersAux
  by_cases hlt : i < g
  · simp only [hlt, ↓reduceIte]
    rw [fc6StepStateAux_eq e1Max e2Flag C1 C2 bPrev i sm (i == g - 1) halfNeg edgeW cur]
    set nxt := fc6RelaxStepList halfNeg cur
      (fc6StepEdges e1Max e2Flag C1 C2 bPrev i sm (i == g - 1) halfNeg edgeW)
      (Array.replicate dpSz (halfNeg * 2))
    have hlast' : (acc.push nxt).getD ((acc.push nxt).size - 1) nxt = nxt := by
      simp [Array.getD]
    have hres := fc6RunStepsAux_eq g e1Max e2Flag C1 C2 dpSz bPrev sm halfNeg edgeW (i + 1) nxt (acc.push nxt) hlast'
    rw [hres]
    have hgt := fc6BuildLayersAux_size_pos g e1Max e2Flag C1 C2 dpSz bPrev sm halfNeg edgeW (i + 1) nxt (acc.push nxt) (by simp)
    simp only [Array.getD, show (fc6BuildLayersAux g e1Max e2Flag C1 C2 dpSz bPrev sm halfNeg edgeW (i + 1) nxt (acc.push nxt)).size - 1 <
      (fc6BuildLayersAux g e1Max e2Flag C1 C2 dpSz bPrev sm halfNeg edgeW (i + 1) nxt (acc.push nxt)).size by omega,
      ↓reduceDIte]
  · simp only [hlt, ↓reduceIte]; exact hlast.symm
termination_by g - i

private theorem fc6ExtractMaxAux_eq (C1 C2 bPrev bgm1 bNext : Nat) (sm : Bool) (halfNeg : Int)
    (cur : Array Int) (c1 c2 : Nat) (best : Int) :
    VoronoiK4.fc6ExtractMaxAux C1 C2 bPrev bgm1 bNext sm halfNeg cur c1 c2 best =
    (if c1 < C1 then
      let b1 := (List.range' c2 (C2 - c2)).foldl (init := best) fun b c2' =>
        let skip := (sm && bPrev == 1 && 1 ≤ c1 + c2') || (sm && bNext == 1 && (bPrev == 1 || 1 ≤ c1 + c2'))
        if skip then b else let v := cur.getD (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6Idx C1 C2 bgm1 bNext c1 c2') (halfNeg * 2); if b < v then v else b
      (List.range' (c1 + 1) (C1 - (c1 + 1))).foldl (init := b1) fun b1' c1' =>
        (List.range C2).foldl (init := b1') fun b c2' =>
          let skip := (sm && bPrev == 1 && 1 ≤ c1' + c2') || (sm && bNext == 1 && (bPrev == 1 || 1 ≤ c1' + c2'))
          if skip then b else let v := cur.getD (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6Idx C1 C2 bgm1 bNext c1' c2') (halfNeg * 2); if b < v then v else b
     else best) := by
  unfold VoronoiK4.fc6ExtractMaxAux
  by_cases hc1 : c1 < C1
  · simp only [hc1, ↓reduceIte]
    by_cases hc2 : c2 < C2
    · simp only [hc2, ↓reduceIte]
      rw [fc6ExtractMaxAux_eq C1 C2 bPrev bgm1 bNext sm halfNeg cur c1 (c2 + 1)]
      simp only [hc1, ↓reduceIte, fc6Idx_eq]
      have hr : List.range' c2 (C2 - c2) = c2 :: List.range' (c2 + 1) (C2 - (c2 + 1)) := by
        have : C2 - c2 = (C2 - (c2 + 1)) + 1 := by omega
        rw [this, List.range'_succ]
      rw [hr, List.foldl_cons]
      by_cases hsk : ((sm && bPrev == 1 && decide (1 ≤ c1 + c2)) || (sm && bNext == 1 && (bPrev == 1 || decide (1 ≤ c1 + c2)))) = true <;>
        simp [hsk]
    · simp only [hc2, ↓reduceIte]
      rw [fc6ExtractMaxAux_eq C1 C2 bPrev bgm1 bNext sm halfNeg cur (c1 + 1) 0]
      have h0 : C2 - c2 = 0 := by omega
      simp only [h0, List.range'_zero, List.foldl_nil]
      by_cases hc1' : c1 + 1 < C1
      · simp only [hc1', ↓reduceIte]
        have hr : List.range' (c1 + 1) (C1 - (c1 + 1)) = (c1 + 1) :: List.range' (c1 + 2) (C1 - (c1 + 2)) := by
          have : C1 - (c1 + 1) = (C1 - (c1 + 2)) + 1 := by omega
          rw [this, List.range'_succ]
        rw [hr, List.foldl_cons, show List.range' 0 (C2 - 0) = List.range C2 by simp [List.range'_eq_map_range]]
      · simp only [hc1', ↓reduceIte, show C1 - (c1 + 1) = 0 by omega, List.range'_zero, List.foldl_nil]
  · simp only [hc1, ↓reduceIte]
termination_by (C1 - c1, C2 - c2)

private theorem fc6FillRowAux_eq (nP C1 C2 bPrev : Nat) (sm : Bool) (halfNeg : Int)
    (cur : Array Int) (pR : Nat) (row : Array Int)
    (hsz : row.size = nP)
    (hprev : ∀ j < pR, ∀ hj : j < nP, row[j]'(hsz ▸ hj) = fc6ExtractMax C1 C2 bPrev (j / 2) (j % 2) sm halfNeg cur) :
    VoronoiK4.fc6FillRowAux nP C1 C2 bPrev sm halfNeg cur pR row =
    Array.ofFn fun j : Fin nP => fc6ExtractMax C1 C2 bPrev (j.val / 2) (j.val % 2) sm halfNeg cur := by
  unfold VoronoiK4.fc6FillRowAux
  by_cases hlt : pR < nP
  · simp only [hlt, ↓reduceIte]
    have hbest : (if sm && pR / 2 == 1 && pR % 2 == 1 then halfNeg * 2
        else VoronoiK4.fc6ExtractMaxAux C1 C2 bPrev (pR / 2) (pR % 2) sm halfNeg cur 0 0 (halfNeg * 2)) =
        fc6ExtractMax C1 C2 bPrev (pR / 2) (pR % 2) sm halfNeg cur := by
      unfold fc6ExtractMax
      split_ifs
      · rfl
      · rw [fc6ExtractMaxAux_eq]
        by_cases hC1 : 0 < C1
        · simp only [hC1, ↓reduceIte]
          rw [list_range_cons_of_pos hC1, List.foldl_cons,
            show List.range' 0 (C2 - 0) = List.range C2 by simp [List.range'_eq_map_range]]
        · have hC1z : C1 = 0 := by omega
          subst hC1z; simp
    rw [hbest]
    refine fc6FillRowAux_eq nP C1 C2 bPrev sm halfNeg cur (pR + 1) _ (by simp [Array.set!, hsz]) fun j hj1 hj2 => ?_
    by_cases hje : j = pR
    · subst hje; exact array_setBang_getElem_self row j _ _
    · rw [array_setBang_getElem_ne row pR j _ (Ne.symm hje)]
      exact hprev j (by omega) hj2
  · simp only [hlt, ↓reduceIte]
    apply Array.ext
    · simp [hsz]
    · intro j hj1 hj2
      have hjn : j < nP := by simpa using hj2
      simp only [Array.getElem_ofFn]
      exact hprev j (by omega) hjn
termination_by nP - pR

private theorem fc6IdentAux_eq (halfNeg : Int) (nP i : Nat) (m : Array (Array Int))
    (hsz : m.size = nP)
    (hrow : ∀ r (hr : r < nP), (m[r]'(hsz ▸ hr)).size = nP)
    (hpre : ∀ r < i, ∀ (hr : r < nP) c (hc : c < nP),
      (m[r]'(hsz ▸ hr))[c]'(by rw [hrow r hr]; exact hc) = if r == c then 0 else halfNeg * 2)
    (hpost : ∀ r, i ≤ r → ∀ (hr : r < nP) c (hc : c < nP),
      (m[r]'(hsz ▸ hr))[c]'(by rw [hrow r hr]; exact hc) = halfNeg * 2) :
    VoronoiK4.fc6IdentAux nP i m =
    Array.ofFn fun r : Fin nP => Array.ofFn fun c : Fin nP => if r.val == c.val then 0 else halfNeg * 2 := by
  unfold VoronoiK4.fc6IdentAux
  by_cases hlt : i < nP
  · simp only [hlt, ↓reduceIte]
    refine fc6IdentAux_eq halfNeg nP (i + 1) _ (by simp [Array.set!, hsz]) ?_ ?_ ?_
    · intro r hr
      by_cases hre : r = i
      · subst hre
        rw [array_setBang_getElem_self]
        simp [Array.set!, Array.getD, hsz, hr, hrow r hr]
      · rw [array_setBang_getElem_ne m i r _ (Ne.symm hre)]
        exact hrow r hr
    · intro r hri hr c hc
      by_cases hre : r = i
      · subst hre
        have hget : (m.set! r ((m.getD r #[]).set! r 0))[r]'(by simp [Array.set!, hsz, hr]) =
            (m[r]'(hsz ▸ hr)).set! r 0 := by
          rw [array_setBang_getElem_self]
          simp [Array.getD, hsz, hr]
        simp only [hget]
        by_cases hce : c = r
        · subst hce; rw [array_setBang_getElem_self]; simp
        · rw [array_setBang_getElem_ne _ r c _ (Ne.symm hce)]
          simp only [beq_false_of_ne (Ne.symm hce)]
          exact hpost r le_rfl hr c hc
      · simp only [array_setBang_getElem_ne m i r _ (Ne.symm hre)]
        exact hpre r (by omega) hr c hc
    · intro r hri hrn c hc
      simp only [array_setBang_getElem_ne m i r _ (by omega)]
      exact hpost r (by omega) hrn c hc
  · simp only [hlt, ↓reduceIte]
    apply Array.ext
    · simp [hsz]
    · intro r hr1 hr2
      have hrn : r < nP := by simpa using hr2
      simp only [Array.getElem_ofFn]
      apply Array.ext
      · simp [hrow r hrn]
      · intro c hc1 hc2
        have hcn : c < nP := by simpa using hc2
        simp only [Array.getElem_ofFn]
        exact hpre r (by omega) hrn c hcn
termination_by nP - i

private def fc6TargetRow (g e1Max e2Flag nP C1 C2 dpSz : Nat) (sm : Bool) (halfNeg : Int)
    (edgeW : Array (Array (Array (Array Int)))) (pL : Nat) : Array Int :=
  let bPrev := pL / 2; let b0 := pL % 2
  if sm && bPrev == 1 && b0 == 1 then Array.replicate nP (halfNeg * 2)
  else
    let initE := fc6InitEdges g e1Max e2Flag C1 C2 bPrev b0 sm halfNeg edgeW
    let cur0 := fc6RelaxInitList halfNeg initE (Array.replicate dpSz (halfNeg * 2))
    let layers := fc6BuildLayersAux g e1Max e2Flag C1 C2 dpSz bPrev sm halfNeg edgeW 1 cur0 #[cur0]
    let curF := layers.getD (layers.size - 1) cur0
    Array.ofFn fun pR : Fin nP =>
      fc6ExtractMax C1 C2 bPrev (pR.val / 2) (pR.val % 2) sm halfNeg curF

private theorem fc6FillAllAux_eq (g e1Max e2Flag nP C1 C2 dpSz : Nat) (sm : Bool) (halfNeg : Int)
    (edgeW : Array (Array (Array (Array Int)))) (pL : Nat) (m : Array (Array Int))
    (hsz : m.size = nP)
    (hpre : ∀ r < pL, ∀ hr : r < nP, m[r]'(hsz ▸ hr) = fc6TargetRow g e1Max e2Flag nP C1 C2 dpSz sm halfNeg edgeW r)
    (hpost : ∀ r, pL ≤ r → ∀ hr : r < nP, m[r]'(hsz ▸ hr) = Array.replicate nP (halfNeg * 2)) :
    VoronoiK4.fc6FillAllAux g e1Max e2Flag nP C1 C2 dpSz sm halfNeg edgeW pL m =
    Array.ofFn fun r : Fin nP => fc6TargetRow g e1Max e2Flag nP C1 C2 dpSz sm halfNeg edgeW r.val := by
  unfold VoronoiK4.fc6FillAllAux
  by_cases hlt : pL < nP
  · simp only [hlt, ↓reduceIte]
    by_cases hsk : (sm && pL / 2 == 1 && pL % 2 == 1) = true
    · simp only [hsk, ↓reduceIte]
      refine fc6FillAllAux_eq g e1Max e2Flag nP C1 C2 dpSz sm halfNeg edgeW (pL + 1) m hsz
        (fun r hr1 hr2 => ?_) (fun r hr1 hr2 => hpost r (by omega) hr2)
      by_cases hre : r = pL
      · subst hre; rw [hpost r le_rfl hr2]; dsimp only [fc6TargetRow]; simp [hsk]
      · exact hpre r (by omega) hr2
    · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
      have hrowEq : VoronoiK4.fc6FillRowAux nP C1 C2 (pL / 2) sm halfNeg
          (VoronoiK4.fc6RunStepsAux g e1Max e2Flag C1 C2 dpSz (pL / 2) sm halfNeg edgeW 1
            (VoronoiK4.fc6InitKdAux g e1Max e2Flag C1 C2 (pL / 2) (pL % 2) sm halfNeg edgeW 0
              (Array.replicate dpSz (halfNeg * 2))))
          0 (Array.replicate nP (halfNeg * 2)) =
          fc6TargetRow g e1Max e2Flag nP C1 C2 dpSz sm halfNeg edgeW pL := by
        set cur0 := fc6RelaxInitList halfNeg
          (fc6InitEdges g e1Max e2Flag C1 C2 (pL / 2) (pL % 2) sm halfNeg edgeW)
          (Array.replicate dpSz (halfNeg * 2))
        rw [fc6InitKdAux_eq,
            fc6RunStepsAux_eq g e1Max e2Flag C1 C2 dpSz (pL / 2) sm halfNeg edgeW 1 cur0 #[cur0] (by simp [Array.getD]),
            fc6FillRowAux_eq nP C1 C2 (pL / 2) sm halfNeg _ 0 _ (Array.size_replicate) (fun _ h => by cases h)]
        dsimp only [fc6TargetRow]; simp [hsk, cur0]
      rw [hrowEq]
      refine fc6FillAllAux_eq g e1Max e2Flag nP C1 C2 dpSz sm halfNeg edgeW (pL + 1) _ (by simp [Array.set!, hsz])
        (fun r hr1 hr2 => ?_) (fun r hr1 hr2 => ?_)
      · by_cases hre : r = pL
        · subst hre; exact array_setBang_getElem_self m r _ _
        · rw [array_setBang_getElem_ne m pL r _ (Ne.symm hre)]
          exact hpre r (by omega) hr2
      · rw [array_setBang_getElem_ne m pL r _ (by omega)]
        exact hpost r (by omega) hr2
  · simp only [hlt, ↓reduceIte]
    apply Array.ext
    · simp [hsz]
    · intro r hr1 hr2
      have hrn : r < nP := by simpa using hr2
      simp only [Array.getElem_ofFn]
      exact hpre r (by omega) hrn
termination_by nP - pL

/-- Exact equality between `VoronoiK4.evalK4Fc6OutMax` (imperative tail-recursive
forward DP) and `Bridges.FlowDualityOnline.evalK4Fc6OutMax` (functional Bellman-layer DP). -/
theorem evalK4Fc6OutMax_eq (g e1Max e2Flag : Nat) (halfNeg : Int)
    (edgeW : Array (Array (Array (Array Int)))) :
    VoronoiK4.evalK4Fc6OutMax g e1Max e2Flag halfNeg edgeW =
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.evalK4Fc6OutMax g e1Max e2Flag halfNeg edgeW := by
  unfold VoronoiK4.evalK4Fc6OutMax DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.evalK4Fc6OutMax
  set sm := e1Max + e2Flag == 1
  set nP := if sm then 3 else 4
  by_cases hg : (g == 0) = true
  · simp only [hg, ↓reduceIte]
    exact fc6IdentAux_eq halfNeg nP 0 _ (by simp [nP]) (fun r hr => by simp [nP]) (fun _ h => by cases h)
      (fun r _ hr c hc => by simp)
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    exact fc6FillAllAux_eq g e1Max e2Flag nP (e1Max + 1) (e2Flag + 1) (4 * (e1Max + 1) * (e2Flag + 1))
      sm halfNeg edgeW 0 _ (by simp [nP]) (fun _ h => by cases h) (fun r _ hr => by simp [nP])

/-! ### Linking `NK`'s `sumFArr`/`sumFArrOO`/`sumBPat` to `KB`'s `resolveFaceList`/`resolveBndList` -/

private theorem sumFArr_go_to_resolveFaceList
    {nkHMap : Online.FastMap Online.FKey}
    {env : SliceEnv}
    (hFace : ∀ fk v, fk.tag ≠ Online.tPAD → nkHMap.getOpt fk = some v →
      ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hPad : ∀ fk v, fk.tag = Online.tPAD → nkHMap.getOpt fk = some v →
      ∃ idx, env.padSlotOpt (toKBFKey fk) = some (idx, v))
    (arr : Array Online.FKey) (tot : Int) (i : Nat) (acc : Int)
    (h1 : Online.sumFArr.go nkHMap arr i acc = some tot) :
    ∃ fIdxs pIdxs,
      resolveFaceList env ((arr.toList.drop i).map toKBFKey) =
        some (fIdxs, pIdxs, tot - acc) ∧
      ((∀ f ∈ arr.toList.drop i, f.tag ≠ Online.tPAD) → pIdxs = []) := by
  unfold Online.sumFArr.go at h1
  by_cases hlt : i < arr.size
  · simp only [hlt, ↓reduceDIte] at h1
    cases hg : nkHMap.getOpt arr[i] with
    | none => rw [hg] at h1; cases h1
    | some v =>
      rw [hg] at h1
      obtain ⟨fIdxs, pIdxs, hrec, hnp⟩ := sumFArr_go_to_resolveFaceList hFace hPad arr tot (i + 1) (acc + v) h1
      have hdrop : arr.toList.drop i = arr[i] :: arr.toList.drop (i + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by simpa using hlt)]; rfl
      rw [hdrop, List.map_cons]
      unfold resolveFaceList
      rw [hrec]; simp only [Bind.bind, Option.bind]
      by_cases hpad : (arr[i].tag == Online.tPAD) = true
      · have hpadEq : arr[i].tag = Online.tPAD := of_decide_eq_true hpad
        have hpad' : ((toKBFKey arr[i]).tag == tPAD) = true := hpad
        simp only [hpad', ↓reduceIte]
        obtain ⟨idx, hslot⟩ := hPad arr[i] v hpadEq hg
        rw [hslot]
        refine ⟨fIdxs, idx :: pIdxs, ?_, fun hall => absurd hpadEq (hall arr[i] (List.mem_cons_self ..))⟩
        simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega
      · have hpadNe : arr[i].tag ≠ Online.tPAD := fun he => hpad (beq_iff_eq.mpr he)
        have hpad' : ((toKBFKey arr[i]).tag == tPAD) = false := beq_false_of_ne hpadNe
        simp only [hpad', Bool.false_eq_true, ↓reduceIte]
        obtain ⟨idx, hslot⟩ := hFace arr[i] v hpadNe hg
        rw [hslot]
        refine ⟨idx :: fIdxs, pIdxs, ?_, fun hall => hnp (fun f hf => hall f (List.mem_cons_of_mem _ hf))⟩
        simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega
  · simp only [hlt, ↓reduceDIte, Option.some.injEq] at h1
    have hdrop : arr.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop]; simp only [List.map_nil, resolveFaceList, h1, sub_self]
    exact ⟨[], [], rfl, fun _ => rfl⟩
termination_by arr.size - i

/-- Whenever `env` agrees with `nkHMap` on non-pad and pad face keys, `sumFArr nkHMap arr = some tot`
implies `resolveFaceList env (arr.map toKBFKey).toList = some (fIdxs, pIdxs, tot)`. -/
private theorem sumFArr_to_resolveFaceList
    {nkHMap : Online.FastMap Online.FKey}
    {env : SliceEnv}
    (hFace : ∀ fk v, fk.tag ≠ Online.tPAD → nkHMap.getOpt fk = some v →
      ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hPad : ∀ fk v, fk.tag = Online.tPAD → nkHMap.getOpt fk = some v →
      ∃ idx, env.padSlotOpt (toKBFKey fk) = some (idx, v))
    {arr : Array Online.FKey} {tot : Int}
    (h : Online.sumFArr nkHMap arr = some tot) :
    ∃ fIdxs pIdxs,
      resolveFaceList env (arr.map toKBFKey).toList = some (fIdxs, pIdxs, tot) ∧
      ((∀ f ∈ arr.toList, f.tag ≠ Online.tPAD) → pIdxs = []) := by
  obtain ⟨fIdxs, pIdxs, hres, hnp⟩ := sumFArr_go_to_resolveFaceList hFace hPad arr tot 0 0 h
  simp only [List.drop_zero, sub_zero, ← Array.toList_map] at hres hnp
  exact ⟨fIdxs, pIdxs, hres, hnp⟩

private theorem sumFArrOO_go_to_resolveFaceList
    {nkHMap : Online.FastMap Online.FKey}
    {env : SliceEnv}
    (hFace : ∀ fk v, fk.tag ≠ Online.tPAD → nkHMap.getOpt fk = some v →
      ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hPad : ∀ fk v, fk.tag = Online.tPAD → nkHMap.getOpt fk = some v →
      ∃ idx, env.padSlotOpt (toKBFKey fk) = some (idx, v))
    (ooCutSep off : Nat)
    (fs : Array Online.FKey)
    (bs : Array Online.BBase)
    (pat : Online.CutPat)
    (fsM : Array FKey)
    (hfsMsz : fsM.size = fs.size)
    (hfsMget : ∀ i (hi : i < fs.size),
      fsM[i]'(by omega) =
        toKBFKey (if off ≤ i && i - off < bs.size then
          let idx := i - off
          let (ck, ci, cj) := pat.specs[idx]!
          let oldB := bs[idx]!
          let nek := Online.newOOEk oldB.ek ck ooCutSep ci cj
          if nek != oldB.ek then Online.renameOOInSOO fs[i] oldB.ek nek else fs[i]
        else fs[i]))
    (tot : Int) (i : Nat) (acc : Int)
    (h1 : Online.sumFArrOO.go nkHMap ooCutSep off fs bs pat i acc = some tot) :
    ∃ fIdxs pIdxs,
      resolveFaceList env (fsM.toList.drop i) = some (fIdxs, pIdxs, tot - acc) ∧
      ((∀ f ∈ fs.toList.drop i, f.tag ≠ Online.tPAD) → pIdxs = []) := by
  unfold Online.sumFArrOO.go at h1
  by_cases hlt : i < fs.size
  · simp only [hlt, ↓reduceDIte] at h1
    set fkNK :=
      if off ≤ i && i - off < bs.size then
        let idx := i - off
        let (ck, ci, cj) := pat.specs[idx]!
        let oldB := bs[idx]!
        let nek := Online.newOOEk oldB.ek ck ooCutSep ci cj
        if nek != oldB.ek then Online.renameOOInSOO fs[i] oldB.ek nek else fs[i]
      else fs[i]
    cases hg : nkHMap.getOpt fkNK with
    | none => rw [hg] at h1; cases h1
    | some v =>
      rw [hg] at h1
      obtain ⟨fIdxs, pIdxs, hrec, hnp⟩ := sumFArrOO_go_to_resolveFaceList hFace hPad ooCutSep off fs bs pat fsM hfsMsz hfsMget tot (i + 1) (acc + v) h1
      have hltM : i < fsM.size := by omega
      have hdrop : fsM.toList.drop i = fsM[i]'hltM :: fsM.toList.drop (i + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by simpa using hltM)]; rfl
      have hdropFS : fs.toList.drop i = fs[i] :: fs.toList.drop (i + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by simpa using hlt)]; rfl
      rw [hdrop, hfsMget i hlt]
      have hfkDef : (if (decide (off ≤ i) && decide (i - off < bs.size)) = true then
          let idx := i - off
          let (ck, ci, cj) := pat.specs[idx]!
          let oldB := bs[idx]!
          let nek := Online.newOOEk oldB.ek ck ooCutSep ci cj
          if nek != oldB.ek then Online.renameOOInSOO fs[i] oldB.ek nek else fs[i]
        else fs[i]) = fkNK := rfl
      rw [hfkDef]
      unfold resolveFaceList
      dsimp only
      rw [hrec]; simp only [Bind.bind, Option.bind_some]
      have hfkTag : fs[i].tag ≠ Online.tPAD →
          fkNK.tag ≠ Online.tPAD := by
        intro hne
        dsimp only [fkNK]; split_ifs
        · unfold Online.renameOOInSOO
          rw [nk_canonFKey_tag]; decide
        · exact hne
        · exact hne
      have htag : (toKBFKey fkNK).tag = fkNK.tag := rfl
      by_cases hpad : (fkNK.tag == Online.tPAD) = true
      · have hpadEq : fkNK.tag = Online.tPAD := of_decide_eq_true hpad
        have hpad' : (fkNK.tag == tPAD) = true := hpad
        rw [htag, hpad']; simp only [↓reduceIte]
        obtain ⟨idx, hslot⟩ := hPad fkNK v hpadEq hg
        rw [hslot]
        refine ⟨fIdxs, idx :: pIdxs, ?_, fun hall => by
          rw [hdropFS] at hall
          exact absurd hpadEq (hfkTag (hall fs[i] (List.mem_cons_self ..)))⟩
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, true_and]; omega
      · have hpadNe : fkNK.tag ≠ Online.tPAD := fun he => hpad (beq_iff_eq.mpr he)
        have hpad' : (fkNK.tag == tPAD) = false := beq_false_of_ne hpadNe
        rw [htag, hpad']; simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨idx, hslot⟩ := hFace fkNK v hpadNe hg
        rw [hslot]
        refine ⟨idx :: fIdxs, pIdxs, ?_, fun hall => by
          rw [hdropFS] at hall
          exact hnp (fun f hf => hall f (List.mem_cons_of_mem _ hf))⟩
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, true_and]; omega
  · simp only [hlt, ↓reduceDIte, Option.some.injEq] at h1
    have hdrop : fsM.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop]; simp only [resolveFaceList, h1, sub_self]
    exact ⟨[], [], rfl, fun _ => rfl⟩
termination_by fs.size - i

private theorem sumFArrOO_to_resolveFaceList
    {nkHMap : Online.FastMap Online.FKey}
    {env : SliceEnv}
    (hFace : ∀ fk v, fk.tag ≠ Online.tPAD → nkHMap.getOpt fk = some v →
      ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hPad : ∀ fk v, fk.tag = Online.tPAD → nkHMap.getOpt fk = some v →
      ∃ idx, env.padSlotOpt (toKBFKey fk) = some (idx, v))
    {ooCutSep off : Nat}
    {fs : Array Online.FKey}
    {bs : Array Online.BBase}
    {pat : Online.CutPat} {tot : Int}
    (h : Online.sumFArrOO nkHMap ooCutSep off fs bs pat = some tot) :
    ∃ fIdxs pIdxs,
      resolveFaceList env
        (applyFanCutPat ooCutSep off (fs.map toKBFKey) (bs.map toKBBBase) (toKBCutPat pat)).1 =
        some (fIdxs, pIdxs, tot) ∧
      ((∀ f ∈ fs.toList, f.tag ≠ Online.tPAD) → pIdxs = []) := by
  unfold Online.sumFArrOO at h
  unfold applyFanCutPat
  dsimp only
  by_cases hoo : (ooCutSep == 0) = true
  · simp only [hoo, ↓reduceIte] at h ⊢
    exact sumFArr_to_resolveFaceList hFace hPad h
  · simp only [hoo, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hmut :
        let fsM := (List.range (bs.map toKBBBase).size).foldl (init := fs.map toKBFKey) fun arr idx =>
          let (ck, ci, cj) := (toKBCutPat pat).specs.getD idx (0, 0, 0)
          let oldB := (bs.map toKBBBase).getD idx default
          let nek := newOOEk oldB.ek ck ooCutSep ci cj
          if nek != oldB.ek then
            arr.set! (off + idx) (renameOOInSOO (arr.getD (off + idx) default) oldB.ek nek)
          else arr
        ∃ hsz : fsM.size = fs.size,
        ∀ i (hi : i < fs.size),
          fsM[i]'(hsz ▸ hi) =
            toKBFKey (if off ≤ i && i - off < bs.size then
              let idx := i - off
              let (ck, ci, cj) := pat.specs[idx]!
              let oldB := bs[idx]!
              let nek := Online.newOOEk oldB.ek ck ooCutSep ci cj
              if nek != oldB.ek then Online.renameOOInSOO fs[i] oldB.ek nek else fs[i]
            else fs[i]) := by
      have hdefB : toKBBBase default = default := rfl
      have hstep : ∀ n ≤ bs.size,
          let fsM := (List.range n).foldl (init := fs.map toKBFKey) fun arr idx =>
            let (ck, ci, cj) := (toKBCutPat pat).specs.getD idx (0, 0, 0)
            let oldB := (bs.map toKBBBase).getD idx default
            let nek := newOOEk oldB.ek ck ooCutSep ci cj
            if nek != oldB.ek then
              arr.set! (off + idx) (renameOOInSOO (arr.getD (off + idx) default) oldB.ek nek)
            else arr
          ∃ hsz : fsM.size = fs.size,
          ∀ i (hi : i < fs.size),
            fsM[i]'(hsz ▸ hi) =
              toKBFKey (if off ≤ i && i - off < n then
                let idx := i - off
                let (ck, ci, cj) := pat.specs[idx]!
                let oldB := bs[idx]!
                let nek := Online.newOOEk oldB.ek ck ooCutSep ci cj
                if nek != oldB.ek then Online.renameOOInSOO fs[i] oldB.ek nek else fs[i]
              else fs[i]) := by
        intro n; induction n with
        | zero =>
          intro _; refine ⟨by simp, fun i hi => by simp⟩
        | succ r ih =>
          intro hr
          obtain ⟨hszR, hgetR⟩ := ih (by omega)
          dsimp only
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          set arrR := (List.range r).foldl (init := fs.map toKBFKey) fun arr idx =>
            let (ck, ci, cj) := (toKBCutPat pat).specs.getD idx (0, 0, 0)
            let oldB := (bs.map toKBBBase).getD idx default
            let nek := newOOEk oldB.ek ck ooCutSep ci cj
            if nek != oldB.ek then
              arr.set! (off + idx) (renameOOInSOO (arr.getD (off + idx) default) oldB.ek nek)
            else arr
          have hsz' : (let (ck, ci, cj) := (toKBCutPat pat).specs.getD r (0, 0, 0)
              let oldB := (bs.map toKBBBase).getD r default
              let nek := newOOEk oldB.ek ck ooCutSep ci cj
              if nek != oldB.ek then
                arrR.set! (off + r) (renameOOInSOO (arrR.getD (off + r) default) oldB.ek nek)
              else arrR).size = fs.size := by
            dsimp only; split_ifs <;> simp [hszR]
          refine ⟨hsz', fun i hi => ?_⟩
          have holdB : (bs.map toKBBBase).getD r default = toKBBBase bs[r]! := by
            rw [array_getD_eq_getBang, array_getBang_map toKBBBase hdefB]
          have hspec : (if h : r < (toKBCutPat pat).specs.size then
              (toKBCutPat pat).specs.getInternal r h else (0, 0, 0)) = pat.specs[r]! :=
            array_getD_eq_getBang pat.specs r
          have hnekEq : newOOEk (toKBBBase bs[r]!).ek pat.specs[r]!.1 ooCutSep
              pat.specs[r]!.2.1 pat.specs[r]!.2.2 =
              toKBEKey (Online.newOOEk bs[r]!.ek pat.specs[r]!.1 ooCutSep
                pat.specs[r]!.2.1 pat.specs[r]!.2.2) := by
            exact newOOEk_eq _ _ _ _ _
          have hbne : (toKBEKey (Online.newOOEk bs[r]!.ek pat.specs[r]!.1 ooCutSep
                pat.specs[r]!.2.1 pat.specs[r]!.2.2) != toKBEKey bs[r]!.ek) =
              (Online.newOOEk bs[r]!.ek pat.specs[r]!.1 ooCutSep
                pat.specs[r]!.2.1 pat.specs[r]!.2.2 != bs[r]!.ek) := by
            by_cases he : Online.newOOEk bs[r]!.ek pat.specs[r]!.1 ooCutSep
                pat.specs[r]!.2.1 pat.specs[r]!.2.2 = bs[r]!.ek
            · simp [he]
            · have h1 : (toKBEKey (Online.newOOEk bs[r]!.ek pat.specs[r]!.1 ooCutSep
                  pat.specs[r]!.2.1 pat.specs[r]!.2.2) != toKBEKey bs[r]!.ek) = true :=
                bne_iff_ne.mpr (fun h' => he (toKBEKey_inj h'))
              have h2 : (Online.newOOEk bs[r]!.ek pat.specs[r]!.1 ooCutSep
                  pat.specs[r]!.2.1 pat.specs[r]!.2.2 != bs[r]!.ek) = true :=
                bne_iff_ne.mpr he
              rw [h1, h2]
          have htoGetD : ∀ (a : Array FKey) (ha : i < a.size),
              a[i]'ha = a.getD i default := fun a ha => by simp [Array.getD, ha]
          rw [htoGetD]
          rw [holdB, hspec]
          change (if newOOEk (toKBBBase bs[r]!).ek pat.specs[r]!.1 ooCutSep
                pat.specs[r]!.2.1 pat.specs[r]!.2.2 != (toKBBBase bs[r]!).ek then
              arrR.set! (off + r) (renameOOInSOO (arrR.getD (off + r) default)
                (toKBBBase bs[r]!).ek _)
            else arrR).getD i default = _
          rw [hnekEq]
          change Array.getD (if toKBEKey _ != toKBEKey bs[r]!.ek then _ else _) i default = _
          rw [hbne]
          by_cases hie : i = off + r
          · subst hie
            have hcond : (decide (off ≤ off + r) && decide (off + r - off < r + 1)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
            have hcond0 : (decide (off ≤ off + r) && decide (off + r - off < r)) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            have hprev : arrR.getD (off + r) default = toKBFKey fs[off + r] := by
              have h1 := hgetR (off + r) hi
              simp only [hcond0, Bool.false_eq_true, ↓reduceIte] at h1
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
              exact h1
            rw [hcond]
            simp only [↓reduceIte, show off + r - off = r by omega]
            by_cases hne : (Online.newOOEk bs[r]!.ek pat.specs[r]!.1 ooCutSep pat.specs[r]!.2.1 pat.specs[r]!.2.2 != bs[r]!.ek) = true
            · simp only [hne, ↓reduceIte]
              rw [← htoGetD (arrR.set! (off + r) _) (by simp [Array.set!, hszR, hi]), array_setBang_getElem_self, hprev]
              exact renameOOInSOO_eq _ _ _
            · simp only [hne, Bool.false_eq_true, ↓reduceIte]
              exact hprev
          · have hneIdx : off + r ≠ i := Ne.symm hie
            have hcondEq : (decide (off ≤ i) && decide (i - off < r + 1)) =
                (decide (off ≤ i) && decide (i - off < r)) := by
              by_cases ho : off ≤ i
              · have : i - off ≠ r := by omega
                simp only [ho, decide_true, Bool.true_and, decide_eq_decide]; omega
              · simp [ho]
            rw [hcondEq]
            by_cases hne : (Online.newOOEk bs[r]!.ek pat.specs[r]!.1 ooCutSep pat.specs[r]!.2.1 pat.specs[r]!.2.2 != bs[r]!.ek) = true
            · simp only [hne, ↓reduceIte]
              rw [← htoGetD (arrR.set! (off + r) _) (by simp [Array.set!, hszR, hi]), array_setBang_getElem_ne arrR (off + r) i _ hneIdx]
              exact hgetR i hi
            · simp only [hne, Bool.false_eq_true, ↓reduceIte]
              rw [← htoGetD arrR (by omega)]
              exact hgetR i hi
      simpa only [Array.size_map] using hstep bs.size le_rfl
    set fsM := (List.range (bs.map toKBBBase).size).foldl (init := fs.map toKBFKey) fun arr idx =>
      let (ck, ci, cj) := (toKBCutPat pat).specs.getD idx (0, 0, 0)
      let oldB := (bs.map toKBBBase).getD idx default
      let nek := newOOEk oldB.ek ck ooCutSep ci cj
      if nek != oldB.ek then
        arr.set! (off + idx) (renameOOInSOO (arr.getD (off + idx) default) oldB.ek nek)
      else arr
    obtain ⟨hfsMsz, hfsMget⟩ := hmut
    obtain ⟨fIdxs, pIdxs, hres, hnp⟩ :=
      sumFArrOO_go_to_resolveFaceList hFace hPad ooCutSep off fs bs pat fsM hfsMsz hfsMget tot 0 0 h
    simp only [List.drop_zero, sub_zero] at hres hnp
    exact ⟨fIdxs, pIdxs, hres, hnp⟩

private theorem sumBPat_go_to_resolveBndList
    {nkCMap : Online.FastMap Online.BSpec}
    {env : SliceEnv}
    (hBnd : ∀ sp v, nkCMap.getOpt sp = some v →
      ∃ idx, env.bndSlotOpt (toKBBSpec sp) = some (idx, v))
    (ooCutSep : Nat)
    (bs : Array Online.BBase)
    (pat : Online.CutPat) (tot : Int) (i : Nat) (acc : Int)
    (h1 : Online.sumBPat.go nkCMap ooCutSep bs pat i acc = some tot) :
    ∃ bIdxs,
      resolveBndList env
        ((List.range' i (bs.size - i)).map fun idx =>
          let (ck, ci, cj) := (toKBCutPat pat).specs.getD idx (0, 0, 0)
          let oldB := (bs.map toKBBBase).getD idx default
          let nek := newOOEk oldB.ek ck ooCutSep ci cj
          (⟨{ oldB with ek := nek }, ck, ci, cj⟩ : BSpec)) =
        some (bIdxs, tot - acc) := by
  have hdefB : toKBBBase default = default := rfl
  unfold Online.sumBPat.go at h1
  by_cases hlt : i < bs.size
  · simp only [hlt, ↓reduceDIte] at h1
    set ck := pat.specs[i]!.1; set ci := pat.specs[i]!.2.1; set cj := pat.specs[i]!.2.2
    set nek := Online.newOOEk bs[i].ek ck ooCutSep ci cj
    cases hg : nkCMap.getOpt ⟨{ bs[i] with ek := nek }, ck, ci, cj⟩ with
    | none => rw [hg] at h1; cases h1
    | some v =>
      rw [hg] at h1
      obtain ⟨bIdxs, hrec⟩ := sumBPat_go_to_resolveBndList hBnd ooCutSep bs pat tot (i + 1) (acc + v) h1
      have hr : List.range' i (bs.size - i) = i :: List.range' (i + 1) (bs.size - (i + 1)) := by
        have : bs.size - i = (bs.size - (i + 1)) + 1 := by omega
        rw [this, List.range'_succ]
      rw [hr, List.map_cons]
      have hspEq : (let (ck', ci', cj') := (toKBCutPat pat).specs.getD i (0, 0, 0)
          let oldB := (bs.map toKBBBase).getD i default
          let nek' := newOOEk oldB.ek ck' ooCutSep ci' cj'
          (⟨{ oldB with ek := nek' }, ck', ci', cj'⟩ : BSpec)) =
          toKBBSpec ⟨{ bs[i] with ek := nek }, ck, ci, cj⟩ := by
        have hs1 : (toKBCutPat pat).specs.getD i (0, 0, 0) = pat.specs[i]! := array_getD_eq_getBang pat.specs i
        have hs2 : (bs.map toKBBBase).getD i default = toKBBBase bs[i] := by
          rw [array_getD_eq_getBang, array_getBang_map toKBBBase hdefB, getElem!_pos bs i hlt]
        rw [hs1, hs2]
        change BSpec.mk ⟨toKBVKey bs[i].ou, toKBVKey bs[i].ov,
          newOOEk (toKBEKey bs[i].ek) ck ooCutSep ci cj, bs[i].hasLeaf, bs[i].isLeaf⟩ ck ci cj = _
        rw [newOOEk_eq]; rfl
      rw [hspEq]
      unfold resolveBndList
      dsimp only
      rw [hrec]; simp only [Bind.bind, Option.bind]
      obtain ⟨idx, hslot⟩ := hBnd _ v hg
      rw [hslot]
      refine ⟨idx :: bIdxs, ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega
  · simp only [hlt, ↓reduceDIte, Option.some.injEq] at h1
    have h0 : bs.size - i = 0 := by omega
    rw [h0]; simp only [List.range'_zero, List.map_nil, resolveBndList, h1, sub_self]
    exact ⟨[], rfl⟩
termination_by bs.size - i

private theorem sumBPat_to_resolveBndList
    {nkCMap : Online.FastMap Online.BSpec}
    {env : SliceEnv}
    (hBnd : ∀ sp v, nkCMap.getOpt sp = some v →
      ∃ idx, env.bndSlotOpt (toKBBSpec sp) = some (idx, v))
    {ooCutSep : Nat}
    {bs : Array Online.BBase}
    {pat : Online.CutPat} {tot : Int}
    (h : Online.sumBPat nkCMap ooCutSep bs pat = some tot) :
    ∃ bIdxs,
      resolveBndList env
        ((List.range (bs.map toKBBBase).size).map fun idx =>
          let (ck, ci, cj) := (toKBCutPat pat).specs.getD idx (0, 0, 0)
          let oldB := (bs.map toKBBBase).getD idx default
          let nek := newOOEk oldB.ek ck ooCutSep ci cj
          (⟨{ oldB with ek := nek }, ck, ci, cj⟩ : BSpec)) =
        some (bIdxs, tot) := by
  obtain ⟨bIdxs, hres⟩ := sumBPat_go_to_resolveBndList hBnd ooCutSep bs pat tot 0 0 h
  rw [Nat.sub_zero, ← List.range_eq_range', sub_zero] at hres
  simpa only [Array.size_map] using ⟨bIdxs, hres⟩

/-! ## Section 5: Direct Monolithic Slice Bridge (`checkK4OnlineSliceDiag` → `SliceEnvWF` + `checkK4OnlineSliceEnv`) -/

/-- Exact `AutoParams` constructed by `Online.checkK4OnlineSliceDiag`. -/
def nkSliceAutoParams (bun : Online.K4RawBundle)
    (sl : Online.K4RawSlice) :
    Online.AutoParams := {
  B := sl.B, K := sl.K, d := sl.d, e1 := sl.e1, a := sl.a, e2 := sl.e2,
  gMax := sl.gMax, gLpMax := sl.gLpMax, s1gMax := sl.s1gMax, degCap := sl.degCap,
  reg := sl.reg, allowS1 := sl.allowS1, fLo := sl.fLo, fHi := sl.fHi,
  degDMin := sl.degDMin, degDMax := sl.degDMax, maxD4 := sl.maxD4,
  twoD4AdjGe8 := sl.twoD4AdjGe8, maxC2 := sl.maxC2, maxMp := sl.maxMp,
  etp := sl.etp, ees := sl.ees, e2tp := sl.e2tp, e2es := sl.e2es,
  useIc := sl.useIc, kOff := sl.kOff, icLe := sl.icLe,
  ooCutSep := sl.ooCutSep, no00 := sl.no00, mTauMode := sl.mTauMode,
  gThrPrice := sl.gThrPrice, factoredC6 := sl.factoredC6, exclCore := sl.exclCore,
  pruneD1 := (bun.kind != 103)
}

/-- Lightweight computable check verifying the `skMap` bijection invariant on `svKeys`/`psiSigs`
(bypasses `Array.qsort` opacity in Lean `module` files). -/
def checkSliceSkMapBijection (bun : Online.K4RawBundle)
    (sl : Online.K4RawSlice) : Bool :=
  let p := nkSliceAutoParams bun sl
  let isD1Prune := sl.d == 1 && p.pruneD1
  let sigs := Online.buildSigmas p
  let psiSigs := if isD1Prune then #[] else sigs.filter (fun s => s.xb == 2)
  let svKeys := (psiSigs.foldl (init := Online.FastSet.empty 16) fun acc s =>
    acc.add (if sl.a == 1 then s.sv else s.svStd)).toSorted Online.cmpVKey
  if svKeys.size == 0 then psiSigs.isEmpty
  else if isD1Prune then false
  else
    match Online.buildSortedMap svKeys
        ((List.range svKeys.size).toArray.map Int.ofNat) with
    | none => false
    | some skMap =>
      (List.range svKeys.size).all (fun i =>
        skMap.getOpt (svKeys.getD i default) == some (Int.ofNat i)) &&
      psiSigs.all (fun s =>
        let sk := if sl.a == 1 then s.sv else s.svStd
        match skMap.getOpt sk with
        | some bi => 0 ≤ bi && bi.toNat < svKeys.size && svKeys.getD bi.toNat default == sk
        | none => false)

/-- Lightweight computable guard covering the exact four side conditions that
`Online.checkK4OnlineSliceDiag` omits relative to `Bridges.FlowDualityOnline`:
1. `checkU30Scale bun.uNum bun.uDen` (`N = 30` scale invariant),
2. `sl.a == 1 → sl.ooCutSep == 0`,
3. `sl.maxC2 == 1 && sl.factoredC6 == 1 → nP ≤ (if e1 + e2 == 1 then 3 else 4)`, and
4. `checkSliceSkMapBijection bun sl` (exact `svKeys`/`skMap` bijection when `psiSigs ≠ #[]`). -/
def checkSliceNativeGuards (bun : Online.K4RawBundle)
    (sl : Online.K4RawSlice) : Bool :=
  checkU30Scale bun.uNum bun.uDen &&
  (if sl.a == 1 then sl.ooCutSep == 0 else true) &&
  (if sl.maxC2 == 1 && sl.factoredC6 == 1 then
    (Online.getPairs sl.e1 sl.e2 sl.a).size ≤
      (if sl.e1 + sl.e2 == 1 then 3 else 4)
   else true) &&
  checkSliceSkMapBijection bun sl

/-- Bundle-level native side-guard check across all slices of a raw bundle. -/
def checkBundleNativeGuards (bun : Online.K4RawBundle) : Bool :=
  bun.slices.all (checkSliceNativeGuards bun)

/-- Shard-level native side-guard check across all decoded bundles of a shard. -/
def checkShardNativeGuards (rawBuns : Array (Array Int)) : Bool :=
  match rawBuns.mapM Online.decodeK4RawBundle with
  | none => false
  | some buns => buns.all checkBundleNativeGuards

/-- `CompactStream.Payload`-parameterized native side-guard check for a shard
(O(N) fast check; never unfolds payload literals inside proofs). -/
def checkShardNativeGuardsPayloads (bunPayloads : Array Payload) : Bool :=
  match bunPayloads.mapM Payload.decode with
  | none => false
  | some rawBuns => checkShardNativeGuards rawBuns

/-! ### Map Partitioning & Index-Map Transport Helpers -/

private theorem assocLookup_index_pair_arr {K : Type} [BEq K] [LawfulBEq K] [Inhabited K]
    (keys : Array K) (vals : Array Int) (k : K) (v : Int)
    (h : assocLookup keys vals k = some v) :
    ∃ idx < keys.size,
      assocLookup keys ((List.range keys.size).toArray.map Int.ofNat) k = some (Int.ofNat idx) ∧
      keys.getD idx default = k ∧ vals.getD idx 0 = v := by
  unfold assocLookup at h ⊢
  set idxVals := (List.range keys.size).toArray.map Int.ofNat
  have hgetIdx : ∀ r < keys.size, idxVals.getD r 0 = Int.ofNat r := fun r hr => by
    simp [idxVals, Array.getD, hr]
  have aux : ∀ n ≤ keys.size, assocLookupPrefix keys vals n k = some v →
      ∃ idx < n,
        assocLookupPrefix keys idxVals n k = some (Int.ofNat idx) ∧
        keys.getD idx default = k ∧ vals.getD idx 0 = v := by
    intro n; induction n with
    | zero => intro _ h0; rw [assocLookupPrefix_zero] at h0; cases h0
    | succ r ih =>
      intro hr h1
      rw [assocLookupPrefix_succ] at h1
      rw [assocLookupPrefix_succ]
      by_cases he : (keys.getD r default == k) = true
      · simp only [he, ↓reduceIte, Option.some.injEq] at h1 ⊢
        exact ⟨r, Nat.lt_succ_self r, hgetIdx r (by omega), eq_of_beq he, h1⟩
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        obtain ⟨idx, hlt, ha, hk, hv⟩ := ih (by omega) h1
        exact ⟨idx, by omega, ha, hk, hv⟩
  exact aux keys.size le_rfl h

private theorem assocLookup_filter_arr {K : Type} [BEq K] [LawfulBEq K] [Inhabited K]
    (p : K → Bool) (keys : Array K) (vals : Array Int) (k : K) (hpk : p k = true) :
    let idxs := (List.range keys.size).filter (fun i => p (keys.getD i default))
    let fKeys := (idxs.map fun i => keys.getD i default).toArray
    let fVals := (idxs.map fun i => vals.getD i 0).toArray
    assocLookup fKeys fVals k = assocLookup keys vals k := by
  dsimp only
  unfold assocLookup
  have aux : ∀ n ≤ keys.size,
      let idxs := (List.range n).filter (fun i => p (keys.getD i default))
      let fKeys := (idxs.map fun i => keys.getD i default).toArray
      let fVals := (idxs.map fun i => vals.getD i 0).toArray
      assocLookupPrefix fKeys fVals fKeys.size k = assocLookupPrefix keys vals n k := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      dsimp only
      rw [List.range_succ (n := r), List.filter_append, List.filter_cons, List.filter_nil]
      rw [assocLookupPrefix_succ]
      by_cases hpr : p (keys.getD r default) = true
      · simp only [hpr, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
        set idxsR := (List.range r).filter (fun i => p (keys.getD i default))
        set fkR := (idxsR.map fun i => keys.getD i default).toArray
        set fvR := (idxsR.map fun i => vals.getD i 0).toArray
        have hfkPush : (idxsR.map (fun i => keys.getD i default) ++ [keys.getD r default]).toArray =
            fkR.push (keys.getD r default) := by
          apply Array.ext'
          simp [fkR]
        have hfvPush : (idxsR.map (fun i => vals.getD i 0) ++ [vals.getD r 0]).toArray =
            fvR.push (vals.getD r 0) := by
          apply Array.ext'
          simp [fvR]
        rw [hfkPush, hfvPush, Array.size_push, assocLookupPrefix_succ]
        have hlastK : (fkR.push (keys.getD r default)).getD fkR.size default = keys.getD r default := by
          simp [Array.getD]
        have hlastV : (fvR.push (vals.getD r 0)).getD fkR.size 0 = vals.getD r 0 := by
          have hsz : fvR.size = fkR.size := by simp [fkR, fvR]
          rw [← hsz]; simp [Array.getD]
        rw [hlastK, hlastV]
        by_cases he : (keys.getD r default == k) = true
        · simp only [he, ↓reduceIte]
        · simp only [he, Bool.false_eq_true, ↓reduceIte]
          have hpre : ∀ m ≤ fkR.size,
              assocLookupPrefix (fkR.push (keys.getD r default)) (fvR.push (vals.getD r 0)) m k =
              assocLookupPrefix fkR fvR m k := by
            intro m; induction m with
            | zero => intro _; rfl
            | succ j ihj =>
              intro hm
              rw [assocLookupPrefix_succ, assocLookupPrefix_succ, ihj (by omega)]
              have hsz : fvR.size = fkR.size := by simp [fkR, fvR]
              have hk' : (fkR.push (keys.getD r default)).getD j default = fkR.getD j default := by
                simp [Array.getD, show j < fkR.size by omega, show j < fkR.size + 1 by omega, Array.getElem_push]
              have hv' : (fvR.push (vals.getD r 0)).getD j 0 = fvR.getD j 0 := by
                simp [Array.getD, show j < fvR.size by omega, show j < fvR.size + 1 by omega, Array.getElem_push]
              rw [hk', hv']
          rw [hpre fkR.size le_rfl]
          exact ih (by omega)
      · simp only [hpr, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        have hne : (keys.getD r default == k) = false := by
          apply beq_false_of_ne; intro he; rw [he] at hpr; exact hpr hpk
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ih (by omega)
  exact aux keys.size le_rfl

private theorem buildIndexMap_of_cap {K : Type} [BEq K] [LawfulBEq K] [Hashable K] [Inhabited K]
    (arr : Array K) (hcap : arr.size < 2 ^ 65) :
    ∃ m : FastMap K,
      buildIndexMap arr = some m ∧
      FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < arr.size ∧
        arr.getD v.toNat default = k) m ∧
      ∀ k : K, m.getOpt k = assocLookup arr ((List.range arr.size).toArray.map Int.ofNat) k := by
  unfold buildIndexMap
  have hne : ¬((arr.size != ((List.range arr.size).toArray.map Int.ofNat).size) = true) := by simp
  cases hm : buildSortedMap arr ((List.range arr.size).toArray.map Int.ofNat) with
  | none =>
    unfold buildSortedMap at hm
    rw [ite_eq_right_iff.mpr (fun hp => absurd hp hne)] at hm; cases hm
  | some m =>
    refine ⟨m, by simp only [hcap, ↓reduceIte], ?_, fun k => kb_buildSortedMap_getOpt_eq hcap hm k⟩
    refine buildSortedMap_wf hcap (fun i hi => ?_) hm
    have hv : ((List.range arr.size).toArray.map Int.ofNat).getD i 0 = Int.ofNat i := by
      simp [Array.getD, hi]
    rw [hv]
    exact ⟨Int.natCast_nonneg i, hi, by simp [Array.getD, hi]⟩

/-- Partition NK's `(fKeys, fShifted)` and `hMap` into KB's non-pad `(faceKeys, faceBounds, faceIdxMap)`
and pad `(padKeys, padBounds, padIdxMap)` tables, with exact lookup agreement and `FastMapWF`. -/
private theorem partition_fMap_to_kb
    {fKeys : Array Online.FKey} {fShifted : Array Int}
    {hMap : Online.FastMap Online.FKey}
    (hh : Online.buildSortedMap fKeys fShifted = some hMap) :
    let faceIdxs := (List.range fKeys.size).filter (fun i => (fKeys.getD i default).tag != Online.tPAD)
    let padIdxs := (List.range fKeys.size).filter (fun i => (fKeys.getD i default).tag == Online.tPAD)
    let faceKeys : Array FKey := (faceIdxs.map fun i => toKBFKey (fKeys.getD i default)).toArray
    let faceBounds : Array Int := (faceIdxs.map fun i => fShifted.getD i 0).toArray
    let padKeys : Array FKey := (padIdxs.map fun i => toKBFKey (fKeys.getD i default)).toArray
    let padBounds : Array Int := (padIdxs.map fun i => fShifted.getD i 0).toArray
    ∃ (faceIdxMap padIdxMap : FastMap FKey),
      faceBounds.size = faceKeys.size ∧
      padBounds.size = padKeys.size ∧
      FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < faceKeys.size ∧
        faceKeys.getD v.toNat default = k) faceIdxMap ∧
      FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < padKeys.size ∧
        padKeys.getD v.toNat default = k) padIdxMap ∧
      (∀ i < faceKeys.size, ∃ j < fKeys.size,
        (fKeys.getD j default).tag ≠ Online.tPAD ∧
        faceKeys.getD i default = toKBFKey (fKeys.getD j default) ∧
        faceBounds.getD i 0 = fShifted.getD j 0) ∧
      (∀ i < padKeys.size, ∃ j < fKeys.size,
        (fKeys.getD j default).tag = Online.tPAD ∧
        padKeys.getD i default = toKBFKey (fKeys.getD j default) ∧
        padBounds.getD i 0 = fShifted.getD j 0) ∧
      (∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v →
        ∃ idx < faceBounds.size,
          faceIdxMap.getOpt (toKBFKey fk) = some (Int.ofNat idx) ∧
          faceBounds.getD idx 0 = v) ∧
      (∀ fk v, fk.tag = Online.tPAD → hMap.getOpt fk = some v →
        ∃ idx < padBounds.size,
          padIdxMap.getOpt (toKBFKey fk) = some (Int.ofNat idx) ∧
          padBounds.getD idx 0 = v) := by
  obtain ⟨_, hcap, hspec⟩ := nk_buildSortedMap_spec hh
  dsimp only
  set faceIdxs := (List.range fKeys.size).filter (fun i => (fKeys.getD i default).tag != Online.tPAD)
  set padIdxs := (List.range fKeys.size).filter (fun i => (fKeys.getD i default).tag == Online.tPAD)
  set faceKeysNK : Array Online.FKey := (faceIdxs.map fun i => fKeys.getD i default).toArray
  set padKeysNK : Array Online.FKey := (padIdxs.map fun i => fKeys.getD i default).toArray
  set faceKeys : Array FKey := (faceIdxs.map fun i => toKBFKey (fKeys.getD i default)).toArray
  set faceBounds : Array Int := (faceIdxs.map fun i => fShifted.getD i 0).toArray
  set padKeys : Array FKey := (padIdxs.map fun i => toKBFKey (fKeys.getD i default)).toArray
  set padBounds : Array Int := (padIdxs.map fun i => fShifted.getD i 0).toArray
  have hfkMap : faceKeys = faceKeysNK.map toKBFKey := by
    apply Array.ext'; simp [faceKeys, faceKeysNK, List.map_map]
  have hpkMap : padKeys = padKeysNK.map toKBFKey := by
    apply Array.ext'; simp [padKeys, padKeysNK, List.map_map]
  have hfaceCap : faceKeys.size < 2 ^ 65 := by
    have : faceIdxs.length ≤ (List.range fKeys.size).length := List.length_filter_le _ _
    simp only [faceKeys, List.size_toArray, List.length_map, List.length_range] at this ⊢; omega
  have hpadCap : padKeys.size < 2 ^ 65 := by
    have : padIdxs.length ≤ (List.range fKeys.size).length := List.length_filter_le _ _
    simp only [padKeys, List.size_toArray, List.length_map, List.length_range] at this ⊢; omega
  obtain ⟨faceIdxMap, _, hwfF, hgetF⟩ := buildIndexMap_of_cap faceKeys hfaceCap
  obtain ⟨padIdxMap, _, hwfP, hgetP⟩ := buildIndexMap_of_cap padKeys hpadCap
  refine ⟨faceIdxMap, padIdxMap, by simp [faceBounds, faceKeys], by simp [padBounds, padKeys],
    hwfF, hwfP, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < faceIdxs.length := by simpa [faceKeys] using hi
    have hmem : faceIdxs[i]'hi' ∈ faceIdxs := List.getElem_mem hi'
    have ⟨hm1, hm2⟩ := List.mem_filter.mp hmem
    refine ⟨faceIdxs[i]'hi', List.mem_range.mp hm1, ?_, ?_, ?_⟩
    · intro he
      rw [Array.getD_eq_getD_getElem?] at he
      simp [he] at hm2
    · simp [faceKeys, Array.getD, hi']
    · simp [faceBounds, Array.getD, hi']
  · intro i hi
    have hi' : i < padIdxs.length := by simpa [padKeys] using hi
    have hmem : padIdxs[i]'hi' ∈ padIdxs := List.getElem_mem hi'
    have ⟨hm1, hm2⟩ := List.mem_filter.mp hmem
    refine ⟨padIdxs[i]'hi', List.mem_range.mp hm1, eq_of_beq hm2, ?_, ?_⟩
    · simp [padKeys, Array.getD, hi']
    · simp [padBounds, Array.getD, hi']
  · intro fk v hne hg
    rw [hspec] at hg
    have hp : (fk.tag != Online.tPAD) = true := bne_iff_ne.mpr hne
    have hf1 := assocLookup_filter_arr (fun f : Online.FKey => f.tag != Online.tPAD) fKeys fShifted fk hp
    dsimp only at hf1
    rw [← hf1] at hg
    obtain ⟨idx, hlt, ha, _, hv⟩ := assocLookup_index_pair_arr faceKeysNK faceBounds fk v hg
    refine ⟨idx, by simpa [faceBounds, faceKeysNK] using hlt, ?_, hv⟩
    rw [hgetF (toKBFKey fk), hfkMap, Array.size_map, assocLookup_map_eq toKBFKey_inj]
    exact ha
  · intro fk v heq hg
    rw [hspec] at hg
    have hp : (fk.tag == Online.tPAD) = true := beq_iff_eq.mpr heq
    have hf1 := assocLookup_filter_arr (fun f : Online.FKey => f.tag == Online.tPAD) fKeys fShifted fk hp
    dsimp only at hf1
    rw [← hf1] at hg
    obtain ⟨idx, hlt, ha, _, hv⟩ := assocLookup_index_pair_arr padKeysNK padBounds fk v hg
    refine ⟨idx, by simpa [padBounds, padKeysNK] using hlt, ?_, hv⟩
    rw [hgetP (toKBFKey fk), hpkMap, Array.size_map, assocLookup_map_eq toKBFKey_inj]
    exact ha

private theorem assocLookupPrefix_none_iff {K : Type} [BEq K] [Inhabited K]
    (keys : Array K) (vals1 vals2 : Array Int) (n : Nat) (k : K) :
    assocLookupPrefix keys vals1 n k = none ↔ assocLookupPrefix keys vals2 n k = none := by
  induction n with
  | zero => rfl
  | succ r ih =>
    rw [assocLookupPrefix_succ, assocLookupPrefix_succ]
    cases (keys.getD r default == k) <;> simp [ih]

/-- Transport NK's `(bKeys, bShifted, cMap)` to KB's `(bndKeys, bndBounds, bndIdxMap)`
with exact lookup agreement (both `some` and `none`) and `FastMapWF`. -/
private theorem bndMap_to_kb
    {bKeys : Array Online.BSpec} {bShifted : Array Int}
    {cMap : Online.FastMap Online.BSpec}
    (hc : Online.buildSortedMap bKeys bShifted = some cMap) :
    let bndKeys : Array BSpec := bKeys.map toKBBSpec
    ∃ bndIdxMap : FastMap BSpec,
      bShifted.size = bndKeys.size ∧
      FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < bndKeys.size ∧
        bndKeys.getD v.toNat default = k) bndIdxMap ∧
      (∀ sp v, cMap.getOpt sp = some v →
        ∃ idx < bShifted.size,
          bndIdxMap.getOpt (toKBBSpec sp) = some (Int.ofNat idx) ∧
          bShifted.getD idx 0 = v) ∧
      (∀ sp, cMap.getOpt sp = none → bndIdxMap.getOpt (toKBBSpec sp) = none) := by
  obtain ⟨hsz, hcap, hspec⟩ := nk_buildSortedMap_spec hc
  dsimp only
  set bndKeys := bKeys.map toKBBSpec
  obtain ⟨bndIdxMap, _, hwf, hget⟩ := buildIndexMap_of_cap bndKeys (by simpa [bndKeys] using hcap)
  refine ⟨bndIdxMap, by simp [bndKeys, hsz], hwf, fun sp v hg => ?_, fun sp hnone => ?_⟩
  · rw [hspec] at hg
    obtain ⟨idx, hlt, ha, _, hv⟩ := assocLookup_index_pair_arr bKeys bShifted sp v hg
    refine ⟨idx, by omega, ?_, hv⟩
    rw [hget (toKBBSpec sp), Array.size_map, assocLookup_map_eq toKBBSpec_inj]
    exact ha
  · rw [hspec] at hnone
    rw [hget (toKBBSpec sp), Array.size_map, assocLookup_map_eq toKBBSpec_inj]
    exact (assocLookupPrefix_none_iff bKeys bShifted _ bKeys.size sp).mp hnone

/-- Transport NK's `qbMap` (built by `insertRaw` fold over `List.range keptQBs.size`)
to KB's `buildIndexMap (keptQBs.map toKBQB)` with exact lookup agreement and `FastMapWF`. -/
private def toKBQB (x : Online.DPState × Online.VKey × Nat) :
    DPState × VKey × Nat :=
  (toKBDPState x.1, toKBVKey x.2.1, x.2.2)

private theorem toKBQB_inj : Function.Injective toKBQB := by
  intro a b h
  rcases a with ⟨s1, t1, g1⟩; rcases b with ⟨s2, t2, g2⟩
  unfold toKBQB at h; simp only [Prod.mk.injEq] at h
  exact Prod.ext (toKBDPState_inj h.1) (Prod.ext (toKBVKey_inj h.2.1) h.2.2)

private theorem qbMap_to_kb
    (keptQBs : Array (Online.DPState × Online.VKey × Nat))
    (hcap : keptQBs.size < 2 ^ 65) :
    let nkQbMap : Online.FastMap (Online.DPState × Online.VKey × Nat) :=
      (List.range keptQBs.size).foldl (init := Online.FastMap.empty keptQBs.size) fun m i =>
        m.insertRaw keptQBs[i]! (Int.ofNat i)
    ∃ qbIdxMap : FastMap (DPState × VKey × Nat),
      FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < (keptQBs.map toKBQB).size ∧
        (keptQBs.map toKBQB).getD v.toNat default = k) qbIdxMap ∧
      ∀ q, qbIdxMap.getOpt (toKBQB q) = nkQbMap.getOpt q := by
  dsimp only
  have hNK : Online.buildSortedMap keptQBs
      ((List.range keptQBs.size).toArray.map Int.ofNat) =
      some ((List.range keptQBs.size).foldl
        (init := Online.FastMap.empty keptQBs.size) fun m i =>
          m.insertRaw keptQBs[i]! (Int.ofNat i)) := by
    unfold Online.buildSortedMap
    have h1 : (keptQBs.size != ((List.range keptQBs.size).toArray.map Int.ofNat).size) = false := by simp
    have h2 : (!decide (keptQBs.size < 2 ^ 65)) = false := by
      simp only [Bool.not_eq_false', decide_eq_true_eq]; exact hcap
    simp only [h1, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    have hfold : ∀ (l : List Nat), (∀ i ∈ l, i < keptQBs.size) →
        ∀ init : Online.FastMap (Online.DPState × Online.VKey × Nat),
          l.foldl (init := init) (fun m i => m.insertRaw (keptQBs.getD i default) (((List.range keptQBs.size).toArray.map Int.ofNat).getD i 0)) =
          l.foldl (init := init) (fun m i => m.insertRaw keptQBs[i]! (Int.ofNat i)) := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons i rest ih =>
        intro hl init
        have hi : i < keptQBs.size := hl i (List.mem_cons_self ..)
        simp only [List.foldl_cons]
        have hk : keptQBs.getD i default = keptQBs[i]! := array_getD_eq_getBang keptQBs i
        have hv : ((List.range keptQBs.size).toArray.map Int.ofNat).getD i 0 = Int.ofNat i := by
          simp [Array.getD, hi]
        rw [hk, hv]
        exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _
    exact hfold (List.range keptQBs.size) (fun _ h => List.mem_range.mp h) _
  obtain ⟨qbIdxMap, _, hwf, hget⟩ := buildIndexMap_of_cap (keptQBs.map toKBQB) (by simpa using hcap)
  obtain ⟨_, _, hspec⟩ := nk_buildSortedMap_spec hNK
  refine ⟨qbIdxMap, hwf, fun q => ?_⟩
  rw [hget (toKBQB q), hspec q, Array.size_map, assocLookup_map_eq toKBQB_inj]

/-- Transport NK's `buildSortedMap arr (range arr.size)` (used for `tauAllIdx` and `skMap`)
to KB's `buildIndexMap (arr.map toKBVKey)` with exact lookup agreement and `FastMapWF`. -/
private theorem vKeyIndexMap_to_kb
    {arr : Array Online.VKey}
    {mNK : Online.FastMap Online.VKey}
    (hNK : Online.buildSortedMap arr ((List.range arr.size).toArray.map Int.ofNat) = some mNK) :
    ∃ mKB : FastMap VKey,
      FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < (arr.map toKBVKey).size ∧
        (arr.map toKBVKey).getD v.toNat default = k) mKB ∧
      ∀ k, mKB.getOpt (toKBVKey k) = mNK.getOpt k := by
  obtain ⟨_, hcap, hspec⟩ := nk_buildSortedMap_spec hNK
  obtain ⟨mKB, _, hwf, hget⟩ := buildIndexMap_of_cap (arr.map toKBVKey) (by simpa using hcap)
  refine ⟨mKB, hwf, fun k => ?_⟩
  rw [hget (toKBVKey k), hspec k, Array.size_map, assocLookup_map_eq toKBVKey_inj]

private theorem pairIdxOfAux_lt_local (pairs : Array (Nat × Nat)) (p : Nat × Nat) (i : Nat)
    (hpos : 0 < pairs.size) :
    pairIdxOfAux pairs p i < pairs.size := by
  unfold pairIdxOfAux
  split_ifs with h1 h2
  · exact h1
  · exact pairIdxOfAux_lt_local pairs p (i + 1) hpos
  · exact hpos
termination_by pairs.size - i

private theorem pairIdxOf_lt_of_getPairs (e1 e2 a : Nat) (p : Nat × Nat) :
    pairIdxOf (getPairs e1 e2 a) p <
      (getPairs e1 e2 a).size :=
  pairIdxOfAux_lt_local _ p 0 (getPairs_size_pos e1 e2 a)

/-! ### Phase-by-Phase `Except String` → `Bridges.FlowDualityOnline` Bridges -/

/-- Canonical injective signature for factored-`C6` `edgeW` memoization (`fc6Memo`). -/
private structure Fc6EdgeWShape (g : Nat) (ew : Array (Array (Array (Array Int)))) : Prop where
  sz0 : ew.size = g
  sz1 : ∀ t (ht : t < g), (ew[t]'(sz0 ▸ ht)).size = 3
  sz2 : ∀ t (ht : t < g) kd (hkd : kd < 3), ((ew[t]'(sz0 ▸ ht))[kd]'(sz1 t ht ▸ hkd)).size = 2
  sz3 : ∀ t (ht : t < g) kd (hkd : kd < 3) bp (hbp : bp < 2),
    (((ew[t]'(sz0 ▸ ht))[kd]'(sz1 t ht ▸ hkd))[bp]'(sz2 t ht kd hkd ▸ hbp)).size = 2

private def fc6SigOf (g : Nat) (ew : Array (Array (Array (Array Int)))) : Array Int :=
  (List.range g).foldl (init := #[Int.ofNat g]) fun acc t =>
    (List.range 3).foldl (init := acc) fun acc2 kd =>
      let tbl := ew.getD t #[]
      let m := tbl.getD kd #[]
      let r0 := m.getD 0 #[]
      let r1 := m.getD 1 #[]
      (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)

private theorem fc6SigOf_push_step (g : Nat) (ew : Array (Array (Array (Array Int)))) :
    (fc6SigOf g ew).size = 1 + 12 * g ∧
    (fc6SigOf g ew).getD 0 0 = Int.ofNat g ∧
    ∀ t < g, ∀ kd < 3, ∀ bp < 2, ∀ bn < 2,
      (fc6SigOf g ew).getD (1 + 12 * t + 4 * kd + 2 * bp + bn) 0 =
        (((ew.getD t #[]).getD kd #[]).getD bp #[]).getD bn 0 := by
  have hgetLt : ∀ (a : Array Int) (x : Int) (idx : Nat), idx < a.size →
      (a.push x).getD idx 0 = a.getD idx 0 := fun a x idx hidx => by
    simp [Array.getD, hidx, show idx < a.size + 1 by omega, Array.getElem_push]
  have hgetEq : ∀ (a : Array Int) (x : Int), (a.push x).getD a.size 0 = x := fun a x => by
    simp [Array.getD]
  have hpush4 : ∀ (a : Array Int) (x0 x1 x2 x3 : Int),
      ((((a.push x0).push x1).push x2).push x3).size = a.size + 4 ∧
      (∀ idx < a.size, ((((a.push x0).push x1).push x2).push x3).getD idx 0 = a.getD idx 0) ∧
      ((((a.push x0).push x1).push x2).push x3).getD a.size 0 = x0 ∧
      ((((a.push x0).push x1).push x2).push x3).getD (a.size + 1) 0 = x1 ∧
      ((((a.push x0).push x1).push x2).push x3).getD (a.size + 2) 0 = x2 ∧
      ((((a.push x0).push x1).push x2).push x3).getD (a.size + 3) 0 = x3 := by
    intro a x0 x1 x2 x3
    refine ⟨by simp, fun idx hidx => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hgetLt _ x3 idx (by simp; omega), hgetLt _ x2 idx (by simp; omega),
        hgetLt _ x1 idx (by simp; omega), hgetLt _ x0 idx hidx]
    · rw [hgetLt _ x3 a.size (by simp only [Array.size_push]; omega),
        hgetLt _ x2 a.size (by simp only [Array.size_push]; omega),
        hgetLt _ x1 a.size (by simp only [Array.size_push]; omega)]
      exact hgetEq a x0
    · rw [hgetLt _ x3 (a.size + 1) (by simp only [Array.size_push]; omega),
        hgetLt _ x2 (a.size + 1) (by simp only [Array.size_push]; omega)]
      have h1 : (a.push x0).size = a.size + 1 := Array.size_push x0
      rw [← h1]; exact hgetEq (a.push x0) x1
    · rw [hgetLt _ x3 (a.size + 2) (by simp only [Array.size_push]; omega)]
      have h2 : ((a.push x0).push x1).size = a.size + 2 := by simp only [Array.size_push]
      rw [← h2]; exact hgetEq ((a.push x0).push x1) x2
    · have h3 : (((a.push x0).push x1).push x2).size = a.size + 3 := by simp only [Array.size_push]
      rw [← h3]; exact hgetEq (((a.push x0).push x1).push x2) x3
  have hstep3 : ∀ (acc : Array Int) (t : Nat),
      let r := (List.range 3).foldl (init := acc) fun acc2 kd =>
        let tbl := ew.getD t #[]
        let m := tbl.getD kd #[]
        let r0 := m.getD 0 #[]
        let r1 := m.getD 1 #[]
        (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)
      r.size = acc.size + 12 ∧
      (∀ idx < acc.size, r.getD idx 0 = acc.getD idx 0) ∧
      (∀ kd < 3, ∀ bp < 2, ∀ bn < 2,
        r.getD (acc.size + 4 * kd + 2 * bp + bn) 0 =
          (((ew.getD t #[]).getD kd #[]).getD bp #[]).getD bn 0) := by
    intro acc t
    have hr3 : List.range 3 = [0, 1, 2] := by decide
    simp only [hr3, List.foldl_cons, List.foldl_nil]
    set a0 := ((((acc.push ((((ew.getD t #[]).getD 0 #[]).getD 0 #[]).getD 0 0)).push
        ((((ew.getD t #[]).getD 0 #[]).getD 0 #[]).getD 1 0)).push
        ((((ew.getD t #[]).getD 0 #[]).getD 1 #[]).getD 0 0)).push
        ((((ew.getD t #[]).getD 0 #[]).getD 1 #[]).getD 1 0))
    set a1 := ((((a0.push ((((ew.getD t #[]).getD 1 #[]).getD 0 #[]).getD 0 0)).push
        ((((ew.getD t #[]).getD 1 #[]).getD 0 #[]).getD 1 0)).push
        ((((ew.getD t #[]).getD 1 #[]).getD 1 #[]).getD 0 0)).push
        ((((ew.getD t #[]).getD 1 #[]).getD 1 #[]).getD 1 0))
    set a2 := ((((a1.push ((((ew.getD t #[]).getD 2 #[]).getD 0 #[]).getD 0 0)).push
        ((((ew.getD t #[]).getD 2 #[]).getD 0 #[]).getD 1 0)).push
        ((((ew.getD t #[]).getD 2 #[]).getD 1 #[]).getD 0 0)).push
        ((((ew.getD t #[]).getD 2 #[]).getD 1 #[]).getD 1 0))
    have h0 := hpush4 acc ((((ew.getD t #[]).getD 0 #[]).getD 0 #[]).getD 0 0)
      ((((ew.getD t #[]).getD 0 #[]).getD 0 #[]).getD 1 0)
      ((((ew.getD t #[]).getD 0 #[]).getD 1 #[]).getD 0 0)
      ((((ew.getD t #[]).getD 0 #[]).getD 1 #[]).getD 1 0)
    have h1 := hpush4 a0 ((((ew.getD t #[]).getD 1 #[]).getD 0 #[]).getD 0 0)
      ((((ew.getD t #[]).getD 1 #[]).getD 0 #[]).getD 1 0)
      ((((ew.getD t #[]).getD 1 #[]).getD 1 #[]).getD 0 0)
      ((((ew.getD t #[]).getD 1 #[]).getD 1 #[]).getD 1 0)
    have h2 := hpush4 a1 ((((ew.getD t #[]).getD 2 #[]).getD 0 #[]).getD 0 0)
      ((((ew.getD t #[]).getD 2 #[]).getD 0 #[]).getD 1 0)
      ((((ew.getD t #[]).getD 2 #[]).getD 1 #[]).getD 0 0)
      ((((ew.getD t #[]).getD 2 #[]).getD 1 #[]).getD 1 0)
    have hs0 : a0.size = acc.size + 4 := h0.1
    have hs1 : a1.size = acc.size + 8 := by rw [h1.1, hs0]
    have hs2 : a2.size = acc.size + 12 := by rw [h2.1, hs1]
    refine ⟨hs2, fun idx hidx => ?_, fun kd hkd bp hbp bn hbn => ?_⟩
    · rw [h2.2.1 idx (by omega), h1.2.1 idx (by omega), h0.2.1 idx hidx]
    · interval_cases kd <;> interval_cases bp <;> interval_cases bn
      · rw [h2.2.1 _ (by omega), h1.2.1 _ (by omega)]; exact h0.2.2.1
      · rw [h2.2.1 _ (by omega), h1.2.1 _ (by omega)]; exact h0.2.2.2.1
      · rw [h2.2.1 _ (by omega), h1.2.1 _ (by omega)]; exact h0.2.2.2.2.1
      · rw [h2.2.1 _ (by omega), h1.2.1 _ (by omega)]; exact h0.2.2.2.2.2
      · rw [h2.2.1 _ (by omega), show acc.size + 4 * 1 + 2 * 0 + 0 = a0.size by omega]; exact h1.2.2.1
      · rw [h2.2.1 _ (by omega), show acc.size + 4 * 1 + 2 * 0 + 1 = a0.size + 1 by omega]; exact h1.2.2.2.1
      · rw [h2.2.1 _ (by omega), show acc.size + 4 * 1 + 2 * 1 + 0 = a0.size + 2 by omega]; exact h1.2.2.2.2.1
      · rw [h2.2.1 _ (by omega), show acc.size + 4 * 1 + 2 * 1 + 1 = a0.size + 3 by omega]; exact h1.2.2.2.2.2
      · rw [show acc.size + 4 * 2 + 2 * 0 + 0 = a1.size by omega]; exact h2.2.2.1
      · rw [show acc.size + 4 * 2 + 2 * 0 + 1 = a1.size + 1 by omega]; exact h2.2.2.2.1
      · rw [show acc.size + 4 * 2 + 2 * 1 + 0 = a1.size + 2 by omega]; exact h2.2.2.2.2.1
      · rw [show acc.size + 4 * 2 + 2 * 1 + 1 = a1.size + 3 by omega]; exact h2.2.2.2.2.2
  have hgo : ∀ n : Nat,
      let r := (List.range n).foldl (init := #[Int.ofNat g]) fun acc t =>
        (List.range 3).foldl (init := acc) fun acc2 kd =>
          let tbl := ew.getD t #[]
          let m := tbl.getD kd #[]
          let r0 := m.getD 0 #[]
          let r1 := m.getD 1 #[]
          (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)
      r.size = 1 + 12 * n ∧
      r.getD 0 0 = Int.ofNat g ∧
      ∀ t < n, ∀ kd < 3, ∀ bp < 2, ∀ bn < 2,
        r.getD (1 + 12 * t + 4 * kd + 2 * bp + bn) 0 =
          (((ew.getD t #[]).getD kd #[]).getD bp #[]).getD bn 0 := by
    intro n; induction n with
    | zero => exact ⟨rfl, rfl, fun _ h => by cases h⟩
    | succ m ih =>
      obtain ⟨hszM, h0M, hgetM⟩ := ih
      dsimp only
      rw [List.range_succ (n := m), List.foldl_append, List.foldl_cons, List.foldl_nil]
      set accM := (List.range m).foldl (init := #[Int.ofNat g]) fun acc t =>
        (List.range 3).foldl (init := acc) fun acc2 kd =>
          let tbl := ew.getD t #[]
          let m' := tbl.getD kd #[]
          let r0 := m'.getD 0 #[]
          let r1 := m'.getD 1 #[]
          (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)
      have hszM' : accM.size = 1 + 12 * m := hszM
      obtain ⟨hs', hpre', hcur'⟩ := hstep3 accM m
      dsimp only at hs' hpre' hcur'
      refine ⟨by omega, ?_, fun t ht kd hkd bp hbp bn hbn => ?_⟩
      · rw [hpre' 0 (by omega)]; exact h0M
      · by_cases htm : t = m
        · subst htm
          have hidx : 1 + 12 * t + 4 * kd + 2 * bp + bn = accM.size + 4 * kd + 2 * bp + bn := by omega
          rw [hidx]; exact hcur' kd hkd bp hbp bn hbn
        · rw [hpre' _ (by omega)]
          exact hgetM t (by omega) kd hkd bp hbp bn hbn
  exact hgo g

private theorem fc6SigOf_inj {g1 g2 : Nat} {ew1 ew2 : Array (Array (Array (Array Int)))}
    (h1 : Fc6EdgeWShape g1 ew1) (h2 : Fc6EdgeWShape g2 ew2)
    (heq : fc6SigOf g1 ew1 = fc6SigOf g2 ew2) :
    g1 = g2 ∧ ew1 = ew2 := by
  have hp1 := fc6SigOf_push_step g1 ew1
  have hp2 := fc6SigOf_push_step g2 ew2
  have hg : g1 = g2 := by
    have h0 := congrArg (fun a => a.getD 0 0) heq
    rw [hp1.2.1, hp2.2.1] at h0
    exact Int.ofNat.inj h0
  subst hg
  refine ⟨rfl, ?_⟩
  apply Array.ext
  · rw [h1.sz0, h2.sz0]
  · intro t ht1 ht2
    have htg : t < g1 := h1.sz0 ▸ ht1
    apply Array.ext
    · rw [h1.sz1 t htg, h2.sz1 t htg]
    · intro kd hkd1 hkd2
      have hkd3 : kd < 3 := h1.sz1 t htg ▸ hkd1
      apply Array.ext
      · rw [h1.sz2 t htg kd hkd3, h2.sz2 t htg kd hkd3]
      · intro bp hbp1 hbp2
        have hbp2' : bp < 2 := h1.sz2 t htg kd hkd3 ▸ hbp1
        apply Array.ext
        · rw [h1.sz3 t htg kd hkd3 bp hbp2', h2.sz3 t htg kd hkd3 bp hbp2']
        · intro bn hbn1 hbn2
          have hbn2' : bn < 2 := h1.sz3 t htg kd hkd3 bp hbp2' ▸ hbn1
          have hval := congrArg (fun a => a.getD (1 + 12 * t + 4 * kd + 2 * bp + bn) 0) heq
          rw [hp1.2.2 t htg kd hkd3 bp hbp2' bn hbn2',
              hp2.2.2 t htg kd hkd3 bp hbp2' bn hbn2'] at hval
          simpa [Array.getD, ht1, ht2, hkd1, hkd2, hbp1, hbp2, hbn1, hbn2] using hval

/-! ### Core & Transition Loop Bridges (`condB`, `condC`, `intCore`, `Psi`, `A1`, `A2`) -/

/-- Exact arithmetic helper for `SliceEnv.stateIdx` bounds across `A1`/`A2`/`A3`. -/
private theorem env_baseIdx_lt {env : SliceEnv}
    (hnPB : env.c.nPB = if env.c.useN3 then 2 else 1)
    (hnQ : env.c.nQ = env.keptQBs.size * env.c.nP)
    {pb : Bool} {qb pi : Nat} (hqb : qb < env.keptQBs.size) (hpi : pi < env.c.nP) :
    (if env.c.useN3 && pb then 1 else 0) * env.c.nQ + (qb * env.c.nP + pi) < env.nL := by
  have hq : qb * env.c.nP + pi < env.c.nQ := by
    rw [hnQ]
    calc qb * env.c.nP + pi < qb * env.c.nP + env.c.nP := Nat.add_lt_add_left hpi _
      _ = (qb + 1) * env.c.nP := by ring
      _ ≤ env.keptQBs.size * env.c.nP := Nat.mul_le_mul_right _ hqb
  unfold SliceEnv.nL
  rw [hnPB]
  cases env.c.useN3 <;> cases pb <;> simp <;> omega

private theorem pb_mem_pbList_lt {env : SliceEnv}
    (hnPB : env.c.nPB = if env.c.useN3 then 2 else 1)
    {pb : Bool} (_hpb : pb ∈ env.pbList) :
    (if env.c.useN3 && pb then 1 else 0) < env.c.nPB := by
  rw [hnPB]
  cases env.c.useN3 <;> cases pb <;> simp

/-- Phase 1 (`condB`): NK's triple loop implies `checkOnlineCondB env = true`
(note NK omits `1 < c.d`, which is strictly stronger). -/
private theorem nk_condB_loop_to_kb
    {c : Online.SliceCtx}
    {tauAll : Array Online.VKey}
    {hMap : Online.FastMap Online.FKey}
    {env : SliceEnv}
    (htauAll : env.tauAll = tauAll.map toKBVKey)
    (ha : env.c.a = c.a) (hfHi : env.c.fHi = c.fHi) (hFd : env.c.Fd = c.Fd) (hCs : env.c.Cs = c.Cs)
    (hZsz : env.certZ.size = env.tauAll.size)
    (hZget : ∀ i < env.tauAll.size, env.certZ.getD i 0 = c.Z.getD i 0)
    (hFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v →
      ∃ idx < env.faceBounds.size, env.faceSlotOpt (toKBFKey fk) = some (idx, v) ∧ env.faceBounds.getD idx 0 = v)
    (hguard : (!env.c.useIc && 1 < env.c.d && (env.c.a == 0 || 1 ≤ env.c.fHi) && !env.isD1Prune) = true →
      forIn (m := Except String) [0:tauAll.size] () (fun i0 _ => do
        forIn (m := Except String) [i0:tauAll.size] () (fun i1 _ => do
          forIn (m := Except String) [i1:tauAll.size] () (fun i2 _ => do
            let t0 := tauAll[i0]!; let t1 := tauAll[i1]!; let t2 := tauAll[i2]!
            let f :=
              if c.a == 1 then
                let mkDD (a b : Online.VKey) : Option Online.EKey × Int :=
                  let lo := if Online.cmpVKey a b == .gt then b else a
                  let hi := if Online.cmpVKey a b == .gt then a else b
                  (some (Online.mkE2 Online.tDD (.vtx lo) (.vtx hi)),
                    if a == b then 0 else if Online.cmpVKey a b == .lt then 1 else -1)
                let (e0, s0) := mkDD t1 t2; let (e1, s1) := mkDD t2 t0; let (e2, s2) := mkDD t0 t1
                Online.canonFKey Online.tDDD ⟨t0, e0, s0⟩ ⟨t1, e1, s1⟩ ⟨t2, e2, s2⟩
              else Online.canonFKey Online.tDDD ⟨t0, none, 0⟩ ⟨t1, none, 0⟩ ⟨t2, none, 0⟩
            let some hv := Online.getF hMap f | throw "condB_miss"
            if hv > (if 0 < c.fHi then c.Fd else c.Cs) + c.Z.getD i0 0 + c.Z.getD i1 0 + c.Z.getD i2 0 then throw "condB"
            pure (.yield ()))
          pure (.yield ()))
        pure (.yield ())) = Except.ok ()) :
    checkOnlineCondB env = true := by
  have hdefV : toKBVKey default = default := rfl
  unfold checkOnlineCondB streamAllOpt condBItems
  by_cases hg : (!env.c.useIc && decide (1 < env.c.d) && (env.c.a == 0 || decide (1 ≤ env.c.fHi)) && !env.isD1Prune) = true
  · simp only [hg, ↓reduceIte, List.all_eq_true]
    have hloop := hguard hg
    have h0 := (forIn_range_except_forall (I := fun _ => True)
      (Q := fun i0 => ∀ i1, i0 ≤ i1 → i1 < tauAll.size → ∀ i2, i1 ≤ i2 → i2 < tauAll.size →
        let t0 := tauAll[i0]!; let t1 := tauAll[i1]!; let t2 := tauAll[i2]!
        let f := if c.a == 1 then
            let mkDD (a b : Online.VKey) : Option Online.EKey × Int :=
              let lo := if Online.cmpVKey a b == .gt then b else a
              let hi := if Online.cmpVKey a b == .gt then a else b
              (some (Online.mkE2 Online.tDD (.vtx lo) (.vtx hi)),
                if a == b then 0 else if Online.cmpVKey a b == .lt then 1 else -1)
            let (e0, s0) := mkDD t1 t2; let (e1, s1) := mkDD t2 t0; let (e2, s2) := mkDD t0 t1
            Online.canonFKey Online.tDDD ⟨t0, e0, s0⟩ ⟨t1, e1, s1⟩ ⟨t2, e2, s2⟩
          else Online.canonFKey Online.tDDD ⟨t0, none, 0⟩ ⟨t1, none, 0⟩ ⟨t2, none, 0⟩
        ∃ hv, hMap.getOpt f = some hv ∧
          hv ≤ (if 0 < c.fHi then c.Fd else c.Cs) + c.Z.getD i0 0 + c.Z.getD i1 0 + c.Z.getD i2 0)
      trivial
      (fun i0 _ _ _ _ => by
        dsimp only [Bind.bind, Except.bind]
        cases h1 : forIn (m := Except String) [i0:tauAll.size] () _ with
        | error _ => trivial
        | ok u1 =>
          refine ⟨trivial, ?_⟩
          exact (forIn_range_except_forall (I := fun _ => True)
            (Q := fun i1 => ∀ i2, i1 ≤ i2 → i2 < tauAll.size → _) trivial
            (fun i1 _ _ _ _ => by
              cases h2 : forIn (m := Except String) [i1:tauAll.size] () _ with
              | error _ => trivial
              | ok u2 =>
                refine ⟨trivial, ?_⟩
                exact (forIn_range_except_forall (I := fun _ => True)
                  (Q := fun i2 => _) trivial
                  (fun i2 _ _ _ _ => by
                    dsimp only [Bind.bind, Except.bind, Online.getF]
                    cases hget : hMap.getOpt _ with
                    | none => trivial
                    | some hv =>
                      by_cases hgt : hv > (if 0 < c.fHi then c.Fd else c.Cs) + c.Z.getD i0 0 + c.Z.getD i1 0 + c.Z.getD i2 0
                      · simp only [hgt, ↓reduceIte]; trivial
                      · simp only [hgt, ↓reduceIte]; exact ⟨trivial, hv, rfl, by omega⟩) h2).2) h1).2)
      hloop).2
    intro triple hmem
    obtain ⟨i0, hi0, hmem1⟩ := List.mem_flatMap.mp hmem
    obtain ⟨di1, hdi1, hmem2⟩ := List.mem_flatMap.mp hmem1
    obtain ⟨di2, hdi2, rfl⟩ := List.mem_map.mp hmem2
    rw [List.mem_range] at hi0 hdi1 hdi2
    have hszT : env.tauAll.size = tauAll.size := by rw [htauAll, Array.size_map]
    have hi0' : i0 < tauAll.size := by omega
    have hi1' : i0 + di1 < tauAll.size := by omega
    have hi2' : i0 + di1 + di2 < tauAll.size := by omega
    obtain ⟨hv, hget, hle⟩ := h0 i0 (Nat.zero_le _) hi0' (i0 + di1) (by omega) hi1' (i0 + di1 + di2) (by omega) hi2'
    have hfTag : (if c.a == 1 then
        let mkDD (a b : Online.VKey) : Option Online.EKey × Int :=
          let lo := if Online.cmpVKey a b == .gt then b else a
          let hi := if Online.cmpVKey a b == .gt then a else b
          (some (Online.mkE2 Online.tDD (.vtx lo) (.vtx hi)),
            if a == b then 0 else if Online.cmpVKey a b == .lt then 1 else -1)
        let (e0, s0) := mkDD tauAll[i0 + di1]! tauAll[i0 + di1 + di2]!
        let (e1, s1) := mkDD tauAll[i0 + di1 + di2]! tauAll[i0]!
        let (e2, s2) := mkDD tauAll[i0]! tauAll[i0 + di1]!
        Online.canonFKey Online.tDDD ⟨tauAll[i0]!, e0, s0⟩ ⟨tauAll[i0 + di1]!, e1, s1⟩ ⟨tauAll[i0 + di1 + di2]!, e2, s2⟩
      else Online.canonFKey Online.tDDD ⟨tauAll[i0]!, none, 0⟩ ⟨tauAll[i0 + di1]!, none, 0⟩ ⟨tauAll[i0 + di1 + di2]!, none, 0⟩).tag ≠
      Online.tPAD := by
      split_ifs <;> (rw [nk_canonFKey_tag]; decide)
    obtain ⟨fIdx, hfLt, hfSlot, hfVal⟩ := hFace _ hv hfTag hget
    have ht0 : env.tauAll.getD i0 default = toKBVKey tauAll[i0]! := by
      rw [htauAll, array_getD_eq_getBang, array_getBang_map toKBVKey hdefV]
    have ht1 : env.tauAll.getD (i0 + di1) default = toKBVKey tauAll[i0 + di1]! := by
      rw [htauAll, array_getD_eq_getBang, array_getBang_map toKBVKey hdefV]
    have ht2 : env.tauAll.getD (i0 + di1 + di2) default = toKBVKey tauAll[i0 + di1 + di2]! := by
      rw [htauAll, array_getD_eq_getBang, array_getBang_map toKBVKey hdefV]
    have hrow : condBRowOf env (i0, i0 + di1, i0 + di1 + di2) =
        some ⟨i0, i0 + di1, i0 + di1 + di2, fIdx⟩ := by
      unfold condBRowOf
      dsimp only [Bind.bind]
      rw [ha, ht0, ht1, ht2, mkDDDFace_eq, hfSlot]; rfl
    rw [hrow]
    unfold DiskCovering.N30.Lower.Energy.FlowDuality.checkK4CondB baseCertOfEnv
    dsimp only
    rw [hZsz, hZget i0 (by omega), hZget (i0 + di1) (by omega), hZget (i0 + di1 + di2) (by omega),
        hfVal, hfHi, hFd, hCs]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hfLt, by omega⟩, by omega⟩, by omega⟩, by omega⟩
  · simp [hg]

/-- Phase 2 (`condC`): NK's `for (tau, tv, bv, rv) in condC` loop implies
`checkOnlineCondC env = true`. -/
private theorem nk_condC_loop_to_kb
    {p : Online.AutoParams}
    {c : Online.SliceCtx}
    {dm : Online.DonorMaps}
    {tauAllIdx : Online.FastMap Online.VKey}
    {env : SliceEnv}
    (hp : env.p = toKBAutoParams p)
    (hd : env.c.d = c.d) (hK : env.c.K = c.K) (hfHi : env.c.fHi = c.fHi)
    (hden : env.c.den = c.den) (hDd : env.c.Dd = c.Dd)
    (hmu2Lo : env.c.mu2Lo = c.mu2Lo) (hmu2Hi : env.c.mu2Hi = c.mu2Hi)
    (hmu3Lo : env.c.mu3Lo = c.mu3Lo) (hmu3Hi : env.c.mu3Hi = c.mu3Hi)
    (hpMap : ∀ v, env.dm.pMap.getOpt (toKBVKey v) = dm.pMap.getOpt v)
    (htauIdx : ∀ t, env.tauAllIdx.getOpt (toKBVKey t) = tauAllIdx.getOpt t)
    (hgetTau : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti →
      env.getTauAllI (toKBVKey t) = some ti ∧ ti < env.tauAll.size ∧
      env.tauAll.getD ti default = toKBVKey t)
    (hpTauSz : env.certPTau.size = env.tauAll.size)
    (hpTauGet : ∀ i < env.tauAll.size, env.certPTau.getD i 0 = (env.dm.pMap.getOpt (env.tauAll.getD i default)).getD 0)
    (hXsz : env.certX.size = env.tauAll.size) (hXget : ∀ i < env.tauAll.size, env.certX.getD i 0 = c.X.getD i 0)
    (hYsz : env.certY.size = env.tauAll.size) (hYget : ∀ i < env.tauAll.size, env.certY.getD i 0 = c.Y.getD i 0)
    (hZsz : env.certZ.size = env.tauAll.size) (hZget : ∀ i < env.tauAll.size, env.certZ.getD i 0 = c.Z.getD i 0)
    (hguard : env.c.useIc = false →
      let loK := p.degDMin
      let hiK := if p.degDMax > 0 then p.degDMax else min c.K p.degCap
      let condC :=
        if c.d == 1 then
          (List.range (hiK - loK + 1)).toArray.map fun dt =>
            let tv := loK + dt
            (Online.mkV1 Online.tD (min tv p.degCap), tv, 0, 0)
        else
          (Online.legalTbrTuples c.d c.K p.degCap c.fHi).filterMap fun (tauRaw, tv, bv, rv) =>
            if tauRaw.tag == Online.tD then
              if tauRaw.a0 < p.degDMin || (p.degDMax > 0 && tauRaw.a0 > p.degDMax) then none
              else some (tauRaw, tv, bv, rv)
            else
              if tauRaw.a0 < p.degDMin then none
              else
                let tc := Online.capTau p.degCap tauRaw
                if (tauAllIdx.getOpt tc).isSome && (p.degDMax == 0 || tc.a0 ≤ p.degDMax) then
                  some (tc, tv, bv, rv)
                else none
      forIn (m := Except String) condC () (fun (tau, tv, bv, rv) _ => do
        let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "condC_ti"
        let some pt := dm.pMap.getOpt tau | throw "condC_pt"
        let n23 := VoronoiK4.evalN23Term c.mu2Lo c.mu2Hi c.mu3Lo c.mu3Hi tv bv
        if VoronoiK2.upperPiRat (-2 * pt) c.den + Int.ofNat tv * c.X.getD ti 0 +
           2 * Int.ofNat bv * c.Y.getD ti 0 + Int.ofNat rv * c.Z.getD ti 0 + n23 > c.Dd then
          throw "condC"
        pure (.yield ())) = Except.ok ()) :
    checkOnlineCondC env = true := by
  unfold checkOnlineCondC streamAllOpt condCItems
  by_cases hu : env.c.useIc = true
  · simp [hu]
  · have huF : env.c.useIc = false := Bool.eq_false_iff.mpr hu
    simp only [huF, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
    have hloop := hguard huF
    have hall := (forIn_array_except_forall (I := fun _ => True)
      (Q := fun item =>
        ∃ ti pt, (tauAllIdx.getOpt item.1).map Int.toNat = some ti ∧
          dm.pMap.getOpt item.1 = some pt ∧
          VoronoiK2.upperPiRat (-2 * pt) c.den +
            Int.ofNat item.2.1 * c.X.getD ti 0 +
            2 * Int.ofNat item.2.2.1 * c.Y.getD ti 0 +
            Int.ofNat item.2.2.2 * c.Z.getD ti 0 +
            VoronoiK4.evalN23Term c.mu2Lo c.mu2Hi c.mu3Lo c.mu3Hi item.2.1 item.2.2.1 ≤ c.Dd)
      trivial
      (fun ⟨tau, tv, bv, rv⟩ _ _ _ => by
        dsimp only [Bind.bind, Except.bind]
        cases hti : (tauAllIdx.getOpt tau).map Int.toNat with
        | none => trivial
        | some ti =>
          dsimp only
          cases hpt : dm.pMap.getOpt tau with
          | none => trivial
          | some pt =>
            dsimp only
            split_ifs with hgt
            · trivial
            · exact ⟨trivial, ti, pt, rfl, rfl, by omega⟩)
      hloop).2
    have hitems : ∀ it ∈ (if env.c.d == 1 then
          let loK := env.p.degDMin
          let hiK := if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap
          (List.range (hiK - loK + 1)).map fun dt =>
            let tv := loK + dt
            (mkV1 tD (min tv env.p.degCap), tv, 0, 0)
        else
          ((legalTbrTuples env.c.d env.c.K env.p.degCap env.c.fHi).filterMap fun (tauRaw, tv, bv, rv) =>
            if tauRaw.tag == tD then
              if tauRaw.a0 < env.p.degDMin || (env.p.degDMax > 0 && tauRaw.a0 > env.p.degDMax) then none
              else some (tauRaw, tv, bv, rv)
            else
              if tauRaw.a0 < env.p.degDMin then none
              else
                let tc := capTau env.p.degCap tauRaw
                if (env.tauAllIdx.getOpt tc).isSome && (env.p.degDMax == 0 || tc.a0 ≤ env.p.degDMax) then
                  some (tc, tv, bv, rv)
                else none).toList),
        ∃ nkIt ∈ (if c.d == 1 then
            let loK := p.degDMin
            let hiK := if p.degDMax > 0 then p.degDMax else min c.K p.degCap
            (List.range (hiK - loK + 1)).toArray.map fun dt =>
              let tv := loK + dt
              (Online.mkV1 Online.tD (min tv p.degCap), tv, 0, 0)
          else
            (Online.legalTbrTuples c.d c.K p.degCap c.fHi).filterMap fun (tauRaw, tv, bv, rv) =>
              if tauRaw.tag == Online.tD then
                if tauRaw.a0 < p.degDMin || (p.degDMax > 0 && tauRaw.a0 > p.degDMax) then none
                else some (tauRaw, tv, bv, rv)
              else
                if tauRaw.a0 < p.degDMin then none
                else
                  let tc := Online.capTau p.degCap tauRaw
                  if (tauAllIdx.getOpt tc).isSome && (p.degDMax == 0 || tc.a0 ≤ p.degDMax) then
                    some (tc, tv, bv, rv)
                  else none).toList,
          it = (toKBVKey nkIt.1, nkIt.2.1, nkIt.2.2.1, nkIt.2.2.2) := by
      intro it hit
      rw [hd, hK, hfHi, hp] at hit
      dsimp only [toKBAutoParams] at hit
      by_cases hd1 : (c.d == 1) = true
      · simp only [hd1, ↓reduceIte] at hit ⊢
        obtain ⟨dt, hdt, rfl⟩ := List.mem_map.mp hit
        refine ⟨(Online.mkV1 Online.tD (min (p.degDMin + dt) p.degCap), p.degDMin + dt, 0, 0), ?_, rfl⟩
        rw [Array.toList_map, List.mem_map]
        exact ⟨dt, by simpa using hdt, rfl⟩
      · simp only [hd1, Bool.false_eq_true, ↓reduceIte] at hit ⊢
        rw [legalTbrTuples_eq, Array.toList_filterMap, List.mem_filterMap] at hit
        obtain ⟨x, hx, hfx⟩ := hit
        rw [Array.toList_map, List.mem_map] at hx
        obtain ⟨⟨tauRaw, tv, bv, rv⟩, hmem, rfl⟩ := hx
        dsimp only at hfx
        rw [Array.toList_filterMap]
        by_cases htag : (tauRaw.tag == Online.tD) = true
        · have htag' : ((toKBVKey tauRaw).tag == tD) = true := htag
          simp only [htag', ↓reduceIte] at hfx
          dsimp only [toKBVKey] at hfx
          split at hfx
          · cases hfx
          · rename_i hbad
            simp only [Option.some.injEq] at hfx; subst hfx
            refine ⟨(tauRaw, tv, bv, rv), List.mem_filterMap.mpr ⟨(tauRaw, tv, bv, rv), hmem, ?_⟩, rfl⟩
            simp only [htag, ↓reduceIte]
            split
            · exact absurd ‹_› hbad
            · rfl
        · have htag' : ((toKBVKey tauRaw).tag == tD) = false := Bool.eq_false_iff.mpr htag
          simp only [htag', Bool.false_eq_true, ↓reduceIte] at hfx
          by_cases hlt : tauRaw.a0 < p.degDMin
          · have hlt' : (toKBVKey tauRaw).a0 < p.degDMin := hlt
            simp only [hlt', ↓reduceIte] at hfx; cases hfx
          · have hlt' : ¬ (toKBVKey tauRaw).a0 < p.degDMin := hlt
            simp only [hlt', ↓reduceIte, capTau_eq, htauIdx] at hfx
            by_cases hok : ((tauAllIdx.getOpt (Online.capTau p.degCap tauRaw)).isSome &&
                (p.degDMax == 0 || decide ((Online.capTau p.degCap tauRaw).a0 ≤ p.degDMax))) = true
            · have hok' : ((tauAllIdx.getOpt (Online.capTau p.degCap tauRaw)).isSome &&
                  (p.degDMax == 0 || decide ((toKBVKey (Online.capTau p.degCap tauRaw)).a0 ≤ p.degDMax))) = true := hok
              simp only [hok', ↓reduceIte, Option.some.injEq] at hfx; subst hfx
              refine ⟨(Online.capTau p.degCap tauRaw, tv, bv, rv),
                List.mem_filterMap.mpr ⟨(tauRaw, tv, bv, rv), hmem, ?_⟩, rfl⟩
              simp only [htag, hlt, hok, Bool.false_eq_true, ↓reduceIte]
            · have hokF : ((tauAllIdx.getOpt (Online.capTau p.degCap tauRaw)).isSome &&
                  (p.degDMax == 0 || decide ((toKBVKey (Online.capTau p.degCap tauRaw)).a0 ≤ p.degDMax))) = false :=
                Bool.eq_false_iff.mpr hok
              simp only [hokF, Bool.false_eq_true, ↓reduceIte] at hfx; cases hfx
    intro it hit
    obtain ⟨nkIt, hnkMem, rfl⟩ := hitems it hit
    obtain ⟨ti, pt, htiNK, hptNK, hle⟩ := hall nkIt hnkMem
    obtain ⟨htiKB, htiLt, htauEq⟩ := hgetTau nkIt.1 ti htiNK
    have hrow : condCRowOf env (toKBVKey nkIt.1, nkIt.2.1, nkIt.2.2.1, nkIt.2.2.2) =
        some ⟨ti, nkIt.2.1, nkIt.2.2.1, nkIt.2.2.2⟩ := by
      unfold condCRowOf; dsimp only [Bind.bind]
      rw [htiKB, Option.bind_some, hpMap, hptNK]; rfl
    rw [hrow]
    unfold DiskCovering.N30.Lower.Energy.FlowDuality.checkK4CondC baseCertOfEnv
    dsimp only
    rw [hpTauSz, hXsz, hYsz, hZsz, hpTauGet ti htiLt, htauEq, hpMap, hptNK, Option.getD_some,
        hXget ti htiLt, hYget ti htiLt, hZget ti htiLt,
        hden, hDd, hmu2Lo, hmu2Hi, hmu3Lo, hmu3Hi, ← upperPiRat_eq, ← evalN23Term_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨htiLt, htiLt⟩, htiLt⟩, htiLt⟩, ?_⟩
    exact sub_nonpos.mpr (by simpa only [Int.ofNat_eq_natCast] using hle)

private theorem enumerateIC_fv (p : Online.AutoParams) (fv kv : Nat) :
    ∀ x ∈ (Online.enumerateIC p fv kv).toList, x.fv = fv := by
  unfold Online.enumerateIC
  let P (arr : Array Online.ICRow) : Prop := ∀ x ∈ arr.toList, x.fv = fv
  refine list_foldl_inv P _ (fun out gIdx hout => ?_) (List.range _) #[] (fun _ h => by cases h)
  dsimp only
  by_cases h1 : ((Online.opCatalog p.d)[gIdx]!.ddd.size != fv) = true
  · simp only [h1, ↓reduceIte]; exact hout
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    generalize (Array.ofFn fun i : Fin p.d => 2 * (Online.opCatalog p.d)[gIdx]!.bVec.getD i.val 0 + (Online.opCatalog p.d)[gIdx]!.jVec.getD i.val 0) = baseV
    generalize (Array.ofFn fun i : Fin p.d => p.degDMin - baseV.getD i.val 0) = minT
    by_cases h2 : ((decide (p.degDMax > 0) && (List.range p.d).any fun i => decide (baseV.getD i 0 > p.degDMax)) || decide (kv < minT.foldl (· + ·) 0)) = true
    · simp only [h2, ↓reduceIte]; exact hout
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      refine list_foldl_inv
        (fun (st : Online.FastSet (Array Nat) × Array Online.ICRow) => P st.2)
        _ (fun ⟨seen, acc⟩ delta hst => ?_) _ _ hout
      dsimp only at hst ⊢
      generalize (Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + delta.getD i.val 0) = tVec
      generalize (Array.ofFn fun i : Fin p.d => tVec.getD i.val 0 + baseV.getD i.val 0) = mRaw
      by_cases h3 : (!((p.degDMax == 0 || mRaw.all (· ≤ p.degDMax)) &&
          (decide (p.maxD4 < 0) || decide (Int.ofNat (mRaw.foldl (fun c m => if m == 4 then c + 1 else c) 0) ≤ p.maxD4)) &&
          (p.twoD4AdjGe8 == 0 || decide (mRaw.foldl (fun c m => if m == 4 then c + 1 else c) 0 < 2) ||
            IntStream.allIdx p.d fun i =>
              if mRaw.getD i 0 ≥ 8 then ((Online.opCatalog p.d)[gIdx]!.adj.getD i #[]).any fun j => mRaw.getD j 0 == 4 else true))) = true
      · simp only [h3, ↓reduceIte]; exact hst
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        generalize Online.canonAutVec (Online.opCatalog p.d)[gIdx]!.auts tVec = canon
        by_cases h4 : seen.map.contains canon = true
        · simp only [h4, ↓reduceIte]; exact hst
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : (p.exclCore.any fun e => e.size == 1 + p.d && e.getD 0 999 == gIdx && e.extract 1 e.size == canon) = true
          · simp only [h5, ↓reduceIte]; exact hst
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            intro r hr
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hr
            rcases hr with hold | rfl
            · exact hst r hold
            · rfl

/-- Phase 3 (`intCore`): NK's integer deep-core loop implies
`checkOnlineIntCore env = true`. -/
private theorem nk_intCore_loop_to_kb
    {p : Online.AutoParams}
    {c : Online.SliceCtx}
    {dm : Online.DonorMaps}
    {hMap : Online.FastMap Online.FKey}
    {tauAllIdx : Online.FastMap Online.VKey}
    {env : SliceEnv}
    (hp : env.p = toKBAutoParams p)
    (hd : env.c.d = c.d) (hK : env.c.K = c.K) (hkOff : env.c.kOff = c.kOff)
    (hfLo : env.c.fLo = c.fLo) (hfHi : env.c.fHi = c.fHi)
    (hden : env.c.den = c.den) (hdCore : env.c.dCore = c.dCore)
    (hmTau : env.c.mTau = c.mTau) (hmAlpha : env.c.mAlpha = c.mAlpha)
    (hmu2Lo : env.c.mu2Lo = c.mu2Lo) (hmu2Hi : env.c.mu2Hi = c.mu2Hi)
    (hmu3Lo : env.c.mu3Lo = c.mu3Lo) (hmu3Hi : env.c.mu3Hi = c.mu3Hi)
    (hfLe : c.fLo ≤ c.fHi)
    (hdCoreSz : env.c.useIc = true → c.fHi - c.fLo + 1 ≤ c.dCore.size)
    (hpMap : ∀ v, env.dm.pMap.getOpt (toKBVKey v) = dm.pMap.getOpt v)
    (hgetTau : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti →
      env.getTauAllI (toKBVKey t) = some ti ∧ ti < env.tauAll.size ∧
      env.tauAll.getD ti default = toKBVKey t)
    (hFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v →
      ∃ idx < env.faceBounds.size, env.faceSlotOpt (toKBFKey fk) = some (idx, v) ∧ env.faceBounds.getD idx 0 = v)
    (hPad : ∀ fk v, fk.tag = Online.tPAD → hMap.getOpt fk = some v →
      ∃ idx, env.padSlotOpt (toKBFKey fk) = some (idx, v))
    (hpTauSz : env.certPTau.size = env.tauAll.size)
    (hpTauGet : ∀ i < env.tauAll.size, env.certPTau.getD i 0 = (env.dm.pMap.getOpt (env.tauAll.getD i default)).getD 0)
    (hXsz : env.certX.size = env.tauAll.size) (hXget : ∀ i < env.tauAll.size, env.certX.getD i 0 = c.X.getD i 0)
    (hYsz : env.certY.size = env.tauAll.size) (hYget : ∀ i < env.tauAll.size, env.certY.getD i 0 = c.Y.getD i 0)
    (hguard : env.c.useIc = true →
      ∃ st0 st1 : Online.OnlineStats,
      let kMax := (Int.ofNat c.K - c.kOff).toNat
      let kVals := if p.icLe == 1 then (List.range (kMax + 1)).toArray else #[kMax]
      forIn (m := Except String) [0:c.fHi - c.fLo + 1] st0 (fun df stA => do
        let fv := c.fLo + df
        let dc := c.dCore.getD df 0
        let stB ← forIn (m := Except String) kVals stA (fun kv stB => do
          let rows := Online.enumerateIC p fv kv
          let stC ← forIn (m := Except String) rows stB (fun r stC => do
            let some fSum := Online.sumFArr hMap r.dddFs | throw "ic_f"
            let lhs ← forIn (m := Except String) [0:c.d] fSum (fun i lhs => do
              let tau := r.taus[i]!
              let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "ic_ti"
              let some pt := dm.pMap.getOpt tau | throw "ic_pt"
              let tv := r.tVec[i]!
              let bv := r.bVec[i]!
              let n23 := VoronoiK4.evalN23Term c.mu2Lo c.mu2Hi c.mu3Lo c.mu3Hi tv bv
              pure (.yield (lhs + VoronoiK2.upperPiRat (-2 * pt) c.den +
                Int.ofNat tv * c.X.getD ti 0 + 2 * Int.ofNat bv * c.Y.getD ti 0 + n23)))
            if c.mTau then
              let _ ← forIn (m := Except String) [0:c.mAlpha.size] () (fun ai _ => do
                if Online.mAlphaAdmissible p.degCap ai r then
                  if lhs + c.mAlpha.getD ai 0 > dc then throw "ic_mtau"
                pure (.yield ()))
              pure (.yield { stC with nCoreRows := stC.nCoreRows + 1 })
            else if lhs > dc then throw "ic_fail"
            else pure (.yield { stC with nCoreRows := stC.nCoreRows + 1 }))
          pure (.yield stC))
        pure (.yield stB)) = Except.ok st1) :
    checkOnlineIntCore env = true := by
  have hdefV : toKBVKey default = default := rfl
  unfold checkOnlineIntCore streamAllOpt intCoreItems
  by_cases hu : env.c.useIc = true
  · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
    obtain ⟨st0, st1, hloop⟩ := hguard hu
    have hrows := (forIn_range_except_forall (I := fun _ => True)
      (Q := fun df =>
        let fv := c.fLo + df; let dc := c.dCore.getD df 0
        let kMax := (Int.ofNat c.K - c.kOff).toNat
        let kVals := if p.icLe == 1 then (List.range (kMax + 1)).toArray else #[kMax]
        ∀ kv ∈ kVals.toList, ∀ r ∈ (Online.enumerateIC p fv kv).toList,
          ∃ fSum lhs,
            Online.sumFArr hMap r.dddFs = some fSum ∧
            forIn (m := Except String) [0:c.d] fSum (fun i lhs => do
              let tau := r.taus[i]!
              let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "ic_ti"
              let some pt := dm.pMap.getOpt tau | throw "ic_pt"
              let tv := r.tVec[i]!
              let bv := r.bVec[i]!
              let n23 := VoronoiK4.evalN23Term c.mu2Lo c.mu2Hi c.mu3Lo c.mu3Hi tv bv
              pure (.yield (lhs + VoronoiK2.upperPiRat (-2 * pt) c.den +
                Int.ofNat tv * c.X.getD ti 0 + 2 * Int.ofNat bv * c.Y.getD ti 0 + n23))) = Except.ok lhs ∧
            (if c.mTau then
               ∀ ai < c.mAlpha.size, Online.mAlphaAdmissible p.degCap ai r = true →
                 lhs + c.mAlpha.getD ai 0 ≤ dc
             else lhs ≤ dc))
      trivial
      (fun df _ _ _ _ => by
        dsimp only [Bind.bind, Except.bind]
        cases h1 : forIn (m := Except String)
            (if p.icLe == 1 then (List.range ((Int.ofNat c.K - c.kOff).toNat + 1)).toArray
             else #[(Int.ofNat c.K - c.kOff).toNat]) _ _ with
        | error _ => trivial
        | ok _ =>
          refine ⟨trivial, ?_⟩
          exact (forIn_array_except_forall (I := fun _ => True)
            (Q := fun kv => ∀ r ∈ (Online.enumerateIC p (c.fLo + df) kv).toList, _)
            trivial
            (fun kv _ _ _ => by
              cases h2 : forIn (m := Except String) (Online.enumerateIC p (c.fLo + df) kv) _ _ with
              | error _ => trivial
              | ok _ =>
                refine ⟨trivial, ?_⟩
                exact (forIn_array_except_forall (I := fun _ => True)
                  (Q := fun r => _) trivial
                  (fun r _ _ _ => by
                    cases hf : Online.sumFArr hMap r.dddFs with
                    | none => trivial
                    | some fSum =>
                      dsimp only [Bind.bind, Except.bind]
                      cases hlhs : forIn (m := Except String) [0:c.d] fSum _ with
                      | error _ => trivial
                      | ok lhs =>
                        by_cases hmt : c.mTau = true
                        · simp only [hmt, ↓reduceIte]
                          cases hma : forIn (m := Except String) [0:c.mAlpha.size] () _ with
                          | error _ => trivial
                          | ok _ =>
                            refine ⟨trivial, fSum, lhs, rfl, hlhs, ?_⟩
                            have ha := (forIn_range_except_forall (I := fun _ => True)
                              (Q := fun ai => Online.mAlphaAdmissible p.degCap ai r = true →
                                lhs + c.mAlpha.getD ai 0 ≤ c.dCore.getD df 0) trivial
                              (fun ai _ _ _ _ => by
                                by_cases hadm : Online.mAlphaAdmissible p.degCap ai r = true
                                · simp only [hadm, ↓reduceIte]
                                  by_cases hgt : lhs + c.mAlpha.getD ai 0 > c.dCore.getD df 0
                                  · simp only [hgt, ↓reduceIte]; trivial
                                  · simp only [hgt, ↓reduceIte]; exact ⟨trivial, fun _ => by omega⟩
                                · simp only [hadm, Bool.false_eq_true, ↓reduceIte]
                                  exact ⟨trivial, fun h => False.elim h⟩) hma).2
                            exact fun ai hai => ha ai (Nat.zero_le _) hai
                        · simp only [hmt, Bool.false_eq_true, ↓reduceIte]
                          by_cases hgt : lhs > c.dCore.getD df 0
                          · simp only [hgt, ↓reduceIte]; trivial
                          · simp only [hgt, ↓reduceIte]; exact ⟨trivial, fSum, lhs, rfl, hlhs, by omega⟩) h2).2) h1).2)
      hloop).2
    intro rKB hrKB
    rw [hfLo, hfHi, hK, hkOff, hp] at hrKB
    obtain ⟨df, hdf, hr1⟩ := List.mem_flatMap.mp hrKB
    rw [List.mem_range] at hdf
    obtain ⟨kv, hkv, hr2⟩ := List.mem_flatMap.mp hr1
    rw [enumerateIC_eq, Array.toList_map, List.mem_map] at hr2
    obtain ⟨r, hrMem, rfl⟩ := hr2
    have hkvArr : kv ∈ (if p.icLe == 1 then (List.range ((Int.ofNat c.K - c.kOff).toNat + 1)).toArray else #[(Int.ofNat c.K - c.kOff).toNat]).toList := by
      dsimp only [toKBAutoParams] at hkv
      by_cases hic : (p.icLe == 1) = true <;> simpa [hic] using hkv
    obtain ⟨fSum, lhs, hfSum, hlhs, hineq⟩ := hrows df (Nat.zero_le _) hdf kv hkvArr r hrMem
    have hnoPad : ∀ f ∈ r.dddFs.toList, f.tag ≠ Online.tPAD :=
      enumerateIC_no_pad p (c.fLo + df) kv r hrMem
    obtain ⟨fIdxs, pIdxs, hresF, hnpF⟩ :=
      sumFArr_to_resolveFaceList
        (fun fk v hne hg => let ⟨idx, _, hsl, _⟩ := hFace fk v hne hg; ⟨idx, hsl⟩)
        hPad hfSum
    have hpNil : pIdxs = [] := hnpF hnoPad
    subst hpNil
    have hdddMapM : ∀ (fks : List Online.FKey) (fI : List Nat) (tot : Int),
        (∀ f ∈ fks, f.tag ≠ Online.tPAD) →
        resolveFaceList env (fks.map toKBFKey) = some (fI, [], tot) →
        (fks.map toKBFKey).mapM (fun fk => (env.faceSlotOpt fk).bind fun a => some a.1) = some fI ∧
        DiskCovering.N30.Lower.Energy.FlowDuality.sumBoundIdxs env.faceBounds fI = some tot := by
      intro fks; induction fks with
      | nil =>
        intro fI tot _ h
        simp only [List.map_nil, resolveFaceList, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
      | cons fk rest ih =>
        intro fI tot hnp h
        have hne : fk.tag ≠ Online.tPAD := hnp fk (List.mem_cons_self ..)
        simp only [List.map_cons, resolveFaceList] at h
        cases hrec : resolveFaceList env (rest.map toKBFKey) with
        | none => rw [hrec] at h; cases h
        | some res =>
          rcases res with ⟨fs', ps', tot'⟩
          rw [hrec] at h; dsimp only [Bind.bind, Option.bind] at h
          have htag : ((toKBFKey fk).tag == tPAD) = false := beq_false_of_ne hne
          rw [htag] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hslot : env.faceSlotOpt (toKBFKey fk) with
          | none => rw [hslot] at h; cases h
          | some iv =>
            rcases iv with ⟨idx, v⟩
            rw [hslot] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            obtain ⟨hm, hs⟩ := ih fs' tot' (fun f hf => hnp f (List.mem_cons_of_mem _ hf)) hrec
            have hbd : idx < env.faceBounds.size ∧ env.faceBounds.getD idx 0 = v := by
              unfold SliceEnv.faceSlotOpt at hslot
              cases hg : env.faceIdxMap.getOpt (toKBFKey fk) with
              | none => rw [hg] at hslot; cases hslot
              | some rv =>
                rw [hg] at hslot; dsimp only [Bind.bind, Option.bind] at hslot
                by_cases hok : (decide (0 ≤ rv) && decide (rv.toNat < env.faceBounds.size)) = true
                · simp only [hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hslot
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
                  exact ⟨hslot.1 ▸ hok.2, hslot.1 ▸ hslot.2⟩
                · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hslot; cases hslot
            refine ⟨?_, ?_⟩
            · simp only [List.map_cons, List.mapM_cons, hslot, Bind.bind, Option.bind_some]
              rw [hm]; rfl
            · unfold DiskCovering.N30.Lower.Energy.FlowDuality.sumBoundIdxs
              have hnotLe : ¬ env.faceBounds.size ≤ idx := by omega
              simp only [hnotLe, ↓reduceIte, hs, hbd.2]
    have hresF' : resolveFaceList env (r.dddFs.toList.map toKBFKey) = some (fIdxs, [], fSum) := by
      simpa [Array.toList_map] using hresF
    obtain ⟨hdddM, hsumF⟩ := hdddMapM r.dddFs.toList fIdxs fSum hnoPad hresF'
    have hdddArrM : (toKBICRow r).dddFs.mapM (fun fk => (env.faceSlotOpt fk).bind fun a => some a.1) =
        some fIdxs.toArray := by
      rw [Array.mapM_eq_mapM_toList]
      have h1 : (toKBICRow r).dddFs.toList = r.dddFs.toList.map toKBFKey := by
        dsimp only [toKBICRow]; exact Array.toList_map
      rw [h1, hdddM]; rfl
    have hrangeD : List.range' ([0:c.d] : Std.Legacy.Range).start ([0:c.d] : Std.Legacy.Range).size
        ([0:c.d] : Std.Legacy.Range).step = List.range c.d := by
      simp [Std.Legacy.Range.size, List.range'_eq_map_range]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', hrangeD] at hlhs
    let deepFn (i : Nat) : Option DiskCovering.N30.Lower.Energy.FlowDuality.K4DeepSpec := do
      let tau := (toKBICRow r).taus.getD i default
      let ti ← env.getTauAllI tau
      let _ ← env.dm.pMap.getOpt tau
      some (⟨ti, (toKBICRow r).tVec.getD i 0, (toKBICRow r).bVec.getD i 0⟩ : DiskCovering.N30.Lower.Energy.FlowDuality.K4DeepSpec)
    have hdeep : ∀ (l : List Nat) (acc out : Int),
        (forIn (m := Except String) l acc fun i lhs => do
          let tau := r.taus[i]!
          let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "ic_ti"
          let some pt := dm.pMap.getOpt tau | throw "ic_pt"
          let tv := r.tVec[i]!
          let bv := r.bVec[i]!
          let n23 := VoronoiK4.evalN23Term c.mu2Lo c.mu2Hi c.mu3Lo c.mu3Hi tv bv
          pure (.yield (lhs + VoronoiK2.upperPiRat (-2 * pt) c.den +
            Int.ofNat tv * c.X.getD ti 0 + 2 * Int.ofNat bv * c.Y.getD ti 0 + n23))) = Except.ok out →
        ∃ ds : List DiskCovering.N30.Lower.Energy.FlowDuality.K4DeepSpec,
          l.mapM deepFn = some ds ∧
          DiskCovering.N30.Lower.Energy.FlowDuality.evalK4DeepSpecs (baseCertOfEnv env #[]) ds = some (out - acc) := by
      intro l; induction l with
      | nil =>
        intro acc out h
        change Except.ok acc = Except.ok out at h
        cases h; exact ⟨[], rfl, by simp [DiskCovering.N30.Lower.Energy.FlowDuality.evalK4DeepSpecs]⟩
      | cons i rest ih =>
        intro acc out h
        rw [List.forIn_cons] at h
        dsimp only [Bind.bind, Except.bind] at h
        cases hti : (tauAllIdx.getOpt r.taus[i]!).map Int.toNat with
        | none => rw [hti] at h; cases h
        | some ti =>
          rw [hti] at h; dsimp only at h
          cases hpt : dm.pMap.getOpt r.taus[i]! with
          | none => rw [hpt] at h; cases h
          | some pt =>
            rw [hpt] at h; dsimp only [Pure.pure, Except.pure] at h
            obtain ⟨htiKB, htiLt, htauEq⟩ := hgetTau r.taus[i]! ti hti
            obtain ⟨dsRest, hdsM, hevalRest⟩ := ih _ out h
            have htauI : (toKBICRow r).taus.getD i default = toKBVKey r.taus[i]! := by
              dsimp only [toKBICRow]; rw [array_getD_eq_getBang, array_getBang_map toKBVKey hdefV]
            have htvI : (toKBICRow r).tVec.getD i 0 = r.tVec[i]! := array_getD_eq_getBang r.tVec i
            have hbvI : (toKBICRow r).bVec.getD i 0 = r.bVec[i]! := array_getD_eq_getBang r.bVec i
            have hdeepI : deepFn i = some ⟨ti, r.tVec[i]!, r.bVec[i]!⟩ := by
              dsimp only [deepFn, Bind.bind]
              rw [htauI, htiKB, Option.bind_some, hpMap, hpt, Option.bind_some, htvI, hbvI]
            refine ⟨⟨ti, r.tVec[i]!, r.bVec[i]!⟩ :: dsRest, ?_, ?_⟩
            · simp only [List.mapM_cons, hdeepI, hdsM, Bind.bind, Option.bind_some]; rfl
            · unfold DiskCovering.N30.Lower.Energy.FlowDuality.evalK4DeepSpecs
              have hnotLe : (decide ((baseCertOfEnv env #[]).pTau.size ≤ ti) ||
                  decide ((baseCertOfEnv env #[]).X.size ≤ ti) ||
                  decide ((baseCertOfEnv env #[]).Y.size ≤ ti)) = false := by
                dsimp only [baseCertOfEnv]
                simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, hpTauSz, hXsz, hYsz]; omega
              simp only [hnotLe, Bool.false_eq_true, ↓reduceIte, hevalRest]
              dsimp only [baseCertOfEnv]
              rw [hpTauGet ti htiLt, htauEq, hpMap, hpt, Option.getD_some,
                  hXget ti htiLt, hYget ti htiLt, hden, hmu2Lo, hmu2Hi, hmu3Lo, hmu3Hi,
                  ← upperPiRat_eq, ← evalN23Term_eq]
              congr 1
              rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
              omega
    obtain ⟨dsList, hdsM, hevalD⟩ := hdeep (List.range c.d) fSum lhs hlhs
    have hdsArrM : (List.range env.c.d).toArray.mapM deepFn = some dsList.toArray := by
      rw [Array.mapM_eq_mapM_toList, hd]
      have h1 : (List.range c.d).toArray.toList = List.range c.d := rfl
      rw [h1, hdsM]; rfl
    have hrow : intCoreRowOf env (toKBICRow r) =
        some (DiskCovering.N30.Lower.Energy.FlowDuality.K4IntCoreRow.mk r.fv (toKBICRow r).toIntCoreTuple fIdxs.toArray dsList.toArray
          (if env.c.mTau then ((List.range env.c.mAlpha.size).filter fun ai => mAlphaAdmissible env.p.degCap ai (toKBICRow r)).toArray else #[])) := by
      unfold intCoreRowOf
      change Option.bind ((toKBICRow r).dddFs.mapM (fun fk => (env.faceSlotOpt fk).bind fun a => some a.1))
        (fun dddIdxs => Option.bind ((List.range env.c.d).toArray.mapM deepFn) (fun deepSpecs => _)) = _
      rw [hdddArrM, Option.bind_some, hdsArrM]; rfl
    rw [hrow]; dsimp only
    have hrfv : r.fv = c.fLo + df := enumerateIC_fv p (c.fLo + df) kv r hrMem
    unfold DiskCovering.N30.Lower.Energy.FlowDuality.checkK4IntCoreRow
    have h1 : fIdxs.toArray.toList = fIdxs := rfl
    have h2 : dsList.toArray.toList = dsList := rfl
    have hfb : (baseCertOfEnv env #[]).faceBounds = env.faceBounds := rfl
    rw [hfb, h1, h2, hsumF, hevalD]
    dsimp only [baseCertOfEnv]
    simp only [hfLo, hfHi, hrfv, hdCore, hmTau, hmAlpha, hp]
    have hdiff : c.fLo + df - c.fLo = df := by omega
    have hdcLt : df < c.dCore.size := by have := hdCoreSz hu; omega
    simp only [hdiff, show c.fLo ≤ c.fLo + df by omega, show c.fLo + df ≤ c.fHi by omega,
      hdcLt, decide_true, Bool.true_and, show fSum + (lhs - fSum) = lhs by omega]
    by_cases hmt : c.mTau = true
    · simp only [hmt, ↓reduceIte] at hineq ⊢
      change (List.filter (fun ai => mAlphaAdmissible (toKBAutoParams p).degCap ai (toKBICRow r)) (List.range c.mAlpha.size)).all _ = true
      rw [List.all_eq_true]
      intro ai hai
      obtain ⟨hai1, hai2⟩ := List.mem_filter.mp hai
      rw [List.mem_range] at hai1
      dsimp only [toKBAutoParams] at hai2
      rw [mAlphaAdmissible_eq] at hai2
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hai1, by have := hineq ai hai1 hai2; omega⟩
    · simp only [hmt, Bool.false_eq_true, ↓reduceIte] at hineq ⊢
      simp only [decide_eq_true_eq]; omega
  · simp [hu]

/-- Phase 5 (`A1` relaxation): NK's 6-nested `A1` `forIn` loop produces the exact same
`pi1` array as `streamRelaxA1` on `a1Items env` and `a1EdgeOf env`. -/
private theorem nk_a1Loop_to_kb
    {p : Online.AutoParams}
    {c : Online.SliceCtx}
    {dm : Online.DonorMaps}
    {hMap : Online.FastMap Online.FKey}
    {cMap : Online.FastMap Online.BSpec}
    {tauAllIdx : Online.FastMap Online.VKey}
    {qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat)}
    {tauBnd activeTaus : Array Online.VKey}
    {sigs : Array Online.DPState}
    {gbs : Array Nat} {isD1Prune : Bool}
    {pi0 : Array Int} {env : SliceEnv}
    (hp : env.p = toKBAutoParams p)
    (hpr : env.isD1Prune = isD1Prune)
    (ha : env.c.a = c.a) (he1 : env.c.e1 = c.e1) (he2 : env.c.e2 = c.e2)
    (hden : env.c.den = c.den) (hA : env.c.A = c.A) (hBp : env.c.Bp = c.Bp)
    (hLeaf : env.c.Leaf = c.Leaf) (hM : env.c.M = c.M) (hMe2 : env.c.Me2 = c.Me2)
    (hgThr : env.c.gThr = c.gThr) (hlamG : env.c.lamG = c.lamG)
    (hmTau : env.c.mTau = c.mTau) (hmAlpha : env.c.mAlpha = c.mAlpha)
    (huseN3 : env.c.useN3 = c.useN3)
    (hnPB : env.c.nPB = c.nPB) (hnPB_def : c.nPB = if c.useN3 then 2 else 1)
    (hnQ : env.c.nQ = c.nQ) (hnQ_def : env.c.nQ = env.keptQBs.size * env.c.nP)
    (hnP : env.c.nP = c.nP) (hpairs : env.c.pairs = c.pairs)
    (hpairs_def : c.pairs = Online.getPairs c.e1 c.e2 c.a)
    (hnP_def : c.nP = c.pairs.size)
    (hhalf : env.c.halfNeg = c.halfNeg) (hneg : env.c.negInf = c.negInf)
    (hneg_def : c.negInf = c.halfNeg * 2)
    (hpi0 : env.pi0 = pi0)
    (hsigs : env.sigs = sigs.map toKBDPState)
    (hgbs : env.gbs = gbs)
    (htauBnd : env.tauBnd = tauBnd.map toKBVKey)
    (hact : ∀ t, isActiveTau env.p env.activeTaus (toKBVKey t) =
      if !isD1Prune then true else activeTaus.any (· == t))
    (hpMap : ∀ v, env.dm.pMap.getOpt (toKBVKey v) = dm.pMap.getOpt v)
    (hgetTau : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti →
      env.getTauAllI (toKBVKey t) = some ti)
    (hgetQB : ∀ s t gb qb, (qbMap.getOpt (s, t, gb)).map Int.toNat = some qb →
      env.getQB (toKBDPState s) (toKBVKey t) gb = some qb ∧ qb < env.keptQBs.size)
    (hFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v →
      ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hPad : ∀ fk v, fk.tag = Online.tPAD → hMap.getOpt fk = some v →
      ∃ idx, env.padSlotOpt (toKBFKey fk) = some (idx, v))
    (hBnd : ∀ sp v, cMap.getOpt sp = some v →
      ∃ idx, env.bndSlotOpt (toKBBSpec sp) = some (idx, v))
    {st0 st1 : Online.OnlineStats} {pi1Out : Array Int}
    (hok : forIn (m := Except String) sigs (st0, Array.replicate (c.nPB * c.nQ) c.negInf) (fun s stA => do
      if isD1Prune && s.xb != 0 then pure (.yield stA)
      else if p.reg == 0 && (if p.a == 1 then s.xb < 1 else s.g < 1) then pure (.yield stA)
      else
        let sv := if c.a == 1 then s.sv else s.svStd
        let some psv := dm.pMap.getOpt sv | throw "a1_psv"
        let svPi := VoronoiK2.upperPiRat (-2 * psv) c.den
        let stB ← forIn (m := Except String) gbs stA (fun gbP stB => do
          if c.a == 1 && s.isLp && gbP == 3 then pure (.yield stB)
          else
            let stC ← forIn (m := Except String) gbs stB (fun gbN stC => do
              if c.a == 1 && s.isLp && gbN == 3 then pure (.yield stC)
              else
                let (fsBase, bsAll, pats, gCnt, lfCnt) :=
                  if c.a == 1 then
                    let (fs, bsL, padOpt, bsR) := Online.sooFanLp s gbP gbN
                    match padOpt with
                    | some bp => (fs, (bsL.push bp) ++ bsR, Online.expandLpPats bsL.size bsR.size c.e1 c.e2, 1 + s.gL + s.gR, 1)
                    | none => (fs, bsL, Online.expandNormPats bsL.size c.e1 c.e2 1, s.g, 0)
                  else
                    let eL := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_L) s.g (Online.oSharedStd gbP s.gbStd)
                    let eR := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_R) s.g (Online.oSharedStd s.gbStd gbN)
                    let (fs, bs) := Online.sooFanStd s.svStd s gbP gbN eL eR (Online.soKeyStd Online.tSO_in s.g)
                    (fs, bs, Online.expandNormPats bs.size c.e1 c.e2 0, s.g, 0)
                let gBonus := if c.gThr > 0 && gCnt ≥ c.gThr then c.lamG else 0
                let stD ← forIn (m := Except String) pats stC (fun pat stD => do
                  let some fSum := Online.sumFArrOO hMap p.ooCutSep 0 fsBase bsAll pat | throw "a1_f"
                  let some bSum := Online.sumBPat cMap p.ooCutSep bsAll pat | throw "a1_b"
                  let pLi := Online.pairIdxOf c.pairs pat.pL
                  let pRi := Online.pairIdxOf c.pairs pat.pR
                  let stE ← forIn (m := Except String) tauBnd stD (fun tau stE => do
                    if !(if !isD1Prune then true else activeTaus.any (· == tau)) then pure (.yield stE)
                    else
                      let some _ := (tauAllIdx.getOpt tau).map Int.toNat | throw "a1_ti"
                      let some q1b := (qbMap.getOpt (s, tau, gbP)).map Int.toNat | throw "a1_q1"
                      let some q2b := (qbMap.getOpt (s, tau, gbN)).map Int.toNat | throw "a1_q2"
                      let mCost :=
                        if c.mTau && pat.nc1 == 1 then
                          c.mAlpha.getD (Online.mAlphaIndex p tau (if s.xb == 0 then 1 else 0)) 0
                        else Int.ofNat pat.nc1 * c.M
                      let w := svPi + fSum + bSum + gBonus -
                        (c.A + Int.ofNat gCnt * c.Bp + Int.ofNat lfCnt * c.Leaf + mCost + Int.ofNat pat.nc2 * c.Me2)
                      let q1 := q1b * c.nP + pLi
                      let q2 := q2b * c.nP + pRi
                      let stF ← forIn (m := Except String) [0:c.nPB] stE (fun pb stF => do
                        let nv := pi0.getD (pb * c.nQ + q1) 0 + w
                        if nv ≤ c.halfNeg then throw "a1_underflow"
                        let idx1 := pb * c.nQ + q2
                        let cur := stF.2.getD idx1 c.negInf
                        if cur ≤ c.halfNeg || cur < nv then
                          pure (.yield ({ stF.1 with nEdges := stF.1.nEdges + 1 }, stF.2.set! idx1 nv))
                        else
                          pure (.yield ({ stF.1 with nEdges := stF.1.nEdges + 1 }, stF.2)))
                      pure (.yield stF))
                  pure (.yield stE))
                pure (.yield stD))
            pure (.yield stC))
        pure (.yield stB)) = Except.ok (st1, pi1Out)) :
    streamRelaxA1 env.nL env.c.halfNeg env.pi0 (a1Items env)
      (a1EdgeOf env) (Array.replicate env.nL env.c.negInf) = some pi1Out := by
  have hfanEq : ∀ (s : Online.DPState) (gbP gbN : Nat),
      a1FanOf env (toKBDPState s) gbP gbN =
        let r := if c.a == 1 then
            let (fs, bsL, padOpt, bsR) := Online.sooFanLp s gbP gbN
            match padOpt with
            | some bp => (fs, (bsL.push bp) ++ bsR, Online.expandLpPats bsL.size bsR.size c.e1 c.e2, 1 + s.gL + s.gR, 1)
            | none => (fs, bsL, Online.expandNormPats bsL.size c.e1 c.e2 1, s.g, 0)
          else
            let eL := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_L) s.g (Online.oSharedStd gbP s.gbStd)
            let eR := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_R) s.g (Online.oSharedStd s.gbStd gbN)
            let (fs, bs) := Online.sooFanStd s.svStd s gbP gbN eL eR (Online.soKeyStd Online.tSO_in s.g)
            (fs, bs, Online.expandNormPats bs.size c.e1 c.e2 0, s.g, 0)
        (r.1.map toKBFKey, r.2.1.map toKBBBase, r.2.2.1.map toKBCutPat, r.2.2.2.1, r.2.2.2.2) := by
    intro s gbP gbN
    unfold a1FanOf
    rw [ha, he1, he2]
    by_cases ha1 : (c.a == 1) = true
    · simp only [ha1, ↓reduceIte, sooFanLp_eq]
      cases hlp : (Online.sooFanLp s gbP gbN).2.2.1 with
      | none =>
        simp only [Option.map_none, expandNormPats_eq, Array.size_map]; rfl
      | some bp =>
        simp only [Option.map_some, expandLpPats_eq, Array.size_map, Array.map_append, Array.map_push]; rfl
    · simp only [ha1, Bool.false_eq_true, ↓reduceIte, dpState_svStd_eq, dpState_gbStd_eq, oSharedStd_eq]
      have heL : soKeyStd (if (toKBDPState s).g == 0 then tSO_ss else tSO_L) (toKBDPState s).g
          (toKBVKey (Online.oSharedStd gbP s.gbStd)) =
          toKBEKey (Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_L) s.g (Online.oSharedStd gbP s.gbStd)) := by
        dsimp only [toKBDPState]; by_cases hg : (s.g == 0) = true <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] <;> rfl
      have heR : soKeyStd (if (toKBDPState s).g == 0 then tSO_ss else tSO_R) (toKBDPState s).g
          (toKBVKey (Online.oSharedStd s.gbStd gbN)) =
          toKBEKey (Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_R) s.g (Online.oSharedStd s.gbStd gbN)) := by
        dsimp only [toKBDPState]; by_cases hg : (s.g == 0) = true <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] <;> rfl
      rw [heL, heR, sooFanStd_eq s.svStd s gbP gbN _ _
        (Online.soKeyStd Online.tSO_in s.g)
        (soKeyStd tSO_in (toKBDPState s).g)
        (fun v => soKeyStd_eq _ _ v)]
      simp only [expandNormPats_eq, Array.size_map]; rfl
  have hrelApp : ∀ (l1 l2 : List (Bool × DPState × Nat × Nat × CutPat × VKey))
      (a0 a1 a2 : Array Int),
      streamRelaxA1 env.nL env.c.halfNeg env.pi0 l1 (a1EdgeOf env) a0 = some a1 →
      streamRelaxA1 env.nL env.c.halfNeg env.pi0 l2 (a1EdgeOf env) a1 = some a2 →
      streamRelaxA1 env.nL env.c.halfNeg env.pi0 (l1 ++ l2) (a1EdgeOf env) a0 = some a2 := by
    intro l1 l2 a0 a1 a2 h1 h2
    unfold streamRelaxA1 at h1 h2 ⊢
    rw [List.foldlM_append, h1]; exact h2
  have hnLEq : env.nL = c.nPB * c.nQ := by unfold SliceEnv.nL; rw [hnPB, hnQ]
  have hpbStep : ∀ (s : Online.DPState) (gbP gbN : Nat)
      (fsBase : Array Online.FKey)
      (bsAll : Array Online.BBase)
      (pats : Array Online.CutPat)
      (gCnt lfCnt : Nat)
      (pat : Online.CutPat) (tau : Online.VKey)
      (psv fSum bSum : Int) (q1b q2b : Nat) (stE stF : Online.OnlineStats × Array Int),
      a1FanOf env (toKBDPState s) gbP gbN =
        (fsBase.map toKBFKey, bsAll.map toKBBBase, pats.map toKBCutPat, gCnt, lfCnt) →
      dm.pMap.getOpt (if c.a == 1 then s.sv else s.svStd) = some psv →
      Online.sumFArrOO hMap p.ooCutSep 0 fsBase bsAll pat = some fSum →
      Online.sumBPat cMap p.ooCutSep bsAll pat = some bSum →
      ((tauAllIdx.getOpt tau).map Int.toNat).isSome = true →
      (qbMap.getOpt (s, tau, gbP)).map Int.toNat = some q1b →
      (qbMap.getOpt (s, tau, gbN)).map Int.toNat = some q2b →
      (let gBonus := if c.gThr > 0 && gCnt ≥ c.gThr then c.lamG else 0
       let mCost :=
         if c.mTau && pat.nc1 == 1 then
           c.mAlpha.getD (Online.mAlphaIndex p tau (if s.xb == 0 then 1 else 0)) 0
         else Int.ofNat pat.nc1 * c.M
       let w := VoronoiK2.upperPiRat (-2 * psv) c.den + fSum + bSum + gBonus -
         (c.A + Int.ofNat gCnt * c.Bp + Int.ofNat lfCnt * c.Leaf + mCost + Int.ofNat pat.nc2 * c.Me2)
       let q1 := q1b * c.nP + Online.pairIdxOf c.pairs pat.pL
       let q2 := q2b * c.nP + Online.pairIdxOf c.pairs pat.pR
       forIn (m := Except String) [0:c.nPB] stE (fun pb st => do
         let nv := pi0.getD (pb * c.nQ + q1) 0 + w
         if nv ≤ c.halfNeg then throw "a1_underflow"
         let idx1 := pb * c.nQ + q2
         let cur := st.2.getD idx1 c.negInf
         if cur ≤ c.halfNeg || cur < nv then
           pure (.yield ({ st.1 with nEdges := st.1.nEdges + 1 }, st.2.set! idx1 nv))
         else
           pure (.yield ({ st.1 with nEdges := st.1.nEdges + 1 }, st.2))) = Except.ok stF) →
      streamRelaxA1 env.nL env.c.halfNeg env.pi0
        (env.pbList.map fun pb => (pb, toKBDPState s, gbP, gbN, toKBCutPat pat, toKBVKey tau))
        (a1EdgeOf env) stE.2 = some stF.2 := by
    intro s gbP gbN fsBase bsAll pats gCnt lfCnt pat tau psv fSum bSum q1b q2b stE stF
      hfan hpsv hfS hbS htiSome hq1 hq2 hforPB
    obtain ⟨ti, hti⟩ := Option.isSome_iff_exists.mp htiSome
    have htiKB := hgetTau tau ti hti
    obtain ⟨hq1KB, hq1Lt⟩ := hgetQB s tau gbP q1b hq1
    obtain ⟨hq2KB, hq2Lt⟩ := hgetQB s tau gbN q2b hq2
    obtain ⟨fIdxs, pIdxs, hresF, _⟩ := sumFArrOO_to_resolveFaceList hFace hPad hfS
    obtain ⟨bIdxs, hresB⟩ := sumBPat_to_resolveBndList hBnd hbS
    have hpLiLt : pairIdxOf env.c.pairs (toKBCutPat pat).pL < env.c.nP := by
      rw [hpairs, hpairs_def, hnP, hnP_def, hpairs_def, ← getPairs_eq]
      exact pairIdxOf_lt_of_getPairs c.e1 c.e2 c.a pat.pL
    have hpRiLt : pairIdxOf env.c.pairs (toKBCutPat pat).pR < env.c.nP := by
      rw [hpairs, hpairs_def, hnP, hnP_def, hpairs_def, ← getPairs_eq]
      exact pairIdxOf_lt_of_getPairs c.e1 c.e2 c.a pat.pR
    have hpLiEq : pairIdxOf env.c.pairs (toKBCutPat pat).pL =
        Online.pairIdxOf c.pairs pat.pL := by
      rw [hpairs, pairIdxOf_eq]; rfl
    have hpRiEq : pairIdxOf env.c.pairs (toKBCutPat pat).pR =
        Online.pairIdxOf c.pairs pat.pR := by
      rw [hpairs, pairIdxOf_eq]; rfl
    set gBonus := if c.gThr > 0 && gCnt ≥ c.gThr then c.lamG else 0
    set mCost :=
      if c.mTau && pat.nc1 == 1 then
        c.mAlpha.getD (Online.mAlphaIndex p tau (if s.xb == 0 then 1 else 0)) 0
      else Int.ofNat pat.nc1 * c.M
    set w := VoronoiK2.upperPiRat (-2 * psv) c.den + fSum + bSum + gBonus -
      (c.A + Int.ofNat gCnt * c.Bp + Int.ofNat lfCnt * c.Leaf + mCost + Int.ofNat pat.nc2 * c.Me2)
    set q1 := q1b * c.nP + Online.pairIdxOf c.pairs pat.pL
    set q2 := q2b * c.nP + Online.pairIdxOf c.pairs pat.pR
    have h1pb : ∀ (pbB : Bool) (pbN : Nat),
        pbN = (if env.c.useN3 && pbB then 1 else 0) →
        ∃ e : DiskCovering.N30.Lower.Energy.FlowDuality.K4TransEdge,
          a1EdgeOf env (pbB, toKBDPState s, gbP, gbN, toKBCutPat pat, toKBVKey tau) = some (e, w) ∧
          e.src = pbN * c.nQ + q1 ∧
          e.dst = env.nL + (pbN * c.nQ + q2) ∧
          e.src < env.nL ∧ pbN * c.nQ + q2 < env.nL := by
      intro pbB pbN hpbN
      unfold a1EdgeOf
      dsimp only [Bind.bind]
      have hsvEq : (if env.c.a == 1 then (toKBDPState s).sv else (toKBDPState s).svStd) =
          toKBVKey (if c.a == 1 then s.sv else s.svStd) := by
        rw [ha]; by_cases ha1 : (c.a == 1) = true <;> simp only [ha1, Bool.false_eq_true, ↓reduceIte, dpState_sv_eq, dpState_svStd_eq]
      rw [hsvEq, hpMap, hpsv, Option.bind_some, hfan]
      have hresF' : resolveFaceList env
          (applyFanCutPat env.p.ooCutSep 0 (fsBase.map toKBFKey) (bsAll.map toKBBBase) (toKBCutPat pat)).1 =
          some (fIdxs, pIdxs, fSum) := by
        rw [hp]; exact hresF
      have hresB' : resolveBndList env
          (applyFanCutPat env.p.ooCutSep 0 (fsBase.map toKBFKey) (bsAll.map toKBBBase) (toKBCutPat pat)).2 =
          some (bIdxs, bSum) := by
        rw [hp]; exact hresB
      rw [hresF', Option.bind_some, hresB', Option.bind_some, htiKB, Option.bind_some,
          hq1KB, Option.bind_some, hq2KB, Option.bind_some]
      let ai : Option Nat :=
        if env.c.mTau && (toKBCutPat pat).nc1 == 1 then
          some (mAlphaIndex env.p (toKBVKey tau) (if (toKBDPState s).xb == 0 then 1 else 0))
        else none
      let extra := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a1ExtraConst (baseCertOfEnv env #[]) gCnt lfCnt
        (toKBCutPat pat).nc1 (toKBCutPat pat).nc2 ai
      let eOut : DiskCovering.N30.Lower.Energy.FlowDuality.K4TransEdge := {
        src := env.stateIdx .l0 pbB q1b (pairIdxOf env.c.pairs (toKBCutPat pat).pL)
        dst := env.stateIdx .l1 pbB q2b (pairIdxOf env.c.pairs (toKBCutPat pat).pR)
        kind := .a1, faceIdxs := fIdxs.toArray, bndIdxs := bIdxs.toArray, padIdxs := pIdxs.toArray
        piAngleNum := -2 * psv, extraConst := extra, cXb0 := false, pbIn := false }
      refine ⟨eOut, ?_, ?_, ?_, ?_, ?_⟩
      · congr 2
        dsimp only [extra, ai]
        unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a1ExtraConst DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.mAlphaCost baseCertOfEnv
        dsimp only [toKBCutPat]
        rw [hden, ← upperPiRat_eq, hgThr, hlamG, hA, hBp, hLeaf, hM, hMe2, hmTau, hmAlpha, hp]
        have hidxEq : mAlphaIndex (toKBAutoParams p) (toKBVKey tau) (if (toKBDPState s).xb == 0 then 1 else 0) =
            Online.mAlphaIndex p tau (if s.xb == 0 then 1 else 0) := rfl
        dsimp only [w, gBonus, mCost]
        by_cases hg : (decide (0 < c.gThr) && decide (c.gThr ≤ gCnt)) = true
        · by_cases hmt : (c.mTau && pat.nc1 == 1) = true <;>
            simp only [hg, hmt, hidxEq, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast] <;> omega
        · have hgF : (decide (0 < c.gThr) && decide (c.gThr ≤ gCnt)) = false := Bool.eq_false_iff.mpr hg
          by_cases hmt : (c.mTau && pat.nc1 == 1) = true <;>
            simp only [hgF, hmt, hidxEq, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast] <;> omega
      · dsimp only [eOut, SliceEnv.stateIdx]; rw [← hpbN, hnQ, hnP, hpLiEq]
      · dsimp only [eOut, SliceEnv.stateIdx]; rw [← hpbN, hnQ, hnP, hpRiEq]
      · dsimp only [eOut, SliceEnv.stateIdx]
        exact env_baseIdx_lt (by rw [hnPB, hnPB_def, huseN3]) hnQ_def hq1Lt hpLiLt
      · rw [hpbN, ← hnQ]; dsimp only [q2]; rw [← hnP, ← hpRiEq]
        exact env_baseIdx_lt (by rw [hnPB, hnPB_def, huseN3]) hnQ_def hq2Lt hpRiLt
    have hitePull : ∀ (b : Bool) (st1 : Online.OnlineStats) (x y : Array Int),
        (if b = true then pure (.yield (st1, x)) else pure (.yield (st1, y))) =
        (pure (.yield (st1, if b = true then x else y)) : Except String (ForInStep (Online.OnlineStats × Array Int))) := by
      intro b _ _ _; cases b <;> rfl
    change (forIn (m := Except String) [0:c.nPB] stE fun pb st => do
        let nv := pi0.getD (pb * c.nQ + q1) 0 + w
        if nv ≤ c.halfNeg then throw "a1_underflow"
        let idx1 := pb * c.nQ + q2
        let cur := st.2.getD idx1 c.negInf
        if cur ≤ c.halfNeg || cur < nv then
          pure (.yield ({ st.1 with nEdges := st.1.nEdges + 1 }, st.2.set! idx1 nv))
        else
          pure (.yield ({ st.1 with nEdges := st.1.nEdges + 1 }, st.2))) = Except.ok stF at hforPB
    simp only [hitePull] at hforPB
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hforPB
    unfold streamRelaxA1 SliceEnv.pbList
    rw [huseN3]
    cases hu : c.useN3 with
    | false =>
      have hpb1 : c.nPB = 1 := by rw [hnPB_def, hu]; rfl
      have hr1 : List.range' ([0:c.nPB] : Std.Legacy.Range).start ([0:c.nPB] : Std.Legacy.Range).size
          ([0:c.nPB] : Std.Legacy.Range).step = [0] := by
        rw [hpb1]; decide
      rw [hr1, List.forIn_cons] at hforPB
      dsimp only [Bind.bind, Except.bind] at hforPB
      by_cases hle : pi0.getD (0 * c.nQ + q1) 0 + w ≤ c.halfNeg
      · simp only [hle, ↓reduceIte] at hforPB; cases hforPB
      · simp only [hle, ↓reduceIte] at hforPB
        change Except.ok _ = Except.ok stF at hforPB
        cases hforPB
        obtain ⟨e, he, hsrc, hdst, hsrcLt, hidx1Lt⟩ := h1pb false 0 (by simp [huseN3, hu])
        rw [hsrc] at hsrcLt
        have hgt : c.halfNeg < pi0.getD (0 * c.nQ + q1) 0 + w := by omega
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil,
          he, hsrc, hdst, Nat.add_sub_cancel_left, hpi0, hhalf, hsrcLt, hidx1Lt,
          decide_true, beq_self_eq_true, Bool.and_self, hgt, ← hneg_def, Bind.bind]
        rfl
    | true =>
      have hpb2 : c.nPB = 2 := by rw [hnPB_def, hu]; rfl
      have hr2 : List.range' ([0:c.nPB] : Std.Legacy.Range).start ([0:c.nPB] : Std.Legacy.Range).size
          ([0:c.nPB] : Std.Legacy.Range).step = [0, 1] := by
        rw [hpb2]; decide
      rw [hr2, List.forIn_cons] at hforPB
      dsimp only [Bind.bind, Except.bind] at hforPB
      by_cases hle0 : pi0.getD (0 * c.nQ + q1) 0 + w ≤ c.halfNeg
      · simp only [hle0, ↓reduceIte] at hforPB; cases hforPB
      · simp only [hle0, ↓reduceIte, Pure.pure, Except.pure] at hforPB
        rw [List.forIn_cons] at hforPB
        dsimp only [Bind.bind, Except.bind] at hforPB
        by_cases hle1 : pi0.getD (1 * c.nQ + q1) 0 + w ≤ c.halfNeg
        · simp only [hle1, ↓reduceIte] at hforPB; cases hforPB
        · simp only [hle1, ↓reduceIte] at hforPB
          change Except.ok _ = Except.ok stF at hforPB
          cases hforPB
          obtain ⟨e0, he0, hsrc0, hdst0, hsrc0Lt, hidx0Lt⟩ := h1pb false 0 (by simp [huseN3, hu])
          obtain ⟨e1, he1', hsrc1, hdst1, hsrc1Lt, hidx1Lt⟩ := h1pb true 1 (by simp [huseN3, hu])
          rw [hsrc0] at hsrc0Lt; rw [hsrc1] at hsrc1Lt
          have hgt0 : c.halfNeg < pi0.getD (0 * c.nQ + q1) 0 + w := by omega
          have hgt1 : c.halfNeg < pi0.getD (1 * c.nQ + q1) 0 + w := by omega
          simp only [↓reduceIte, List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil,
            he0, hsrc0, hdst0, Nat.add_sub_cancel_left, hpi0, hhalf, hsrc0Lt, hidx0Lt,
            decide_true, beq_self_eq_true, Bool.and_self, hgt0, Bind.bind,
            he1', hsrc1, hdst1, hsrc1Lt, hidx1Lt, hgt1, ← hneg_def]
          rfl
  rw [← Array.forIn_toList] at hok
  have hpi1Init : Array.replicate env.nL env.c.negInf = Array.replicate (c.nPB * c.nQ) c.negInf := by
    rw [hnLEq, hneg]
  rw [hpi1Init]
  have hForInOk : ∀ {α σ : Type} {xs : List α} {init out : σ}
      {f : α → σ → Except String (ForInStep σ)},
      forIn (m := Except String) xs init f = Except.ok out →
      ∀ (I : List α → σ → Prop), I [] init →
      (∀ pref a suf s, xs = pref ++ a :: suf → I pref s →
        match f a s with
        | Except.error _ => True
        | Except.ok (ForInStep.yield s') => I (pref ++ [a]) s'
        | Except.ok (ForInStep.done s') => I xs s') →
      I xs out := fun hok I h0 hs => forIn_list_except_ok I h0 hs hok
  have hmain := hForInOk hok
    (fun pref (st : Online.OnlineStats × Array Int) =>
      streamRelaxA1 env.nL env.c.halfNeg env.pi0
        ((pref.map toKBDPState).flatMap fun s =>
          if (env.isD1Prune && s.xb != 0) ||
             (env.p.reg == 0 && (if env.p.a == 1 then s.xb < 1 else s.g < 1)) then []
          else
            env.gbs.toList.flatMap fun gbP =>
              if env.c.a == 1 && s.isLp && gbP == 3 then []
              else
                env.gbs.toList.flatMap fun gbN =>
                  if env.c.a == 1 && s.isLp && gbN == 3 then []
                  else
                    let (_, _, pats, _, _) := a1FanOf env s gbP gbN
                    pats.toList.flatMap fun pat =>
                      (env.tauBnd.toList.filter (isActiveTau env.p env.activeTaus)).flatMap fun tau =>
                        env.pbList.map fun pb => (pb, s, gbP, gbN, pat, tau))
        (a1EdgeOf env) (Array.replicate (c.nPB * c.nQ) c.negInf) = some st.2)
    rfl
    (fun pref s _ stA _ hpref => by
      dsimp only [Bind.bind, Except.bind]
      have hskip1 : (env.isD1Prune && (toKBDPState s).xb != 0) = (isD1Prune && s.xb != 0) := by
        rw [hpr]; rfl
      have hskip2 : (env.p.reg == 0 && (if env.p.a == 1 then (toKBDPState s).xb < 1 else (toKBDPState s).g < 1)) =
          (p.reg == 0 && (if p.a == 1 then s.xb < 1 else s.g < 1)) := by
        rw [hp]; rfl
      by_cases h1 : (isD1Prune && s.xb != 0) = true
      · simp only [h1, ↓reduceIte, Pure.pure, Except.pure, List.map_append, List.map_cons, List.map_nil,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, hskip1, Bool.true_or, List.append_nil]
        exact hpref
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (p.reg == 0 && (if p.a == 1 then s.xb < 1 else s.g < 1)) = true
        · simp only [h2, ↓reduceIte, Pure.pure, Except.pure, List.map_append, List.map_cons, List.map_nil,
            List.flatMap_append, List.flatMap_cons, List.flatMap_nil, hskip1, hskip2, Bool.or_true, List.append_nil]
          exact hpref
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          cases hpsv : dm.pMap.getOpt (if c.a == 1 then s.sv else s.svStd) with
          | none => trivial
          | some psv =>
            dsimp only
            cases hgbP : forIn (m := Except String) gbs stA _ with
            | error _ => trivial
            | ok stB =>
              dsimp only [Pure.pure, Except.pure]
              rw [List.map_append, List.map_cons, List.map_nil, List.flatMap_append,
                  List.flatMap_cons, List.flatMap_nil, List.append_nil, hskip1, hskip2,
                  Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2]
              simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
              refine hrelApp _ _ _ stA.2 stB.2 hpref ?_
              rw [← Array.forIn_toList] at hgbP
              rw [hgbs]
              exact hForInOk hgbP
                (fun prefP st => streamRelaxA1 env.nL env.c.halfNeg env.pi0
                  (prefP.flatMap fun gbP =>
                    if env.c.a == 1 && (toKBDPState s).isLp && gbP == 3 then []
                    else gbs.toList.flatMap fun gbN =>
                      if env.c.a == 1 && (toKBDPState s).isLp && gbN == 3 then []
                      else
                        let (_, _, pats, _, _) := a1FanOf env (toKBDPState s) gbP gbN
                        pats.toList.flatMap fun pat =>
                          (env.tauBnd.toList.filter (isActiveTau env.p env.activeTaus)).flatMap fun tau =>
                            env.pbList.map fun pb => (pb, toKBDPState s, gbP, gbN, pat, tau))
                  (a1EdgeOf env) stA.2 = some st.2)
                rfl
                (fun prefP gbP _ st1 _ hp1 => by
                  dsimp only [Bind.bind, Except.bind]
                  have hskP : (env.c.a == 1 && (toKBDPState s).isLp && gbP == 3) = (c.a == 1 && s.isLp && gbP == 3) := by
                    rw [ha]; rfl
                  by_cases hP : (c.a == 1 && s.isLp && gbP == 3) = true
                  · simp only [hP, ↓reduceIte, Pure.pure, Except.pure, List.flatMap_append,
                      List.flatMap_cons, List.flatMap_nil, hskP, List.append_nil]; exact hp1
                  · simp only [hP, Bool.false_eq_true, ↓reduceIte]
                    cases hgbN : forIn (m := Except String) gbs st1 _ with
                    | error _ => trivial
                    | ok st2 =>
                      dsimp only [Pure.pure, Except.pure]
                      rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hskP, Bool.eq_false_iff.mpr hP]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      refine hrelApp _ _ _ st1.2 st2.2 hp1 ?_
                      rw [← Array.forIn_toList] at hgbN
                      exact hForInOk hgbN
                        (fun prefN st => streamRelaxA1 env.nL env.c.halfNeg env.pi0
                          (prefN.flatMap fun gbN =>
                            if env.c.a == 1 && (toKBDPState s).isLp && gbN == 3 then []
                            else
                              let (_, _, pats, _, _) := a1FanOf env (toKBDPState s) gbP gbN
                              pats.toList.flatMap fun pat =>
                                (env.tauBnd.toList.filter (isActiveTau env.p env.activeTaus)).flatMap fun tau =>
                                  env.pbList.map fun pb => (pb, toKBDPState s, gbP, gbN, pat, tau))
                          (a1EdgeOf env) st1.2 = some st.2)
                        rfl
                        (fun prefN gbN _ st2' _ hp2 => by
                          dsimp only [Bind.bind, Except.bind]
                          have hskN : (env.c.a == 1 && (toKBDPState s).isLp && gbN == 3) = (c.a == 1 && s.isLp && gbN == 3) := by
                            rw [ha]; rfl
                          by_cases hN : (c.a == 1 && s.isLp && gbN == 3) = true
                          · simp only [hN, ↓reduceIte, Pure.pure, Except.pure, List.flatMap_append,
                              List.flatMap_cons, List.flatMap_nil, hskN, List.append_nil]; exact hp2
                          · simp only [hN, Bool.false_eq_true, ↓reduceIte]
                            cases hpatL : forIn (m := Except String)
                                (_ : Array Online.CutPat) st2' _ with
                            | error _ => trivial
                            | ok st3 =>
                              dsimp only [Pure.pure, Except.pure]
                              rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hskN, Bool.eq_false_iff.mpr hN]
                              simp only [Bool.false_eq_true, ↓reduceIte]
                              refine hrelApp _ _ _ st2'.2 st3.2 hp2 ?_
                              rw [← Array.forIn_toList] at hpatL
                              rw [hfanEq s gbP gbN, Array.toList_map]
                              exact hForInOk hpatL
                                (fun prefPat st => streamRelaxA1 env.nL env.c.halfNeg env.pi0
                                  ((prefPat.map toKBCutPat).flatMap fun pat =>
                                    (env.tauBnd.toList.filter (isActiveTau env.p env.activeTaus)).flatMap fun tau =>
                                      env.pbList.map fun pb => (pb, toKBDPState s, gbP, gbN, pat, tau))
                                  (a1EdgeOf env) st2'.2 = some st.2)
                                rfl
                                (fun prefPat pat _ st3' _ hp3 => by
                                  cases hfS : Online.sumFArrOO hMap p.ooCutSep 0 _ _ pat with
                                  | none => trivial
                                  | some fSum =>
                                    cases hbS : Online.sumBPat cMap p.ooCutSep _ pat with
                                    | none => trivial
                                    | some bSum =>
                                      have hExY : ∀ {α : Type} {x : Except String α} {v : α},
                                          Except.bind x (fun a => pure (ForInStep.yield a)) =
                                          Except.ok (ForInStep.yield v) → x = Except.ok v := by
                                        intro _ x _ h; cases x with | error _ => cases h | ok _ => cases h; rfl
                                      have hExD : ∀ {α : Type} {x : Except String α} {v : α},
                                          Except.bind x (fun a => pure (ForInStep.yield a)) =
                                          Except.ok (ForInStep.done v) → False := by
                                        intro _ x _ h; cases x <;> cases h
                                      split
                                      · trivial
                                      · rename_i st4 htauM
                                        dsimp only at htauM
                                        have htauL := hExY htauM
                                        rw [List.map_append, List.map_cons, List.map_nil, List.flatMap_append,
                                            List.flatMap_cons, List.flatMap_nil, List.append_nil]
                                        refine hrelApp _ _ _ st3'.2 st4.2 hp3 ?_
                                        rw [← Array.forIn_toList] at htauL
                                        rw [htauBnd, Array.toList_map]
                                        exact hForInOk htauL
                                          (fun prefT st => streamRelaxA1 env.nL env.c.halfNeg env.pi0
                                            (((prefT.map toKBVKey).filter (isActiveTau env.p env.activeTaus)).flatMap fun tau =>
                                              env.pbList.map fun pb => (pb, toKBDPState s, gbP, gbN, toKBCutPat pat, tau))
                                            (a1EdgeOf env) st3'.2 = some st.2)
                                          rfl
                                          (fun prefT tau _ st4' _ hp4 => by
                                            by_cases hta : (if !isD1Prune then true else activeTaus.any (· == tau)) = true
                                            · simp only [hta, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                              cases hti : (tauAllIdx.getOpt tau).map Int.toNat with
                                              | none => trivial
                                              | some ti =>
                                                dsimp only
                                                cases hq1 : (qbMap.getOpt (s, tau, gbP)).map Int.toNat with
                                                | none => trivial
                                                | some q1b =>
                                                  dsimp only
                                                  cases hq2 : (qbMap.getOpt (s, tau, gbN)).map Int.toNat with
                                                  | none => trivial
                                                  | some q2b =>
                                                    dsimp only
                                                    cases hpbL : forIn (m := Except String) [0:c.nPB] st4' _ with
                                                    | error _ => trivial
                                                    | ok st5 =>
                                                      dsimp only [Pure.pure, Except.pure]
                                                      simp only [List.map_append, List.map_cons, List.map_nil,
                                                          List.filter_append, List.filter_cons, List.filter_nil,
                                                          hact tau, hta, ↓reduceIte, List.flatMap_append,
                                                          List.flatMap_cons, List.flatMap_nil, List.append_nil]
                                                      refine hrelApp _ _ _ st4'.2 st5.2 hp4 ?_
                                                      exact hpbStep s gbP gbN _ _ _ _ _ pat tau psv fSum bSum q1b q2b st4' st5
                                                        (hfanEq s gbP gbN) hpsv hfS hbS (by simp [hti]) hq1 hq2 hpbL
                                            · have htaF : (if !isD1Prune then true else activeTaus.any (· == tau)) = false :=
                                                Bool.eq_false_iff.mpr hta
                                              simp only [htaF, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                                                Pure.pure, Except.pure, List.map_append, List.map_cons, List.map_nil,
                                                List.filter_append, List.filter_cons, List.filter_nil, hact tau,
                                                List.append_nil]
                                              exact hp4)
                                      · rename_i hDone
                                        dsimp only at hDone
                                        exact False.elim (hExD hDone)))))
  unfold a1Items
  rw [hsigs, Array.toList_map]
  exact hmain

/-! ### Section 5B-2: Psi-Block, `A2`, `A3`, `A3_ear`, and `A3_ear2` Loop Bridges -/

private theorem nk_psiStage_tuple_to_kb
    {T O : Type} {p : Online.AutoParams} {c : Online.SliceCtx}
    {tauBnd : Array Online.VKey} {hMap : Online.FastMap Online.FKey}
    {getTauAllI : Online.VKey → Option Nat} {env : SliceEnv}
    (hp : env.p = toKBAutoParams p) (hCs : env.c.Cs = c.Cs) (hY : env.c.Y = c.Y)
    (htauBnd : env.tauBnd = tauBnd.map toKBVKey) (hnT : c.nT = tauBnd.size)
    (hgetTau : ∀ t, env.getTauAllI (toKBVKey t) = getTauAllI t)
    (hFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v →
      ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (s : Online.DPState) (tagL tagR : Nat) (bi : Nat)
    (proj : T → Array (Array (Nat × Nat × Int))) (other : T → O)
    (upd : T → Array (Array (Nat × Nat × Int)) → T)
    (hproj_upd : ∀ t a, proj (upd t a) = a) (hother_upd : ∀ t a, other (upd t a) = other t)
    (stA stB : T) (hbi : bi < (proj stA).size)
    (hok : forIn (m := Except String) [0:c.nT] stA (fun u stU => do
      let tL := tauBnd[u]!
      match getTauAllI tL with
      | some tiL =>
        let stU' ← forIn (m := Except String) [0:c.nT] stU (fun v stV => do
          let tR := tauBnd[v]!
          match getTauAllI tR with
          | some tiR =>
            match Online.getF hMap (Online.mkSDDFace p s tL tR tagL tagR) with
            | some hv =>
              let w := hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0
              pure (.yield (upd stV ((proj stV).set! bi ((proj stV)[bi]!.push (u, v, w)))))
            | _ => throw "psi_f"
          | _ => throw "psi_tiR")
        pure (.yield stU')
      | _ => throw "psi_tiL") = Except.ok stB) :
    other stB = other stA ∧ (proj stB).size = (proj stA).size ∧
    (∀ j, j ≠ bi → (proj stB)[j]! = (proj stA)[j]!) ∧
    (List.range env.tauBnd.size).foldlM (init := (proj stA)[bi]!) (fun acc1 u => do
      let tL := env.tauBnd.getD u default
      let tiL ← env.getTauAllI tL
      (List.range env.tauBnd.size).foldlM (init := acc1) fun acc2 v => do
        let tR := env.tauBnd.getD v default
        let tiR ← env.getTauAllI tR
        let hv ← (env.faceSlotOpt (mkSDDFace env.p (toKBDPState s) tL tR tagL tagR)).map Prod.snd
        some (acc2.push (u, v, hv - env.c.Cs - env.c.Y.getD tiL 0 - env.c.Y.getD tiR 0))) = some (proj stB)[bi]! := by
  have hdefV : toKBVKey default = default := rfl
  have hszB : env.tauBnd.size = c.nT := by rw [htauBnd, Array.size_map, hnT]
  have hrg : List.range' ([0:c.nT] : Std.Legacy.Range).start ([0:c.nT] : Std.Legacy.Range).size
      ([0:c.nT] : Std.Legacy.Range).step = List.range c.nT := by
    simp [Std.Legacy.Range.size, List.range'_eq_map_range]
  have htGet : ∀ k, env.tauBnd.getD k default = toKBVKey tauBnd[k]! := fun k => by
    rw [htauBnd, array_getD_eq_getBang, array_getBang_map toKBVKey hdefV]
  have hin : ∀ (l : List Nat) (u tiL : Nat) (x y : T), bi < (proj x).size →
      (forIn (m := Except String) l x fun v stV => do
        let tR := tauBnd[v]!
        match getTauAllI tR with
        | some tiR =>
          match Online.getF hMap (Online.mkSDDFace p s tauBnd[u]! tR tagL tagR) with
          | some hv =>
            let w := hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0
            pure (.yield (upd stV ((proj stV).set! bi ((proj stV)[bi]!.push (u, v, w)))))
          | _ => throw "psi_f"
        | _ => throw "psi_tiR") = Except.ok y →
      other y = other x ∧ (proj y).size = (proj x).size ∧ (∀ j, j ≠ bi → (proj y)[j]! = (proj x)[j]!) ∧
      l.foldlM (init := (proj x)[bi]!) (fun acc2 v => do
        let tR := env.tauBnd.getD v default
        let tiR ← env.getTauAllI tR
        let hv ← (env.faceSlotOpt (mkSDDFace env.p (toKBDPState s) (env.tauBnd.getD u default) tR tagL tagR)).map Prod.snd
        some (acc2.push (u, v, hv - env.c.Cs - env.c.Y.getD tiL 0 - env.c.Y.getD tiR 0))) = some (proj y)[bi]! := by
    intro l; induction l with
    | nil => intro _ _ x y _ h; change Except.ok x = Except.ok y at h; cases h; exact ⟨rfl, rfl, fun _ _ => rfl, rfl⟩
    | cons v rs ih =>
      intro u tiL x y hbi0 h; rw [List.forIn_cons] at h; dsimp only [Bind.bind, Except.bind, Online.getF] at h
      cases htiR : getTauAllI tauBnd[v]!; · simp only [htiR] at h; cases h
      rename_i tiR; simp only [htiR] at h
      cases hf : hMap.getOpt (Online.mkSDDFace p s tauBnd[u]! tauBnd[v]! tagL tagR); · simp only [hf] at h; cases h
      rename_i hv; simp only [hf, Pure.pure, Except.pure] at h
      have hnp : (Online.mkSDDFace p s tauBnd[u]! tauBnd[v]! tagL tagR).tag ≠ Online.tPAD := by
        unfold Online.mkSDDFace; split_ifs <;> (rw [nk_canonFKey_tag]; decide)
      obtain ⟨_, hslot⟩ := hFace _ hv hnp hf
      set w := hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0
      set x1 := upd x ((proj x).set! bi ((proj x)[bi]!.push (u, v, w)))
      have hpx1 : proj x1 = (proj x).set! bi ((proj x)[bi]!.push (u, v, w)) := hproj_upd _ _
      have hsz1 : (proj x1).size = (proj x).size := by rw [hpx1]; exact Array.size_setIfInBounds ..
      have hself : (proj x1)[bi]! = (proj x)[bi]!.push (u, v, hv - env.c.Cs - env.c.Y.getD tiL 0 - env.c.Y.getD tiR 0) := by
        rw [hpx1, ← array_getD_eq_getBang]; simp [Array.getD, hbi0, w, hCs, hY]
      obtain ⟨ho, hsz, hoth, hfl⟩ := ih u tiL x1 y (by omega) h
      rw [hother_upd] at ho; rw [hself] at hfl
      refine ⟨ho, by omega, fun j hj => ?_, ?_⟩
      · rw [hoth j hj, hpx1, ← array_getD_eq_getBang, ← array_getD_eq_getBang]
        dsimp only [Array.getD]; by_cases hjs : j < (proj x).size <;> simp [hjs, Ne.symm hj]
      · rw [List.foldlM_cons]; dsimp only [Bind.bind]
        have htiR' : env.getTauAllI (env.tauBnd.getD v default) = some tiR := by rw [htGet, hgetTau, htiR]
        have hf' : (env.faceSlotOpt (mkSDDFace env.p (toKBDPState s) (env.tauBnd.getD u default) (env.tauBnd.getD v default) tagL tagR)).map Prod.snd = some hv := by
          rw [htGet, htGet, hp, mkSDDFace_eq, hslot]; rfl
        rw [htiR', Option.bind_some, hf', Option.bind_some, Option.bind_some]; exact hfl
  have hout : ∀ (l : List Nat) (x y : T), bi < (proj x).size →
      (forIn (m := Except String) l x fun u stU => do
        let tL := tauBnd[u]!
        match getTauAllI tL with
        | some tiL =>
          let stU' ← forIn (m := Except String) [0:c.nT] stU fun v stV => do
            let tR := tauBnd[v]!
            match getTauAllI tR with
            | some tiR =>
              match Online.getF hMap (Online.mkSDDFace p s tL tR tagL tagR) with
              | some hv =>
                let w := hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0
                pure (.yield (upd stV ((proj stV).set! bi ((proj stV)[bi]!.push (u, v, w)))))
              | _ => throw "psi_f"
            | _ => throw "psi_tiR"
          pure (.yield stU')
        | _ => throw "psi_tiL") = Except.ok y →
      other y = other x ∧ (proj y).size = (proj x).size ∧ (∀ j, j ≠ bi → (proj y)[j]! = (proj x)[j]!) ∧
      l.foldlM (init := (proj x)[bi]!) (fun acc1 u => do
        let tL := env.tauBnd.getD u default
        let tiL ← env.getTauAllI tL
        (List.range c.nT).foldlM (init := acc1) fun acc2 v => do
          let tR := env.tauBnd.getD v default
          let tiR ← env.getTauAllI tR
          let hv ← (env.faceSlotOpt (mkSDDFace env.p (toKBDPState s) tL tR tagL tagR)).map Prod.snd
          some (acc2.push (u, v, hv - env.c.Cs - env.c.Y.getD tiL 0 - env.c.Y.getD tiR 0))) = some (proj y)[bi]! := by
    intro l; induction l with
    | nil => intro x y _ h; change Except.ok x = Except.ok y at h; cases h; exact ⟨rfl, rfl, fun _ _ => rfl, rfl⟩
    | cons u rs ih =>
      intro x y hbi0 h; rw [List.forIn_cons] at h; dsimp only [Bind.bind, Except.bind] at h
      cases htiL : getTauAllI tauBnd[u]!; · simp only [htiL] at h; cases h
      rename_i tiL; simp only [htiL] at h
      cases h2 : forIn (m := Except String) [0:c.nT] x (fun v stV =>
          match getTauAllI tauBnd[v]! with
          | some tiR => match Online.getF hMap (Online.mkSDDFace p s tauBnd[u]! tauBnd[v]! tagL tagR) with
            | some hv => pure (.yield (upd stV ((proj stV).set! bi ((proj stV)[bi]!.push (u, v, hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0)))))
            | _ => throw "psi_f"
          | _ => throw "psi_tiR"); · rw [h2] at h; cases h
      rename_i z; rw [h2] at h; dsimp only [Pure.pure, Except.pure] at h
      rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg] at h2
      obtain ⟨hoz, hszz, hothz, hflz⟩ := hin (List.range c.nT) u tiL x z hbi0 h2
      obtain ⟨hoy, hszy, hothy, hfly⟩ := ih z y (by omega) h
      refine ⟨by rw [hoy, hoz], by omega, fun j hj => by rw [hothy j hj, hothz j hj], ?_⟩
      have htiL' : env.getTauAllI (env.tauBnd.getD u default) = some tiL := by rw [htGet, hgetTau, htiL]
      rw [List.foldlM_cons]; dsimp only [Bind.bind] at hflz ⊢; rw [htiL', Option.bind_some, hflz]; exact hfly
  rw [hszB]; rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg] at hok
  exact hout (List.range c.nT) stA stB hbi hok

private theorem nk_psiLoops_to_kb
    {p : Online.AutoParams} {c : Online.SliceCtx}
    {tauBnd : Array Online.VKey} {hMap : Online.FastMap Online.FKey}
    {getTauAllI : Online.VKey → Option Nat}
    {sigs psiSigs : Array Online.DPState} {isD1Prune : Bool}
    {pot : VoronoiK4.K4PotSlice} {svKeys : Array Online.VKey}
    {skMap : Online.FastMap Online.VKey} {env : SliceEnv}
    (hp : env.p = toKBAutoParams p)
    (ha : env.c.a = c.a) (hCs : env.c.Cs = c.Cs) (hY : env.c.Y = c.Y)
    (hnT : env.c.nT = c.nT) (hhalf : env.c.halfNeg = c.halfNeg)
    (hnTBnd : c.nT = tauBnd.size)
    (htauBnd : env.tauBnd = tauBnd.map toKBVKey)
    (hsigs : env.sigs = sigs.map toKBDPState)
    (hpr : env.isD1Prune = isD1Prune)
    (hpsiSigs : psiSigs = if isD1Prune then #[] else sigs.filter (fun s => s.xb == 2))
    (hsvKeys : env.svKeys = svKeys.map toKBVKey)
    (hgetTau : ∀ t, env.getTauAllI (toKBVKey t) = getTauAllI t)
    (hFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v →
      ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hskBij : ∀ s ∈ psiSigs.toList,
      let sk := if c.a == 1 then s.sv else s.svStd
      ∃ bi < svKeys.size, skMap.getOpt sk = some (Int.ofNat bi) ∧ svKeys.getD bi default = sk)
    (hskInv : ∀ bi < svKeys.size, skMap.getOpt (svKeys.getD bi default) = some (Int.ofNat bi))
    {fe1 me1 le1 : Array (Array (Nat × Nat × Int))}
    {st0 st1 : Online.OnlineStats} {psiBlksOut : Array VoronoiK4.K4PsiBlock}
    (hloop1 : svKeys.size > 0 →
      forIn (m := Except String) psiSigs
        (Array.replicate svKeys.size #[], Array.replicate svKeys.size #[], Array.replicate svKeys.size #[])
        (fun s stArr => do
          let sk := if c.a == 1 then s.sv else s.svStd
          let bi := ((skMap.getOpt sk).getD 0).toNat
          let stArr' ← forIn (m := Except String)
            #[(0, Online.tSD_L, Online.tSD_M), (1, Online.tSD_M, Online.tSD_M), (2, Online.tSD_M, Online.tSD_R)]
            stArr (fun (stg, tagL, tagR) stM => do
              let stM' ← forIn (m := Except String) [0:c.nT] stM (fun u stU => do
                let tL := tauBnd[u]!
                let some tiL := getTauAllI tL | throw "psi_tiL"
                let stU' ← forIn (m := Except String) [0:c.nT] stU (fun v stV => do
                  let tR := tauBnd[v]!
                  let some tiR := getTauAllI tR | throw "psi_tiR"
                  let f := Online.mkSDDFace p s tL tR tagL tagR
                  let some hv := Online.getF hMap f | throw "psi_f"
                  let w := hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0
                  let stV' :=
                    if stg == 0 then (stV.1.set! bi (stV.1[bi]!.push (u, v, w)), stV.2.1, stV.2.2)
                    else if stg == 1 then (stV.1, stV.2.1.set! bi (stV.2.1[bi]!.push (u, v, w)), stV.2.2)
                    else (stV.1, stV.2.1, stV.2.2.set! bi (stV.2.2[bi]!.push (u, v, w)))
                  pure (.yield stV'))
                pure (.yield stU'))
              pure (.yield stM'))
          pure (.yield stArr')) = Except.ok (fe1, me1, le1))
    (hloop2 : svKeys.size > 0 →
      let gScale := VoronoiK4.gScaleOfBits pot.gBits
      let mStride := if c.nT > 1 then c.nT * (c.nT - 1) else 0
      forIn (m := Except String) [0:svKeys.size] (Array.emptyWithCapacity svKeys.size, st0)
        (fun bi stB => do
          let some blk := VoronoiK4.reconstructK4PsiBlock c.nT c.halfNeg pot.sent gScale pot.psiMnd
            (bi * mStride) fe1[bi]! me1[bi]! le1[bi]! | throw "psi_reconstruct"
          if !VoronoiK4.checkK4PsiBlock blk then throw "psi_check"
          pure (.yield (stB.1.push blk,
            { stB.2 with nPsiBlks := stB.2.nPsiBlks + 1, nPsiIneqs := stB.2.nPsiIneqs + me1[bi]!.size * c.nT }))) =
        Except.ok (psiBlksOut, st1))
    (hZero : svKeys.size = 0 → psiBlksOut = #[]) :
    let blks := psiBlksOut.map toFDPsiBlock
    blks.size = env.svKeys.size ∧
    blks.toList.all checkK4PsiBlock = true ∧
    (∀ bi < env.svKeys.size,
      let sk := env.svKeys.getD bi default
      let blk := blks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
      let psiSigsKB := if env.isD1Prune then #[] else env.sigs.filter (fun s => s.xb == 2)
      let getFaceVal (f : FKey) : Option Int := (env.faceSlotOpt f).map Prod.snd
      ∃ fe me le,
        buildPsiStageEdges env.p env.c env.tauBnd env.getTauAllI getFaceVal psiSigsKB sk tSD_L tSD_M = some fe ∧
        buildPsiStageEdges env.p env.c env.tauBnd env.getTauAllI getFaceVal psiSigsKB sk tSD_M tSD_M = some me ∧
        buildPsiStageEdges env.p env.c env.tauBnd env.getTauAllI getFaceVal psiSigsKB sk tSD_M tSD_R = some le ∧
        blk.firstEdges = fe ∧ blk.midEdges = me ∧ blk.lastEdges = le ∧
        blk.nT = env.c.nT ∧ blk.halfNeg = env.c.halfNeg) := by
  have hdefV : toKBVKey default = default := rfl
  have hszSV : env.svKeys.size = svKeys.size := by rw [hsvKeys, Array.size_map]
  by_cases hpos : svKeys.size > 0
  · have hl1 := hloop1 hpos
    have hl2 := hloop2 hpos
    have hpsiSigsKB : (if env.isD1Prune then #[] else env.sigs.filter (fun s => s.xb == 2)) =
        psiSigs.map toKBDPState := by
      rw [hpr, hsigs, hpsiSigs]
      cases isD1Prune
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Array.filter_map]; rfl
      · simp
    -- Step 1: track stage arrays along `psiSigs`
    let stageStep (s : DPState) (tagL tagR : Nat) (acc : Array (Nat × Nat × Int)) :
        Option (Array (Nat × Nat × Int)) :=
      (List.range env.tauBnd.size).foldlM (init := acc) fun acc1 u => do
        let tL := env.tauBnd.getD u default
        let tiL ← env.getTauAllI tL
        (List.range env.tauBnd.size).foldlM (init := acc1) fun acc2 v => do
          let tR := env.tauBnd.getD v default
          let tiR ← env.getTauAllI tR
          let f := mkSDDFace env.p s tL tR tagL tagR
          let hv ← (env.faceSlotOpt f).map Prod.snd
          let w := hv - env.c.Cs - env.c.Y.getD tiL 0 - env.c.Y.getD tiR 0
          some (acc2.push (u, v, w))
    have hbuildEq : ∀ (xs : List Online.DPState) (sk : Online.VKey) (tagL tagR : Nat),
        buildPsiStageEdges env.p env.c env.tauBnd env.getTauAllI
          (fun f => (env.faceSlotOpt f).map Prod.snd) (xs.map toKBDPState).toArray (toKBVKey sk) tagL tagR =
        ((xs.map toKBDPState).filter (fun s => (if env.c.a == 1 then s.sv else s.svStd) == toKBVKey sk)).foldlM
          (init := #[]) (fun acc s => stageStep s tagL tagR acc) := by
      intro xs sk tagL tagR
      unfold buildPsiStageEdges
      rw [← Array.foldlM_toList, Array.toList_filter]
    rw [← Array.forIn_toList] at hl1
    have hinv1 := forIn_list_except_ok
      (fun pref (st : Array (Array (Nat × Nat × Int)) × Array (Array (Nat × Nat × Int)) × Array (Array (Nat × Nat × Int))) =>
        st.1.size = svKeys.size ∧ st.2.1.size = svKeys.size ∧ st.2.2.size = svKeys.size ∧
        ∀ bi < svKeys.size,
          let sk := toKBVKey (svKeys.getD bi default)
          buildPsiStageEdges env.p env.c env.tauBnd env.getTauAllI
            (fun f => (env.faceSlotOpt f).map Prod.snd) (pref.map toKBDPState).toArray sk tSD_L tSD_M = some st.1[bi]! ∧
          buildPsiStageEdges env.p env.c env.tauBnd env.getTauAllI
            (fun f => (env.faceSlotOpt f).map Prod.snd) (pref.map toKBDPState).toArray sk tSD_M tSD_M = some st.2.1[bi]! ∧
          buildPsiStageEdges env.p env.c env.tauBnd env.getTauAllI
            (fun f => (env.faceSlotOpt f).map Prod.snd) (pref.map toKBDPState).toArray sk tSD_M tSD_R = some st.2.2[bi]!)
      (by
        refine ⟨by simp, by simp, by simp, fun bi hbi => ?_⟩
        have hrp : (Array.replicate svKeys.size (#[] : Array (Nat × Nat × Int)))[bi]! = #[] := by
          rw [← array_getD_eq_getBang, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hbi])]
          simp
        rw [hrp]; exact ⟨rfl, rfl, rfl⟩)
      (fun pref s suf stA hsplit ⟨hszF, hszM, hszL, hbiAll⟩ => by
        dsimp only [Bind.bind, Except.bind]
        have hsMem : s ∈ psiSigs.toList := by rw [hsplit]; simp
        obtain ⟨biS, hbiSLt, hskGet, hsvEq⟩ := hskBij s hsMem
        have hbiVal : ((skMap.getOpt (if c.a == 1 then s.sv else s.svStd)).getD 0).toNat = biS := by
          rw [hskGet]; rfl
        rw [← Array.forIn_toList,
          show (#[(0, Online.tSD_L, Online.tSD_M), (1, Online.tSD_M, Online.tSD_M), (2, Online.tSD_M, Online.tSD_R)] : Array (Nat × Nat × Nat)).toList =
            [(0, Online.tSD_L, Online.tSD_M), (1, Online.tSD_M, Online.tSD_M), (2, Online.tSD_M, Online.tSD_R)] from rfl,
          List.forIn_cons]
        dsimp only [Bind.bind, Except.bind]
        cases h0 : forIn (m := Except String) [0:c.nT] stA _ with
        | error _ => trivial
        | ok stM0 =>
          dsimp only [Pure.pure, Except.pure]
          rw [List.forIn_cons]; dsimp only [Bind.bind, Except.bind]
          cases h1 : forIn (m := Except String) [0:c.nT] stM0 _ with
          | error _ => trivial
          | ok stM1 =>
            dsimp only [Pure.pure, Except.pure]
            rw [List.forIn_cons]; dsimp only [Bind.bind, Except.bind]
            cases h2 : forIn (m := Except String) [0:c.nT] stM1 _ with
            | error _ => trivial
            | ok stM2 =>
              dsimp only [Pure.pure, Except.pure]
              rw [hbiVal] at h0 h1 h2
              obtain ⟨h0o, hszF', hothF, hstF⟩ := nk_psiStage_tuple_to_kb hp hCs hY htauBnd hnTBnd hgetTau hFace
                s Online.tSD_L Online.tSD_M biS (fun x => x.1) (fun x => (x.2.1, x.2.2)) (fun x a => (a, x.2.1, x.2.2))
                (fun _ _ => rfl) (fun _ _ => rfl) stA stM0 (by omega)
                (by simpa only [Bind.bind, Except.bind, beq_self_eq_true, ↓reduceIte] using h0)
              obtain ⟨h0m, h0l⟩ := Prod.mk.inj h0o
              obtain ⟨h1o, hszM', hothM, hstM⟩ := nk_psiStage_tuple_to_kb hp hCs hY htauBnd hnTBnd hgetTau hFace
                s Online.tSD_M Online.tSD_M biS (fun x => x.2.1) (fun x => (x.1, x.2.2)) (fun x a => (x.1, a, x.2.2))
                (fun _ _ => rfl) (fun _ _ => rfl) stM0 stM1 (by rw [h0m]; omega)
                (by simpa only [Bind.bind, Except.bind, Pure.pure, Except.pure, show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] using h1)
              obtain ⟨h1f, h1l⟩ := Prod.mk.inj h1o
              obtain ⟨h2o, hszL', hothL, hstL⟩ := nk_psiStage_tuple_to_kb hp hCs hY htauBnd hnTBnd hgetTau hFace
                s Online.tSD_M Online.tSD_R biS (fun x => x.2.2) (fun x => (x.1, x.2.1)) (fun x a => (x.1, x.2.1, a))
                (fun _ _ => rfl) (fun _ _ => rfl) stM1 stM2 (by rw [h1l, h0l]; omega)
                (by simpa only [Bind.bind, Except.bind, Pure.pure, Except.pure, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] using h2)
              obtain ⟨h2f, h2m⟩ := Prod.mk.inj h2o
              refine ⟨by rw [h2f, h1f, hszF', hszF], by rw [h2m, hszM', h0m, hszM], by rw [hszL', h1l, h0l, hszL], fun bi hbi => ?_⟩
              obtain ⟨hpF, hpM, hpL⟩ := hbiAll bi hbi
              rw [hbuildEq (pref ++ [s]), hbuildEq (pref ++ [s]), hbuildEq (pref ++ [s])]
              rw [hbuildEq pref] at hpF hpM hpL
              have hskS : (if env.c.a == 1 then (toKBDPState s).sv else (toKBDPState s).svStd) =
                  toKBVKey (if c.a == 1 then s.sv else s.svStd) := by
                rw [ha]; by_cases ha1 : (c.a == 1) = true <;> simp only [ha1, Bool.false_eq_true, ↓reduceIte, dpState_sv_eq, dpState_svStd_eq]
              by_cases hbiEq : bi = biS
              · subst hbiEq
                have heqB : ((if env.c.a == 1 then (toKBDPState s).sv else (toKBDPState s).svStd) == toKBVKey (svKeys.getD bi default)) = true := by
                  rw [hskS, hsvEq]; exact beq_self_eq_true _
                rw [h0m] at hstM; rw [h1l, h0l] at hstL
                rw [List.map_append, List.map_cons, List.map_nil, List.filter_append, List.filter_cons, List.filter_nil, heqB]
                simp only [↓reduceIte, List.foldlM_append, List.foldlM_cons, List.foldlM_nil]
                have hbf : ∀ {α : Type} (x : Option α), (x.bind fun a => some a) = x := fun x => by cases x <;> rfl
                refine ⟨?_, ?_, ?_⟩
                · simp only [hpF, Bind.bind, Pure.pure, Option.bind_some, h2f, h1f, hbf]; exact hstF
                · simp only [hpM, Bind.bind, Pure.pure, Option.bind_some, h2m, hbf]; exact hstM
                · simp only [hpL, Bind.bind, Pure.pure, Option.bind_some, hbf]; exact hstL
              · have hneB : ((if env.c.a == 1 then (toKBDPState s).sv else (toKBDPState s).svStd) == toKBVKey (svKeys.getD bi default)) = false := by
                  rw [hskS]
                  apply beq_false_of_ne
                  intro heq
                  have heqNK := toKBVKey_inj heq
                  have h1' := hskInv bi hbi
                  rw [← heqNK, hskGet] at h1'
                  simp only [Option.some.injEq] at h1'
                  exact hbiEq (Int.ofNat.inj h1').symm
                rw [List.map_append, List.map_cons, List.map_nil, List.filter_append, List.filter_cons, List.filter_nil, hneB]
                simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
                rw [h2f, h1f, hothF bi hbiEq, h2m, hothM bi hbiEq, h0m, hothL bi hbiEq, h1l, h0l]
                exact ⟨hpF, hpM, hpL⟩)
      hl1
    obtain ⟨_, _, _, hstages⟩ := hinv1
    -- Step 2: reconstruction + check loop over `[0:svKeys.size]`
    have hrg2 : List.range' ([0:svKeys.size] : Std.Legacy.Range).start ([0:svKeys.size] : Std.Legacy.Range).size
        ([0:svKeys.size] : Std.Legacy.Range).step = List.range svKeys.size := by
      simp [Std.Legacy.Range.size, List.range'_eq_map_range]
    dsimp only at hl2
    rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg2] at hl2
    have hinv2 := forIn_list_except_ok
      (fun pref (st : Array VoronoiK4.K4PsiBlock × Online.OnlineStats) =>
        st.1.size = pref.length ∧
        ∀ (k : Nat) (hk : k < pref.length),
          let bi := pref[k]'hk
          let blk := st.1.getD k default
          VoronoiK4.checkK4PsiBlock blk = true ∧
          blk.firstEdges = fe1[bi]! ∧ blk.midEdges = me1[bi]! ∧ blk.lastEdges = le1[bi]! ∧
          blk.nT = c.nT ∧ blk.halfNeg = c.halfNeg)
      ⟨by simp, fun _ hk => by simp at hk⟩
      (fun pref bi _ stB _ ⟨hsz, hall⟩ => by
        dsimp only [Bind.bind, Except.bind]
        cases hrec : VoronoiK4.reconstructK4PsiBlock c.nT c.halfNeg pot.sent (VoronoiK4.gScaleOfBits pot.gBits) pot.psiMnd
            (bi * (if c.nT > 1 then c.nT * (c.nT - 1) else 0)) fe1[bi]! me1[bi]! le1[bi]! with
        | none => trivial
        | some blk =>
          dsimp only
          by_cases hchk : VoronoiK4.checkK4PsiBlock blk = true
          · simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure]
            have hrecFields : blk.firstEdges = fe1[bi]! ∧ blk.midEdges = me1[bi]! ∧ blk.lastEdges = le1[bi]! ∧
                blk.nT = c.nT ∧ blk.halfNeg = c.halfNeg := by
              unfold VoronoiK4.reconstructK4PsiBlock at hrec
              dsimp only at hrec
              by_cases hgt1 : c.nT > 1
              · simp only [hgt1, ↓reduceIte] at hrec
                split at hrec
                · cases hrec
                · split at hrec
                  · cases hrec
                  · split at hrec
                    · cases hrec
                    · cases hrec; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
              · simp only [hgt1, ↓reduceIte] at hrec
                split at hrec
                · cases hrec
                · split at hrec
                  · cases hrec
                  · split at hrec
                    · cases hrec
                    · cases hrec; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            refine ⟨by simp [hsz], fun k hk => ?_⟩
            rw [List.length_append, List.length_singleton] at hk
            by_cases hlt : k < pref.length
            · have heqP : (pref ++ [bi])[k] = pref[k] := List.getElem_append_left hlt
              have heqA : (stB.1.push blk).getD k default = stB.1.getD k default := by
                simp [Array.getD, show k < stB.1.size by omega, show k < stB.1.size + 1 by omega, Array.getElem_push]
              rw [heqP, heqA]; exact hall k hlt
            · have hkEq : k = pref.length := by omega
              subst hkEq
              have heqP : (pref ++ [bi])[pref.length] = bi := by simp
              have heqA : (stB.1.push blk).getD pref.length default = blk := by
                simp [Array.getD, ← hsz]
              rw [heqP, heqA]; exact ⟨hchk, hrecFields⟩
          · have hchkF : VoronoiK4.checkK4PsiBlock blk = false := Bool.eq_false_iff.mpr hchk
            simp only [hchkF, Bool.not_false, ↓reduceIte]; trivial)
      hl2
    obtain ⟨hszOut, hallOut⟩ := hinv2
    dsimp only at hszOut
    rw [List.length_range] at hszOut
    refine ⟨by simp [hszOut, hszSV], ?_, fun bi hbi => ?_⟩
    · rw [Array.toList_map, List.all_map, List.all_eq_true]
      intro blk hblk
      obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hblk)
      have h1 := hallOut k (by simpa [hszOut] using hk)
      have hget : psiBlksOut.getD k default = psiBlksOut[k]'hk := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
      rw [hget] at h1
      dsimp only [Function.comp]
      rw [checkK4PsiBlock_eq]; exact h1.1
    · have hbi' : bi < svKeys.size := by omega
      have h1 := hallOut bi (by simpa using hbi')
      simp only [List.getElem_range] at h1
      have hst := hstages bi hbi'
      have hskEq : env.svKeys.getD bi default = toKBVKey (svKeys.getD bi default) := by
        rw [hsvKeys, array_getD_eq_getBang, array_getD_eq_getBang, array_getBang_map toKBVKey hdefV]
      have hblkEq : (psiBlksOut.map toFDPsiBlock).getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩ =
          toFDPsiBlock (psiBlksOut.getD bi default) := by
        rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by simp [hszOut, hbi']),
          Array.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some, Array.getElem_map]
      rw [hskEq, hblkEq, hpsiSigsKB]
      have htoArr : (psiSigs.toList.map toKBDPState).toArray = psiSigs.map toKBDPState := by
        rw [← Array.toList_map, Array.toArray_toList]
      rw [htoArr] at hst
      refine ⟨fe1[bi]!, me1[bi]!, le1[bi]!, hst.1, hst.2.1, hst.2.2, ?_, ?_, ?_, ?_, ?_⟩
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2.1
      · rw [hnT]; exact h1.2.2.2.2.1
      · rw [hhalf]; exact h1.2.2.2.2.2
  · have hsz0 : svKeys.size = 0 := by omega
    rw [hZero hsz0]
    refine ⟨by simp [hszSV, hsz0], by simp, fun bi hbi => by omega⟩

/-- Reusable 1-line extractor for `forIn [0:nPB]` throwing on `lhs > rhs` (A3 / A3_ear / A3_ear2). -/
private theorem forIn_pb_le {nPB : Nat} {lhs rhs : Nat → Int} {msg : String} {stA stB : Online.OnlineStats}
    (h : forIn (m := Except String) [0:nPB] stA (fun pb st => do
      if lhs pb > rhs pb then throw msg
      pure (.yield { st with nEdges := st.nEdges + 1 })) = Except.ok stB) :
    ∀ pb < nPB, lhs pb ≤ rhs pb := by
  have hall := (forIn_range_except_forall (I := fun _ => True) (Q := fun pb => lhs pb ≤ rhs pb) trivial
    (fun pb _ _ _ _ => by
      by_cases hgt : lhs pb > rhs pb
      · simp only [hgt, ↓reduceIte]; trivial
      · simp only [hgt, ↓reduceIte]; exact ⟨trivial, by omega⟩) h).2
  exact fun pb hpb => hall pb (Nat.zero_le _) hpb

/-- Reusable 1-line extractor for `forIn [0:nPB]` guarding `halfNeg < p1v` (A2). -/
private theorem forIn_pb_a2_le {nPB : Nat} {halfNeg : Int} {p1v addv rhs : Nat → Int} {msg : String}
    {stA stB : Online.OnlineStats}
    (h : forIn (m := Except String) [0:nPB] stA (fun pb st => do
      let v := p1v pb
      if halfNeg < v then
        if v + addv pb > rhs pb then throw msg
      pure (.yield { st with nEdges := st.nEdges + 1 })) = Except.ok stB) :
    ∀ pb < nPB, halfNeg < p1v pb → p1v pb + addv pb ≤ rhs pb := by
  have hall := (forIn_range_except_forall (I := fun _ => True)
    (Q := fun pb => halfNeg < p1v pb → p1v pb + addv pb ≤ rhs pb) trivial
    (fun pb _ _ _ _ => by
      by_cases hp : halfNeg < p1v pb
      · simp only [hp, ↓reduceIte]
        by_cases hgt : p1v pb + addv pb > rhs pb
        · simp only [hgt, ↓reduceIte]; trivial
        · simp only [hgt, ↓reduceIte]; exact ⟨trivial, fun _ => by omega⟩
      · simp only [hp, ↓reduceIte]; exact ⟨trivial, False.elim⟩) h).2
  exact fun pb hpb => hall pb (Nat.zero_le _) hpb

/-- Phase 6 (`A2` transitions: `xb = 0`, `xb = 1`, `xb = 2` Psi): NK's `A2` loop implies
all three `A2` `streamAllOpt` / `streamAllOptSkip` checks in `checkK4OnlineSliceEnv`. -/
private theorem nk_a2Loop_to_kb
    {p : Online.AutoParams} {c : Online.SliceCtx}
    {hMap : Online.FastMap Online.FKey}
    {tauAllIdx skToIdx : Online.FastMap Online.VKey}
    {qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat)}
    {tauBnd activeTaus : Array Online.VKey} {sigs : Array Online.DPState}
    {gbs : Array Nat} {isD1Prune : Bool}
    {pi1 pi2 : Array Int} {psiBlks : Array VoronoiK4.K4PsiBlock}
    {env : SliceEnv}
    (hp : env.p = toKBAutoParams p) (hpr : env.isD1Prune = isD1Prune)
    (ha : env.c.a = c.a) (hCs : env.c.Cs = c.Cs)
    (hmu2Lo : env.c.mu2Lo = c.mu2Lo) (hmu2Hi : env.c.mu2Hi = c.mu2Hi)
    (hmu3Lo : env.c.mu3Lo = c.mu3Lo) (hmu3Hi : env.c.mu3Hi = c.mu3Hi)
    (huseN3 : env.c.useN3 = c.useN3)
    (hnPB : env.c.nPB = c.nPB) (hnPB_def : c.nPB = if c.useN3 then 2 else 1)
    (hnQ : env.c.nQ = c.nQ) (hnQ_def : env.c.nQ = env.keptQBs.size * env.c.nP)
    (hnP : env.c.nP = c.nP) (hnT : env.c.nT = c.nT)
    (hhalf : env.c.halfNeg = c.halfNeg) (hneg : env.c.negInf = c.negInf)
    (hpi2 : env.pi2 = pi2) (hsigs : env.sigs = sigs.map toKBDPState)
    (hgbs : env.gbs = gbs) (htauBnd : env.tauBnd = tauBnd.map toKBVKey)
    (hpsiBlks : env.psiBlks = psiBlks.map toFDPsiBlock)
    (hpsiMeta : ∀ bi < env.psiBlks.size,
      (env.psiBlks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩).nT = env.c.nT ∧
      (env.psiBlks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩).halfNeg = env.c.halfNeg)
    (hact : ∀ t, isActiveTau env.p env.activeTaus (toKBVKey t) =
      if !isD1Prune then true else activeTaus.any (· == t))
    (hgetTau : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti → env.getTauAllI (toKBVKey t) = some ti)
    (hYget : ∀ i < env.tauAll.size, env.certY.getD i 0 = c.Y.getD i 0)
    (hgetTauLt : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti → ti < env.tauAll.size)
    (hgetQB : ∀ s t gb qb, (qbMap.getOpt (s, t, gb)).map Int.toNat = some qb →
      env.getQB (toKBDPState s) (toKBVKey t) gb = some qb ∧ qb < env.keptQBs.size)
    (hFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v →
      ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hskPsi : ∀ s ∈ sigs.toList, !isD1Prune = true → s.xb = 2 →
      let sk := if c.a == 1 then s.sv else s.svStd
      ∃ bi < psiBlks.size, skToIdx.getOpt sk = some (Int.ofNat bi) ∧ env.getSkIdx (toKBVKey sk) = some bi)
    {st0 st1 : Online.OnlineStats}
    (hok : forIn (m := Except String) sigs st0 (fun s stA => do
      if isD1Prune && s.xb != 0 then pure (.yield stA)
      else
        let cxb0 := s.xb == 0
        let n2Pen := if cxb0 then c.mu2Lo - c.mu2Hi else 0
        let stB ← forIn (m := Except String) gbs stA (fun gbN stB => do
          if c.a == 1 && s.isLp && gbN == 3 then pure (.yield stB)
          else if s.xb == 0 then
            let stC ← forIn (m := Except String) tauBnd stB (fun tau stC => do
              if !(if !isD1Prune then true else activeTaus.any (· == tau)) then pure (.yield stC)
              else
                let some _ := (tauAllIdx.getOpt tau).map Int.toNat | throw "a2_ti"
                let some qb := (qbMap.getOpt (s, tau, gbN)).map Int.toNat | throw "a2_q"
                let stD ← forIn (m := Except String) [0:c.nP] stC (fun pi stD => do
                  let q := qb * c.nP + pi
                  let stE ← forIn (m := Except String) [0:c.nPB] stD (fun pb stE => do
                    let p1v := pi1.getD (pb * c.nQ + q) c.negInf
                    if c.halfNeg < p1v then
                      let npb := if c.useN3 && cxb0 then 1 else 0
                      let n3Pen := if c.useN3 && pb == 1 && cxb0 then c.mu3Lo - c.mu3Hi else 0
                      if p1v + n2Pen + n3Pen > pi2.getD (npb * c.nQ + q) 0 then throw "a2_xb0"
                    pure (.yield { stE with nEdges := stE.nEdges + 1 }))
                  pure (.yield stE))
                pure (.yield stD))
            pure (.yield stC)
          else if s.xb == 1 then
            let stC ← forIn (m := Except String) tauBnd stB (fun tL stC => do
              let some tiL := (tauAllIdx.getOpt tL).map Int.toNat | throw "a2_tiL"
              let some q2b := (qbMap.getOpt (s, tL, gbN)).map Int.toNat | throw "a2_q2"
              let stD ← forIn (m := Except String) tauBnd stC (fun tR stD => do
                let some tiR := (tauAllIdx.getOpt tR).map Int.toNat | throw "a2_tiR"
                let some q3b := (qbMap.getOpt (s, tR, gbN)).map Int.toNat | throw "a2_q3"
                let some hv := Online.getF hMap (Online.mkSDDFace p s tL tR Online.tSD_L Online.tSD_R) | throw "a2_f"
                let w0 := hv - (c.Cs + c.Y.getD tiL 0 + c.Y.getD tiR 0)
                let stE ← forIn (m := Except String) [0:c.nP] stD (fun pi stE => do
                  let q2 := q2b * c.nP + pi; let q3 := q3b * c.nP + pi
                  let stF ← forIn (m := Except String) [0:c.nPB] stE (fun pb stF => do
                    let p1v := pi1.getD (pb * c.nQ + q2) c.negInf
                    if c.halfNeg < p1v then
                      if p1v + w0 > pi2.getD q3 0 then throw "a2_xb1"
                    pure (.yield { stF with nEdges := stF.nEdges + 1 }))
                  pure (.yield stF))
                pure (.yield stE))
              pure (.yield stD))
            pure (.yield stC)
          else
            let sk := if c.a == 1 then s.sv else s.svStd
            let bi := ((skToIdx.getOpt sk).getD 0).toNat
            let blk := psiBlks[bi]!
            let stC ← forIn (m := Except String) [0:c.nT] stB (fun u stC => do
              let some q2b := (qbMap.getOpt (s, tauBnd[u]!, gbN)).map Int.toNat | throw "a2p_q2"
              let stD ← forIn (m := Except String) [0:c.nT] stC (fun v stD => do
                let some q3b := (qbMap.getOpt (s, tauBnd[v]!, gbN)).map Int.toNat | throw "a2p_q3"
                let dv := VoronoiK4.matGet blk.matD u v c.halfNeg
                if dv ≤ c.halfNeg then pure (.yield stD)
                else
                  let stE ← forIn (m := Except String) [0:c.nP] stD (fun pi stE => do
                    let q2 := q2b * c.nP + pi; let q3 := q3b * c.nP + pi
                    let stF ← forIn (m := Except String) [0:c.nPB] stE (fun pb stF => do
                      let p1v := pi1.getD (pb * c.nQ + q2) c.negInf
                      if c.halfNeg < p1v then
                        if p1v + dv > pi2.getD q3 0 then throw "a2_xb2"
                      pure (.yield { stF with nEdges := stF.nEdges + 1 }))
                    pure (.yield stF))
                  pure (.yield stE))
              pure (.yield stD))
            pure (.yield stC))
        pure (.yield stB)) = Except.ok st1) :
    streamAllOpt (a2Xb0Items env) (a2Xb0EdgeOf env) (a2EdgeOk env pi1) = true ∧
    streamAllOpt (a2Xb1Items env) (a2Xb1EdgeOf env) (a2EdgeOk env pi1) = true ∧
    streamAllOptSkip (a2PsiItems env) (a2PsiEdgeOf env) (a2EdgeOk env pi1) = true := by
  have hdefV : toKBVKey default = default := rfl
  have hnPBEnv : env.c.nPB = if env.c.useN3 then 2 else 1 := by rw [hnPB, hnPB_def, huseN3]
  have hAllS := (forIn_array_except_forall (I := fun _ => True)
    (Q := fun s =>
      (isD1Prune && s.xb != 0) = false →
      ∀ gbN ∈ gbs.toList, (c.a == 1 && s.isLp && gbN == 3) = false →
        ((s.xb == 0) = true → ∀ tau ∈ tauBnd.toList,
          (if !isD1Prune then true else activeTaus.any (· == tau)) = true →
          ∃ ti qb, (tauAllIdx.getOpt tau).map Int.toNat = some ti ∧
            (qbMap.getOpt (s, tau, gbN)).map Int.toNat = some qb ∧
            ∀ pi < c.nP, ∀ pb < c.nPB,
              let q := qb * c.nP + pi; let p1v := pi1.getD (pb * c.nQ + q) c.negInf
              c.halfNeg < p1v →
                p1v + (c.mu2Lo - c.mu2Hi) + (if c.useN3 && pb == 1 then c.mu3Lo - c.mu3Hi else 0) ≤
                  pi2.getD ((if c.useN3 then 1 else 0) * c.nQ + q) 0) ∧
        ((s.xb == 1) = true → ∀ tL ∈ tauBnd.toList, ∃ tiL q2b,
          (tauAllIdx.getOpt tL).map Int.toNat = some tiL ∧ (qbMap.getOpt (s, tL, gbN)).map Int.toNat = some q2b ∧
          ∀ tR ∈ tauBnd.toList, ∃ tiR q3b hv,
            (tauAllIdx.getOpt tR).map Int.toNat = some tiR ∧ (qbMap.getOpt (s, tR, gbN)).map Int.toNat = some q3b ∧
            hMap.getOpt (Online.mkSDDFace p s tL tR Online.tSD_L Online.tSD_R) = some hv ∧
            ∀ pi < c.nP, ∀ pb < c.nPB,
              let p1v := pi1.getD (pb * c.nQ + (q2b * c.nP + pi)) c.negInf
              c.halfNeg < p1v → p1v + (hv - (c.Cs + c.Y.getD tiL 0 + c.Y.getD tiR 0)) ≤ pi2.getD (q3b * c.nP + pi) 0) ∧
        ((s.xb == 0) = false → (s.xb == 1) = false →
          let bi := ((skToIdx.getOpt (if c.a == 1 then s.sv else s.svStd)).getD 0).toNat
          let blk := psiBlks[bi]!
          ∀ u < c.nT, ∃ q2b, (qbMap.getOpt (s, tauBnd[u]!, gbN)).map Int.toNat = some q2b ∧
            ∀ v < c.nT, ∃ q3b, (qbMap.getOpt (s, tauBnd[v]!, gbN)).map Int.toNat = some q3b ∧
              let dv := VoronoiK4.matGet blk.matD u v c.halfNeg
              c.halfNeg < dv → ∀ pi < c.nP, ∀ pb < c.nPB,
                let p1v := pi1.getD (pb * c.nQ + (q2b * c.nP + pi)) c.negInf
                c.halfNeg < p1v → p1v + dv ≤ pi2.getD (q3b * c.nP + pi) 0))
    trivial
    (fun s _ _ _ => by
      dsimp only [Bind.bind, Except.bind]
      by_cases hsk : (isD1Prune && s.xb != 0) = true
      · simp only [hsk, ↓reduceIte, Pure.pure, Except.pure]; exact ⟨trivial, fun h => by cases h⟩
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
        cases hgb : forIn (m := Except String) gbs _ _ with
        | error _ => trivial
        | ok _ =>
          refine ⟨trivial, fun _ => ?_⟩
          exact (forIn_array_except_forall (I := fun _ => True) (Q := fun gbN => _) trivial
            (fun gbN _ _ _ => by
              by_cases hskG : (c.a == 1 && s.isLp && gbN == 3) = true
              · simp only [hskG, ↓reduceIte, Pure.pure, Except.pure]; exact ⟨trivial, fun h => by cases h⟩
              · simp only [hskG, Bool.false_eq_true, ↓reduceIte]
                by_cases h0 : (s.xb == 0) = true
                · simp only [h0, ↓reduceIte]
                  cases ht : forIn (m := Except String) tauBnd _ _ with
                  | error _ => trivial
                  | ok _ =>
                    refine ⟨trivial, fun _ => ⟨?_, fun h1 => by simp [beq_iff_eq] at h0 h1; omega, fun h0' => by cases h0'⟩⟩
                    intro _
                    exact (forIn_array_except_forall (I := fun _ => True)
                      (Q := fun tau => (if !isD1Prune then true else activeTaus.any (· == tau)) = true →
                        ∃ ti qb, (tauAllIdx.getOpt tau).map Int.toNat = some ti ∧
                          (qbMap.getOpt (s, tau, gbN)).map Int.toNat = some qb ∧
                          ∀ pi < c.nP, ∀ pb < c.nPB,
                            let q := qb * c.nP + pi; let p1v := pi1.getD (pb * c.nQ + q) c.negInf
                            c.halfNeg < p1v →
                              p1v + (c.mu2Lo - c.mu2Hi) + (if c.useN3 && pb == 1 then c.mu3Lo - c.mu3Hi else 0) ≤
                                pi2.getD ((if c.useN3 then 1 else 0) * c.nQ + q) 0)
                      trivial
                      (fun tau _ _ _ => by
                        by_cases hta : (if !isD1Prune then true else activeTaus.any (· == tau)) = true
                        · simp only [hta, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          cases hti : (tauAllIdx.getOpt tau).map Int.toNat with
                          | none => trivial
                          | some ti =>
                            cases hqb : (qbMap.getOpt (s, tau, gbN)).map Int.toNat with
                            | none => trivial
                            | some qb =>
                              dsimp only [Bind.bind, Except.bind]
                              cases hpi : forIn (m := Except String) [0:c.nP] _ _ with
                              | error _ => trivial
                              | ok _ =>
                                refine ⟨trivial, fun _ => ⟨ti, qb, rfl, rfl, fun pi hpiLt pb hpbLt hp1 => ?_⟩⟩
                                have hpiAll := (forIn_range_except_forall (I := fun _ => True)
                                  (Q := fun pi => ∀ pb < c.nPB,
                                    let q := qb * c.nP + pi; let p1v := pi1.getD (pb * c.nQ + q) c.negInf
                                    c.halfNeg < p1v → p1v + (c.mu2Lo - c.mu2Hi) + (if c.useN3 && pb == 1 then c.mu3Lo - c.mu3Hi else 0) ≤ pi2.getD ((if c.useN3 then 1 else 0) * c.nQ + q) 0)
                                  trivial
                                  (fun pi _ _ _ _ => by
                                    cases hpb : forIn (m := Except String) [0:c.nPB] _ _ with
                                    | error _ => trivial
                                    | ok _ =>
                                      refine ⟨trivial, fun pb hpbLt hp1' => ?_⟩
                                      have hpbAll := (forIn_range0_except_forall (I := fun _ => True)
                                        (Q := fun pb =>
                                          let p1v := pi1.getD (pb * c.nQ + (qb * c.nP + pi)) c.negInf
                                          c.halfNeg < p1v →
                                            p1v + (c.mu2Lo - c.mu2Hi) +
                                              (if c.useN3 && pb == 1 then c.mu3Lo - c.mu3Hi else 0) ≤
                                              pi2.getD ((if c.useN3 then 1 else 0) * c.nQ + (qb * c.nP + pi)) 0)
                                        trivial
                                        (fun pb _ _ _ => by
                                          by_cases hp1c : c.halfNeg < pi1.getD (pb * c.nQ + (qb * c.nP + pi)) c.negInf
                                          · simp only [hp1c, Bool.and_true, ↓reduceIte]
                                            by_cases hgt : pi1.getD (pb * c.nQ + (qb * c.nP + pi)) c.negInf + (c.mu2Lo - c.mu2Hi) +
                                                (if c.useN3 && pb == 1 then c.mu3Lo - c.mu3Hi else 0) >
                                                pi2.getD ((if c.useN3 then 1 else 0) * c.nQ + (qb * c.nP + pi)) 0
                                            · simp only [hgt, ↓reduceIte]; trivial
                                            · simp only [hgt, ↓reduceIte]; exact ⟨trivial, fun _ => by omega⟩
                                          · simp only [hp1c, ↓reduceIte]; exact ⟨trivial, fun h => by cases h⟩) hpb).2
                                      exact hpbAll pb hpbLt hp1') hpi).2
                                exact hpiAll pi (Nat.zero_le _) hpiLt pb hpbLt hp1
                        · simp only [Bool.eq_false_iff.mpr hta, Bool.not_false, ↓reduceIte, Pure.pure, Except.pure]
                          exact ⟨trivial, fun h => by cases h⟩) ht).2
                · simp only [h0, Bool.false_eq_true, ↓reduceIte]
                  by_cases h1 : (s.xb == 1) = true
                  · simp only [h1, ↓reduceIte]
                    cases htL : forIn (m := Except String) tauBnd _ _ with
                    | error _ => trivial
                    | ok _ =>
                      refine ⟨trivial, fun _ => ⟨False.elim, fun _ => ?_, fun _ h1' => by cases h1'⟩⟩
                      exact (forIn_array_except_forall (I := fun _ => True) (Q := fun tL => _) trivial
                        (fun tL _ _ _ => by
                          cases htiL : (tauAllIdx.getOpt tL).map Int.toNat with
                          | none => trivial
                          | some tiL =>
                            cases hq2 : (qbMap.getOpt (s, tL, gbN)).map Int.toNat with
                            | none => trivial
                            | some q2b =>
                              dsimp only
                              cases htR : forIn (m := Except String) tauBnd _ _ with
                              | error _ => trivial
                              | ok _ =>
                                refine ⟨trivial, tiL, q2b, rfl, rfl, ?_⟩
                                exact (forIn_array_except_forall (I := fun _ => True) (Q := fun tR => _) trivial
                                  (fun tR _ _ _ => by
                                    dsimp only [Bind.bind, Except.bind, Online.getF]
                                    cases htiR : (tauAllIdx.getOpt tR).map Int.toNat with
                                    | none => trivial
                                    | some tiR =>
                                      cases hq3 : (qbMap.getOpt (s, tR, gbN)).map Int.toNat with
                                      | none => trivial
                                      | some q3b =>
                                        cases hf : hMap.getOpt (Online.mkSDDFace p s tL tR Online.tSD_L Online.tSD_R) with
                                        | none => trivial
                                        | some hv =>
                                          dsimp only [Bind.bind, Except.bind]
                                          cases hpi : forIn (m := Except String) [0:c.nP] _ _ with
                                          | error _ => trivial
                                          | ok _ =>
                                            refine ⟨trivial, tiR, q3b, hv, rfl, rfl, rfl, fun pi hpiLt pb hpbLt hp1 => ?_⟩
                                            have hpiAll := (forIn_range_except_forall (I := fun _ => True)
                                              (Q := fun pi => ∀ pb < c.nPB,
                                                let p1v := pi1.getD (pb * c.nQ + (q2b * c.nP + pi)) c.negInf
                                                c.halfNeg < p1v → p1v + (hv - (c.Cs + c.Y.getD tiL 0 + c.Y.getD tiR 0)) ≤ pi2.getD (q3b * c.nP + pi) 0)
                                              trivial
                                              (fun pi _ _ _ _ => by
                                                dsimp only [Bind.bind, Except.bind]
                                                cases hpb : forIn (m := Except String) [0:c.nPB] _ _ with
                                                | error _ => trivial
                                                | ok _ => exact ⟨trivial, forIn_pb_a2_le hpb⟩) hpi).2
                                            exact hpiAll pi (Nat.zero_le _) hpiLt pb hpbLt hp1) htR).2) htL).2
                  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                    cases hu : forIn (m := Except String) [0:c.nT] _ _ with
                    | error _ => trivial
                    | ok _ =>
                      refine ⟨trivial, fun _ => ⟨False.elim, False.elim, fun _ _ => ?_⟩⟩
                      exact (forIn_range0_except_forall (I := fun _ => True) (Q := fun u => _) trivial
                        (fun u _ _ _ => by
                          cases hq2 : (qbMap.getOpt (s, tauBnd[u]!, gbN)).map Int.toNat with
                          | none => trivial
                          | some q2b =>
                            dsimp only [Bind.bind, Except.bind]
                            cases hv : forIn (m := Except String) [0:c.nT] _ _ with
                            | error _ => trivial
                            | ok _ =>
                              refine ⟨trivial, q2b, rfl, ?_⟩
                              exact (forIn_range0_except_forall (I := fun _ => True) (Q := fun v => _) trivial
                                (fun v _ _ _ => by
                                  cases hq3 : (qbMap.getOpt (s, tauBnd[v]!, gbN)).map Int.toNat with
                                  | none => trivial
                                  | some q3b =>
                                    dsimp only
                                    by_cases hdv : VoronoiK4.matGet psiBlks[((skToIdx.getOpt (if c.a == 1 then s.sv else s.svStd)).getD 0).toNat]!.matD u v c.halfNeg ≤ c.halfNeg
                                    · simp only [hdv, ↓reduceIte, Pure.pure, Except.pure]
                                      exact ⟨trivial, q3b, rfl, fun h => by omega⟩
                                    · simp only [hdv, ↓reduceIte]
                                      cases hpi : forIn (m := Except String) [0:c.nP] _ _ with
                                      | error _ => trivial
                                      | ok _ =>
                                        refine ⟨trivial, q3b, rfl, fun _ pi hpiLt pb hpbLt hp1 => ?_⟩
                                        have hpiAll := (forIn_range_except_forall (I := fun _ => True)
                                          (Q := fun pi => ∀ pb < c.nPB,
                                            let p1v := pi1.getD (pb * c.nQ + (q2b * c.nP + pi)) c.negInf
                                            c.halfNeg < p1v → p1v + VoronoiK4.matGet psiBlks[((skToIdx.getOpt (if c.a == 1 then s.sv else s.svStd)).getD 0).toNat]!.matD u v c.halfNeg ≤ pi2.getD (q3b * c.nP + pi) 0)
                                          trivial
                                          (fun pi _ _ _ _ => by
                                            dsimp only [Bind.bind, Except.bind]
                                            cases hpb : forIn (m := Except String) [0:c.nPB] _ _ with
                                            | error _ => trivial
                                            | ok _ => exact ⟨trivial, forIn_pb_a2_le hpb⟩) hpi).2
                                        exact hpiAll pi (Nat.zero_le _) hpiLt pb hpbLt hp1) hv).2) hu).2) hgb).2)
    hok).2
  refine ⟨?_, ?_, ?_⟩
  · -- 1. a2Xb0
    unfold streamAllOpt a2Xb0Items
    rw [List.all_eq_true, hsigs, hgbs, htauBnd, Array.toList_map, Array.toList_map]
    intro it hit
    obtain ⟨sKB, hsKB, hit1⟩ := List.mem_flatMap.mp hit
    obtain ⟨s, hsMem, rfl⟩ := List.mem_map.mp hsKB
    by_cases hxb : (s.xb == 0) = true
    · have hneF : ((toKBDPState s).xb != 0) = false := by simp [toKBDPState, bne, hxb]
      simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hit1
      obtain ⟨gbN, hgbMem, hit2⟩ := List.mem_flatMap.mp hit1
      by_cases hskG : (c.a == 1 && s.isLp && gbN == 3) = true
      · have hskG' : (env.c.a == 1 && (toKBDPState s).isLp && gbN == 3) = true := by rw [ha]; exact hskG
        simp [hskG'] at hit2
      · have hskGF : (c.a == 1 && s.isLp && gbN == 3) = false := Bool.eq_false_iff.mpr hskG
        have hskGF' : (env.c.a == 1 && (toKBDPState s).isLp && gbN == 3) = false := by rw [ha]; exact hskGF
        simp only [hskGF', Bool.false_eq_true, ↓reduceIte] at hit2
        obtain ⟨tauKB, htauKB, hit3⟩ := List.mem_flatMap.mp hit2
        obtain ⟨htauM, htauAct⟩ := List.mem_filter.mp htauKB
        obtain ⟨tau, htauMem, rfl⟩ := List.mem_map.mp htauM
        obtain ⟨pi, hpiR, hit4⟩ := List.mem_flatMap.mp hit3
        rw [List.mem_range] at hpiR
        obtain ⟨pbB, hpbMem, rfl⟩ := List.mem_map.mp hit4
        rw [hact tau] at htauAct
        have hsk0 : (isD1Prune && s.xb != 0) = false := by simp [bne, hxb]
        obtain ⟨ti, qb, hti, hqb, hineq⟩ := (hAllS s hsMem hsk0 gbN hgbMem hskGF).1 hxb tau htauMem htauAct
        obtain ⟨hqbKB, hqbLt⟩ := hgetQB s tau gbN qb hqb
        have hEdge : a2Xb0EdgeOf env (pbB, toKBDPState s, gbN, toKBVKey tau, pi) =
            some (⟨env.stateIdx .l1 pbB qb pi, env.stateIdx .l2 env.c.useN3 qb pi, .a2Xb0, #[], #[], #[], 0, 0, true, pbB⟩,
              (env.c.mu2Lo - env.c.mu2Hi) + (if env.c.useN3 && pbB then env.c.mu3Lo - env.c.mu3Hi else 0)) := by
          unfold a2Xb0EdgeOf; dsimp only [Bind.bind]
          rw [hgetTau tau ti hti, Option.bind_some, hqbKB]; rfl
        rw [hEdge]; dsimp only [a2EdgeOk, SliceEnv.stateIdx]
        have hidx1 : (if env.c.useN3 && pbB then 1 else 0) * env.c.nQ + (qb * env.c.nP + pi) < env.nL :=
          env_baseIdx_lt hnPBEnv hnQ_def hqbLt hpiR
        have hidx2 : (if env.c.useN3 && env.c.useN3 then 1 else 0) * env.c.nQ + (qb * env.c.nP + pi) < env.nL :=
          env_baseIdx_lt hnPBEnv hnQ_def hqbLt hpiR
        have hpbLt : (if c.useN3 && pbB then 1 else 0) < c.nPB := by
          rw [← hnPB, ← huseN3]; exact pb_mem_pbList_lt hnPBEnv hpbMem
        simp only [Bool.and_self] at hidx2 ⊢
        simp only [Nat.add_sub_cancel_left, hidx1, hidx2, decide_true, beq_self_eq_true, Bool.true_and]
        rw [hhalf, hneg, hpi2, hnQ, hnP, huseN3, hmu2Lo, hmu2Hi, hmu3Lo, hmu3Hi]
        by_cases hp1 : c.halfNeg < pi1.getD ((if c.useN3 && pbB then 1 else 0) * c.nQ + (qb * c.nP + pi)) c.negInf
        · simp only [hp1, ↓reduceIte, decide_eq_true_eq]
          have h := hineq pi (by omega) (if c.useN3 && pbB then 1 else 0) hpbLt hp1
          cases hu : c.useN3 <;> cases pbB <;> simp only [hu, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.one_mul, Nat.zero_mul] at h ⊢ <;> omega
        · simp only [hp1, ↓reduceIte]
    · have hneT : ((toKBDPState s).xb != 0) = true := by simp [toKBDPState, bne, Bool.eq_false_iff.mpr hxb]
      simp [hneT] at hit1
  · -- 2. a2Xb1
    unfold streamAllOpt a2Xb1Items
    rw [hpr]
    by_cases hd1 : isD1Prune = true
    · simp [hd1]
    · have hd1F : isD1Prune = false := Bool.eq_false_iff.mpr hd1
      simp only [hd1F, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, hsigs, hgbs, htauBnd, Array.toList_map]
      intro it hit
      obtain ⟨sKB, hsKB, hit1⟩ := List.mem_flatMap.mp hit
      obtain ⟨s, hsMem, rfl⟩ := List.mem_map.mp hsKB
      by_cases hxb : (s.xb == 1) = true
      · have hneF : ((toKBDPState s).xb != 1) = false := by simp [toKBDPState, bne, hxb]
        simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hit1
        obtain ⟨gbN, hgbMem, hit2⟩ := List.mem_flatMap.mp hit1
        by_cases hskG : (c.a == 1 && s.isLp && gbN == 3) = true
        · have hskG' : (env.c.a == 1 && (toKBDPState s).isLp && gbN == 3) = true := by rw [ha]; exact hskG
          simp [hskG'] at hit2
        · have hskGF : (c.a == 1 && s.isLp && gbN == 3) = false := Bool.eq_false_iff.mpr hskG
          have hskGF' : (env.c.a == 1 && (toKBDPState s).isLp && gbN == 3) = false := by rw [ha]; exact hskGF
          simp only [hskGF', Bool.false_eq_true, ↓reduceIte] at hit2
          obtain ⟨tLKB, htLKB, hit3⟩ := List.mem_flatMap.mp hit2
          obtain ⟨tL, htLMem, rfl⟩ := List.mem_map.mp htLKB
          obtain ⟨tRKB, htRKB, hit4⟩ := List.mem_flatMap.mp hit3
          obtain ⟨tR, htRMem, rfl⟩ := List.mem_map.mp htRKB
          obtain ⟨pi, hpiR, hit5⟩ := List.mem_flatMap.mp hit4
          rw [List.mem_range] at hpiR
          obtain ⟨pbB, hpbMem, rfl⟩ := List.mem_map.mp hit5
          obtain ⟨tiL, q2b, htiL, hq2, hR⟩ := (hAllS s hsMem (by simp [hd1F]) gbN hgbMem hskGF).2.1 hxb tL htLMem
          obtain ⟨tiR, q3b, hv, htiR, hq3, hfGet, hineq⟩ := hR tR htRMem
          obtain ⟨hq2KB, hq2Lt⟩ := hgetQB s tL gbN q2b hq2
          obtain ⟨hq3KB, hq3Lt⟩ := hgetQB s tR gbN q3b hq3
          have hfTag : (Online.mkSDDFace p s tL tR Online.tSD_L Online.tSD_R).tag ≠ Online.tPAD := by
            unfold Online.mkSDDFace; split_ifs <;> (rw [nk_canonFKey_tag]; decide)
          obtain ⟨fIdx, hfSlot⟩ := hFace _ hv hfTag hfGet
          have hEdge : a2Xb1EdgeOf env (pbB, toKBDPState s, gbN, toKBVKey tL, toKBVKey tR, pi) =
              some (⟨env.stateIdx .l1 pbB q2b pi, env.stateIdx .l2 false q3b pi, .a2Xb1, #[fIdx], #[], #[], 0,
                DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a2Xb1ExtraConst (baseCertOfEnv env #[]) tiL tiR, false, false⟩,
                hv + DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a2Xb1ExtraConst (baseCertOfEnv env #[]) tiL tiR) := by
            unfold a2Xb1EdgeOf; dsimp only [Bind.bind]
            rw [hgetTau tL tiL htiL, Option.bind_some, hgetTau tR tiR htiR, Option.bind_some,
              hq2KB, Option.bind_some, hq3KB, Option.bind_some, hp, mkSDDFace_eq]
            change Option.bind (env.faceSlotOpt (toKBFKey (Online.mkSDDFace p s tL tR Online.tSD_L Online.tSD_R))) _ = _
            rw [hfSlot]; rfl
          rw [hEdge]; dsimp only [a2EdgeOk, SliceEnv.stateIdx]
          have hidx1 : (if env.c.useN3 && pbB then 1 else 0) * env.c.nQ + (q2b * env.c.nP + pi) < env.nL :=
            env_baseIdx_lt hnPBEnv hnQ_def hq2Lt hpiR
          have hidx2 : (if env.c.useN3 && false then 1 else 0) * env.c.nQ + (q3b * env.c.nP + pi) < env.nL :=
            env_baseIdx_lt hnPBEnv hnQ_def hq3Lt hpiR
          have hpbLt : (if c.useN3 && pbB then 1 else 0) < c.nPB := by
            rw [← hnPB, ← huseN3]; exact pb_mem_pbList_lt hnPBEnv hpbMem
          simp only [Nat.add_sub_cancel_left, hidx1, hidx2, decide_true, beq_self_eq_true, Bool.and_self, Bool.true_and]
          rw [hhalf, hneg, hpi2, hnQ, hnP, huseN3]
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
          by_cases hp1 : c.halfNeg < pi1.getD ((if c.useN3 && pbB then 1 else 0) * c.nQ + (q2b * c.nP + pi)) c.negInf
          · simp only [hp1, ↓reduceIte, decide_eq_true_eq]
            have h := hineq pi (by omega) (if c.useN3 && pbB then 1 else 0) hpbLt hp1
            unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a2Xb1ExtraConst baseCertOfEnv
            dsimp only
            rw [hCs, hYget tiL (hgetTauLt tL tiL htiL), hYget tiR (hgetTauLt tR tiR htiR)]
            omega
          · simp only [hp1, ↓reduceIte]
      · have hneT : ((toKBDPState s).xb != 1) = true := by simp [toKBDPState, bne, Bool.eq_false_iff.mpr hxb]
        simp [hneT] at hit1
  · -- 3. a2Psi
    unfold streamAllOptSkip a2PsiItems
    rw [hpr]
    by_cases hd1 : isD1Prune = true
    · simp [hd1]
    · have hd1F : isD1Prune = false := Bool.eq_false_iff.mpr hd1
      simp only [hd1F, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, hsigs, hgbs, Array.toList_map]
      intro it hit
      obtain ⟨sKB, hsKB, hit1⟩ := List.mem_flatMap.mp hit
      obtain ⟨s, hsMem, rfl⟩ := List.mem_map.mp hsKB
      by_cases hxb : (s.xb == 2) = true
      · have hxbEq : s.xb = 2 := beq_iff_eq.mp hxb
        have hneF : ((toKBDPState s).xb != 2) = false := by simp [toKBDPState, bne, hxb]
        simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hit1
        obtain ⟨gbN, hgbMem, hit2⟩ := List.mem_flatMap.mp hit1
        by_cases hskG : (c.a == 1 && s.isLp && gbN == 3) = true
        · have hskG' : (env.c.a == 1 && (toKBDPState s).isLp && gbN == 3) = true := by rw [ha]; exact hskG
          simp [hskG'] at hit2
        · have hskGF : (c.a == 1 && s.isLp && gbN == 3) = false := Bool.eq_false_iff.mpr hskG
          have hskGF' : (env.c.a == 1 && (toKBDPState s).isLp && gbN == 3) = false := by rw [ha]; exact hskGF
          simp only [hskGF', Bool.false_eq_true, ↓reduceIte] at hit2
          obtain ⟨u, huR, hit3⟩ := List.mem_flatMap.mp hit2
          obtain ⟨v, hvR, hit4⟩ := List.mem_flatMap.mp hit3
          obtain ⟨pi, hpiR, hit5⟩ := List.mem_flatMap.mp hit4
          obtain ⟨pbB, hpbMem, rfl⟩ := List.mem_map.mp hit5
          rw [List.mem_range] at huR hvR hpiR
          obtain ⟨bi, hbiLt, hskGet, hskEnv⟩ := hskPsi s hsMem (by simp [hd1F]) hxbEq
          have hbiVal : ((skToIdx.getOpt (if c.a == 1 then s.sv else s.svStd)).getD 0).toNat = bi := by
            rw [hskGet]; rfl
          have h0F : (s.xb == 0) = false := by simp [hxbEq]
          have h1F : (s.xb == 1) = false := by simp [hxbEq]
          obtain ⟨q2b, hq2, hvAll⟩ := (hAllS s hsMem (by simp [hd1F]) gbN hgbMem hskGF).2.2 h0F h1F u (by omega)
          obtain ⟨q3b, hq3, hineq⟩ := hvAll v (by omega)
          rw [hbiVal] at hineq
          obtain ⟨hq2KB, hq2Lt⟩ := hgetQB s tauBnd[u]! gbN q2b hq2
          obtain ⟨hq3KB, hq3Lt⟩ := hgetQB s tauBnd[v]! gbN q3b hq3
          have hskKB : (if env.c.a == 1 then (toKBDPState s).sv else (toKBDPState s).svStd) =
              toKBVKey (if c.a == 1 then s.sv else s.svStd) := by
            rw [ha]; by_cases ha1 : (c.a == 1) = true <;> simp only [ha1, Bool.false_eq_true, ↓reduceIte, dpState_sv_eq, dpState_svStd_eq]
          have htU : env.tauBnd.getD u default = toKBVKey tauBnd[u]! := by
            rw [htauBnd, array_getD_eq_getBang, array_getBang_map toKBVKey hdefV]
          have htV : env.tauBnd.getD v default = toKBVKey tauBnd[v]! := by
            rw [htauBnd, array_getD_eq_getBang, array_getBang_map toKBVKey hdefV]
          have hblkEq : env.psiBlks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩ = toFDPsiBlock psiBlks[bi]! := by
            rw [hpsiBlks, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hbiLt]),
              Option.getD_some, Array.getElem_map, getElem!_pos psiBlks bi hbiLt]
          have hdvEq : matGet (env.psiBlks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩).matD u v env.c.halfNeg =
              VoronoiK4.matGet psiBlks[bi]!.matD u v c.halfNeg := by
            rw [hblkEq, hhalf]; rfl
          have hmeta := hpsiMeta bi (by rw [hpsiBlks, Array.size_map]; exact hbiLt)
          unfold a2PsiEdgeOf
          dsimp only [Bind.bind]
          rw [hskKB, hskEnv, Option.bind_some, htU, hq2KB, Option.bind_some, htV, hq3KB, Option.bind_some, hdvEq, hhalf]
          by_cases hdv : VoronoiK4.matGet psiBlks[bi]!.matD u v c.halfNeg ≤ c.halfNeg
          · simp [hdv]
          · have hbad : (decide ((env.psiBlks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩).nT ≤ u) ||
                decide ((env.psiBlks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩).nT ≤ v) ||
                (env.psiBlks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩).halfNeg != c.halfNeg) = false := by
              rw [hmeta.1, hmeta.2, hhalf]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_self_eq_false, and_true]
              exact ⟨by omega, by omega⟩
            simp only [hdv, ↓reduceIte, hbad, Bool.false_eq_true]
            dsimp only [a2EdgeOk, SliceEnv.stateIdx]
            have hidx1 : (if env.c.useN3 && pbB then 1 else 0) * env.c.nQ + (q2b * env.c.nP + pi) < env.nL :=
              env_baseIdx_lt hnPBEnv hnQ_def hq2Lt hpiR
            have hidx2 : (if env.c.useN3 && false then 1 else 0) * env.c.nQ + (q3b * env.c.nP + pi) < env.nL :=
              env_baseIdx_lt hnPBEnv hnQ_def hq3Lt hpiR
            have hpbLt : (if c.useN3 && pbB then 1 else 0) < c.nPB := by
              rw [← hnPB, ← huseN3]; exact pb_mem_pbList_lt hnPBEnv hpbMem
            simp only [Nat.add_sub_cancel_left, hidx1, hidx2, decide_true, beq_self_eq_true, Bool.and_self, Bool.true_and]
            rw [hhalf, hneg, hpi2, hnQ, hnP, huseN3]
            simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
            by_cases hp1 : c.halfNeg < pi1.getD ((if c.useN3 && pbB then 1 else 0) * c.nQ + (q2b * c.nP + pi)) c.negInf
            · simp only [hp1, ↓reduceIte, decide_eq_true_eq]
              exact hineq (by omega) pi (by omega) (if c.useN3 && pbB then 1 else 0) hpbLt hp1
            · simp only [hp1, ↓reduceIte]
      · have hneT : ((toKBDPState s).xb != 2) = true := by simp [toKBDPState, bne, Bool.eq_false_iff.mpr hxb]
        simp [hneT] at hit1

/-- Phase 7 (`A3` transitions): NK's `A3` loop implies `streamAllOpt (a3Items env) (a3EdgeOf env) (a3EdgeOk env) = true`. -/
private theorem nk_a3Loop_to_kb
    {p : Online.AutoParams} {c : Online.SliceCtx}
    {hMap : Online.FastMap Online.FKey}
    {tauAllIdx : Online.FastMap Online.VKey}
    {qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat)}
    {tauBnd activeTaus : Array Online.VKey} {sigs : Array Online.DPState}
    {isD1Prune : Bool} {pi0 pi2 : Array Int} {env : SliceEnv}
    (hp : env.p = toKBAutoParams p) (hpr : env.isD1Prune = isD1Prune)
    (ha : env.c.a = c.a) (hpa : p.a = c.a) (hno00 : env.c.no00 = c.no00)
    (huseN3 : env.c.useN3 = c.useN3)
    (hnPB : env.c.nPB = c.nPB) (hnPB_def : c.nPB = if c.useN3 then 2 else 1)
    (hnQ : env.c.nQ = c.nQ) (hnQ_def : env.c.nQ = env.keptQBs.size * env.c.nP)
    (hnP : env.c.nP = c.nP) (hpi0 : env.pi0 = pi0) (hpi2 : env.pi2 = pi2)
    (hsigs : env.sigs = sigs.map toKBDPState) (htauBnd : env.tauBnd = tauBnd.map toKBVKey)
    (hact : ∀ t, isActiveTau env.p env.activeTaus (toKBVKey t) =
      if !isD1Prune then true else activeTaus.any (· == t))
    (hgetTau : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti →
      env.getTauAllI (toKBVKey t) = some ti ∧ ti < env.tauAll.size)
    (hXget : ∀ i < env.tauAll.size, env.certX.getD i 0 = c.X.getD i 0)
    (hgetQB : ∀ s t gb qb, (qbMap.getOpt (s, t, gb)).map Int.toNat = some qb →
      env.getQB (toKBDPState s) (toKBVKey t) gb = some qb ∧ qb < env.keptQBs.size)
    (hFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v →
      ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    {st0 st1 : Online.OnlineStats}
    (hok : forIn (m := Except String) sigs st0 (fun s1 stA => do
      if isD1Prune && s1.xb != 0 then pure (.yield stA)
      else
        let stB ← forIn (m := Except String) sigs stA (fun s2 stB => do
          if isD1Prune && s2.xb != 0 then pure (.yield stB)
          else if c.a == 1 && s1.isLp && s2.isLp then pure (.yield stB)
          else if c.no00 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0 then pure (.yield stB)
          else
            let ekSS := if c.a == 1 then Online.ssKeyLp s1 s2 else Online.ssKeyStd s1 s2
            let some ssoV := Online.getF hMap (Online.mkSSOFace p s1 s2 (if p.a == 1 then s1.gbR else s1.gbStd) (if p.a == 1 then s2.gbL else s2.gbStd)) | throw "a3_sso"
            let stC ← forIn (m := Except String) tauBnd stB (fun tau stC => do
              if !(if !isD1Prune then true else activeTaus.any (· == tau)) then pure (.yield stC)
              else
                let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "a3_ti"
                let some dssV := Online.getF hMap (Online.mkDSSFace p s1 s2 tau ekSS) | throw "a3_dss"
                let w := dssV + ssoV - c.X.getD ti 0
                let some q3b := (qbMap.getOpt (s1, tau, if c.a == 1 then s2.gbL else s2.gbStd)).map Int.toNat | throw "a3_q3"
                let some q1b := (qbMap.getOpt (s2, tau, if c.a == 1 then s1.gbR else s1.gbStd)).map Int.toNat | throw "a3_q1"
                let stD ← forIn (m := Except String) [0:c.nP] stC (fun pi stD => do
                  let q3 := q3b * c.nP + pi; let q1 := q1b * c.nP + pi
                  let stE ← forIn (m := Except String) [0:c.nPB] stD (fun pb stE => do
                    if pi2.getD (pb * c.nQ + q3) 0 + w > pi0.getD (pb * c.nQ + q1) 0 then throw "a3"
                    pure (.yield { stE with nEdges := stE.nEdges + 1 }))
                  pure (.yield stE))
                pure (.yield stD))
            pure (.yield stC))
        pure (.yield stB)) = Except.ok st1) :
    streamAllOpt (a3Items env) (a3EdgeOf env) (a3EdgeOk env) = true := by
  have hnPBEnv : env.c.nPB = if env.c.useN3 then 2 else 1 := by rw [hnPB, hnPB_def, huseN3]
  have hall := (forIn_array_except_forall (I := fun _ => True)
    (Q := fun s1 => (isD1Prune && s1.xb != 0) = false →
      ∀ s2 ∈ sigs.toList, (isD1Prune && s2.xb != 0) = false → (c.a == 1 && s1.isLp && s2.isLp) = false →
        (c.no00 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0) = false →
        ∃ ssoV, hMap.getOpt (Online.mkSSOFace p s1 s2 (if p.a == 1 then s1.gbR else s1.gbStd) (if p.a == 1 then s2.gbL else s2.gbStd)) = some ssoV ∧
          ∀ tau ∈ tauBnd.toList, (if !isD1Prune then true else activeTaus.any (· == tau)) = true →
            ∃ ti dssV q3b q1b,
              (tauAllIdx.getOpt tau).map Int.toNat = some ti ∧
              hMap.getOpt (Online.mkDSSFace p s1 s2 tau (if c.a == 1 then Online.ssKeyLp s1 s2 else Online.ssKeyStd s1 s2)) = some dssV ∧
              (qbMap.getOpt (s1, tau, if c.a == 1 then s2.gbL else s2.gbStd)).map Int.toNat = some q3b ∧
              (qbMap.getOpt (s2, tau, if c.a == 1 then s1.gbR else s1.gbStd)).map Int.toNat = some q1b ∧
              ∀ pi < c.nP, ∀ pb < c.nPB,
                pi2.getD (pb * c.nQ + (q3b * c.nP + pi)) 0 + (dssV + ssoV - c.X.getD ti 0) ≤
                  pi0.getD (pb * c.nQ + (q1b * c.nP + pi)) 0)
    trivial
    (fun s1 _ _ _ => by
      dsimp only [Bind.bind, Except.bind]
      by_cases h1 : (isD1Prune && s1.xb != 0) = true
      · simp only [h1, ↓reduceIte, Pure.pure, Except.pure]; exact ⟨trivial, fun h => by cases h⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        cases hs2 : forIn (m := Except String) sigs _ _ with
        | error _ => trivial
        | ok _ =>
          refine ⟨trivial, fun _ => ?_⟩
          exact (forIn_array_except_forall (I := fun _ => True) (Q := fun s2 => _) trivial
            (fun s2 _ _ _ => by
              dsimp only [Bind.bind, Except.bind, Online.getF]
              by_cases h2 : (isD1Prune && s2.xb != 0) = true
              · simp only [h2, ↓reduceIte, Pure.pure, Except.pure]; exact ⟨trivial, fun h => by cases h⟩
              · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                by_cases h3 : (c.a == 1 && s1.isLp && s2.isLp) = true
                · simp only [h3, ↓reduceIte, Pure.pure, Except.pure]; exact ⟨trivial, fun _ h => by cases h⟩
                · simp only [h3, Bool.false_eq_true, ↓reduceIte]
                  by_cases h4 : (c.no00 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0) = true
                  · simp only [h4, ↓reduceIte, Pure.pure, Except.pure]; exact ⟨trivial, fun _ _ h => by cases h⟩
                  · simp only [h4, Bool.false_eq_true, ↓reduceIte]
                    cases hsso : hMap.getOpt _ with
                    | none => trivial
                    | some ssoV =>
                      dsimp only
                      cases ht : forIn (m := Except String) tauBnd _ _ with
                      | error _ => trivial
                      | ok _ =>
                        refine ⟨trivial, fun _ _ _ => ⟨ssoV, rfl, ?_⟩⟩
                        exact (forIn_array_except_forall (I := fun _ => True) (Q := fun tau => _) trivial
                          (fun tau _ _ _ => by
                            by_cases hta : (if !isD1Prune then true else activeTaus.any (· == tau)) = true
                            · simp only [hta, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                              cases hti : (tauAllIdx.getOpt tau).map Int.toNat with
                              | none => trivial
                              | some ti =>
                                cases hdss : hMap.getOpt _ with
                                | none => trivial
                                | some dssV =>
                                  cases hq3 : (qbMap.getOpt (s1, tau, if c.a == 1 then s2.gbL else s2.gbStd)).map Int.toNat with
                                  | none => trivial
                                  | some q3b =>
                                    cases hq1 : (qbMap.getOpt (s2, tau, if c.a == 1 then s1.gbR else s1.gbStd)).map Int.toNat with
                                    | none => trivial
                                    | some q1b =>
                                      dsimp only [Bind.bind, Except.bind]
                                      cases hpi : forIn (m := Except String) [0:c.nP] _ _ with
                                      | error _ => trivial
                                      | ok _ =>
                                        refine ⟨trivial, fun _ => ⟨ti, dssV, q3b, q1b, rfl, rfl, rfl, rfl, fun pi hpiLt pb hpbLt => ?_⟩⟩
                                        have hpiAll := (forIn_range_except_forall (I := fun _ => True)
                                          (Q := fun pi => ∀ pb < c.nPB,
                                            pi2.getD (pb * c.nQ + (q3b * c.nP + pi)) 0 + (dssV + ssoV - c.X.getD ti 0) ≤
                                              pi0.getD (pb * c.nQ + (q1b * c.nP + pi)) 0)
                                          trivial
                                          (fun pi _ _ _ _ => by
                                            cases hpb : forIn (m := Except String) [0:c.nPB] _ _ with
                                            | error _ => trivial
                                            | ok _ => exact ⟨trivial, forIn_pb_le hpb⟩) hpi).2
                                        exact hpiAll pi (Nat.zero_le _) hpiLt pb hpbLt
                            · simp only [Bool.eq_false_iff.mpr hta, Bool.not_false, ↓reduceIte, Pure.pure, Except.pure]
                              exact ⟨trivial, fun h => by cases h⟩) ht).2) hs2).2)
    hok).2
  unfold streamAllOpt a3Items
  rw [List.all_eq_true, hsigs, htauBnd, Array.toList_map, Array.toList_map]
  intro it hit
  obtain ⟨s1KB, hs1KB, hit1⟩ := List.mem_flatMap.mp hit
  obtain ⟨s1, hs1Mem, rfl⟩ := List.mem_map.mp hs1KB
  by_cases h1 : (isD1Prune && s1.xb != 0) = true
  · have h1' : (env.isD1Prune && (toKBDPState s1).xb != 0) = true := by rw [hpr]; exact h1
    simp [h1'] at hit1
  · have h1F : (isD1Prune && s1.xb != 0) = false := Bool.eq_false_iff.mpr h1
    have h1F' : (env.isD1Prune && (toKBDPState s1).xb != 0) = false := by rw [hpr]; exact h1F
    simp only [h1F', Bool.false_eq_true, ↓reduceIte] at hit1
    obtain ⟨s2KB, hs2KB, hit2⟩ := List.mem_flatMap.mp hit1
    obtain ⟨s2, hs2Mem, rfl⟩ := List.mem_map.mp hs2KB
    by_cases hsk : ((isD1Prune && s2.xb != 0) || (c.a == 1 && s1.isLp && s2.isLp) ||
        (c.no00 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0)) = true
    · have hsk' : ((env.isD1Prune && (toKBDPState s2).xb != 0) || (env.c.a == 1 && (toKBDPState s1).isLp && (toKBDPState s2).isLp) ||
          (env.c.no00 && !(toKBDPState s1).isLp && !(toKBDPState s2).isLp && (toKBDPState s1).xb == 0 && (toKBDPState s2).xb == 0 && (toKBDPState s1).g == 0 && (toKBDPState s2).g == 0)) = true := by
        rw [hpr, ha, hno00]; exact hsk
      simp [hsk'] at hit2
    · have hskF := Bool.eq_false_iff.mpr hsk
      have hskF' : ((env.isD1Prune && (toKBDPState s2).xb != 0) || (env.c.a == 1 && (toKBDPState s1).isLp && (toKBDPState s2).isLp) ||
          (env.c.no00 && !(toKBDPState s1).isLp && !(toKBDPState s2).isLp && (toKBDPState s1).xb == 0 && (toKBDPState s2).xb == 0 && (toKBDPState s1).g == 0 && (toKBDPState s2).g == 0)) = false := by
        rw [hpr, ha, hno00]; exact hskF
      simp only [hskF', Bool.false_eq_true, ↓reduceIte] at hit2
      simp only [Bool.or_eq_false_iff] at hskF
      obtain ⟨tauKB, htauKB, hit3⟩ := List.mem_flatMap.mp hit2
      obtain ⟨htauM, htauAct⟩ := List.mem_filter.mp htauKB
      obtain ⟨tau, htauMem, rfl⟩ := List.mem_map.mp htauM
      obtain ⟨pi, hpiR, hit4⟩ := List.mem_flatMap.mp hit3
      rw [List.mem_range] at hpiR
      obtain ⟨pbB, hpbMem, rfl⟩ := List.mem_map.mp hit4
      rw [hact tau] at htauAct
      obtain ⟨ssoV, hssoGet, hTauAll⟩ := hall s1 hs1Mem h1F s2 hs2Mem hskF.1.1 hskF.1.2 hskF.2
      obtain ⟨ti, dssV, q3b, q1b, hti, hdssGet, hq3, hq1, hineq⟩ := hTauAll tau htauMem htauAct
      obtain ⟨htiKB, htiLt⟩ := hgetTau tau ti hti
      obtain ⟨hq3KB, hq3Lt⟩ := hgetQB s1 tau _ q3b hq3
      obtain ⟨hq1KB, hq1Lt⟩ := hgetQB s2 tau _ q1b hq1
      have hdssTag : (Online.mkDSSFace p s1 s2 tau (if c.a == 1 then Online.ssKeyLp s1 s2 else Online.ssKeyStd s1 s2)).tag ≠ Online.tPAD := by
        unfold Online.mkDSSFace; split_ifs <;> (rw [nk_canonFKey_tag]; decide)
      have hssoTag : (Online.mkSSOFace p s1 s2 (if p.a == 1 then s1.gbR else s1.gbStd) (if p.a == 1 then s2.gbL else s2.gbStd)).tag ≠ Online.tPAD := by
        unfold Online.mkSSOFace; split_ifs <;> (rw [nk_canonFKey_tag]; decide)
      obtain ⟨fDss, hfDss⟩ := hFace _ dssV hdssTag hdssGet
      obtain ⟨fSso, hfSso⟩ := hFace _ ssoV hssoTag hssoGet
      have hekEq : (if env.c.a == 1 then ssKeyLp (toKBDPState s1) (toKBDPState s2)
            else ssKeyStd (toKBDPState s1) (toKBDPState s2)) =
          toKBEKey (if c.a == 1 then Online.ssKeyLp s1 s2 else Online.ssKeyStd s1 s2) := by
        rw [ha]; by_cases ha1 : (c.a == 1) = true <;> simp only [ha1, Bool.false_eq_true, ↓reduceIte, ssKeyLp_eq, ssKeyStd_eq]
      have hgb1 : (if env.c.a == 1 then (toKBDPState s1).gbR else (toKBDPState s1).gbStd) =
          (if c.a == 1 then s1.gbR else s1.gbStd) := by
        rw [ha]; by_cases ha1 : (c.a == 1) = true <;> simp only [ha1, Bool.false_eq_true, ↓reduceIte, dpState_gbR_eq, dpState_gbStd_eq]
      have hgb2 : (if env.c.a == 1 then (toKBDPState s2).gbL else (toKBDPState s2).gbStd) =
          (if c.a == 1 then s2.gbL else s2.gbStd) := by
        rw [ha]; by_cases ha1 : (c.a == 1) = true <;> simp only [ha1, Bool.false_eq_true, ↓reduceIte, dpState_gbL_eq, dpState_gbStd_eq]
      have hEdge : a3EdgeOf env (pbB, toKBDPState s1, toKBDPState s2, toKBVKey tau, pi) =
          some (⟨env.stateIdx .l2 pbB q3b pi, env.stateIdx .l0 pbB q1b pi, .a3, #[fDss, fSso], #[], #[], 0,
            DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a3ExtraConst (baseCertOfEnv env #[]) ti, false, false⟩,
            dssV + ssoV + DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a3ExtraConst (baseCertOfEnv env #[]) ti) := by
        unfold a3EdgeOf; dsimp only [Bind.bind]
        rw [hekEq, hgb1, hgb2, hp, mkDSSFace_eq, hfDss, Option.bind_some]
        rw [hpa] at hfSso
        rw [mkSSOFace_eq, hfSso, Option.bind_some, htiKB, Option.bind_some, hq3KB, Option.bind_some, hq1KB]; rfl
      rw [hEdge]; dsimp only [a3EdgeOk, SliceEnv.stateIdx]
      have hidx2 : (if env.c.useN3 && pbB then 1 else 0) * env.c.nQ + (q3b * env.c.nP + pi) < env.nL :=
        env_baseIdx_lt hnPBEnv hnQ_def hq3Lt hpiR
      have hidx0 : (if env.c.useN3 && pbB then 1 else 0) * env.c.nQ + (q1b * env.c.nP + pi) < env.nL :=
        env_baseIdx_lt hnPBEnv hnQ_def hq1Lt hpiR
      have hpbLt : (if c.useN3 && pbB then 1 else 0) < c.nPB := by
        rw [← hnPB, ← huseN3]; exact pb_mem_pbList_lt hnPBEnv hpbMem
      simp only [Nat.add_sub_cancel_left, hidx2, hidx0, decide_true, beq_self_eq_true, Bool.and_self, Bool.true_and]
      rw [hpi0, hpi2, hnQ, hnP, huseN3, decide_eq_true_eq]
      unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a3ExtraConst baseCertOfEnv
      dsimp only
      rw [hXget ti htiLt]
      have h := hineq pi (by omega) (if c.useN3 && pbB then 1 else 0) hpbLt
      omega

/-- Fast `padOpt` shape lemmas for `Online.sooFanLp` avoiding `canonFKey` unfolding. -/
private theorem nk_sooFanLp_pad_none (g gbP gbN : Nat) :
    (Online.sooFanLp ⟨false, 0, g, 0, 0⟩ gbP gbN).2.2.1 = none := by
  unfold Online.sooFanLp; simp only [Bool.not_false, ↓reduceIte]; split_ifs <;> rfl

private theorem nk_sooFanLp_pad_some (gL gR gbP gbN : Nat) :
    ∃ bp, (Online.sooFanLp ⟨true, 0, 0, gL, gR⟩ gbP gbN).2.2.1 = some bp := by
  unfold Online.sooFanLp; simp

private theorem array3_map_toKBFKey (a b c : Online.FKey) :
    (#[a, b, c] : Array Online.FKey).map toKBFKey = #[toKBFKey a, toKBFKey b, toKBFKey c] := by
  apply Array.ext
  · simp
  · intro i hi _; simp at hi; interval_cases i <;> simp

/-- Phase 8 (`A3_ear` transitions): NK's `allowS1` loop implies
`(if env.c.allowS1 then streamAllOpt (a3EarItems env) (a3EarEdgeOf env) (a3EdgeOk env) else true) = true`. -/
private theorem nk_a3EarLoop_to_kb
    {p : Online.AutoParams} {c : Online.SliceCtx} {dm : Online.DonorMaps}
    {hMap : Online.FastMap Online.FKey} {cMap : Online.FastMap Online.BSpec}
    {tauAllIdx : Online.FastMap Online.VKey}
    {qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat)}
    {tauBnd activeTaus : Array Online.VKey} {sigs : Array Online.DPState}
    {isD1Prune : Bool} {pi0 pi2 : Array Int} {env : SliceEnv}
    (hp : env.p = toKBAutoParams p) (hpr : env.isD1Prune = isD1Prune)
    (hallowS1 : env.c.allowS1 = c.allowS1)
    (ha : env.c.a = c.a) (hden : env.c.den = c.den) (hA : env.c.A = c.A)
    (hBp : env.c.Bp = c.Bp) (hLeaf : env.c.Leaf = c.Leaf)
    (hM : env.c.M = c.M) (hMe2 : env.c.Me2 = c.Me2)
    (hlamEar : env.c.lamEar = c.lamEar) (hlamG : env.c.lamG = c.lamG) (hgThr : env.c.gThr = c.gThr)
    (hmTau : env.c.mTau = c.mTau) (hmAlpha : env.c.mAlpha = c.mAlpha)
    (he1 : env.c.e1 = c.e1) (he2 : env.c.e2 = c.e2) (huseN3 : env.c.useN3 = c.useN3)
    (hnPB : env.c.nPB = c.nPB) (hnPB_def : c.nPB = if c.useN3 then 2 else 1)
    (hnQ : env.c.nQ = c.nQ) (hnQ_def : env.c.nQ = env.keptQBs.size * env.c.nP)
    (hnP : env.c.nP = c.nP) (hnP_def : env.c.nP = env.c.pairs.size)
    (hpairs : env.c.pairs = c.pairs) (hpairs_def : env.c.pairs = getPairs env.c.e1 env.c.e2 env.c.a)
    (hpi0 : env.pi0 = pi0) (hpi2 : env.pi2 = pi2)
    (hsigs : env.sigs = sigs.map toKBDPState) (htauBnd : env.tauBnd = tauBnd.map toKBVKey)
    (ha1Sep : c.a == 1 → p.ooCutSep = 0) (ha1MTau : c.a == 1 → c.mTau = false)
    (hact : ∀ t, isActiveTau env.p env.activeTaus (toKBVKey t) =
      if !isD1Prune then true else activeTaus.any (· == t))
    (hpMap : ∀ k, env.dm.pMap.getOpt (toKBVKey k) = dm.pMap.getOpt k)
    (hgetTau : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti →
      env.getTauAllI (toKBVKey t) = some ti ∧ ti < env.tauAll.size)
    (hXget : ∀ i < env.tauAll.size, env.certX.getD i 0 = c.X.getD i 0)
    (hgetQB : ∀ s t gb qb, (qbMap.getOpt (s, t, gb)).map Int.toNat = some qb →
      env.getQB (toKBDPState s) (toKBVKey t) gb = some qb ∧ qb < env.keptQBs.size)
    (hFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v →
      ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hPad : ∀ fk v, fk.tag = Online.tPAD → hMap.getOpt fk = some v →
      ∃ idx, env.padSlotOpt (toKBFKey fk) = some (idx, v))
    (hBnd : ∀ sp v, cMap.getOpt sp = some v →
      ∃ idx, env.bndSlotOpt (toKBBSpec sp) = some (idx, v))
    {st0 st1 : Online.OnlineStats}
    (hok : (if c.allowS1 then
      forIn (m := Except String) sigs st0 (fun s1 stA => do
        if isD1Prune && s1.xb != 0 then pure (.yield stA)
        else
          let stB ← forIn (m := Except String) sigs stA (fun s2 stB => do
            if isD1Prune && s2.xb != 0 then pure (.yield stB)
            else if c.a == 1 && s1.isLp && s2.isLp then pure (.yield stB)
            else if c.a == 1 then
              let ekSS := Online.ssKeyLp s1 s2
              let stC ← forIn (m := Except String) [0:min p.gMax p.s1gMax + 1] stB (fun gT stC => do
                let sT : Online.DPState := ⟨false, 0, gT, 0, 0⟩
                let some psvT := dm.pMap.getOpt sT.sv | throw "a3e_psvT"
                let svPi := VoronoiK2.upperPiRat (-2 * psvT) c.den
                let oL := Online.oSharedLp s1.gbR sT.gbL; let oR := Online.oSharedLp sT.gbR s2.gbL
                let ekL := Online.ssKeyLp s1 sT; let ekR := Online.ssKeyLp sT s2
                let fSSS := Online.canonFKey Online.tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
                let fL := Online.canonFKey Online.tSSO ⟨s1.sv, some (Online.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (Online.soKeyLp s1 true oL), 1⟩
                let fR := Online.canonFKey Online.tSSO ⟨sT.sv, some (Online.soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (Online.soKeyLp sT true oR), 1⟩
                let (fFan, bFan, _, _) := Online.sooFanLp sT s1.gbR s2.gbL
                let some baseF := Online.sumFArr hMap (#[fSSS, fL, fR] ++ fFan) | throw "a3e_baseF"
                let gBonus := if c.gThr > 0 && gT ≥ c.gThr then c.lamG else 0
                let pats := Online.expandNormPats bFan.size c.e1 c.e2 1
                let stD ← forIn (m := Except String) pats stC (fun pat stD => do
                  let some bSum := Online.sumBPat cMap p.ooCutSep bFan pat | throw "a3e_b"
                  let pLi := Online.pairIdxOf c.pairs pat.pL; let pRi := Online.pairIdxOf c.pairs pat.pR
                  let stE ← forIn (m := Except String) tauBnd stD (fun tau stE => do
                    if !(if !isD1Prune then true else activeTaus.any (· == tau)) then pure (.yield stE)
                    else
                      let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "a3e_ti"
                      let some dssV := Online.getF hMap (Online.mkDSSFace p s1 s2 tau ekSS) | throw "a3e_dss"
                      let some q3b := (qbMap.getOpt (s1, tau, sT.gbL)).map Int.toNat | throw "a3e_q3"
                      let some q1b := (qbMap.getOpt (s2, tau, sT.gbR)).map Int.toNat | throw "a3e_q1"
                      let w := svPi + dssV + baseF + bSum + c.lamEar + gBonus -
                        (c.X.getD ti 0 + c.A + Int.ofNat gT * c.Bp + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2)
                      let q3 := q3b * c.nP + pLi; let q1 := q1b * c.nP + pRi
                      let stF ← forIn (m := Except String) [0:c.nPB] stE (fun pb stF => do
                        if pi2.getD (pb * c.nQ + q3) 0 + w > pi0.getD (pb * c.nQ + q1) 0 then throw "a3e_lp"
                        pure (.yield { stF with nEdges := stF.nEdges + 1 }))
                      pure (.yield stF))
                  pure (.yield stE))
                pure (.yield stD))
              if !s1.isLp && !s2.isLp then
                let stD ← forIn (m := Except String) [0:p.gLpMax + 1] stC (fun gL stD => do
                  let stE ← forIn (m := Except String) [0:p.gLpMax + 1 - gL] stD (fun gR stE => do
                    if 1 + gL + gR > p.s1gMax + 1 && c.e1 == 0 && c.e2 == 0 then pure (.yield stE)
                    else
                      let sT : Online.DPState := ⟨true, 0, 0, gL, gR⟩
                      let some psvT := dm.pMap.getOpt sT.sv | throw "a3elp_psv"
                      let svPi := VoronoiK2.upperPiRat (-2 * psvT) c.den
                      let oL := Online.oSharedLp s1.gbR sT.gbL; let oR := Online.oSharedLp sT.gbR s2.gbL
                      let ekL := Online.ssKeyLp s1 sT; let ekR := Online.ssKeyLp sT s2
                      let fSSS := Online.canonFKey Online.tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
                      let fL := Online.canonFKey Online.tSSO ⟨s1.sv, some (Online.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (Online.soKeyLp s1 true oL), 1⟩
                      let fR := Online.canonFKey Online.tSSO ⟨sT.sv, some (Online.soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (Online.soKeyLp sT true oR), 1⟩
                      let (fsLf, bsL, padOpt, bsR) := Online.sooFanLp sT s1.gbR s2.gbL
                      let allBs := match padOpt with | some bp => (bsL.push bp) ++ bsR | none => bsL
                      let some baseF := Online.sumFArr hMap (#[fSSS, fL, fR] ++ fsLf) | throw "a3elp_baseF"
                      let gCnt := 1 + gL + gR
                      let gBonus := if c.gThr > 0 && gCnt ≥ c.gThr then c.lamG else 0
                      let pats := Online.expandLpPats bsL.size bsR.size c.e1 c.e2
                      let stF ← forIn (m := Except String) pats stE (fun pat stF => do
                        let some bSum := Online.sumBPat cMap p.ooCutSep allBs pat | throw "a3elp_b"
                        let pLi := Online.pairIdxOf c.pairs pat.pL; let pRi := Online.pairIdxOf c.pairs pat.pR
                        let stG ← forIn (m := Except String) tauBnd stF (fun tau stG => do
                          if !(if !isD1Prune then true else activeTaus.any (· == tau)) then pure (.yield stG)
                          else
                            let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "a3elp_ti"
                            let some dssV := Online.getF hMap (Online.mkDSSFace p s1 s2 tau ekSS) | throw "a3elp_dss"
                            let some q3b := (qbMap.getOpt (s1, tau, sT.gbL)).map Int.toNat | throw "a3elp_q3"
                            let some q1b := (qbMap.getOpt (s2, tau, sT.gbR)).map Int.toNat | throw "a3elp_q1"
                            let w := svPi + dssV + baseF + bSum + c.lamEar + gBonus -
                              (c.X.getD ti 0 + c.A + Int.ofNat gCnt * c.Bp + c.Leaf + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2)
                            let q3 := q3b * c.nP + pLi; let q1 := q1b * c.nP + pRi
                            let stH ← forIn (m := Except String) [0:c.nPB] stG (fun pb stH => do
                              if pi2.getD (pb * c.nQ + q3) 0 + w > pi0.getD (pb * c.nQ + q1) 0 then throw "a3elp"
                              pure (.yield { stH with nEdges := stH.nEdges + 1 }))
                            pure (.yield stH))
                        pure (.yield stG))
                      pure (.yield stF))
                  pure (.yield stE))
                pure (.yield stD)
              else pure (.yield stC)
            else
              let stC ← forIn (m := Except String) [0:min p.gMax p.s1gMax + 1] stB (fun gT stC => do
                if p.reg == 0 && gT < 1 then pure (.yield stC)
                else
                  let sh := Online.buildEar1StdShape p s1 s2 gT
                  let some psvT := dm.pMap.getOpt sh.svT | throw "a3es_psv"
                  let svPi := VoronoiK2.upperPiRat (-2 * psvT) c.den
                  let gBonus := if c.gThr > 0 && gT ≥ c.gThr then c.lamG else 0
                  let pats := Online.expandNormPats sh.bsBase.size c.e1 c.e2 0
                  let stD ← forIn (m := Except String) pats stC (fun pat stD => do
                    let some fSum := Online.sumFArrOO hMap p.ooCutSep 3 sh.fsBase sh.bsBase pat | throw "a3es_f"
                    let some bSum := Online.sumBPat cMap p.ooCutSep sh.bsBase pat | throw "a3es_b"
                    let pLi := Online.pairIdxOf c.pairs pat.pL; let pRi := Online.pairIdxOf c.pairs pat.pR
                    let stE ← forIn (m := Except String) tauBnd stD (fun tau stE => do
                      if !(if !isD1Prune then true else activeTaus.any (· == tau)) then pure (.yield stE)
                      else
                        let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "a3es_ti"
                        let some dssV := Online.getF hMap (Online.mkDSSFace p s1 s2 tau sh.ekSS) | throw "a3es_dss"
                        let some q3b := (qbMap.getOpt (s1, tau, sh.gbT)).map Int.toNat | throw "a3es_q3"
                        let some q1b := (qbMap.getOpt (s2, tau, sh.gbT)).map Int.toNat | throw "a3es_q1"
                        let mCost :=
                          if c.mTau && pat.nc1 == 1 then c.mAlpha.getD (Online.mAlphaIndex p tau 0) 0
                          else Int.ofNat pat.nc1 * c.M
                        let w := svPi + dssV + fSum + bSum + c.lamEar + gBonus -
                          (c.X.getD ti 0 + c.A + Int.ofNat gT * c.Bp + mCost + Int.ofNat pat.nc2 * c.Me2)
                        let q3 := q3b * c.nP + pLi; let q1 := q1b * c.nP + pRi
                        let stF ← forIn (m := Except String) [0:c.nPB] stE (fun pb stF => do
                          if pi2.getD (pb * c.nQ + q3) 0 + w > pi0.getD (pb * c.nQ + q1) 0 then throw "a3es"
                          pure (.yield { stF with nEdges := stF.nEdges + 1 }))
                        pure (.yield stF))
                    pure (.yield stE))
                  pure (.yield stD))
              pure (.yield stC))
          pure (.yield stB))
      else pure st0) = Except.ok st1) :
    (if env.c.allowS1 then
      streamAllOpt (a3EarItems env) (a3EarEdgeOf env) (a3EdgeOk env)
    else true) = true := by
  rw [hallowS1]
  by_cases haS : c.allowS1 = true
  · simp only [haS, ↓reduceIte] at hok ⊢
    have hnPBEnv : env.c.nPB = if env.c.useN3 then 2 else 1 := by rw [hnPB, hnPB_def, huseN3]
    have hPairLt : ∀ pr, pairIdxOf env.c.pairs pr < env.c.nP := fun pr => by
      rw [hnP_def, hpairs_def]; exact pairIdxOf_lt_of_getPairs _ _ _ pr
    -- Generic inner check: `a3EdgeOk` from a single NK `a3Ear` item
    have hEdgeCheck : ∀ (pbB : Bool) (hpbM : pbB ∈ env.pbList) (s1 s2 tip : Online.DPState)
        (pat : Online.CutPat) (tau : Online.VKey)
        (svT : Online.VKey) (ekSS : Online.EKey) (fsBase : Array Online.FKey) (bsAll : Array Online.BBase)
        (patsKB : Array CutPat) (gCnt lfCnt gbL gbR : Nat)
        (psvT fTot bTot dssV : Int) (ti q3b q1b : Nat) (ooSep : Nat)
        (hshape : a3EarShapeOf env (toKBDPState s1) (toKBDPState s2) (toKBDPState tip) =
          (toKBVKey svT, toKBEKey ekSS, fsBase.map toKBFKey, bsAll.map toKBBBase, patsKB, gCnt, lfCnt, gbL, gbR))
        (hooEq : (if env.c.a == 1 then 0 else env.p.ooCutSep) = ooSep)
        (hpsv : dm.pMap.getOpt svT = some psvT)
        (hfOO : Online.sumFArrOO hMap ooSep 3 fsBase bsAll pat = some fTot)
        (hbS : Online.sumBPat cMap ooSep bsAll pat = some bTot)
        (hti : (tauAllIdx.getOpt tau).map Int.toNat = some ti)
        (hdss : hMap.getOpt (Online.mkDSSFace p s1 s2 tau ekSS) = some dssV)
        (hq3 : (qbMap.getOpt (s1, tau, gbL)).map Int.toNat = some q3b)
        (hq1 : (qbMap.getOpt (s2, tau, gbR)).map Int.toNat = some q1b)
        (hineq : ∀ pb < c.nPB,
          let mCost := if c.mTau && pat.nc1 == 1 then c.mAlpha.getD (Online.mAlphaIndex p tau 0) 0 else Int.ofNat pat.nc1 * c.M
          let gBonus := if c.gThr > 0 && gCnt ≥ c.gThr then c.lamG else 0
          let w := VoronoiK2.upperPiRat (-2 * psvT) c.den + dssV + fTot + bTot + c.lamEar + gBonus -
            (c.X.getD ti 0 + c.A + Int.ofNat gCnt * c.Bp + Int.ofNat lfCnt * c.Leaf + mCost + Int.ofNat pat.nc2 * c.Me2)
          pi2.getD (pb * c.nQ + (q3b * c.nP + Online.pairIdxOf c.pairs pat.pL)) 0 + w ≤
            pi0.getD (pb * c.nQ + (q1b * c.nP + Online.pairIdxOf c.pairs pat.pR)) 0),
        ∃ b, a3EarEdgeOf env (pbB, toKBDPState s1, toKBDPState s2, toKBDPState tip, toKBCutPat pat, toKBVKey tau) = some b ∧
          a3EdgeOk env b = true := by
      intro pbB hpbM s1 s2 tip pat tau svT ekSS fsBase bsAll patsKB gCnt lfCnt gbL gbR psvT fTot bTot dssV ti q3b q1b ooSep
        hshape hooEq hpsv hfOO hbS hti hdss hq3 hq1 hineq
      obtain ⟨fIdxsT, pIdxsT, hrfT, _⟩ := sumFArrOO_to_resolveFaceList hFace hPad hfOO
      obtain ⟨bIdxs, hrb⟩ := sumBPat_to_resolveBndList hBnd hbS
      obtain ⟨htiKB, htiLt⟩ := hgetTau tau ti hti
      obtain ⟨hq3KB, hq3Lt⟩ := hgetQB s1 tau gbL q3b hq3
      obtain ⟨hq1KB, hq1Lt⟩ := hgetQB s2 tau gbR q1b hq1
      have hdssTag : (Online.mkDSSFace p s1 s2 tau ekSS).tag ≠ Online.tPAD := by
        unfold Online.mkDSSFace; split_ifs <;> (rw [nk_canonFKey_tag]; decide)
      obtain ⟨fDss, hfDss⟩ := hFace _ dssV hdssTag hdss
      have hrf : resolveFaceList env
          (mkDSSFace env.p (toKBDPState s1) (toKBDPState s2) (toKBVKey tau) (toKBEKey ekSS) ::
            (applyFanCutPat ooSep 3 (fsBase.map toKBFKey) (bsAll.map toKBBBase) (toKBCutPat pat)).1) =
          some (fDss :: fIdxsT, pIdxsT, dssV + fTot) := by
        unfold resolveFaceList; dsimp only [Bind.bind]
        rw [hrfT, Option.bind_some, hp, mkDSSFace_eq]
        have hnp : ((toKBFKey (Online.mkDSSFace p s1 s2 tau ekSS)).tag == tPAD) = false :=
          beq_false_of_ne hdssTag
        simp only [hnp, Bool.false_eq_true, ↓reduceIte, hfDss]; rfl
      have hrb' : resolveBndList env
          (applyFanCutPat ooSep 3 (fsBase.map toKBFKey) (bsAll.map toKBBBase) (toKBCutPat pat)).2 =
          some (bIdxs, bTot) := by
        unfold applyFanCutPat; exact hrb
      have hEdge : a3EarEdgeOf env (pbB, toKBDPState s1, toKBDPState s2, toKBDPState tip, toKBCutPat pat, toKBVKey tau) =
          some (⟨env.stateIdx .l2 pbB q3b (pairIdxOf env.c.pairs (toKBCutPat pat).pL),
            env.stateIdx .l0 pbB q1b (pairIdxOf env.c.pairs (toKBCutPat pat).pR),
            .a3Ear, (fDss :: fIdxsT).toArray, bIdxs.toArray, pIdxsT.toArray, -2 * psvT,
            DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a3EarExtraConst (baseCertOfEnv env #[]) ti gCnt lfCnt (toKBCutPat pat).nc1 (toKBCutPat pat).nc2
              (if env.c.mTau && (toKBCutPat pat).nc1 == 1 then some (mAlphaIndex env.p (toKBVKey tau) 0) else none),
            false, false⟩,
            DiskCovering.N30.Lower.Energy.FlowDuality.upperPiRat (-2 * psvT) env.c.den + (dssV + fTot) + bTot +
              DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a3EarExtraConst (baseCertOfEnv env #[]) ti gCnt lfCnt (toKBCutPat pat).nc1 (toKBCutPat pat).nc2
                (if env.c.mTau && (toKBCutPat pat).nc1 == 1 then some (mAlphaIndex env.p (toKBVKey tau) 0) else none)) := by
        unfold a3EarEdgeOf; dsimp only [Bind.bind]
        rw [hshape, hpMap, hpsv, Option.bind_some, hooEq, hrf, Option.bind_some, hrb', Option.bind_some,
          htiKB, Option.bind_some, hq3KB, Option.bind_some, hq1KB]; rfl
      refine ⟨_, hEdge, ?_⟩
      dsimp only [a3EdgeOk, SliceEnv.stateIdx]
      have hpLiEq : pairIdxOf env.c.pairs (toKBCutPat pat).pL = Online.pairIdxOf c.pairs pat.pL := by
        rw [hpairs]; exact pairIdxOf_eq c.pairs pat.pL
      have hpRiEq : pairIdxOf env.c.pairs (toKBCutPat pat).pR = Online.pairIdxOf c.pairs pat.pR := by
        rw [hpairs]; exact pairIdxOf_eq c.pairs pat.pR
      have hidx2 : (if env.c.useN3 && pbB then 1 else 0) * env.c.nQ + (q3b * env.c.nP + pairIdxOf env.c.pairs (toKBCutPat pat).pL) < env.nL :=
        env_baseIdx_lt hnPBEnv hnQ_def hq3Lt (hPairLt _)
      have hidx0 : (if env.c.useN3 && pbB then 1 else 0) * env.c.nQ + (q1b * env.c.nP + pairIdxOf env.c.pairs (toKBCutPat pat).pR) < env.nL :=
        env_baseIdx_lt hnPBEnv hnQ_def hq1Lt (hPairLt _)
      have hpbLt : (if c.useN3 && pbB then 1 else 0) < c.nPB := by
        rw [← hnPB, ← huseN3]; exact pb_mem_pbList_lt hnPBEnv hpbM
      simp only [Nat.add_sub_cancel_left, hidx2, hidx0, decide_true, beq_self_eq_true, Bool.and_self, Bool.true_and]
      rw [hpi0, hpi2, hnQ, hnP, huseN3, hpLiEq, hpRiEq, decide_eq_true_eq]
      unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a3EarExtraConst DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.mAlphaCost baseCertOfEnv
      dsimp only
      rw [hXget ti htiLt, hden, hA, hBp, hLeaf, hM, hMe2, hlamEar, hlamG, hgThr, hmTau, hmAlpha, hp, mAlphaIndex_eq, ← upperPiRat_eq]
      have h := hineq (if c.useN3 && pbB then 1 else 0) hpbLt
      dsimp only at h
      have hnc1 : (toKBCutPat pat).nc1 = pat.nc1 := rfl
      have hnc2 : (toKBCutPat pat).nc2 = pat.nc2 := rfl
      rw [hnc1, hnc2]
      by_cases hmt : (c.mTau && pat.nc1 == 1) = true <;>
      by_cases hgB : (0 < c.gThr && c.gThr ≤ gCnt) = true
      · simp only [hmt, hgB, ↓reduceIte, Int.ofNat_eq_natCast] at h ⊢; omega
      · simp only [hmt, hgB, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast] at h ⊢; omega
      · simp only [hmt, hgB, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast] at h ⊢; omega
      · simp only [hmt, hgB, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast] at h ⊢; omega
    let QNorm (s1 s2 : Online.DPState) (gT : Nat) : Prop :=
      let sT : Online.DPState := ⟨false, 0, gT, 0, 0⟩
      let ekSS := Online.ssKeyLp s1 s2
      let oL := Online.oSharedLp s1.gbR sT.gbL; let oR := Online.oSharedLp sT.gbR s2.gbL
      let ekL := Online.ssKeyLp s1 sT; let ekR := Online.ssKeyLp sT s2
      let fSSS := Online.canonFKey Online.tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
      let fL := Online.canonFKey Online.tSSO ⟨s1.sv, some (Online.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (Online.soKeyLp s1 true oL), 1⟩
      let fR := Online.canonFKey Online.tSSO ⟨sT.sv, some (Online.soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (Online.soKeyLp sT true oR), 1⟩
      let (fFan, bFan, _, _) := Online.sooFanLp sT s1.gbR s2.gbL
      ∃ psvT baseF, dm.pMap.getOpt sT.sv = some psvT ∧
        Online.sumFArr hMap (#[fSSS, fL, fR] ++ fFan) = some baseF ∧
        ∀ pat ∈ (Online.expandNormPats bFan.size c.e1 c.e2 1).toList,
          ∃ bSum, Online.sumBPat cMap p.ooCutSep bFan pat = some bSum ∧
            ∀ tau ∈ tauBnd.toList, (if !isD1Prune then true else activeTaus.any (· == tau)) = true →
              ∃ ti dssV q3b q1b,
                (tauAllIdx.getOpt tau).map Int.toNat = some ti ∧
                hMap.getOpt (Online.mkDSSFace p s1 s2 tau ekSS) = some dssV ∧
                (qbMap.getOpt (s1, tau, sT.gbL)).map Int.toNat = some q3b ∧
                (qbMap.getOpt (s2, tau, sT.gbR)).map Int.toNat = some q1b ∧
                ∀ pb < c.nPB,
                  let w := VoronoiK2.upperPiRat (-2 * psvT) c.den + dssV + baseF + bSum + c.lamEar +
                    (if c.gThr > 0 && gT ≥ c.gThr then c.lamG else 0) -
                    (c.X.getD ti 0 + c.A + Int.ofNat gT * c.Bp + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2)
                  pi2.getD (pb * c.nQ + (q3b * c.nP + Online.pairIdxOf c.pairs pat.pL)) 0 + w ≤
                    pi0.getD (pb * c.nQ + (q1b * c.nP + Online.pairIdxOf c.pairs pat.pR)) 0
    have hall := (forIn_array_except_forall (I := fun _ => True)
      (Q := fun s1 => (isD1Prune && s1.xb != 0) = false →
        ∀ s2 ∈ sigs.toList, (isD1Prune && s2.xb != 0) = false → (c.a == 1 && s1.isLp && s2.isLp) = false →
          ((c.a == 1) = true →
            (∀ gT < min p.gMax p.s1gMax + 1, QNorm s1 s2 gT) ∧
            ((!s1.isLp && !s2.isLp) = true →
              ∀ gL < p.gLpMax + 1, ∀ gR < p.gLpMax + 1 - gL,
                (1 + gL + gR > p.s1gMax + 1 && c.e1 == 0 && c.e2 == 0) = false →
                let sT : Online.DPState := ⟨true, 0, 0, gL, gR⟩
                let ekSS := Online.ssKeyLp s1 s2
                let oL := Online.oSharedLp s1.gbR sT.gbL; let oR := Online.oSharedLp sT.gbR s2.gbL
                let ekL := Online.ssKeyLp s1 sT; let ekR := Online.ssKeyLp sT s2
                let fSSS := Online.canonFKey Online.tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
                let fL := Online.canonFKey Online.tSSO ⟨s1.sv, some (Online.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (Online.soKeyLp s1 true oL), 1⟩
                let fR := Online.canonFKey Online.tSSO ⟨sT.sv, some (Online.soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (Online.soKeyLp sT true oR), 1⟩
                let (fsLf, bsL, padOpt, bsR) := Online.sooFanLp sT s1.gbR s2.gbL
                let allBs := match padOpt with | some bp => (bsL.push bp) ++ bsR | none => bsL
                ∃ psvT baseF, dm.pMap.getOpt sT.sv = some psvT ∧
                  Online.sumFArr hMap (#[fSSS, fL, fR] ++ fsLf) = some baseF ∧
                  ∀ pat ∈ (Online.expandLpPats bsL.size bsR.size c.e1 c.e2).toList,
                    ∃ bSum, Online.sumBPat cMap p.ooCutSep allBs pat = some bSum ∧
                      ∀ tau ∈ tauBnd.toList, (if !isD1Prune then true else activeTaus.any (· == tau)) = true →
                        ∃ ti dssV q3b q1b,
                          (tauAllIdx.getOpt tau).map Int.toNat = some ti ∧
                          hMap.getOpt (Online.mkDSSFace p s1 s2 tau ekSS) = some dssV ∧
                          (qbMap.getOpt (s1, tau, sT.gbL)).map Int.toNat = some q3b ∧
                          (qbMap.getOpt (s2, tau, sT.gbR)).map Int.toNat = some q1b ∧
                          ∀ pb < c.nPB,
                            let gCnt := 1 + gL + gR
                            let w := VoronoiK2.upperPiRat (-2 * psvT) c.den + dssV + baseF + bSum + c.lamEar +
                              (if c.gThr > 0 && gCnt ≥ c.gThr then c.lamG else 0) -
                              (c.X.getD ti 0 + c.A + Int.ofNat gCnt * c.Bp + c.Leaf + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2)
                            pi2.getD (pb * c.nQ + (q3b * c.nP + Online.pairIdxOf c.pairs pat.pL)) 0 + w ≤
                              pi0.getD (pb * c.nQ + (q1b * c.nP + Online.pairIdxOf c.pairs pat.pR)) 0)) ∧
          ((c.a == 1) = false →
            ∀ gT < min p.gMax p.s1gMax + 1, (p.reg == 0 && gT < 1) = false →
              let sh := Online.buildEar1StdShape p s1 s2 gT
              ∃ psvT, dm.pMap.getOpt sh.svT = some psvT ∧
                ∀ pat ∈ (Online.expandNormPats sh.bsBase.size c.e1 c.e2 0).toList,
                  ∃ fSum bSum,
                    Online.sumFArrOO hMap p.ooCutSep 3 sh.fsBase sh.bsBase pat = some fSum ∧
                    Online.sumBPat cMap p.ooCutSep sh.bsBase pat = some bSum ∧
                    ∀ tau ∈ tauBnd.toList, (if !isD1Prune then true else activeTaus.any (· == tau)) = true →
                      ∃ ti dssV q3b q1b,
                        (tauAllIdx.getOpt tau).map Int.toNat = some ti ∧
                        hMap.getOpt (Online.mkDSSFace p s1 s2 tau sh.ekSS) = some dssV ∧
                        (qbMap.getOpt (s1, tau, sh.gbT)).map Int.toNat = some q3b ∧
                        (qbMap.getOpt (s2, tau, sh.gbT)).map Int.toNat = some q1b ∧
                        ∀ pb < c.nPB,
                          let mCost := if c.mTau && pat.nc1 == 1 then c.mAlpha.getD (Online.mAlphaIndex p tau 0) 0 else Int.ofNat pat.nc1 * c.M
                          let w := VoronoiK2.upperPiRat (-2 * psvT) c.den + dssV + fSum + bSum + c.lamEar +
                            (if c.gThr > 0 && gT ≥ c.gThr then c.lamG else 0) -
                            (c.X.getD ti 0 + c.A + Int.ofNat gT * c.Bp + mCost + Int.ofNat pat.nc2 * c.Me2)
                          pi2.getD (pb * c.nQ + (q3b * c.nP + Online.pairIdxOf c.pairs pat.pL)) 0 + w ≤
                            pi0.getD (pb * c.nQ + (q1b * c.nP + Online.pairIdxOf c.pairs pat.pR)) 0))
      trivial
      (fun s1 _ _ _ => by
        dsimp only [Bind.bind, Except.bind]
        by_cases h1 : (isD1Prune && s1.xb != 0) = true
        · simp only [h1, ↓reduceIte, Pure.pure, Except.pure]; exact ⟨trivial, fun h => by cases h⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          cases hs2 : forIn (m := Except String) sigs _ _ with
          | error _ => trivial
          | ok _ =>
            refine ⟨trivial, fun _ => ?_⟩
            exact (forIn_array_except_forall (I := fun _ => True) (Q := fun s2 => _) trivial
              (fun s2 _ _ _ => by
                by_cases h2 : (isD1Prune && s2.xb != 0) = true
                · simp only [h2, ↓reduceIte, Pure.pure, Except.pure]; exact ⟨trivial, fun h => by cases h⟩
                · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                  by_cases h3 : (c.a == 1 && s1.isLp && s2.isLp) = true
                  · simp only [h3, ↓reduceIte, Pure.pure, Except.pure]; exact ⟨trivial, fun _ h => by cases h⟩
                  · simp only [h3, Bool.false_eq_true, ↓reduceIte]
                    by_cases ha1 : (c.a == 1) = true
                    · simp only [ha1, ↓reduceIte]
                      cases hgT : forIn (m := Except String) [0:min p.gMax p.s1gMax + 1] _ _ with
                      | error _ => trivial
                      | ok stC =>
                        have hNorm : ∀ gT, 0 ≤ gT → gT < min p.gMax p.s1gMax + 1 → QNorm s1 s2 gT :=
                          (forIn_range_except_forall (I := fun _ => True) trivial
                            (fun gT _ _ _ _ => by
                              dsimp only [Online.getF, QNorm]
                              cases hpsv : dm.pMap.getOpt (Online.DPState.sv ⟨false, 0, gT, 0, 0⟩) with
                              | none => trivial
                              | some psvT =>
                                dsimp only
                                cases hbf : Online.sumFArr hMap _ with
                                | none => trivial
                                | some baseF =>
                                  dsimp only
                                  cases hpats : forIn (m := Except String) (Online.expandNormPats _ c.e1 c.e2 1) _ _ with
                                  | error _ => trivial
                                  | ok _ =>
                                    refine ⟨trivial, psvT, baseF, rfl, rfl, ?_⟩
                                    exact (forIn_array_except_forall (I := fun _ => True) (Q := fun pat => _) trivial
                                      (fun pat _ _ _ => by
                                        cases hb : Online.sumBPat cMap p.ooCutSep _ pat with
                                        | none => trivial
                                        | some bSum =>
                                          dsimp only
                                          cases ht : forIn (m := Except String) tauBnd _ _ with
                                          | error _ => trivial
                                          | ok _ =>
                                            refine ⟨trivial, bSum, rfl, ?_⟩
                                            exact (forIn_array_except_forall (I := fun _ => True) (Q := fun tau => _) trivial
                                              (fun tau _ _ _ => by
                                                by_cases hta : (if !isD1Prune then true else activeTaus.any (· == tau)) = true
                                                · simp only [hta, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                  cases hti : (tauAllIdx.getOpt tau).map Int.toNat with
                                                  | none => trivial
                                                  | some ti =>
                                                    cases hdss : hMap.getOpt _ with
                                                    | none => trivial
                                                    | some dssV =>
                                                      cases hq3 : (qbMap.getOpt (s1, tau, _)).map Int.toNat with
                                                      | none => trivial
                                                      | some q3b =>
                                                        cases hq1 : (qbMap.getOpt (s2, tau, _)).map Int.toNat with
                                                        | none => trivial
                                                        | some q1b =>
                                                          dsimp only
                                                          cases hpb : forIn (m := Except String) [0:c.nPB] _ _ with
                                                          | error _ => trivial
                                                          | ok _ => exact ⟨trivial, fun _ => ⟨ti, dssV, q3b, q1b, rfl, rfl, rfl, rfl, forIn_pb_le hpb⟩⟩
                                                · simp only [Bool.eq_false_iff.mpr hta, Bool.not_false, ↓reduceIte, Pure.pure, Except.pure]
                                                  exact ⟨trivial, fun h => by cases h⟩) ht).2) hpats).2) hgT).2
                        by_cases hnlp : (!s1.isLp && !s2.isLp) = true
                        · simp only [hnlp, ↓reduceIte]
                          cases hgL : forIn (m := Except String) [0:p.gLpMax + 1] stC _ with
                          | error _ => trivial
                          | ok _ =>
                            refine ⟨trivial, fun _ _ => ⟨fun _ => ⟨fun gT hg => hNorm gT (Nat.zero_le _) hg, fun _ => ?_⟩, fun h => by cases h⟩⟩
                            exact (forIn_range0_except_forall (I := fun _ => True) (Q := fun gL => _) trivial
                              (fun gL _ _ _ => by
                                cases hgR : forIn (m := Except String) [0:p.gLpMax + 1 - gL] _ _ with
                                | error _ => trivial
                                | ok _ =>
                                  refine ⟨trivial, ?_⟩
                                  exact (forIn_range0_except_forall (I := fun _ => True) (Q := fun gR => _) trivial
                                    (fun gR _ _ _ => by
                                      by_cases hsk : (1 + gL + gR > p.s1gMax + 1 && c.e1 == 0 && c.e2 == 0) = true
                                      · simp only [hsk, ↓reduceIte, Pure.pure, Except.pure]; exact ⟨trivial, fun h => by cases h⟩
                                      · simp only [hsk, Bool.false_eq_true, ↓reduceIte, Online.getF]
                                        cases hpsv : dm.pMap.getOpt (Online.DPState.sv ⟨true, 0, 0, gL, gR⟩) with
                                        | none => trivial
                                        | some psvT =>
                                          dsimp only
                                          cases hbf : Online.sumFArr hMap _ with
                                          | none => trivial
                                          | some baseF =>
                                            dsimp only
                                            cases hpats : forIn (m := Except String) (Online.expandLpPats _ _ c.e1 c.e2) _ _ with
                                            | error _ => trivial
                                            | ok _ =>
                                              refine ⟨trivial, fun _ => ⟨psvT, baseF, rfl, rfl, ?_⟩⟩
                                              exact (forIn_array_except_forall (I := fun _ => True) (Q := fun pat => _) trivial
                                                (fun pat _ _ _ => by
                                                  cases hb : Online.sumBPat cMap p.ooCutSep _ pat with
                                                  | none => trivial
                                                  | some bSum =>
                                                    dsimp only
                                                    cases ht : forIn (m := Except String) tauBnd _ _ with
                                                    | error _ => trivial
                                                    | ok _ =>
                                                      refine ⟨trivial, bSum, rfl, ?_⟩
                                                      exact (forIn_array_except_forall (I := fun _ => True) (Q := fun tau => _) trivial
                                                        (fun tau _ _ _ => by
                                                          by_cases hta : (if !isD1Prune then true else activeTaus.any (· == tau)) = true
                                                          · simp only [hta, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                            cases hti : (tauAllIdx.getOpt tau).map Int.toNat with
                                                            | none => trivial
                                                            | some ti =>
                                                              cases hdss : hMap.getOpt _ with
                                                              | none => trivial
                                                              | some dssV =>
                                                                cases hq3 : (qbMap.getOpt (s1, tau, (⟨true, 0, 0, gL, gR⟩ : Online.DPState).gbL)).map Int.toNat with
                                                                | none => trivial
                                                                | some q3b =>
                                                                  cases hq1 : (qbMap.getOpt (s2, tau, (⟨true, 0, 0, gL, gR⟩ : Online.DPState).gbR)).map Int.toNat with
                                                                  | none => trivial
                                                                  | some q1b =>
                                                                    dsimp only
                                                                    cases hpb : forIn (m := Except String) [0:c.nPB] _ _ with
                                                                    | error _ => trivial
                                                                    | ok _ => exact ⟨trivial, fun _ => ⟨ti, dssV, q3b, q1b, rfl, rfl, rfl, rfl, forIn_pb_le hpb⟩⟩
                                                          · simp only [Bool.eq_false_iff.mpr hta, Bool.not_false, ↓reduceIte, Pure.pure, Except.pure]
                                                            exact ⟨trivial, fun h => by cases h⟩) ht).2) hpats).2) hgR).2) hgL).2
                        · simp only [hnlp, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure]
                          exact ⟨trivial, fun _ _ => ⟨fun _ => ⟨fun gT hg => hNorm gT (Nat.zero_le _) hg, False.elim⟩, fun h => by cases h⟩⟩
                    · simp only [ha1, Bool.false_eq_true, ↓reduceIte]
                      cases hgT : forIn (m := Except String) [0:min p.gMax p.s1gMax + 1] _ _ with
                      | error _ => trivial
                      | ok _ =>
                        refine ⟨trivial, fun _ _ => ⟨False.elim, fun _ => ?_⟩⟩
                        exact (forIn_range0_except_forall (I := fun _ => True) (Q := fun gT => _) trivial
                          (fun gT _ _ _ => by
                            by_cases hreg : (p.reg == 0 && gT < 1) = true
                            · simp only [hreg, ↓reduceIte, Pure.pure, Except.pure]; exact ⟨trivial, fun h => by cases h⟩
                            · simp only [hreg, Bool.false_eq_true, ↓reduceIte, Online.getF]
                              cases hpsv : dm.pMap.getOpt (Online.buildEar1StdShape p s1 s2 gT).svT with
                              | none => trivial
                              | some psvT =>
                                dsimp only
                                cases hpats : forIn (m := Except String) (Online.expandNormPats _ c.e1 c.e2 0) _ _ with
                                | error _ => trivial
                                | ok _ =>
                                  refine ⟨trivial, fun _ => ⟨psvT, rfl, ?_⟩⟩
                                  exact (forIn_array_except_forall (I := fun _ => True) (Q := fun pat => _) trivial
                                    (fun pat _ _ _ => by
                                      cases hf : Online.sumFArrOO hMap p.ooCutSep 3 _ _ pat with
                                      | none => trivial
                                      | some fSum =>
                                        dsimp only
                                        cases hb : Online.sumBPat cMap p.ooCutSep _ pat with
                                        | none => trivial
                                        | some bSum =>
                                          dsimp only
                                          cases ht : forIn (m := Except String) tauBnd _ _ with
                                          | error _ => trivial
                                          | ok _ =>
                                            refine ⟨trivial, fSum, bSum, rfl, rfl, ?_⟩
                                            exact (forIn_array_except_forall (I := fun _ => True) (Q := fun tau => _) trivial
                                              (fun tau _ _ _ => by
                                                by_cases hta : (if !isD1Prune then true else activeTaus.any (· == tau)) = true
                                                · simp only [hta, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                  cases hti : (tauAllIdx.getOpt tau).map Int.toNat with
                                                  | none => trivial
                                                  | some ti =>
                                                    cases hdss : hMap.getOpt _ with
                                                    | none => trivial
                                                    | some dssV =>
                                                      cases hq3 : (qbMap.getOpt (s1, tau, _)).map Int.toNat with
                                                      | none => trivial
                                                      | some q3b =>
                                                        cases hq1 : (qbMap.getOpt (s2, tau, _)).map Int.toNat with
                                                        | none => trivial
                                                        | some q1b =>
                                                          dsimp only
                                                          cases hpb : forIn (m := Except String) [0:c.nPB] _ _ with
                                                          | error _ => trivial
                                                          | ok _ => exact ⟨trivial, fun _ => ⟨ti, dssV, q3b, q1b, rfl, rfl, rfl, rfl, forIn_pb_le hpb⟩⟩
                                                · simp only [Bool.eq_false_iff.mpr hta, Bool.not_false, ↓reduceIte, Pure.pure, Except.pure]
                                                  exact ⟨trivial, fun h => by cases h⟩) ht).2) hpats).2) hgT).2) hs2).2)
      hok).2
    -- Discharge `streamAllOpt (a3EarItems env) (a3EarEdgeOf env) (a3EdgeOk env)`
    unfold streamAllOpt a3EarItems
    rw [hallowS1, haS]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, hsigs, htauBnd, Array.toList_map]
    intro it hit
    obtain ⟨s1KB, hs1KB, hit1⟩ := List.mem_flatMap.mp hit
    obtain ⟨s1, hs1Mem, rfl⟩ := List.mem_map.mp hs1KB
    by_cases h1 : (isD1Prune && s1.xb != 0) = true
    · have h1' : (env.isD1Prune && (toKBDPState s1).xb != 0) = true := by rw [hpr]; exact h1
      simp [h1'] at hit1
    · have h1F : (isD1Prune && s1.xb != 0) = false := Bool.eq_false_iff.mpr h1
      have h1F' : (env.isD1Prune && (toKBDPState s1).xb != 0) = false := by rw [hpr]; exact h1F
      simp only [h1F', Bool.false_eq_true, ↓reduceIte] at hit1
      obtain ⟨s2KB, hs2KB, hit2⟩ := List.mem_flatMap.mp hit1
      obtain ⟨s2, hs2Mem, rfl⟩ := List.mem_map.mp hs2KB
      by_cases h2 : ((isD1Prune && s2.xb != 0) || (c.a == 1 && s1.isLp && s2.isLp)) = true
      · have h2' : ((env.isD1Prune && (toKBDPState s2).xb != 0) || (env.c.a == 1 && (toKBDPState s1).isLp && (toKBDPState s2).isLp)) = true := by
          rw [hpr, ha]; exact h2
        simp [h2'] at hit2
      · have h2F := Bool.eq_false_iff.mpr h2
        have h2F' : ((env.isD1Prune && (toKBDPState s2).xb != 0) || (env.c.a == 1 && (toKBDPState s1).isLp && (toKBDPState s2).isLp)) = false := by
          rw [hpr, ha]; exact h2F
        simp only [h2F', Bool.false_eq_true, ↓reduceIte] at hit2
        simp only [Bool.or_eq_false_iff] at h2F
        obtain ⟨tipKB, htipMem, hit3⟩ := List.mem_flatMap.mp hit2
        obtain ⟨patKB, hpatMem, hit4⟩ := List.mem_flatMap.mp hit3
        obtain ⟨tauKB, htauKB, hit5⟩ := List.mem_flatMap.mp hit4
        obtain ⟨htauM, htauAct⟩ := List.mem_filter.mp htauKB
        obtain ⟨tau, htauMem, rfl⟩ := List.mem_map.mp htauM
        obtain ⟨pbB, hpbMem, rfl⟩ := List.mem_map.mp hit5
        rw [hact tau] at htauAct
        have hpair := hall s1 hs1Mem h1F s2 hs2Mem h2F.1 h2F.2
        unfold a3EarTipsOf at htipMem
        rw [ha, hp, he1, he2] at htipMem
        by_cases ha1 : (c.a == 1) = true
        · simp only [ha1, ↓reduceIte, List.mem_append] at htipMem
          have hsep0 : p.ooCutSep = 0 := ha1Sep ha1
          have hmtF : c.mTau = false := ha1MTau ha1
          rcases htipMem with hNormM | hLpM
          · obtain ⟨gT, hgTR, rfl⟩ := List.mem_map.mp hNormM
            rw [List.mem_range] at hgTR
            let sT : Online.DPState := ⟨false, 0, gT, 0, 0⟩
            have hshapeN : a3EarShapeOf env (toKBDPState s1) (toKBDPState s2) (toKBDPState sT) =
                (toKBVKey sT.sv, toKBEKey (Online.ssKeyLp s1 s2),
                  (#[Online.canonFKey Online.tSSS ⟨s1.sv, some (Online.ssKeyLp sT s2), 1⟩ ⟨sT.sv, some (Online.ssKeyLp s1 s2), -1⟩ ⟨s2.sv, some (Online.ssKeyLp s1 sT), 1⟩,
                     Online.canonFKey Online.tSSO ⟨s1.sv, some (Online.soKeyLp sT false (Online.oSharedLp s1.gbR sT.gbL)), -1⟩ ⟨Online.oSharedLp s1.gbR sT.gbL, some (Online.ssKeyLp s1 sT), -1⟩ ⟨sT.sv, some (Online.soKeyLp s1 true (Online.oSharedLp s1.gbR sT.gbL)), 1⟩,
                     Online.canonFKey Online.tSSO ⟨sT.sv, some (Online.soKeyLp s2 false (Online.oSharedLp sT.gbR s2.gbL)), -1⟩ ⟨Online.oSharedLp sT.gbR s2.gbL, some (Online.ssKeyLp sT s2), -1⟩ ⟨s2.sv, some (Online.soKeyLp sT true (Online.oSharedLp sT.gbR s2.gbL)), 1⟩] ++
                   (Online.sooFanLp sT s1.gbR s2.gbL).1).map toKBFKey,
                  (Online.sooFanLp sT s1.gbR s2.gbL).2.1.map toKBBBase,
                  (Online.expandNormPats (Online.sooFanLp sT s1.gbR s2.gbL).2.1.size c.e1 c.e2 1).map toKBCutPat,
                  gT, 0, sT.gbL, sT.gbR) := by
              unfold a3EarShapeOf
              rw [ha, ha1]; dsimp only [↓reduceIte]
              rw [he1, he2, dpState_gbL_eq, dpState_gbR_eq, dpState_gbL_eq, dpState_gbR_eq, dpState_sv_eq, dpState_sv_eq, dpState_sv_eq,
                ssKeyLp_eq, ssKeyLp_eq, ssKeyLp_eq, oSharedLp_eq, oSharedLp_eq,
                soKeyLp_eq, soKeyLp_eq, soKeyLp_eq, soKeyLp_eq, sooFanLp_eq]
              have hpadNone : (Online.sooFanLp sT s1.gbR s2.gbL).2.2.1 = none := nk_sooFanLp_pad_none gT s1.gbR s2.gbL
              rw [hpadNone, Option.map_none]
              dsimp only
              rw [Array.size_map, expandNormPats_eq, Array.map_append]
              refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
              rw [array3_map_toKBFKey]
              congr 1; simp only [← canonFKey_eq]; rfl
            rw [show (⟨false, 0, gT, 0, 0⟩ : DPState) = toKBDPState sT from rfl] at hpatMem ⊢
            rw [hshapeN, Array.toList_map] at hpatMem
            obtain ⟨pat, hpatM, rfl⟩ := List.mem_map.mp hpatMem
            obtain ⟨psvT, baseF, hpsv, hbaseF, hpatsAll⟩ := (hpair.1 ha1).1 gT hgTR
            obtain ⟨bSum, hbSum, htauAll⟩ := hpatsAll pat hpatM
            obtain ⟨ti, dssV, q3b, q1b, hti, hdss, hq3, hq1, hineq⟩ := htauAll tau htauMem htauAct
            rw [hsep0] at hbSum
            obtain ⟨bOut, hbEq, hbOk⟩ := hEdgeCheck pbB hpbMem s1 s2 sT pat tau _ _ _ _ _ gT 0 sT.gbL sT.gbR psvT baseF bSum dssV ti q3b q1b 0
              hshapeN (by rw [ha, ha1]; rfl) hpsv
              (by unfold Online.sumFArrOO; exact hbaseF) hbSum hti hdss hq3 hq1
              (fun pb hpb => by
                have h := hineq pb hpb; simp only [hmtF, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast] at h ⊢; omega)
            rw [hbEq]; exact hbOk
          · by_cases hs12 : (s1.isLp || s2.isLp) = true
            · rw [show ((toKBDPState s1).isLp || (toKBDPState s2).isLp) = true from hs12] at hLpM
              simp only [↓reduceIte, List.not_mem_nil] at hLpM
            · have hs12F : (s1.isLp || s2.isLp) = false := Bool.eq_false_iff.mpr hs12
              have hnlp : (!s1.isLp && !s2.isLp) = true := by
                cases h1l : s1.isLp <;> cases h2l : s2.isLp <;> simp [h1l, h2l] at hs12F ⊢
              rw [show ((toKBDPState s1).isLp || (toKBDPState s2).isLp) = false from hs12F] at hLpM
              simp only [Bool.false_eq_true, ↓reduceIte] at hLpM
              obtain ⟨gL, hgLR, hgRM⟩ := List.mem_flatMap.mp hLpM
              obtain ⟨gR, hgRR, hfilt⟩ := List.mem_filterMap.mp hgRM
              rw [List.mem_range] at hgLR hgRR
              dsimp only [toKBAutoParams] at hfilt
              split at hfilt
              · cases hfilt
              · rename_i hcond
                have hskF : (1 + gL + gR > p.s1gMax + 1 && c.e1 == 0 && c.e2 == 0) = false :=
                  Bool.eq_false_iff.mpr hcond
                cases hfilt
                let sT : Online.DPState := ⟨true, 0, 0, gL, gR⟩
                let fFan := (Online.sooFanLp sT s1.gbR s2.gbL).1
                let bsL := (Online.sooFanLp sT s1.gbR s2.gbL).2.1
                let padOpt := (Online.sooFanLp sT s1.gbR s2.gbL).2.2.1
                let bsR := (Online.sooFanLp sT s1.gbR s2.gbL).2.2.2
                let allBs := match padOpt with | some bp => (bsL.push bp) ++ bsR | none => bsL
                obtain ⟨bp, hbpEq⟩ := nk_sooFanLp_pad_some gL gR s1.gbR s2.gbL
                have hshapeL : a3EarShapeOf env (toKBDPState s1) (toKBDPState s2) (toKBDPState sT) =
                    (toKBVKey sT.sv, toKBEKey (Online.ssKeyLp s1 s2),
                      (#[Online.canonFKey Online.tSSS ⟨s1.sv, some (Online.ssKeyLp sT s2), 1⟩ ⟨sT.sv, some (Online.ssKeyLp s1 s2), -1⟩ ⟨s2.sv, some (Online.ssKeyLp s1 sT), 1⟩,
                         Online.canonFKey Online.tSSO ⟨s1.sv, some (Online.soKeyLp sT false (Online.oSharedLp s1.gbR sT.gbL)), -1⟩ ⟨Online.oSharedLp s1.gbR sT.gbL, some (Online.ssKeyLp s1 sT), -1⟩ ⟨sT.sv, some (Online.soKeyLp s1 true (Online.oSharedLp s1.gbR sT.gbL)), 1⟩,
                         Online.canonFKey Online.tSSO ⟨sT.sv, some (Online.soKeyLp s2 false (Online.oSharedLp sT.gbR s2.gbL)), -1⟩ ⟨Online.oSharedLp sT.gbR s2.gbL, some (Online.ssKeyLp sT s2), -1⟩ ⟨s2.sv, some (Online.soKeyLp sT true (Online.oSharedLp sT.gbR s2.gbL)), 1⟩] ++
                       fFan).map toKBFKey,
                      allBs.map toKBBBase,
                      (Online.expandLpPats bsL.size bsR.size c.e1 c.e2).map toKBCutPat,
                      1 + gL + gR, 1, sT.gbL, sT.gbR) := by
                  unfold a3EarShapeOf
                  rw [ha, ha1]; simp only [↓reduceIte]
                  rw [he1, he2, dpState_gbL_eq, dpState_gbR_eq, dpState_gbL_eq, dpState_gbR_eq, dpState_sv_eq, dpState_sv_eq, dpState_sv_eq,
                    ssKeyLp_eq, ssKeyLp_eq, ssKeyLp_eq, oSharedLp_eq, oSharedLp_eq,
                    soKeyLp_eq, soKeyLp_eq, soKeyLp_eq, soKeyLp_eq, sooFanLp_eq]
                  rw [show (Online.sooFanLp sT s1.gbR s2.gbL).2.2.1 = some bp from hbpEq, Option.map_some]
                  dsimp only
                  rw [Array.size_map, Array.size_map, expandLpPats_eq]
                  dsimp only [fFan, bsL, bsR, allBs, padOpt]
                  rw [hbpEq, Array.map_append, Array.map_append, Array.map_push, array3_map_toKBFKey]
                  simp only [← canonFKey_eq]
                  rfl
                rw [show (⟨true, 0, 0, gL, gR⟩ : DPState) = toKBDPState sT from rfl] at hpatMem ⊢
                rw [hshapeL, Array.toList_map] at hpatMem
                obtain ⟨pat, hpatM, rfl⟩ := List.mem_map.mp hpatMem
                obtain ⟨psvT, baseF, hpsv, hbaseF, hpatsAll⟩ := (hpair.1 ha1).2 hnlp gL hgLR gR hgRR hskF
                obtain ⟨bSum, hbSum, htauAll⟩ := hpatsAll pat hpatM
                obtain ⟨ti, dssV, q3b, q1b, hti, hdss, hq3, hq1, hineq⟩ := htauAll tau htauMem htauAct
                rw [hsep0] at hbSum
                obtain ⟨bOut, hbEq, hbOk⟩ := hEdgeCheck pbB hpbMem s1 s2 sT pat tau _ _ _ allBs _ (1 + gL + gR) 1 sT.gbL sT.gbR psvT baseF bSum dssV ti q3b q1b 0
                  hshapeL (by rw [ha, ha1]; rfl) hpsv
                  (by unfold Online.sumFArrOO; exact hbaseF) hbSum hti hdss hq3 hq1
                  (fun pb hpb => by
                    have h := hineq pb hpb; simp only [hmtF, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast] at h ⊢; omega)
                rw [hbEq]; exact hbOk
        · have ha1F : (c.a == 1) = false := Bool.eq_false_iff.mpr ha1
          simp only [ha1F, Bool.false_eq_true, ↓reduceIte] at htipMem
          obtain ⟨gT, hgTR, hfilt⟩ := List.mem_filterMap.mp htipMem
          rw [List.mem_range] at hgTR
          by_cases hreg : (p.reg == 0 && decide (gT < 1)) = true
          · simp only [toKBAutoParams, hreg, ↓reduceIte] at hfilt; cases hfilt
          · have hregF : (p.reg == 0 && decide (gT < 1)) = false := Bool.eq_false_iff.mpr hreg
            simp only [toKBAutoParams, hregF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfilt
            subst hfilt
            let sT : Online.DPState := ⟨false, 0, gT, 0, 0⟩
            let sh := Online.buildEar1StdShape p s1 s2 gT
            have hshapeS : a3EarShapeOf env (toKBDPState s1) (toKBDPState s2) (toKBDPState sT) =
                (toKBVKey sh.svT, toKBEKey sh.ekSS, sh.fsBase.map toKBFKey, sh.bsBase.map toKBBBase,
                  (Online.expandNormPats sh.bsBase.size c.e1 c.e2 0).map toKBCutPat, gT, 0, sh.gbT, sh.gbT) := by
              unfold a3EarShapeOf
              simp only [ha, ha1F, Bool.false_eq_true, ↓reduceIte, hp, he1, he2,
                show (toKBDPState sT).g = gT from rfl, buildEar1StdShape_eq, toKBEar1Shape, Array.size_map, expandNormPats_eq]
              rfl
            rw [show (⟨false, 0, gT, 0, 0⟩ : DPState) = toKBDPState sT from rfl] at hpatMem ⊢
            rw [hshapeS, Array.toList_map] at hpatMem
            obtain ⟨pat, hpatM, rfl⟩ := List.mem_map.mp hpatMem
            obtain ⟨psvT, hpsv, hpatsAll⟩ := hpair.2 ha1F gT hgTR hregF
            obtain ⟨fSum, bSum, hfSum, hbSum, htauAll⟩ := hpatsAll pat hpatM
            obtain ⟨ti, dssV, q3b, q1b, hti, hdss, hq3, hq1, hineq⟩ := htauAll tau htauMem htauAct
            obtain ⟨bOut, hbEq, hbOk⟩ := hEdgeCheck pbB hpbMem s1 s2 sT pat tau sh.svT sh.ekSS sh.fsBase sh.bsBase _ gT 0 sh.gbT sh.gbT psvT fSum bSum dssV ti q3b q1b p.ooCutSep
              hshapeS (by rw [ha, ha1F, hp]; rfl) hpsv hfSum hbSum hti hdss hq3 hq1
              (fun pb hpb => by
                have h := hineq pb hpb; simp only [Int.ofNat_eq_natCast] at h ⊢; omega)
            rw [hbEq]; exact hbOk
  · simp [haS]

/-- Shared single-`kd` step of NK's factored-`C6` `edgeW`/`sigEW` builder. -/
private def nkFc6KdStep (c : Online.SliceCtx) (cMap : Online.FastMap Online.BSpec)
    (b : Online.BBase) (kd : Nat) (st : Array (Array (Array Int)) × Array Int) :
    Id (ForInStep (Array (Array (Array Int)) × Array Int)) := do
  let (tbl, sigEW) := st
  let singleMode := c.e1 + c.e2 == 1
  let mut m00 := c.negInf; let mut m01 := c.negInf; let mut m10 := c.negInf; let mut m11 := c.negInf
  if !((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)) then
    let be : Int := if kd > 0 then 1 else 0
    let mPen := if kd == 1 then c.M else if kd == 2 then c.Me2 else 0
    for bp in (#[0, 1] : Array Nat) do
      if singleMode && be == 1 && bp == 1 then continue
      for bn in (#[0, 1] : Array Nat) do
        if singleMode && ((be == 1 && bn == 1) || (bp == 1 && bn == 1)) then continue
        if c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0) then continue
        match cMap.getOpt ⟨b, kd, be - Int.ofNat bp, be - Int.ofNat bn⟩ with
        | some cv =>
          let wv := cv - mPen
          if bp == 0 && bn == 0 then m00 := wv
          else if bp == 0 then m01 := wv
          else if bn == 0 then m10 := wv
          else m11 := wv
        | none => pure ()
  pure (.yield (tbl.push #[#[m00, m01], #[m10, m11]], (((sigEW.push m00).push m01).push m10).push m11))

/-- Shared factored-`C6` `(edgeW, sigEW)` builder matching NK's `for b in sh.bsBase` loop. -/
private def nkFc6BuildEW (c : Online.SliceCtx) (cMap : Online.FastMap Online.BSpec)
    (gCnt : Nat) (bsBase : Array Online.BBase) :
    Array (Array (Array (Array Int))) × Array Int :=
  Id.run (forIn (m := Id) bsBase (Array.emptyWithCapacity gCnt, #[Int.ofNat gCnt]) fun b (ew, sigEW) => do
    let (tbl, sigEW') ← forIn (m := Id) (#[0, 1, 2] : Array Nat) (Array.emptyWithCapacity 3, sigEW) (nkFc6KdStep c cMap b)
    pure (.yield (ew.push tbl, sigEW')))

/-- Helper: NK's 2×2 `(bp, bn)` loop inside `A3_ear2` (`factoredC6 == 1`) produces the exact
`Array.ofFn` cell table of `buildFc6EdgeW` and pushes its 4 entries to `sigEW`. -/
private theorem nk_fc6EdgeW_build_eq
    {c : Online.SliceCtx} {cMap : Online.FastMap Online.BSpec}
    {env : SliceEnv}
    (he1 : env.c.e1 = c.e1) (he2 : env.c.e2 = c.e2)
    (hM : env.c.M = c.M) (hMe2 : env.c.Me2 = c.Me2) (hneg : env.c.negInf = c.negInf)
    (hBndEq : ∀ sp, (env.bndSlotOpt (toKBBSpec sp)).map Prod.snd = cMap.getOpt sp)
    (bsBase : Array Online.BBase) :
    let gCnt := bsBase.size
    let res := nkFc6BuildEW c cMap gCnt bsBase
    res.1 = buildFc6EdgeW env (bsBase.map toKBBBase) ∧
    res.2 = fc6SigOf gCnt res.1 ∧
    Fc6EdgeWShape gCnt res.1 := by
  have hkdStep : ∀ (b : Online.BBase) (kd : Nat) (tbl0 : Array (Array (Array Int))) (sig : Array Int),
      let cell (bp bn : Nat) : Int :=
        let skipKd := (kd == 1 && env.c.e1 == 0) || (kd == 2 && env.c.e2 == 0)
        let be : Int := if 0 < kd then 1 else 0
        let mPen := if kd == 1 then env.c.M else if kd == 2 then env.c.Me2 else 0
        if skipKd ||
           ((env.c.e1 + env.c.e2 == 1) && be == 1 && bp == 1) ||
           ((env.c.e1 + env.c.e2 == 1) && ((be == 1 && bn == 1) || (bp == 1 && bn == 1))) ||
           (env.c.e1 + env.c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) then
          env.c.negInf
        else
          match env.bndSlotOpt ⟨toKBBBase b, kd, be - (bp : Int), be - (bn : Int)⟩ with
          | some (_, cv) => cv - mPen
          | none => env.c.negInf
      nkFc6KdStep c cMap b kd (tbl0, sig) = ForInStep.yield
        (tbl0.push #[#[cell 0 0, cell 0 1], #[cell 1 0, cell 1 1]],
         (((sig.push (cell 0 0)).push (cell 0 1)).push (cell 1 0)).push (cell 1 1)) := by
    intro b kd tbl0 sig
    have hget : ∀ bp bn : Nat,
        (match env.bndSlotOpt ⟨toKBBBase b, kd, (if 0 < kd then 1 else 0) - (bp : Int), (if 0 < kd then 1 else 0) - (bn : Int)⟩ with
         | some (_, cv) => cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
         | none => c.negInf) =
        (match cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat bp, (if kd > 0 then 1 else 0) - Int.ofNat bn⟩ with
         | some cv => cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
         | none => c.negInf) := by
      intro bp bn
      have h1 := hBndEq ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat bp, (if kd > 0 then 1 else 0) - Int.ofNat bn⟩
      simp only [toKBBSpec, Int.ofNat_eq_natCast] at h1 ⊢
      change (env.bndSlotOpt ⟨toKBBBase b, kd, (if 0 < kd then 1 else 0) - (bp : Int), (if 0 < kd then 1 else 0) - (bn : Int)⟩).map Prod.snd = _ at h1
      cases hb1 : env.bndSlotOpt ⟨toKBBBase b, kd, (if 0 < kd then 1 else 0) - (bp : Int), (if 0 < kd then 1 else 0) - (bn : Int)⟩ with
      | none => rw [hb1] at h1; rw [← h1]; rfl
      | some iv => rw [hb1] at h1; rw [← h1]; rfl
    unfold nkFc6KdStep
    dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [he1, he2, hM, hMe2, hneg]
    by_cases hskip : ((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)) = true
    · simp only [hskip, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_or]
    · have hskipF : ((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)) = false := Bool.eq_false_iff.mpr hskip
      simp only [hskipF, Bool.not_false, Bool.false_or, ↓reduceIte,
        ← Array.forIn_toList, List.forIn_cons, List.forIn_nil]
      dsimp only [Bind.bind, Pure.pure, Id.run]
      have hvEq : ∀ bp bn : Nat,
          (if ((c.e1 + c.e2 == 1) && (if 0 < kd then (1 : Int) else 0) == 1 && bp == 1) ||
              ((c.e1 + c.e2 == 1) && (((if 0 < kd then (1 : Int) else 0) == 1 && bn == 1) || (bp == 1 && bn == 1))) ||
              (c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) then
            c.negInf
          else
            match env.bndSlotOpt ⟨toKBBBase b, kd, (if 0 < kd then 1 else 0) - (bp : Int), (if 0 < kd then 1 else 0) - (bn : Int)⟩ with
            | some (_, cv) => cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
            | none => c.negInf) =
          (if ((c.e1 + c.e2 == 1) && (if kd > 0 then (1 : Int) else 0) == 1 && bp == 1) ||
              ((c.e1 + c.e2 == 1) && (((if kd > 0 then (1 : Int) else 0) == 1 && bn == 1) || (bp == 1 && bn == 1))) ||
              (c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) then
            c.negInf
          else
            match cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat bp, (if kd > 0 then 1 else 0) - Int.ofNat bn⟩ with
            | some cv => cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
            | none => c.negInf) := fun bp bn => by rw [hget bp bn]
      rw [hvEq 0 0, hvEq 0 1, hvEq 1 0, hvEq 1 1]
      by_cases he0 : c.e1 + c.e2 = 0
      · have h0t : (c.e1 + c.e2 == 0) = true := beq_iff_eq.mpr he0
        have h1f : (c.e1 + c.e2 == 1) = false := beq_false_of_ne (by omega)
        by_cases hkd0 : kd = 0
        · subst hkd0
          simp only [h0t, h1f, show (0 > 0) = False from by decide, show (0 != 0) = false from rfl,
            show (1 != 0) = true from rfl, show (0 == 0) = true from rfl, show (0 == 1) = false from rfl,
            show (1 == 1) = true from rfl,
            Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, ↓reduceIte]
          cases cMap.getOpt ⟨b, 0, 0 - Int.ofNat 0, 0 - Int.ofNat 0⟩ <;> rfl
        · have hne : (kd != 0) = true := bne_iff_ne.mpr hkd0
          simp only [h0t, h1f, hne, Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or, Bool.or_true,
            Bool.false_eq_true, ↓reduceIte]
      · have h0f : (c.e1 + c.e2 == 0) = false := beq_false_of_ne he0
        by_cases he1' : c.e1 + c.e2 = 1
        · have h1t : (c.e1 + c.e2 == 1) = true := beq_iff_eq.mpr he1'
          by_cases hkdP : kd > 0
          · simp only [h0f, h1t, hkdP, show ((1 : Int) == 1) = true from rfl,
              show (0 == 0) = true from rfl, show (0 == 1) = false from rfl,
              show (1 == 1) = true from rfl,
              Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, ↓reduceIte]
            cases cMap.getOpt ⟨b, kd, 1 - Int.ofNat 0, 1 - Int.ofNat 0⟩ <;> rfl
          · simp only [h0f, h1t, hkdP, show ((0 : Int) == 1) = false from rfl,
              show (0 == 0) = true from rfl, show (0 == 1) = false from rfl,
              show (1 == 0) = false from rfl, show (1 == 1) = true from rfl,
              Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, ↓reduceIte]
            cases cMap.getOpt ⟨b, kd, 0 - Int.ofNat 0, 0 - Int.ofNat 0⟩ <;>
            cases cMap.getOpt ⟨b, kd, 0 - Int.ofNat 0, 0 - Int.ofNat 1⟩ <;>
            cases cMap.getOpt ⟨b, kd, 0 - Int.ofNat 1, 0 - Int.ofNat 0⟩ <;> rfl
        · have h1f : (c.e1 + c.e2 == 1) = false := beq_false_of_ne he1'
          simp only [h0f, h1f, show (0 == 0) = true from rfl, show (0 == 1) = false from rfl,
            show (1 == 0) = false from rfl, show (1 == 1) = true from rfl,
            Bool.false_and, Bool.true_and, Bool.or_false, ↓reduceIte]
          cases cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat 0, (if kd > 0 then 1 else 0) - Int.ofNat 0⟩ <;>
          cases cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat 0, (if kd > 0 then 1 else 0) - Int.ofNat 1⟩ <;>
          cases cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat 1, (if kd > 0 then 1 else 0) - Int.ofNat 0⟩ <;>
          cases cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat 1, (if kd > 0 then 1 else 0) - Int.ofNat 1⟩ <;> rfl
  let mkCell (b : Online.BBase) : Array (Array (Array Int)) :=
    Array.ofFn fun kdF : Fin 3 =>
      let kd := kdF.val
      let skipKd := (kd == 1 && env.c.e1 == 0) || (kd == 2 && env.c.e2 == 0)
      let be : Int := if 0 < kd then 1 else 0
      let mPen := if kd == 1 then env.c.M else if kd == 2 then env.c.Me2 else 0
      Array.ofFn fun bpF : Fin 2 =>
        let bp := bpF.val
        Array.ofFn fun bnF : Fin 2 =>
          let bn := bnF.val
          if skipKd ||
             ((env.c.e1 + env.c.e2 == 1) && be == 1 && bp == 1) ||
             ((env.c.e1 + env.c.e2 == 1) && ((be == 1 && bn == 1) || (bp == 1 && bn == 1))) ||
             (env.c.e1 + env.c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) then
            env.c.negInf
          else
            match env.bndSlotOpt ⟨toKBBBase b, kd, be - (bp : Int), be - (bn : Int)⟩ with
            | some (_, cv) => cv - mPen
            | none => env.c.negInf
  have htbl : ∀ (b : Online.BBase) (sig0 : Array Int),
      let step3 : Array (Array (Array Int)) × Array Int :=
        forIn (m := Id) (#[0, 1, 2] : Array Nat) (Array.emptyWithCapacity 3, sig0) (nkFc6KdStep c cMap b)
      step3.1 = mkCell b ∧
      step3.2 = (List.range 3).foldl (init := sig0) (fun acc2 kd =>
        let m := (mkCell b).getD kd #[]
        let r0 := m.getD 0 #[]; let r1 := m.getD 1 #[]
        (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)) := by
    intro b sig0
    dsimp only
    rw [← Array.forIn_toList, show (#[0, 1, 2] : Array Nat).toList = [0, 1, 2] from rfl]
    simp only [List.forIn_cons, List.forIn_nil]
    dsimp only [Bind.bind, Pure.pure, Id.run]
    rw [hkdStep b 0]; dsimp only; rw [hkdStep b 1]; dsimp only; rw [hkdStep b 2]; dsimp only
    have hofFn2 : ∀ (f : Fin 2 → Int), Array.ofFn f = #[f ⟨0, by decide⟩, f ⟨1, by decide⟩] := fun f => by
      apply Array.ext
      · simp
      · intro i hi _; simp at hi; interval_cases i <;> simp
    have hofFn2A : ∀ (f : Fin 2 → Array Int), Array.ofFn f = #[f ⟨0, by decide⟩, f ⟨1, by decide⟩] := fun f => by
      apply Array.ext
      · simp
      · intro i hi _; simp at hi; interval_cases i <;> simp
    have hofFn3 : ∀ (f : Fin 3 → Array (Array Int)), Array.ofFn f = #[f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩] := fun f => by
      apply Array.ext
      · simp
      · intro i hi _; simp at hi; interval_cases i <;> simp
    have hr3 : List.range 3 = [0, 1, 2] := by decide
    rw [hr3, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    simp only [mkCell, hofFn3, hofFn2A, hofFn2]
    refine ⟨?_, rfl⟩
    apply Array.ext
    · simp
    · intro i hi _; simp at hi; interval_cases i <;> rfl
  -- Induction along `bsBase.toList`
  unfold nkFc6BuildEW
  dsimp only
  rw [← Array.forIn_toList]
  have hgo : ∀ (pref suf : List Online.BBase), pref ++ suf = bsBase.toList →
      let initEW := (pref.map mkCell).toArray
      let initSig := (List.range pref.length).foldl (init := #[Int.ofNat bsBase.size]) fun acc t =>
        (List.range 3).foldl (init := acc) fun acc2 kd =>
          let m := (initEW.getD t #[]).getD kd #[]
          let r0 := m.getD 0 #[]; let r1 := m.getD 1 #[]
          (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)
      let out := Id.run (forIn (m := Id) suf (initEW, initSig) fun b (ew, sigEW) => do
        let (tbl, sigEW') ← forIn (m := Id) (#[0, 1, 2] : Array Nat) (Array.emptyWithCapacity 3, sigEW) (nkFc6KdStep c cMap b)
        pure (.yield (ew.push tbl, sigEW')))
      out.1 = buildFc6EdgeW env (bsBase.map toKBBBase) ∧
      out.2 = fc6SigOf bsBase.size out.1 := by
    intro pref suf; induction suf generalizing pref with
    | nil =>
      intro hsp
      rw [List.append_nil] at hsp
      have hlen : pref.length = bsBase.size := by rw [hsp]; simp
      dsimp only [Id.run, List.forIn_nil, Pure.pure]
      have hew : (pref.map mkCell).toArray = buildFc6EdgeW env (bsBase.map toKBBBase) := by
        unfold buildFc6EdgeW
        apply Array.ext'
        rw [List.toList_toArray, Array.toList_map, Array.toList_map, ← hsp, List.map_map]
        rfl
      refine ⟨hew, ?_⟩
      unfold fc6SigOf; rw [hlen]
    | cons b rest ih =>
      intro hsp
      dsimp only [Id.run]
      rw [List.forIn_cons]
      dsimp only [Bind.bind, Pure.pure]
      rw [(htbl b _).1, (htbl b _).2]
      have hsp' : (pref ++ [b]) ++ rest = bsBase.toList := by simpa [List.append_assoc] using hsp
      have hih := ih (pref ++ [b]) hsp'
      have hewPush : ((pref.map mkCell).toArray.push (mkCell b)) = ((pref ++ [b]).map mkCell).toArray := by
        apply Array.ext'; simp [List.map_append, List.map_cons, List.map_nil]
      have hsigPush :
          (List.range 3).foldl (init := (List.range pref.length).foldl (init := #[Int.ofNat bsBase.size]) fun acc t =>
            (List.range 3).foldl (init := acc) fun acc2 kd =>
              let m := (((pref.map mkCell).toArray).getD t #[]).getD kd #[]
              let r0 := m.getD 0 #[]; let r1 := m.getD 1 #[]
              (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0))
            (fun acc2 kd =>
              let m := (mkCell b).getD kd #[]
              let r0 := m.getD 0 #[]; let r1 := m.getD 1 #[]
              (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)) =
          (List.range (pref ++ [b]).length).foldl (init := #[Int.ofNat bsBase.size]) fun acc t =>
            (List.range 3).foldl (init := acc) fun acc2 kd =>
              let m := ((((pref ++ [b]).map mkCell).toArray).getD t #[]).getD kd #[]
              let r0 := m.getD 0 #[]; let r1 := m.getD 1 #[]
              (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0) := by
        rw [List.length_append, List.length_singleton, List.range_succ (n := pref.length), List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hpre : ∀ (l : List Nat) (init : Array Int), (∀ t ∈ l, t < pref.length) →
            l.foldl (init := init) (fun acc t =>
              (List.range 3).foldl (init := acc) fun acc2 kd =>
                let m := (((pref.map mkCell).toArray).getD t #[]).getD kd #[]
                let r0 := m.getD 0 #[]; let r1 := m.getD 1 #[]
                (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)) =
            l.foldl (init := init) (fun acc t =>
              (List.range 3).foldl (init := acc) fun acc2 kd =>
                let m := ((((pref ++ [b]).map mkCell).toArray).getD t #[]).getD kd #[]
                let r0 := m.getD 0 #[]; let r1 := m.getD 1 #[]
                (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)) := by
          intro l; induction l with
          | nil => intro _ _; rfl
          | cons t ts ihL =>
            intro init hl
            have htLt : t < pref.length := hl t (List.mem_cons_self ..)
            simp only [List.foldl_cons]
            have hcellEq : ((pref.map mkCell).toArray).getD t #[] = (((pref ++ [b]).map mkCell).toArray).getD t #[] := by
              simp [Array.getD, htLt, show t < pref.length + 1 by omega]
            rw [hcellEq]
            exact ihL _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        rw [hpre (List.range pref.length) _ (fun _ h => List.mem_range.mp h)]
        have hlast : ((((pref ++ [b]).map mkCell).toArray).getD pref.length #[]) = mkCell b := by
          simp [Array.getD]
        rw [hlast]
      rw [hewPush, hsigPush]
      exact hih
  have h0 := hgo [] bsBase.toList rfl
  have hres1 : (Id.run (forIn (m := Id) bsBase.toList (Array.emptyWithCapacity bsBase.size, #[Int.ofNat bsBase.size]) _)).1 =
      buildFc6EdgeW env (bsBase.map toKBBBase) := h0.1
  refine ⟨hres1, h0.2, ?_⟩
  rw [hres1]
  unfold buildFc6EdgeW
  exact {
    sz0 := by simp
    sz1 := fun t ht => by simp [Array.getElem_map]
    sz2 := fun t ht kd hkd => by simp [Array.getElem_map]
    sz3 := fun t ht kd hkd bp hbp => by simp [Array.getElem_map]
  }

/-- Factored-`C6` memo invariant for `A3_ear2` (`fc6Memo`). -/
private def Fc6MemoInv (c : Online.SliceCtx) (m : Array (Array Int × Array (Array Int))) : Prop :=
  ∀ sg mat, (sg, mat) ∈ m.toList →
    ∀ g ew, Fc6EdgeWShape g ew → sg = fc6SigOf g ew →
      mat = VoronoiK4.evalK4Fc6OutMax g c.e1 c.e2 c.halfNeg ew

/-- Shared `gM`-step body of NK's `maxC2` loop (shared between `nk_a3Ear2_gM_step` and `nk_a3Ear2Loop_to_kb`). -/
private def nkA3Ear2GMStep (p : Online.AutoParams) (c : Online.SliceCtx) (dm : Online.DonorMaps)
    (hMap : Online.FastMap Online.FKey) (cMap : Online.FastMap Online.BSpec)
    (tauAllIdx : Online.FastMap Online.VKey)
    (qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat))
    (tauBnd activeTaus : Array Online.VKey) (isD1Prune : Bool) (pi0 pi2 : Array Int)
    (s1 s2 : Online.DPState) (kindTag gT gM : Nat)
    (fc6Memo : Array (Array Int × Array (Array Int))) (stIn : Online.OnlineStats) :
    Except String (ForInStep (Array (Array Int × Array (Array Int)) × Online.OnlineStats)) := do
  let sh := Online.buildEar2Shape p s1 s2 kindTag gT gM
  let some psvT := dm.pMap.getOpt sh.svT | throw "a3e2_psvT"
  let some psvM := dm.pMap.getOpt sh.svM | throw "a3e2_psvM"
  let svPi := VoronoiK2.upperPiRat (-2 * (psvT + psvM)) c.den
  let gCnt := gT + gM
  let gBonus := if c.gThr > 0 && (gT ≥ c.gThr || gM ≥ c.gThr) then c.lamG else 0
  if p.factoredC6 == 1 then
    let some fBase := Online.sumFArr hMap sh.fsBase | throw "fc6_fBase"
    let (edgeW, sigEW) := nkFc6BuildEW c cMap gCnt sh.bsBase
    if !Online.fc6EdgeWNoUnderflow gCnt c.halfNeg edgeW then throw "fc6_underflow"
    let (fc6Memo', dpM) :=
      match fc6Memo.find? (fun (sg, _) => sg == sigEW) with
      | some (_, mat) => (fc6Memo, mat)
      | none =>
        let mat := VoronoiK4.evalK4Fc6OutMax gCnt c.e1 c.e2 c.halfNeg edgeW
        (fc6Memo.push (sigEW, mat), mat)
    let baseW := svPi + fBase + gBonus - (2 * c.A + Int.ofNat gCnt * c.Bp + c.M2)
    let stT ← forIn (m := Except String) tauBnd stIn (fun tau stT => do
      if !(if !isD1Prune then true else activeTaus.any (· == tau)) then pure (.yield stT)
      else
        let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "fc6_ti"
        let some dssV := Online.getF hMap (Online.mkDSSFace p s1 s2 tau sh.ekRoot) | throw "fc6_dss"
        let tW := baseW + dssV - c.X.getD ti 0
        let some q3b := (qbMap.getOpt (s1, tau, sh.ga1)).map Int.toNat | throw "fc6_q3"
        let some q1b := (qbMap.getOpt (s2, tau, sh.gb2)).map Int.toNat | throw "fc6_q1"
        let stPL ← forIn (m := Except String) [0:c.nP] stT (fun pLi stPL => do
          let stPR ← forIn (m := Except String) [0:c.nP] stPL (fun pRi stPR => do
            let dvm := VoronoiK4.matGet dpM pLi pRi c.negInf
            if c.halfNeg < dvm then
              let w := tW + dvm
              let q3 := q3b * c.nP + pLi; let q1 := q1b * c.nP + pRi
              let stPB ← forIn (m := Except String) [0:c.nPB] stPR (fun pb stPB => do
                if pi2.getD (pb * c.nQ + q3) 0 + w > pi0.getD (pb * c.nQ + q1) 0 then throw "fc6"
                pure (.yield stPB))
              pure (.yield stPB)
            else pure (.yield stPR))
          pure (.yield stPR))
        pure (.yield { stPL with nFc6Taus := stPL.nFc6Taus + 1 }))
    pure (.yield (fc6Memo', stT))
  else
    let pats := Online.expandNormPats sh.bsBase.size c.e1 c.e2 0
    let stP ← forIn (m := Except String) pats stIn (fun pat stP => do
      let some fSum := Online.sumFArrOO hMap p.ooCutSep 5 sh.fsBase sh.bsBase pat | throw "a3e2_f"
      let some bSum := Online.sumBPat cMap p.ooCutSep sh.bsBase pat | throw "a3e2_b"
      let pLi := Online.pairIdxOf c.pairs pat.pL; let pRi := Online.pairIdxOf c.pairs pat.pR
      let basePat := svPi + fSum + bSum + gBonus -
        (2 * c.A + Int.ofNat gCnt * c.Bp + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2 + c.M2)
      let stT ← forIn (m := Except String) tauBnd stP (fun tau stT => do
        if !(if !isD1Prune then true else activeTaus.any (· == tau)) then pure (.yield stT)
        else
          let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "a3e2_ti"
          let some dssV := Online.getF hMap (Online.mkDSSFace p s1 s2 tau sh.ekRoot) | throw "a3e2_dss"
          let w := basePat + dssV - c.X.getD ti 0
          let some q3b := (qbMap.getOpt (s1, tau, sh.ga1)).map Int.toNat | throw "a3e2_q3"
          let some q1b := (qbMap.getOpt (s2, tau, sh.gb2)).map Int.toNat | throw "a3e2_q1"
          let q3 := q3b * c.nP + pLi; let q1 := q1b * c.nP + pRi
          let stPB ← forIn (m := Except String) [0:c.nPB] stT (fun pb stPB => do
            if pi2.getD (pb * c.nQ + q3) 0 + w > pi0.getD (pb * c.nQ + q1) 0 then throw "a3e2"
            pure (.yield { stPB with nEdges := stPB.nEdges + 1 }))
          pure (.yield stPB))
      pure (.yield stT))
    pure (.yield (fc6Memo, stP))

/-- Shared per-`(s1, s2, kindTag, gT, gM)` postcondition of NK's `maxC2` inner loop. -/
private def A3Ear2GMProp (p : Online.AutoParams) (c : Online.SliceCtx) (dm : Online.DonorMaps)
    (hMap : Online.FastMap Online.FKey) (cMap : Online.FastMap Online.BSpec)
    (tauAllIdx : Online.FastMap Online.VKey)
    (qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat))
    (tauBnd activeTaus : Array Online.VKey) (isD1Prune : Bool) (pi0 pi2 : Array Int)
    (env : SliceEnv) (s1 s2 : Online.DPState) (kindTag gT gM : Nat) : Prop :=
  let sh := Online.buildEar2Shape p s1 s2 kindTag gT gM
  ∃ psvT psvM, dm.pMap.getOpt sh.svT = some psvT ∧ dm.pMap.getOpt sh.svM = some psvM ∧
    ((p.factoredC6 == 1) = true →
      let edgeW := buildFc6EdgeW env (sh.bsBase.map toKBBBase)
      let dpM := VoronoiK4.evalK4Fc6OutMax (gT + gM) c.e1 c.e2 c.halfNeg edgeW
      ∃ fBase, Online.sumFArr hMap sh.fsBase = some fBase ∧
        Online.fc6EdgeWNoUnderflow (gT + gM) c.halfNeg edgeW = true ∧
        ∀ tau ∈ tauBnd.toList, (if !isD1Prune then true else activeTaus.any (· == tau)) = true →
          ∃ ti dssV q3b q1b,
            (tauAllIdx.getOpt tau).map Int.toNat = some ti ∧
            hMap.getOpt (Online.mkDSSFace p s1 s2 tau sh.ekRoot) = some dssV ∧
            (qbMap.getOpt (s1, tau, sh.ga1)).map Int.toNat = some q3b ∧
            (qbMap.getOpt (s2, tau, sh.gb2)).map Int.toNat = some q1b ∧
            ∀ pLi < c.nP, ∀ pRi < c.nP,
              let dvm := VoronoiK4.matGet dpM pLi pRi c.negInf
              c.halfNeg < dvm → ∀ pb < c.nPB,
                let gBonus := if c.gThr > 0 && (gT ≥ c.gThr || gM ≥ c.gThr) then c.lamG else 0
                let w := VoronoiK2.upperPiRat (-2 * (psvT + psvM)) c.den + fBase + gBonus -
                  (2 * c.A + Int.ofNat (gT + gM) * c.Bp + c.M2) + dssV - c.X.getD ti 0 + dvm
                pi2.getD (pb * c.nQ + (q3b * c.nP + pLi)) 0 + w ≤
                  pi0.getD (pb * c.nQ + (q1b * c.nP + pRi)) 0) ∧
    ((p.factoredC6 == 1) = false →
      ∀ pat ∈ (Online.expandNormPats sh.bsBase.size c.e1 c.e2 0).toList,
        ∃ fSum bSum,
          Online.sumFArrOO hMap p.ooCutSep 5 sh.fsBase sh.bsBase pat = some fSum ∧
          Online.sumBPat cMap p.ooCutSep sh.bsBase pat = some bSum ∧
          ∀ tau ∈ tauBnd.toList, (if !isD1Prune then true else activeTaus.any (· == tau)) = true →
            ∃ ti dssV q3b q1b,
              (tauAllIdx.getOpt tau).map Int.toNat = some ti ∧
              hMap.getOpt (Online.mkDSSFace p s1 s2 tau sh.ekRoot) = some dssV ∧
              (qbMap.getOpt (s1, tau, sh.ga1)).map Int.toNat = some q3b ∧
              (qbMap.getOpt (s2, tau, sh.gb2)).map Int.toNat = some q1b ∧
              ∀ pb < c.nPB,
                let gBonus := if c.gThr > 0 && (gT ≥ c.gThr || gM ≥ c.gThr) then c.lamG else 0
                let w := VoronoiK2.upperPiRat (-2 * (psvT + psvM)) c.den + fSum + bSum + gBonus -
                  (2 * c.A + Int.ofNat (gT + gM) * c.Bp + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2 + c.M2) +
                  dssV - c.X.getD ti 0
                pi2.getD (pb * c.nQ + (q3b * c.nP + Online.pairIdxOf c.pairs pat.pL)) 0 + w ≤
                  pi0.getD (pb * c.nQ + (q1b * c.nP + Online.pairIdxOf c.pairs pat.pR)) 0)

/-- Inner `gM`-step extractor for `A3_ear2` directly matching `forIn_range_except_forall`'s step obligation. -/
private theorem nk_a3Ear2_gM_step
    {p : Online.AutoParams} {c : Online.SliceCtx} {dm : Online.DonorMaps}
    {hMap : Online.FastMap Online.FKey} {cMap : Online.FastMap Online.BSpec}
    {tauAllIdx : Online.FastMap Online.VKey}
    {qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat)}
    {tauBnd activeTaus : Array Online.VKey} {isD1Prune : Bool} {pi0 pi2 : Array Int}
    {env : SliceEnv}
    (he1 : env.c.e1 = c.e1) (he2 : env.c.e2 = c.e2)
    (hM : env.c.M = c.M) (hMe2 : env.c.Me2 = c.Me2) (hneg : env.c.negInf = c.negInf)
    (hBndEq : ∀ sp, (env.bndSlotOpt (toKBBSpec sp)).map Prod.snd = cMap.getOpt sp)
    (s1 s2 : Online.DPState) (kindTag gT gM : Nat)
    (hShSz : (Online.buildEar2Shape p s1 s2 kindTag gT gM).bsBase.size = gT + gM)
    (fc6Memo : Array (Array Int × Array (Array Int))) (stIn : Online.OnlineStats)
    (hMI : Fc6MemoInv c fc6Memo) :
    match nkA3Ear2GMStep p c dm hMap cMap tauAllIdx qbMap tauBnd activeTaus isD1Prune pi0 pi2 s1 s2 kindTag gT gM fc6Memo stIn with
    | .error _ => True
    | .ok (.yield out) =>
      Fc6MemoInv c out.1 ∧
      A3Ear2GMProp p c dm hMap cMap tauAllIdx qbMap tauBnd activeTaus isD1Prune pi0 pi2 env s1 s2 kindTag gT gM
    | .ok (.done _) => False := by
  unfold A3Ear2GMProp
  unfold nkA3Ear2GMStep
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Online.getF]
  let sh := Online.buildEar2Shape p s1 s2 kindTag gT gM
  cases hpt : dm.pMap.getOpt sh.svT with
  | none => trivial
  | some psvT =>
    dsimp only
    cases hpm : dm.pMap.getOpt sh.svM with
    | none => trivial
    | some psvM =>
      dsimp only
      by_cases hfc : (p.factoredC6 == 1) = true
      · simp only [hfc, ↓reduceIte]
        cases hfb : Online.sumFArr hMap sh.fsBase with
        | none => trivial
        | some fBase =>
          dsimp only
          have hEW := nk_fc6EdgeW_build_eq he1 he2 hM hMe2 hneg hBndEq sh.bsBase
          dsimp only at hEW; rw [hShSz] at hEW
          generalize hresEW : nkFc6BuildEW c cMap (gT + gM) sh.bsBase = resEW at hEW ⊢
          by_cases huf : Online.fc6EdgeWNoUnderflow (gT + gM) c.halfNeg resEW.1 = true
          · simp only [huf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            set memoPair := match fc6Memo.find? (fun (sg, _) => sg == resEW.2) with
              | some (_, mat) => (fc6Memo, mat)
              | none =>
                let mat := VoronoiK4.evalK4Fc6OutMax (gT + gM) c.e1 c.e2 c.halfNeg resEW.1
                (fc6Memo.push (resEW.2, mat), mat)
            have hdpM : memoPair.2 = VoronoiK4.evalK4Fc6OutMax (gT + gM) c.e1 c.e2 c.halfNeg resEW.1 ∧
                Fc6MemoInv c memoPair.1 := by
              dsimp only [memoPair]
              cases hfd : fc6Memo.find? (fun (sg, _) => sg == resEW.2) with
              | some pM =>
                rcases pM with ⟨sg0, mat0⟩
                have hmem := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hfd)
                have hbeq := Array.find?_some hfd
                dsimp only at hbeq
                have hsgEq : sg0 = fc6SigOf (gT + gM) resEW.1 := by rw [eq_of_beq hbeq, hEW.2.1]
                exact ⟨hMI sg0 mat0 hmem (gT + gM) resEW.1 hEW.2.2 hsgEq, hMI⟩
              | none =>
                refine ⟨rfl, fun sg' mat' hm' g' ew' hsh' hsg' => ?_⟩
                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hm'
                rcases hm' with hmOld | hmNew
                · exact hMI sg' mat' hmOld g' ew' hsh' hsg'
                · simp only [Prod.mk.injEq] at hmNew
                  rcases hmNew with ⟨rfl, rfl⟩
                  rw [hEW.2.1] at hsg'
                  obtain ⟨rfl, rfl⟩ := fc6SigOf_inj hEW.2.2 hsh' hsg'
                  rfl
            cases ht : forIn (m := Except String) tauBnd stIn _ with
            | error _ => trivial
            | ok stT =>
              dsimp only
              refine ⟨hdpM.2, psvT, psvM, rfl, rfl, fun _ => ⟨fBase, rfl, by rwa [← hEW.1], ?_⟩, fun h => by cases h⟩
              exact (forIn_array_except_forall (I := fun _ => True)
                (Q := fun tau => (if !isD1Prune then true else activeTaus.any (· == tau)) = true →
                  ∃ ti dssV q3b q1b,
                    (tauAllIdx.getOpt tau).map Int.toNat = some ti ∧
                    hMap.getOpt (Online.mkDSSFace p s1 s2 tau sh.ekRoot) = some dssV ∧
                    (qbMap.getOpt (s1, tau, sh.ga1)).map Int.toNat = some q3b ∧
                    (qbMap.getOpt (s2, tau, sh.gb2)).map Int.toNat = some q1b ∧
                    ∀ pLi < c.nP, ∀ pRi < c.nP,
                      let dvm := VoronoiK4.matGet (VoronoiK4.evalK4Fc6OutMax (gT + gM) c.e1 c.e2 c.halfNeg (buildFc6EdgeW env (sh.bsBase.map toKBBBase))) pLi pRi c.negInf
                      c.halfNeg < dvm → ∀ pb < c.nPB,
                        let gBonus := if c.gThr > 0 && (gT ≥ c.gThr || gM ≥ c.gThr) then c.lamG else 0
                        let w := VoronoiK2.upperPiRat (-2 * (psvT + psvM)) c.den + fBase + gBonus -
                          (2 * c.A + Int.ofNat (gT + gM) * c.Bp + c.M2) + dssV - c.X.getD ti 0 + dvm
                        pi2.getD (pb * c.nQ + (q3b * c.nP + pLi)) 0 + w ≤
                          pi0.getD (pb * c.nQ + (q1b * c.nP + pRi)) 0)
                trivial
                (fun tau _ _ _ => by
                  by_cases hta : (if !isD1Prune then true else activeTaus.any (· == tau)) = true
                  · simp only [hta, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    cases hti : (tauAllIdx.getOpt tau).map Int.toNat with
                    | none => trivial
                    | some ti =>
                      cases hdss : hMap.getOpt _ with
                      | none => trivial
                      | some dssV =>
                        cases hq3 : (qbMap.getOpt (s1, tau, sh.ga1)).map Int.toNat with
                        | none => trivial
                        | some q3b =>
                          cases hq1 : (qbMap.getOpt (s2, tau, sh.gb2)).map Int.toNat with
                          | none => trivial
                          | some q1b =>
                            dsimp only
                            cases hpL : forIn (m := Except String) [0:c.nP] _ _ with
                            | error _ => trivial
                            | ok _ =>
                              refine ⟨trivial, fun _ => ⟨ti, dssV, q3b, q1b, rfl, rfl, rfl, rfl, fun pLi hpLi pRi hpRi hdvm pb hpb => ?_⟩⟩
                              have hpLAll := (forIn_range_except_forall (I := fun _ => True)
                                (Q := fun pLi => ∀ pRi < c.nP,
                                  let dvm := VoronoiK4.matGet memoPair.2 pLi pRi c.negInf
                                  c.halfNeg < dvm → ∀ pb < c.nPB,
                                    let gBonus := if c.gThr > 0 && (gT ≥ c.gThr || gM ≥ c.gThr) then c.lamG else 0
                                    let w := VoronoiK2.upperPiRat (-2 * (psvT + psvM)) c.den + fBase + gBonus -
                                      (2 * c.A + Int.ofNat (gT + gM) * c.Bp + c.M2) + dssV - c.X.getD ti 0 + dvm
                                    pi2.getD (pb * c.nQ + (q3b * c.nP + pLi)) 0 + w ≤
                                      pi0.getD (pb * c.nQ + (q1b * c.nP + pRi)) 0)
                                trivial
                                (fun pLi _ _ _ _ => by
                                  cases hpR : forIn (m := Except String) [0:c.nP] _ _ with
                                  | error _ => trivial
                                  | ok _ =>
                                    refine ⟨trivial, ?_⟩
                                    exact (forIn_range0_except_forall (I := fun _ => True) (Q := fun pRi => _) trivial
                                      (fun pRi _ _ _ => by
                                        by_cases hdv : c.halfNeg < VoronoiK4.matGet memoPair.2 pLi pRi c.negInf
                                        · simp only [hdv, ↓reduceIte]
                                          cases hpbL : forIn (m := Except String) [0:c.nPB] _ _ with
                                          | error _ => trivial
                                          | ok _ =>
                                            refine ⟨trivial, fun _ => ?_⟩
                                            exact (forIn_range0_except_forall (I := fun _ => True)
                                              (Q := fun pb =>
                                                let gBonus := if c.gThr > 0 && (gT ≥ c.gThr || gM ≥ c.gThr) then c.lamG else 0
                                                let w := VoronoiK2.upperPiRat (-2 * (psvT + psvM)) c.den + fBase + gBonus -
                                                  (2 * c.A + Int.ofNat (gT + gM) * c.Bp + c.M2) + dssV - c.X.getD ti 0 +
                                                  VoronoiK4.matGet memoPair.2 pLi pRi c.negInf
                                                pi2.getD (pb * c.nQ + (q3b * c.nP + pLi)) 0 + w ≤
                                                  pi0.getD (pb * c.nQ + (q1b * c.nP + pRi)) 0)
                                              trivial
                                              (fun pb _ _ _ => by
                                                by_cases hgt' : pi2.getD (pb * c.nQ + (q3b * c.nP + pLi)) 0 +
                                                  (VoronoiK2.upperPiRat (-2 * (psvT + psvM)) c.den + fBase +
                                                    (if c.gThr > 0 && (gT ≥ c.gThr || gM ≥ c.gThr) then c.lamG else 0) -
                                                    (2 * c.A + Int.ofNat (gT + gM) * c.Bp + c.M2) + dssV - c.X.getD ti 0 +
                                                    VoronoiK4.matGet memoPair.2 pLi pRi c.negInf) >
                                                  pi0.getD (pb * c.nQ + (q1b * c.nP + pRi)) 0
                                                · simp only [hgt', ↓reduceIte]; trivial
                                                · simp only [hgt', ↓reduceIte]; exact ⟨trivial, by omega⟩) hpbL).2
                                        · simp only [hdv, ↓reduceIte]; exact ⟨trivial, fun h => by cases h⟩) hpR).2) hpL).2
                              have hres := hpLAll pLi (Nat.zero_le _) hpLi pRi hpRi
                              rw [hdpM.1, hEW.1] at hres
                              exact hres hdvm pb hpb
                  · simp only [Bool.eq_false_iff.mpr hta, Bool.not_false, ↓reduceIte]
                    exact ⟨trivial, fun h => by cases h⟩) ht).2
          · simp only [Bool.eq_false_iff.mpr huf, Bool.not_false, ↓reduceIte]; trivial
      · simp only [hfc, Bool.false_eq_true, ↓reduceIte]
        cases hpats : forIn (m := Except String) (Online.expandNormPats sh.bsBase.size c.e1 c.e2 0) stIn _ with
        | error _ => trivial
        | ok stP =>
          dsimp only
          refine ⟨hMI, psvT, psvM, rfl, rfl, False.elim, fun _ => ?_⟩
          exact (forIn_array_except_forall (I := fun _ => True)
            (Q := fun pat => ∃ fSum bSum,
              Online.sumFArrOO hMap p.ooCutSep 5 sh.fsBase sh.bsBase pat = some fSum ∧
              Online.sumBPat cMap p.ooCutSep sh.bsBase pat = some bSum ∧
              ∀ tau ∈ tauBnd.toList, (if !isD1Prune then true else activeTaus.any (· == tau)) = true →
                ∃ ti dssV q3b q1b,
                  (tauAllIdx.getOpt tau).map Int.toNat = some ti ∧
                  hMap.getOpt (Online.mkDSSFace p s1 s2 tau sh.ekRoot) = some dssV ∧
                  (qbMap.getOpt (s1, tau, sh.ga1)).map Int.toNat = some q3b ∧
                  (qbMap.getOpt (s2, tau, sh.gb2)).map Int.toNat = some q1b ∧
                  ∀ pb < c.nPB,
                    let gBonus := if c.gThr > 0 && (gT ≥ c.gThr || gM ≥ c.gThr) then c.lamG else 0
                    let w := VoronoiK2.upperPiRat (-2 * (psvT + psvM)) c.den + fSum + bSum + gBonus -
                      (2 * c.A + Int.ofNat (gT + gM) * c.Bp + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2 + c.M2) +
                      dssV - c.X.getD ti 0
                    pi2.getD (pb * c.nQ + (q3b * c.nP + Online.pairIdxOf c.pairs pat.pL)) 0 + w ≤
                      pi0.getD (pb * c.nQ + (q1b * c.nP + Online.pairIdxOf c.pairs pat.pR)) 0)
            trivial
            (fun pat _ _ _ => by
              cases hf : Online.sumFArrOO hMap p.ooCutSep 5 sh.fsBase sh.bsBase pat with
              | none => trivial
              | some fSum =>
                dsimp only
                cases hb : Online.sumBPat cMap p.ooCutSep sh.bsBase pat with
                | none => trivial
                | some bSum =>
                  dsimp only
                  cases ht : forIn (m := Except String) tauBnd _ _ with
                  | error _ => trivial
                  | ok _ =>
                    refine ⟨trivial, fSum, bSum, rfl, rfl, ?_⟩
                    exact (forIn_array_except_forall (I := fun _ => True)
                      (Q := fun tau => (if !isD1Prune then true else activeTaus.any (· == tau)) = true →
                        ∃ ti dssV q3b q1b,
                          (tauAllIdx.getOpt tau).map Int.toNat = some ti ∧
                          hMap.getOpt (Online.mkDSSFace p s1 s2 tau sh.ekRoot) = some dssV ∧
                          (qbMap.getOpt (s1, tau, sh.ga1)).map Int.toNat = some q3b ∧
                          (qbMap.getOpt (s2, tau, sh.gb2)).map Int.toNat = some q1b ∧
                          ∀ pb < c.nPB,
                            let gBonus := if c.gThr > 0 && (gT ≥ c.gThr || gM ≥ c.gThr) then c.lamG else 0
                            let w := VoronoiK2.upperPiRat (-2 * (psvT + psvM)) c.den + fSum + bSum + gBonus -
                              (2 * c.A + Int.ofNat (gT + gM) * c.Bp + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2 + c.M2) +
                              dssV - c.X.getD ti 0
                            pi2.getD (pb * c.nQ + (q3b * c.nP + Online.pairIdxOf c.pairs pat.pL)) 0 + w ≤
                              pi0.getD (pb * c.nQ + (q1b * c.nP + Online.pairIdxOf c.pairs pat.pR)) 0)
                      trivial
                      (fun tau _ _ _ => by
                        by_cases hta : (if !isD1Prune then true else activeTaus.any (· == tau)) = true
                        · simp only [hta, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          cases hti : (tauAllIdx.getOpt tau).map Int.toNat with
                          | none => trivial
                          | some ti =>
                            cases hdss : hMap.getOpt _ with
                            | none => trivial
                            | some dssV =>
                              cases hq3 : (qbMap.getOpt (s1, tau, sh.ga1)).map Int.toNat with
                              | none => trivial
                              | some q3b =>
                                cases hq1 : (qbMap.getOpt (s2, tau, sh.gb2)).map Int.toNat with
                                | none => trivial
                                | some q1b =>
                                  dsimp only
                                  cases hpb : forIn (m := Except String) [0:c.nPB] _ _ with
                                  | error _ => trivial
                                  | ok _ => exact ⟨trivial, fun _ => ⟨ti, dssV, q3b, q1b, rfl, rfl, rfl, rfl, forIn_pb_le hpb⟩⟩
                        · simp only [Bool.eq_false_iff.mpr hta, Bool.not_false, ↓reduceIte]
                          exact ⟨trivial, fun h => by cases h⟩) ht).2) hpats).2

/-- Phase 9 (`A3_ear2` transitions, both factored-`C6` and unfactored): NK's `maxC2` loop implies
`env.c.maxC2 = true → (if env.p.factoredC6 == 1 then ∃ entries, buildFc6Entries env = some entries ∧ streamAllOpt (a3Ear2FacItems env entries) ... else streamAllOpt (a3Ear2UnfacItems env) ...)`. -/
private theorem nk_a3Ear2Loop_to_kb
    {p : Online.AutoParams} {c : Online.SliceCtx} {dm : Online.DonorMaps}
    {hMap : Online.FastMap Online.FKey} {cMap : Online.FastMap Online.BSpec}
    {tauAllIdx : Online.FastMap Online.VKey}
    {qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat)}
    {tauBnd activeTaus : Array Online.VKey} {sigs : Array Online.DPState}
    {isD1Prune : Bool} {pi0 pi2 : Array Int} {env : SliceEnv}
    (hp : env.p = toKBAutoParams p) (hpr : env.isD1Prune = isD1Prune)
    (hmaxC2 : env.c.maxC2 = c.maxC2)
    (hden : env.c.den = c.den) (hA : env.c.A = c.A) (hBp : env.c.Bp = c.Bp)
    (hM : env.c.M = c.M) (hMe2 : env.c.Me2 = c.Me2) (hM2 : env.c.M2 = c.M2)
    (hlamG : env.c.lamG = c.lamG) (hgThr : env.c.gThr = c.gThr)
    (he1 : env.c.e1 = c.e1) (he2 : env.c.e2 = c.e2) (huseN3 : env.c.useN3 = c.useN3)
    (hhalf : env.c.halfNeg = c.halfNeg) (hneg : env.c.negInf = c.negInf)
    (hnPB : env.c.nPB = c.nPB) (hnPB_def : c.nPB = if c.useN3 then 2 else 1)
    (hnQ : env.c.nQ = c.nQ) (hnQ_def : env.c.nQ = env.keptQBs.size * env.c.nP)
    (hnP : env.c.nP = c.nP) (hnP_def : env.c.nP = env.c.pairs.size)
    (hpairs : env.c.pairs = c.pairs) (hpairs_def : env.c.pairs = getPairs env.c.e1 env.c.e2 env.c.a)
    (hpi0 : env.pi0 = pi0) (hpi2 : env.pi2 = pi2)
    (hsigs : env.sigs = sigs.map toKBDPState) (htauBnd : env.tauBnd = tauBnd.map toKBVKey)
    (hact : ∀ t, isActiveTau env.p env.activeTaus (toKBVKey t) =
      if !isD1Prune then true else activeTaus.any (· == t))
    (hpMap : ∀ k, env.dm.pMap.getOpt (toKBVKey k) = dm.pMap.getOpt k)
    (hgetTau : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti →
      env.getTauAllI (toKBVKey t) = some ti ∧ ti < env.tauAll.size)
    (hXget : ∀ i < env.tauAll.size, env.certX.getD i 0 = c.X.getD i 0)
    (hgetQB : ∀ s t gb qb, (qbMap.getOpt (s, t, gb)).map Int.toNat = some qb →
      env.getQB (toKBDPState s) (toKBVKey t) gb = some qb ∧ qb < env.keptQBs.size)
    (hFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v →
      ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hPad : ∀ fk v, fk.tag = Online.tPAD → hMap.getOpt fk = some v →
      ∃ idx, env.padSlotOpt (toKBFKey fk) = some (idx, v))
    (hBndEq : ∀ sp, (env.bndSlotOpt (toKBBSpec sp)).map Prod.snd = cMap.getOpt sp)
    (hnPExp : c.maxC2 = true → (p.factoredC6 == 1) = true → c.nP ≤ (if c.e1 + c.e2 == 1 then 3 else 4))
    {st0 st1 : Online.OnlineStats}
    (hok : (if c.maxC2 then do
      let effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
      let (fc6Memo, stA) ← forIn (m := Except String) sigs ((#[] : Array (Array Int × Array (Array Int))), st0) (fun s1 stS1 => do
        if isD1Prune && s1.xb != 0 then pure (.yield stS1)
        else
          let stS2 ← forIn (m := Except String) sigs stS1 (fun s2 stS2 => do
            if isD1Prune && s2.xb != 0 then pure (.yield stS2)
            else
              let stK ← forIn (m := Except String) #[Online.t2L, Online.t2R] stS2 (fun kindTag stK => do
                let stGT ← forIn (m := Except String) [1:p.gMax + 1] stK (fun gT stGT => do
                  let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
                  let stGM ← forIn (m := Except String) [0:gMHi + 1] stGT (fun gM (fc6Memo, stGM) =>
                    nkA3Ear2GMStep p c dm hMap cMap tauAllIdx qbMap tauBnd activeTaus isD1Prune pi0 pi2 s1 s2 kindTag gT gM fc6Memo stGM)
                  pure (.yield stGM))
                pure (.yield stGT))
              pure (.yield stK))
          pure (.yield stS2))
      pure { stA with nFc6Caps := fc6Memo.size }
    else pure st0) = Except.ok st1) :
    (if !env.c.maxC2 then true
     else if env.p.factoredC6 == 1 then
       match buildFc6Entries env with
       | none => false
       | some entries =>
         streamAllOpt (a3Ear2FacItems env entries)
           (a3Ear2FacEdgeOf env entries) (a3EdgeOk env)
     else
       streamAllOpt (a3Ear2UnfacItems env)
         (a3Ear2UnfacEdgeOf env) (a3EdgeOk env)) = true := by
  rw [hmaxC2]
  by_cases hc2 : c.maxC2 = true
  · simp only [hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    dsimp only [Bind.bind, Except.bind] at hok
    cases hloop : forIn (m := Except String) sigs ((#[] : Array (Array Int × Array (Array Int))), st0) _ with
    | error _ => rw [hloop] at hok; cases hok
    | ok stFin =>
      have hnPBEnv : env.c.nPB = if env.c.useN3 then 2 else 1 := by rw [hnPB, hnPB_def, huseN3]
      have hBnd : ∀ sp v, cMap.getOpt sp = some v → ∃ idx, env.bndSlotOpt (toKBBSpec sp) = some (idx, v) := by
        intro sp v hv
        have h1 := hBndEq sp
        rw [hv] at h1
        cases h2 : env.bndSlotOpt (toKBBSpec sp) with
        | none => rw [h2] at h1; cases h1
        | some iv => rw [h2] at h1; simp only [Option.map_some, Option.some.injEq] at h1; exact ⟨iv.1, by rw [← h1]⟩
      have hShBsSz : ∀ s1 s2 kt gT gM, (Online.buildEar2Shape p s1 s2 kt gT gM).bsBase.size = gT + gM := by
        intro s1 s2 kt gT gM
        have h1 : (buildEar2Shape (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) kt gT gM).bsBase.size = gT + gM :=
          buildEar2Shape_bsBase_size _ _ _ _ _ _
        rw [buildEar2Shape_eq] at h1; simpa [toKBEar2Shape] using h1
      have hPairLt : ∀ pr, pairIdxOf env.c.pairs pr < env.c.nP := fun pr => by
        rw [hnP_def, hpairs_def]; exact pairIdxOf_lt_of_getPairs _ _ _ pr
      -- Extract all 5 loop levels cleanly by calling `nk_a3Ear2_gM_step` at the inner level
      have hStepLift : ∀ {α : Type} {f : Except String α} {v : α},
          Except.bind f (fun x => pure (ForInStep.yield x)) = Except.ok (ForInStep.yield v) → f = Except.ok v := by
        intro _ f _ h; cases f <;> cases h; rfl
      let GMProp := A3Ear2GMProp p c dm hMap cMap tauAllIdx qbMap tauBnd activeTaus isD1Prune pi0 pi2 env
      have hall := (forIn_array_except_forall
        (I := fun st : Array (Array Int × Array (Array Int)) × Online.OnlineStats => Fc6MemoInv c st.1)
        (Q := fun s1 => (isD1Prune && s1.xb != 0) = false →
          ∀ s2 ∈ sigs.toList, (isD1Prune && s2.xb != 0) = false →
            ∀ kindTag ∈ (#[Online.t2L, Online.t2R] : Array Nat).toList,
              ∀ gT, 1 ≤ gT → gT < p.gMax + 1 →
                let effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
                let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
                ∀ gM < gMHi + 1, GMProp s1 s2 kindTag gT gM)
        (fun _ _ h => by simp at h)
        (fun s1 _ stS1 hMI1 => by
          by_cases h1 : (isD1Prune && s1.xb != 0) = true
          · simp only [h1, ↓reduceIte, Pure.pure, Except.pure]; exact ⟨hMI1, fun h => by cases h⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            cases hs2 : forIn (m := Except String) sigs stS1 _ with
            | error _ => trivial
            | ok stS2 =>
              have hS2 := forIn_array_except_forall (I := fun st => Fc6MemoInv c st.1)
                (Q := fun s2 => (isD1Prune && s2.xb != 0) = false →
                  ∀ kindTag ∈ (#[Online.t2L, Online.t2R] : Array Nat).toList,
                    ∀ gT, 1 ≤ gT → gT < p.gMax + 1 →
                      let effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
                      let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
                      ∀ gM < gMHi + 1, GMProp s1 s2 kindTag gT gM) hMI1
                (fun s2 _ stA hMI2 => by
                  by_cases h2 : (isD1Prune && s2.xb != 0) = true
                  · simp only [h2, ↓reduceIte, Pure.pure, Except.pure]; exact ⟨hMI2, fun h => by cases h⟩
                  · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                    cases hk : forIn (m := Except String) #[Online.t2L, Online.t2R] stA _ with
                    | error _ => trivial
                    | ok stK =>
                      have hK := forIn_array_except_forall (I := fun st => Fc6MemoInv c st.1)
                        (Q := fun kindTag => ∀ gT, 1 ≤ gT → gT < p.gMax + 1 →
                          let effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
                          let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
                          ∀ gM < gMHi + 1, GMProp s1 s2 kindTag gT gM) hMI2
                        (fun kindTag _ stB hMI3 => by
                          cases hgt : forIn (m := Except String) [1:p.gMax + 1] stB _ with
                          | error _ => trivial
                          | ok stGT =>
                            have hGT := forIn_range_except_forall (I := fun st => Fc6MemoInv c st.1)
                              (Q := fun gT =>
                                let effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
                                let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
                                ∀ gM < gMHi + 1, GMProp s1 s2 kindTag gT gM) hMI3
                              (fun gT _ _ stC hMI4 => by
                                cases hgm : forIn (m := Except String) [0:_ + 1] stC _ with
                                | error _ => trivial
                                | ok stGM =>
                                  have hGM := forIn_range_except_forall (I := fun st => Fc6MemoInv c st.1)
                                    (Q := fun gM => GMProp s1 s2 kindTag gT gM) hMI4
                                    (fun gM _ _ stD hMI5 => by
                                      rcases stD with ⟨fc6Memo, stGM⟩
                                      dsimp only
                                      have hstep := nk_a3Ear2_gM_step (dm := dm) (hMap := hMap) (tauAllIdx := tauAllIdx)
                                        (qbMap := qbMap) (tauBnd := tauBnd) (activeTaus := activeTaus)
                                        (isD1Prune := isD1Prune) (pi0 := pi0) (pi2 := pi2)
                                        he1 he2 hM hMe2 hneg hBndEq s1 s2 kindTag gT gM
                                        (hShBsSz s1 s2 kindTag gT gM) fc6Memo stGM hMI5
                                      cases hres : nkA3Ear2GMStep p c dm hMap cMap tauAllIdx qbMap tauBnd activeTaus
                                          isD1Prune pi0 pi2 s1 s2 kindTag gT gM fc6Memo stGM with
                                      | error _ => trivial
                                      | ok step =>
                                        rw [hres] at hstep
                                        cases step with
                                        | done _ => exact hstep
                                        | yield out => exact hstep) hgm
                                  exact ⟨hGM.1, fun gM hgM => hGM.2 gM (Nat.zero_le _) hgM⟩) hgt
                            exact ⟨hGT.1, hGT.2⟩) hk
                      exact ⟨hK.1, fun _ => hK.2⟩) hs2
              exact ⟨hS2.1, fun _ => hS2.2⟩)
        hloop).2
      -- Discharge factored vs unfactored branches
      have hdomInfo : ∀ it ∈ ear2DomainItems env,
          ∃ s1 s2 : Online.DPState,
            s1 ∈ sigs.toList ∧ s2 ∈ sigs.toList ∧
            (isD1Prune && s1.xb != 0) = false ∧ (isD1Prune && s2.xb != 0) = false ∧
            it.1 = toKBDPState s1 ∧ it.2.1 = toKBDPState s2 ∧
            1 ≤ it.2.2.2.1 ∧ it.2.2.2.1 < p.gMax + 1 ∧
            it.2.2.2.2 < min p.gMax (if it.2.2.2.1 ≤ (if p.maxMp > 0 then p.maxMp else 2 * p.gMax)
              then (if p.maxMp > 0 then p.maxMp else 2 * p.gMax) - it.2.2.2.1 else 0) + 1 := by
        intro it hit
        unfold ear2DomainItems at hit
        rw [hmaxC2, hc2, hsigs, Array.toList_map] at hit
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hit
        obtain ⟨s1KB, hs1KB, h1⟩ := List.mem_flatMap.mp hit
        obtain ⟨s1, hs1M, rfl⟩ := List.mem_map.mp hs1KB
        by_cases h1sk : (isD1Prune && s1.xb != 0) = true
        · rw [hpr, show ((toKBDPState s1).xb != 0) = (s1.xb != 0) from rfl, h1sk] at h1; simp at h1
        · have h1F := Bool.eq_false_iff.mpr h1sk
          rw [hpr, show ((toKBDPState s1).xb != 0) = (s1.xb != 0) from rfl, h1F] at h1
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨s2KB, hs2KB, h2⟩ := List.mem_flatMap.mp h1
          obtain ⟨s2, hs2M, rfl⟩ := List.mem_map.mp hs2KB
          by_cases h2sk : (isD1Prune && s2.xb != 0) = true
          · rw [show ((toKBDPState s2).xb != 0) = (s2.xb != 0) from rfl, h2sk] at h2; simp at h2
          · have h2F := Bool.eq_false_iff.mpr h2sk
            rw [show ((toKBDPState s2).xb != 0) = (s2.xb != 0) from rfl, h2F] at h2
            simp only [Bool.false_eq_true, ↓reduceIte] at h2
            obtain ⟨orient, _, h3⟩ := List.mem_flatMap.mp h2
            obtain ⟨dgT, hdgT, h4⟩ := List.mem_flatMap.mp h3
            obtain ⟨gM, hgM, rfl⟩ := List.mem_map.mp h4
            rw [List.mem_range, hp] at hdgT hgM
            dsimp only [toKBAutoParams] at hdgT hgM
            exact ⟨s1, s2, hs1M, hs2M, h1F, h2F, rfl, rfl, show 1 ≤ 1 + dgT by omega, show 1 + dgT < p.gMax + 1 by omega, hgM⟩
      have horTag : ∀ orient : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4Ear2Orient,
          orientTag orient ∈ (#[Online.t2L, Online.t2R] : Array Nat).toList := by
        intro o; cases o <;> simp [orientTag, t2L, t2R, Online.t2L, Online.t2R]
      by_cases hfc : (p.factoredC6 == 1) = true
      · have hfcKB : (env.p.factoredC6 == 1) = true := by rw [hp]; exact hfc
        simp only [hfcKB, ↓reduceIte]
        have hnPLe : ¬(env.c.nP > (if env.c.e1 + env.c.e2 == 1 then 3 else 4)) := by
          have := hnPExp hc2 hfc; rw [hnP, he1, he2]; omega
        let EntProp (ent : Fc6PortEntry) : Prop :=
          ∃ s1 s2 : Online.DPState,
            ent.s1 = toKBDPState s1 ∧ ent.s2 = toKBDPState s2 ∧
            ent.pLi < c.nP ∧ ent.pRi < c.nP ∧
            ent.sh = toKBEar2Shape (Online.buildEar2Shape p s1 s2 (orientTag ent.orient) ent.gT ent.gM) ∧
            ∀ tau ∈ tauBnd.toList, (if !isD1Prune then true else activeTaus.any (· == tau)) = true →
              ∃ ti dssV q3b q1b,
                (tauAllIdx.getOpt tau).map Int.toNat = some ti ∧
                hMap.getOpt (Online.mkDSSFace p s1 s2 tau (Online.buildEar2Shape p s1 s2 (orientTag ent.orient) ent.gT ent.gM).ekRoot) = some dssV ∧
                (qbMap.getOpt (s1, tau, (Online.buildEar2Shape p s1 s2 (orientTag ent.orient) ent.gT ent.gM).ga1)).map Int.toNat = some q3b ∧
                (qbMap.getOpt (s2, tau, (Online.buildEar2Shape p s1 s2 (orientTag ent.orient) ent.gT ent.gM).gb2)).map Int.toNat = some q1b ∧
                ∀ pb < c.nPB,
                  let gBonus := if c.gThr > 0 && (ent.gT ≥ c.gThr || ent.gM ≥ c.gThr) then c.lamG else 0
                  let w := VoronoiK2.upperPiRat (-2 * (ent.psvT + ent.psvM)) c.den + ent.fBaseSum + gBonus -
                    (2 * c.A + Int.ofNat (ent.gT + ent.gM) * c.Bp + c.M2) + dssV - c.X.getD ti 0 + ent.dvm
                  pi2.getD (pb * c.nQ + (q3b * c.nP + ent.pLi)) 0 + w ≤
                    pi0.getD (pb * c.nQ + (q1b * c.nP + ent.pRi)) 0
        have hBuild : ∃ entries, buildFc6Entries env = some entries ∧
            ∀ ent ∈ entries, EntProp ent := by
          unfold buildFc6Entries
          simp only [hmaxC2, hc2, hfcKB, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnPLe]
          have hfold : ∀ (l : List (DPState × DPState × DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4Ear2Orient × Nat × Nat)),
              (∀ it ∈ l, it ∈ ear2DomainItems env) →
              ∀ acc : List Fc6PortEntry,
              (∀ ent ∈ acc, EntProp ent) →
              ∃ out, l.foldlM (init := acc) (fun acc (s1, s2, orient, gT, gM) => do
                let sh := buildEar2Shape env.p s1 s2 (orientTag orient) gT gM
                let psvT ← env.dm.pMap.getOpt sh.svT
                let psvM ← env.dm.pMap.getOpt sh.svM
                let (fBaseIdxs, pBaseIdxs, fBaseSum) ← resolveFaceList env sh.fsBase.toList
                if !pBaseIdxs.isEmpty then none
                let gCnt := gT + gM
                if gCnt == 0 then none
                let edgeW := buildFc6EdgeW env sh.bsBase
                if !fc6EdgeWNoUnderflow gCnt env.c.halfNeg edgeW then none
                let dpM := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.evalK4Fc6OutMax gCnt env.c.e1 env.c.e2 env.c.halfNeg edgeW
                let added := (List.range env.c.nP).flatMap fun pLi =>
                  (List.range env.c.nP).filterMap fun pRi =>
                    let dvm := matGet dpM pLi pRi env.c.negInf
                    if env.c.halfNeg < dvm && !((env.c.e1 + env.c.e2 == 1) && pLi / 2 == 1 && pLi % 2 == 1) then
                      some { s1, s2, orient, gT, gM, pLi, pRi, sh, psvT, psvM, fBaseIdxs, fBaseSum, edgeW, dvm }
                    else none
                some (acc ++ added)) = some out ∧
              ∀ ent ∈ out, EntProp ent := by
            intro l; induction l with
            | nil => intro _ acc hacc; exact ⟨acc, rfl, hacc⟩
            | cons it rest ih =>
              intro hsub acc hacc
              rcases it with ⟨s1KB, s2KB, orient, gT, gM⟩
              obtain ⟨s1, s2, hs1M, hs2M, h1F, h2F, rfl, rfl, hgTGe, hgTLt, hgMLt⟩ :=
                hdomInfo _ (hsub _ (List.mem_cons_self ..))
              obtain ⟨psvT, psvM, hpt, hpm, hfcRes, _⟩ :=
                hall s1 hs1M h1F s2 hs2M h2F (orientTag orient) (horTag orient) gT hgTGe hgTLt gM hgMLt
              obtain ⟨fBase, hfBase, huf, htauAll⟩ := hfcRes hfc
              let shNK := Online.buildEar2Shape p s1 s2 (orientTag orient) gT gM
              have hshEq : buildEar2Shape env.p (toKBDPState s1) (toKBDPState s2) (orientTag orient) gT gM =
                  toKBEar2Shape shNK := by rw [hp]; exact buildEar2Shape_eq p s1 s2 _ gT gM
              obtain ⟨fBaseIdxs, pBaseIdxs, hrf, hnp⟩ := sumFArr_to_resolveFaceList hFace hPad hfBase
              have hnoPad : ∀ f ∈ shNK.fsBase.toList, f.tag ≠ Online.tPAD := by
                intro f hf
                exact buildEar2Shape_no_pad (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) (orientTag orient) gT gM
                  (toKBFKey f) (by rw [buildEar2Shape_eq]; dsimp only [toKBEar2Shape]; rw [Array.toList_map]; exact List.mem_map.mpr ⟨f, hf, rfl⟩)
              have hpEmp : pBaseIdxs = [] := hnp hnoPad
              have hgNe0 : (gT + gM == 0) = false := by dsimp only at hgTGe; rw [beq_eq_false_iff_ne]; omega
              have hufKB : fc6EdgeWNoUnderflow (gT + gM) env.c.halfNeg (buildFc6EdgeW env (toKBEar2Shape shNK).bsBase) = true := by
                rw [hhalf, fc6EdgeWNoUnderflow_eq]; exact huf
              have hdpEq : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.evalK4Fc6OutMax (gT + gM) env.c.e1 env.c.e2 env.c.halfNeg (buildFc6EdgeW env (toKBEar2Shape shNK).bsBase) =
                  VoronoiK4.evalK4Fc6OutMax (gT + gM) c.e1 c.e2 c.halfNeg (buildFc6EdgeW env (shNK.bsBase.map toKBBBase)) := by
                rw [he1, he2, hhalf]; exact (evalK4Fc6OutMax_eq ..).symm
              rw [List.foldlM_cons]; dsimp only [Bind.bind]
              rw [hshEq, show (toKBEar2Shape shNK).svT = toKBVKey shNK.svT from rfl,
                show (toKBEar2Shape shNK).svM = toKBVKey shNK.svM from rfl,
                hpMap, hpt, Option.bind_some, hpMap, hpm, Option.bind_some,
                show (toKBEar2Shape shNK).fsBase = shNK.fsBase.map toKBFKey from rfl,
                hrf, Option.bind_some, hpEmp]
              simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgNe0, hufKB, Option.bind_some]
              refine ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) _ (fun ent hent => ?_)
              rcases List.mem_append.mp hent with hOld | hNew
              · exact hacc ent hOld
              · obtain ⟨pLi, hpLiR, h1⟩ := List.mem_flatMap.mp hNew
                obtain ⟨pRi, hpRiR, h2⟩ := List.mem_filterMap.mp h1
                rw [List.mem_range, hnP] at hpLiR hpRiR
                split at h2
                · rename_i hcond
                  simp only [Option.some.injEq] at h2; subst h2
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  refine ⟨s1, s2, rfl, rfl, hpLiR, hpRiR, rfl, fun tau htauM htauAct => ?_⟩
                  obtain ⟨ti, dssV, q3b, q1b, hti, hdss, hq3, hq1, hineq⟩ := htauAll tau htauM htauAct
                  refine ⟨ti, dssV, q3b, q1b, hti, hdss, hq3, hq1, fun pb hpb => ?_⟩
                  have hdvmEq : matGet (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.evalK4Fc6OutMax (gT + gM) env.c.e1 env.c.e2 env.c.halfNeg (buildFc6EdgeW env (toKBEar2Shape shNK).bsBase)) pLi pRi env.c.negInf =
                      VoronoiK4.matGet (VoronoiK4.evalK4Fc6OutMax (gT + gM) c.e1 c.e2 c.halfNeg (buildFc6EdgeW env (shNK.bsBase.map toKBBBase))) pLi pRi c.negInf := by
                    rw [hdpEq, hneg]; rfl
                  have hdvGt : c.halfNeg < VoronoiK4.matGet (VoronoiK4.evalK4Fc6OutMax (gT + gM) c.e1 c.e2 c.halfNeg (buildFc6EdgeW env (shNK.bsBase.map toKBBBase))) pLi pRi c.negInf := by
                    rw [← hdvmEq, ← hhalf]; exact hcond.1
                  have h := hineq pLi hpLiR pRi hpRiR hdvGt pb hpb
                  dsimp only; rw [hdvmEq]; exact h
                · cases h2
          exact hfold (ear2DomainItems env) (fun _ h => h) [] (fun _ h => by cases h)
        obtain ⟨entries, hBuildEq, hentAll⟩ := hBuild
        rw [hBuildEq]
        unfold streamAllOpt a3Ear2FacItems
        rw [List.all_eq_true, htauBnd, Array.toList_map]
        intro it hit
        obtain ⟨idx, hidxR, hit1⟩ := List.mem_flatMap.mp hit
        rw [List.mem_range] at hidxR
        obtain ⟨tauKB, htauKB, hit2⟩ := List.mem_flatMap.mp hit1
        obtain ⟨htauM, htauAct⟩ := List.mem_filter.mp htauKB
        obtain ⟨tau, htauMem, rfl⟩ := List.mem_map.mp htauM
        obtain ⟨pbB, hpbMem, rfl⟩ := List.mem_map.mp hit2
        rw [hact tau] at htauAct
        set ent := entries[idx]'hidxR
        obtain ⟨s1, s2, hs1Eq, hs2Eq, hpLiLt, hpRiLt, hshEq, htauAll⟩ := hentAll ent (List.getElem_mem hidxR)
        obtain ⟨ti, dssV, q3b, q1b, hti, hdss, hq3, hq1, hineq⟩ := htauAll tau htauMem htauAct
        obtain ⟨htiKB, htiLt⟩ := hgetTau tau ti hti
        obtain ⟨hq3KB, hq3Lt⟩ := hgetQB s1 tau _ q3b hq3
        obtain ⟨hq1KB, hq1Lt⟩ := hgetQB s2 tau _ q1b hq1
        have hdssTag : (Online.mkDSSFace p s1 s2 tau (Online.buildEar2Shape p s1 s2 (orientTag ent.orient) ent.gT ent.gM).ekRoot).tag ≠ Online.tPAD := by
          unfold Online.mkDSSFace; split_ifs <;> (rw [nk_canonFKey_tag]; decide)
        obtain ⟨fDss, hfDss⟩ := hFace _ dssV hdssTag hdss
        unfold a3Ear2FacEdgeOf; dsimp only [Bind.bind]
        rw [List.getElem?_eq_getElem hidxR, Option.bind_some, hs1Eq, hs2Eq, hshEq, hp]
        dsimp only [toKBEar2Shape]
        rw [mkDSSFace_eq, hfDss, Option.bind_some, htiKB, Option.bind_some, hq3KB, Option.bind_some, hq1KB]
        dsimp only [Option.bind, a3EdgeOk, SliceEnv.stateIdx]
        dsimp only [ent] at hpLiLt hpRiLt
        have hidx2 : (if env.c.useN3 && pbB then 1 else 0) * env.c.nQ + (q3b * env.c.nP + entries[idx].pLi) < env.nL :=
          env_baseIdx_lt hnPBEnv hnQ_def hq3Lt (by omega)
        have hidx0 : (if env.c.useN3 && pbB then 1 else 0) * env.c.nQ + (q1b * env.c.nP + entries[idx].pRi) < env.nL :=
          env_baseIdx_lt hnPBEnv hnQ_def hq1Lt (by omega)
        have hpbLt : (if c.useN3 && pbB then 1 else 0) < c.nPB := by
          rw [← hnPB, ← huseN3]; exact pb_mem_pbList_lt hnPBEnv hpbMem
        simp only [Nat.add_sub_cancel_left, hidx2, hidx0, decide_true, beq_self_eq_true, Bool.and_self, Bool.true_and]
        rw [hpi0, hpi2, hnQ, hnP, huseN3, decide_eq_true_eq]
        unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a3Ear2FactoredExtraConst baseCertOfEnv
        dsimp only
        rw [hXget ti htiLt, hden, hA, hBp, hM2, hlamG, hgThr, ← upperPiRat_eq]
        have h := hineq (if c.useN3 && pbB then 1 else 0) hpbLt
        dsimp only [ent] at h
        by_cases hgB : (0 < c.gThr && (c.gThr ≤ entries[idx].gT || c.gThr ≤ entries[idx].gM)) = true
        · simp only [hgB, ↓reduceIte, Int.ofNat_eq_natCast] at h ⊢; omega
        · simp only [hgB, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast] at h ⊢; omega
      · have hfcF : (p.factoredC6 == 1) = false := Bool.eq_false_iff.mpr hfc
        have hfcKBF : (env.p.factoredC6 == 1) = false := by rw [hp]; exact hfcF
        simp only [hfcKBF, Bool.false_eq_true, ↓reduceIte]
        unfold streamAllOpt a3Ear2UnfacItems
        rw [hmaxC2, hc2, hfcKBF, htauBnd, Array.toList_map]
        simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
        intro it hit
        obtain ⟨dom, hdomM, hit1⟩ := List.mem_flatMap.mp hit
        rcases dom with ⟨s1KB, s2KB, orient, gT, gM⟩
        obtain ⟨s1, s2, hs1M, hs2M, h1F, h2F, rfl, rfl, hgTGe, hgTLt, hgMLt⟩ := hdomInfo _ hdomM
        let shNK := Online.buildEar2Shape p s1 s2 (orientTag orient) gT gM
        have hshEq : buildEar2Shape env.p (toKBDPState s1) (toKBDPState s2) (orientTag orient) gT gM =
            toKBEar2Shape shNK := by rw [hp]; exact buildEar2Shape_eq p s1 s2 _ gT gM
        rw [hshEq, show (toKBEar2Shape shNK).bsBase = shNK.bsBase.map toKBBBase from rfl,
          Array.size_map, he1, he2, expandNormPats_eq, Array.toList_map] at hit1
        obtain ⟨patKB, hpatKB, hit2⟩ := List.mem_flatMap.mp hit1
        obtain ⟨pat, hpatM, rfl⟩ := List.mem_map.mp hpatKB
        obtain ⟨tauKB, htauKB, hit3⟩ := List.mem_flatMap.mp hit2
        obtain ⟨htauM, htauAct⟩ := List.mem_filter.mp htauKB
        obtain ⟨tau, htauMem, rfl⟩ := List.mem_map.mp htauM
        obtain ⟨pbB, hpbMem, rfl⟩ := List.mem_map.mp hit3
        rw [hact tau] at htauAct
        obtain ⟨psvT, psvM, hpt, hpm, _, hunfRes⟩ :=
          hall s1 hs1M h1F s2 hs2M h2F (orientTag orient) (horTag orient) gT hgTGe hgTLt gM hgMLt
        obtain ⟨fSum, bSum, hfSum, hbSum, htauAll⟩ := hunfRes hfcF pat hpatM
        obtain ⟨ti, dssV, q3b, q1b, hti, hdss, hq3, hq1, hineq⟩ := htauAll tau htauMem htauAct
        obtain ⟨fIdxsT, pIdxsT, hrfT, hnpT⟩ := sumFArrOO_to_resolveFaceList hFace hPad hfSum
        have hpEmp : pIdxsT = [] := hnpT fun f hf =>
          buildEar2Shape_no_pad (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) (orientTag orient) gT gM
            (toKBFKey f) (by rw [buildEar2Shape_eq]; dsimp only [toKBEar2Shape]; rw [Array.toList_map]; exact List.mem_map.mpr ⟨f, hf, rfl⟩)
        obtain ⟨bIdxs, hrb⟩ := sumBPat_to_resolveBndList hBnd hbSum
        obtain ⟨htiKB, htiLt⟩ := hgetTau tau ti hti
        obtain ⟨hq3KB, hq3Lt⟩ := hgetQB s1 tau shNK.ga1 q3b hq3
        obtain ⟨hq1KB, hq1Lt⟩ := hgetQB s2 tau shNK.gb2 q1b hq1
        have hdssTag : (Online.mkDSSFace p s1 s2 tau shNK.ekRoot).tag ≠ Online.tPAD := by
          unfold Online.mkDSSFace; split_ifs <;> (rw [nk_canonFKey_tag]; decide)
        obtain ⟨fDss, hfDss⟩ := hFace _ dssV hdssTag hdss
        have hrf : resolveFaceList env
            (mkDSSFace env.p (toKBDPState s1) (toKBDPState s2) (toKBVKey tau) (toKBEKey shNK.ekRoot) ::
              (applyFanCutPat p.ooCutSep 5 (shNK.fsBase.map toKBFKey) (shNK.bsBase.map toKBBBase) (toKBCutPat pat)).1) =
            some (fDss :: fIdxsT, [], dssV + fSum) := by
          unfold resolveFaceList; dsimp only [Bind.bind]
          rw [hrfT, hpEmp, Option.bind_some, hp, mkDSSFace_eq]
          have hnp : ((toKBFKey (Online.mkDSSFace p s1 s2 tau shNK.ekRoot)).tag == tPAD) = false :=
            beq_false_of_ne hdssTag
          simp only [hnp, Bool.false_eq_true, ↓reduceIte, hfDss]; rfl
        have hrb' : resolveBndList env
            (applyFanCutPat p.ooCutSep 5 (shNK.fsBase.map toKBFKey) (shNK.bsBase.map toKBBBase) (toKBCutPat pat)).2 =
            some (bIdxs, bSum) := by
          unfold applyFanCutPat; exact hrb
        unfold a3Ear2UnfacEdgeOf; dsimp only [Bind.bind]
        rw [hshEq, show (toKBEar2Shape shNK).svT = toKBVKey shNK.svT from rfl,
          show (toKBEar2Shape shNK).svM = toKBVKey shNK.svM from rfl,
          show (toKBEar2Shape shNK).fsBase = shNK.fsBase.map toKBFKey from rfl,
          show (toKBEar2Shape shNK).bsBase = shNK.bsBase.map toKBBBase from rfl,
          show (toKBEar2Shape shNK).ekRoot = toKBEKey shNK.ekRoot from rfl,
          show (toKBEar2Shape shNK).ga1 = shNK.ga1 from rfl,
          show (toKBEar2Shape shNK).gb2 = shNK.gb2 from rfl,
          hpMap, hpt, Option.bind_some, hpMap, hpm, Option.bind_some,
          show env.p.ooCutSep = p.ooCutSep from by rw [hp]; rfl,
          hrf, Option.bind_some]
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrb', Option.bind_some,
          htiKB, hq3KB, hq1KB]
        dsimp only [a3EdgeOk, SliceEnv.stateIdx]
        have hpLiEq : pairIdxOf env.c.pairs (toKBCutPat pat).pL = Online.pairIdxOf c.pairs pat.pL := by
          rw [hpairs]; exact pairIdxOf_eq c.pairs pat.pL
        have hpRiEq : pairIdxOf env.c.pairs (toKBCutPat pat).pR = Online.pairIdxOf c.pairs pat.pR := by
          rw [hpairs]; exact pairIdxOf_eq c.pairs pat.pR
        have hidx2 : (if env.c.useN3 && pbB then 1 else 0) * env.c.nQ + (q3b * env.c.nP + pairIdxOf env.c.pairs (toKBCutPat pat).pL) < env.nL :=
          env_baseIdx_lt hnPBEnv hnQ_def hq3Lt (hPairLt _)
        have hidx0 : (if env.c.useN3 && pbB then 1 else 0) * env.c.nQ + (q1b * env.c.nP + pairIdxOf env.c.pairs (toKBCutPat pat).pR) < env.nL :=
          env_baseIdx_lt hnPBEnv hnQ_def hq1Lt (hPairLt _)
        have hpbLt : (if c.useN3 && pbB then 1 else 0) < c.nPB := by
          rw [← hnPB, ← huseN3]; exact pb_mem_pbList_lt hnPBEnv hpbMem
        simp only [Nat.add_sub_cancel_left, hidx2, hidx0, decide_true, beq_self_eq_true, Bool.and_self, Bool.true_and]
        rw [hpi0, hpi2, hnQ, hnP, huseN3, hpLiEq, hpRiEq, decide_eq_true_eq]
        unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a3Ear2UnfactoredExtraConst baseCertOfEnv
        dsimp only
        rw [hXget ti htiLt, hden, hA, hBp, hM, hMe2, hM2, hlamG, hgThr, ← upperPiRat_eq]
        have h := hineq (if c.useN3 && pbB then 1 else 0) hpbLt
        dsimp only at h
        have hnc1 : (toKBCutPat pat).nc1 = pat.nc1 := rfl
        have hnc2 : (toKBCutPat pat).nc2 = pat.nc2 := rfl
        rw [hnc1, hnc2]
        by_cases hgB : (0 < c.gThr && (c.gThr ≤ gT || c.gThr ≤ gM)) = true
        · simp only [hgB, ↓reduceIte, Int.ofNat_eq_natCast] at h ⊢; omega
        · simp only [hgB, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast] at h ⊢; omega
  · simp [hc2]


/-! ### Section 5C: Direct Top-Level Bridge for `checkK4OnlineSliceDiag`, `checkK4OnlineBundleBool`, & `checkK4OnlineShard` -/

private theorem array_mapM_except_ok {α β : Type} [Inhabited α] [Inhabited β]
    {f : α → Except String β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = Except.ok ys) :
    ys.size = xs.size ∧ ∀ i < xs.size, f (xs.getD i default) = Except.ok (ys.getD i default) := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hm : xs.toList.mapM f with
  | error e => simp [hm] at h
  | ok l =>
    simp only [hm, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    have aux : ∀ (as : List α) (bs : List β), as.mapM f = Except.ok bs →
        ∃ hlen : bs.length = as.length, ∀ i (hi : i < as.length),
          f (as[i]'hi) = Except.ok (bs[i]'(hlen ▸ hi)) := by
      intro as; induction as with
      | nil =>
        intro bs hbs
        simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hbs
        subst hbs; exact ⟨rfl, fun _ hi => by cases hi⟩
      | cons a rest ih =>
        intro bs hbs
        simp only [List.mapM_cons, Bind.bind, Except.bind] at hbs
        cases hfa : f a with
        | error e => rw [hfa] at hbs; cases hbs
        | ok b =>
          rw [hfa] at hbs; dsimp only at hbs
          cases hmr : rest.mapM f with
          | error e => rw [hmr] at hbs; cases hbs
          | ok bs' =>
            rw [hmr] at hbs; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hbs
            subst hbs
            obtain ⟨hlen, hget⟩ := ih bs' hmr
            refine ⟨by simp [hlen], fun i hi => ?_⟩
            cases i with
            | zero => exact hfa
            | succ j => exact hget j (Nat.lt_of_succ_lt_succ hi)
    obtain ⟨hlen, hget⟩ := aux xs.toList l hm
    refine ⟨by simpa using hlen, fun i hi => ?_⟩
    have hi' : i < xs.toList.length := by simpa using hi
    have h1 := hget i hi'
    have hL : xs.getD i default = xs.toList[i]'hi' := by simp [Array.getD, hi]
    have hR : l.toArray.getD i default = l[i]'(hlen ▸ hi') := by
      have hiL : i < l.length := hlen ▸ hi'
      simp [Array.getD, hiL]
    rw [hL, hR]; exact h1

private theorem array_mapM_option_ok {α β : Type}
    {f : α → Option β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = some ys) :
    ∃ hsz : ys.size = xs.size, ∀ i (hi : i < xs.size),
      f (xs[i]'hi) = some (ys[i]'(hsz ▸ hi)) := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hm : xs.toList.mapM f with
  | none => simp [hm] at h
  | some l =>
    simp only [hm, Option.map_eq_map, Option.map, Option.some.injEq] at h
    subst h
    have aux : ∀ (as : List α) (bs : List β), as.mapM f = some bs →
        ∃ hlen : bs.length = as.length, ∀ i (hi : i < as.length),
          f (as[i]'hi) = some (bs[i]'(hlen ▸ hi)) := by
      intro as; induction as with
      | nil =>
        intro bs hbs
        simp only [List.mapM_nil, Pure.pure, Option.some.injEq] at hbs
        subst hbs; exact ⟨rfl, fun _ hi => by cases hi⟩
      | cons a rest ih =>
        intro bs hbs
        simp only [List.mapM_cons, Option.bind_eq_bind] at hbs
        cases hfa : f a with
        | none => rw [hfa] at hbs; cases hbs
        | some b =>
          rw [hfa] at hbs; dsimp only [Option.bind] at hbs
          cases hmr : rest.mapM f with
          | none => rw [hmr] at hbs; cases hbs
          | some bs' =>
            rw [hmr] at hbs; simp only [Option.pure_def, Option.some.injEq] at hbs
            subst hbs
            obtain ⟨hlen, hget⟩ := ih bs' hmr
            refine ⟨by simp [hlen], fun i hi => ?_⟩
            cases i with
            | zero => exact hfa
            | succ j => exact hget j (Nat.lt_of_succ_lt_succ hi)
    obtain ⟨hlen, hget⟩ := aux xs.toList l hm
    refine ⟨by simpa using hlen, fun i hi => ?_⟩
    exact hget i (by simpa using hi)

private theorem forIn_list_except_pure {α σ : Type} (l : List α) (init : σ)
    (f : α → σ → ForInStep σ) :
    forIn (m := Except String) l init (fun x s => pure (f x s)) =
      Except.ok (Id.run (forIn (m := Id) l init f)) := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.forIn_cons, Bind.bind, Except.bind, Pure.pure, Except.pure, Id.run]
    cases hf : f a init with
    | done s' => rfl
    | yield s' => exact ih s'

private theorem forIn_array_except_pure_eq {α σ : Type} (xs : Array α) (init : σ)
    (f1 : α → σ → Except String (ForInStep σ))
    (f2 : α → σ → ForInStep σ)
    (h : ∀ x s, f1 x s = pure (f2 x s)) :
    forIn (m := Except String) xs init f1 =
      Except.ok (Id.run (forIn (m := Id) xs init f2)) := by
  have hfun : f1 = fun x s => pure (f2 x s) := funext fun x => funext fun s => h x s
  rw [hfun, ← Array.forIn_toList, ← Array.forIn_toList]
  exact forIn_list_except_pure xs.toList init f2

private theorem forIn_list_except_map_state {α σ₁ σ₂ : Type} (g : σ₁ → σ₂)
    (l : List α) (init : σ₁)
    (f1 : α → σ₁ → Except String (ForInStep σ₁))
    (f2 : α → σ₂ → Except String (ForInStep σ₂))
    (hstep : ∀ x s,
      (f1 x s).map (fun r => match r with | .yield s' => .yield (g s') | .done s' => .done (g s')) =
        f2 x (g s)) :
    (forIn (m := Except String) l init f1).map g = forIn (m := Except String) l (g init) f2 := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.forIn_cons, Bind.bind, Except.bind]
    have hs := hstep a init
    rw [← hs]
    cases h1 : f1 a init with
    | error e => rfl
    | ok r =>
      cases r with
      | done s' => rfl
      | yield s' => exact ih s'

private theorem forIn_array_except_map_state {α σ₁ σ₂ : Type} (g : σ₁ → σ₂)
    (xs : Array α) (init : σ₁)
    (f1 : α → σ₁ → Except String (ForInStep σ₁))
    (f2 : α → σ₂ → Except String (ForInStep σ₂))
    (hstep : ∀ x s,
      (f1 x s).map (fun r => match r with | .yield s' => .yield (g s') | .done s' => .done (g s')) =
        f2 x (g s)) :
    (forIn (m := Except String) xs init f1).map g = forIn (m := Except String) xs (g init) f2 := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  exact forIn_list_except_map_state g xs.toList init f1 f2 hstep

private theorem forIn_range_except_map_state {σ₁ σ₂ : Type} (g : σ₁ → σ₂)
    (lo hi : Nat) (init : σ₁)
    (f1 : Nat → σ₁ → Except String (ForInStep σ₁))
    (f2 : Nat → σ₂ → Except String (ForInStep σ₂))
    (hstep : ∀ x s,
      (f1 x s).map (fun r => match r with | .yield s' => .yield (g s') | .done s' => .done (g s')) =
        f2 x (g s)) :
    (forIn (m := Except String) [lo:hi] init f1).map g = forIn (m := Except String) [lo:hi] (g init) f2 := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_list_except_map_state g _ init f1 f2 hstep

private theorem forIn_array_except_map_state_ok {α σ₁ σ₂ : Type} (g : σ₁ → σ₂)
    {xs : Array α} {init out : σ₁}
    {f1 : α → σ₁ → Except String (ForInStep σ₁)}
    {f2 : α → σ₂ → Except String (ForInStep σ₂)}
    (hok : forIn (m := Except String) xs init f1 = Except.ok out)
    (hstep : ∀ x s,
      (f1 x s).map (fun r => match r with | .yield s' => .yield (g s') | .done s' => .done (g s')) =
        f2 x (g s)) :
    forIn (m := Except String) xs (g init) f2 = Except.ok (g out) := by
  rw [← forIn_array_except_map_state g xs init f1 f2 hstep, hok]; rfl

private theorem forIn_range_except_map_state_ok {σ₁ σ₂ : Type} (g : σ₁ → σ₂)
    {lo hi : Nat} {init out : σ₁}
    {f1 : Nat → σ₁ → Except String (ForInStep σ₁)}
    {f2 : Nat → σ₂ → Except String (ForInStep σ₂)}
    (hok : forIn (m := Except String) [lo:hi] init f1 = Except.ok out)
    (hstep : ∀ x s,
      (f1 x s).map (fun r => match r with | .yield s' => .yield (g s') | .done s' => .done (g s')) =
        f2 x (g s)) :
    forIn (m := Except String) [lo:hi] (g init) f2 = Except.ok (g out) := by
  rw [← forIn_range_except_map_state g lo hi init f1 f2 hstep, hok]; rfl

private theorem except_map_bind_yield {σ₁ σ₂ : Type} (g : σ₁ → σ₂)
    {x : Except String σ₁} {y : Except String σ₂}
    (h : x.map g = y) :
    (x >>= fun s => pure (ForInStep.yield s)).map
      (fun r => match r with | .yield s' => .yield (g s') | .done s' => .done (g s')) =
    (y >>= fun s => pure (ForInStep.yield s)) := by
  rw [← h]; cases x <;> rfl

private theorem except_map_yield_pair {α β : Type} (b : β)
    {f : ForInStep (α × β) → ForInStep (β × α)}
    (hf : ∀ v, f (ForInStep.yield (v, b)) = ForInStep.yield (b, v))
    {x y : Except String α} (h : x = y) :
    (Except.bind x fun v => (pure (ForInStep.yield (v, b)) : Except String (ForInStep (α × β)))).map f =
    Except.bind y (fun v => pure (ForInStep.yield (b, v))) := by
  subst h; cases x with | error _ => rfl | ok v => exact congrArg Except.ok (hf v)

private theorem forIn_array_except_congr {α σ : Type} (xs : Array α) (init : σ)
    {f1 f2 : α → σ → Except String (ForInStep σ)} (h : ∀ x s, f1 x s = f2 x s) :
    forIn (m := Except String) xs init f1 = forIn (m := Except String) xs init f2 := by
  have : f1 = f2 := funext fun x => funext fun s => h x s
  rw [this]

private theorem except_bind_const_map {α γ : Type} (a0 : α) (k : α → γ)
    {x : Except String PUnit} {y : Except String α}
    (h : x.map (fun _ => a0) = y) :
    Except.bind x (fun _ => (pure (k a0) : Except String γ)) =
    Except.bind y (fun v => pure (k v)) := by
  subst h; cases x <;> rfl

private theorem except_match_map_yield {σ₁ σ₂ : Type} (g : σ₁ → σ₂)
    {f : ForInStep σ₁ → ForInStep σ₂}
    (hf : ∀ v, f (ForInStep.yield v) = ForInStep.yield (g v))
    {x : Except String σ₁} {y : Except String σ₂}
    (h : x.map g = y) :
    (Except.bind x fun v => (pure (ForInStep.yield v) : Except String (ForInStep σ₁))).map f =
    Except.bind y (fun v => pure (ForInStep.yield v)) := by
  subst h; cases x with | error _ => rfl | ok v => exact congrArg Except.ok (hf v)

private theorem except_bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {y : β}
    (h : (x >>= f) = Except.ok y) : ∃ a, x = Except.ok a ∧ f a = Except.ok y := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem ite_throw_jp_ok {c : Bool} {msg : String}
    {jp : Unit → Except String Online.OnlineStats} {stOut : Online.OnlineStats}
    (h : (if c = true then (throw msg >>= jp) else jp ()) = Except.ok stOut) :
    c = false ∧ jp () = Except.ok stOut := by
  by_cases hc : c = true
  · simp only [hc, ↓reduceIte] at h; cases h
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨hcf, h⟩

private theorem eq_true_of_not_eq_false {b : Bool} (h : (!b) = false) : b = true := by
  cases b <;> first | rfl | cases h

private theorem eq_false_of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> first | rfl | cases h

private theorem split_ite_ok {c : Bool} {a b : Except String Online.OnlineStats} {y : Online.OnlineStats}
    (h : (if c = true then a else b) = Except.ok y) :
    (c = true ∧ a = Except.ok y) ∨ (c = false ∧ b = Except.ok y) := by
  by_cases hc : c = true
  · simp only [hc, ↓reduceIte] at h; exact Or.inl ⟨hc, h⟩
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr ⟨hcf, h⟩

private theorem split_ite_prop_ok {P : Prop} [Decidable P] {a b : Except String Online.OnlineStats}
    {y : Online.OnlineStats} (h : (if P then a else b) = Except.ok y) :
    (P ∧ a = Except.ok y) ∨ (¬P ∧ b = Except.ok y) := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; exact Or.inl ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h; exact Or.inr ⟨hp, h⟩

private theorem peel_core_ite {P Q : Bool} {a b : Except String Unit}
    {ic : Except String Online.OnlineStats} {stInit : Online.OnlineStats}
    {tail : Online.OnlineStats → Except String Online.OnlineStats}
    {stOut : Online.OnlineStats}
    (h : (if P = true then
            (if Q = true then (a >>= fun _ => b >>= fun _ => tail stInit)
             else (b >>= fun _ => tail stInit))
          else (ic >>= tail)) = Except.ok stOut) :
    ∃ st0,
      ((P = true ∧ Q = true ∧ a = Except.ok () ∧ b = Except.ok ()) ∨
       (P = true ∧ Q = false ∧ b = Except.ok ()) ∨
       (P = false ∧ ic = Except.ok st0)) ∧
      tail st0 = Except.ok stOut := by
  rcases split_ite_ok h with ⟨hP, h⟩ | ⟨hP, h⟩
  · rcases split_ite_ok h with ⟨hQ, h⟩ | ⟨hQ, h⟩
    · obtain ⟨_, ha, h⟩ := except_bind_ok h
      obtain ⟨_, hb, h⟩ := except_bind_ok h
      exact ⟨stInit, Or.inl ⟨hP, hQ, ha, hb⟩, h⟩
    · obtain ⟨_, hb, h⟩ := except_bind_ok h
      exact ⟨stInit, Or.inr (Or.inl ⟨hP, hQ, hb⟩), h⟩
  · obtain ⟨st0, hic, h⟩ := except_bind_ok h
    exact ⟨st0, Or.inr (Or.inr ⟨hP, hic⟩), h⟩

private theorem peel_ite_opt_bind_ok {α β : Type} {c : Bool}
    {a : Except String α} {x0 : α} {tail : α → Except String β} {y : β}
    (h : (if c = true then (a >>= tail) else tail x0) = Except.ok y) :
    ∃ x, ((c = true ∧ a = Except.ok x) ∨ (c = false ∧ x = x0)) ∧ tail x = Except.ok y := by
  by_cases hc : c = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨x, hx, ht⟩ := except_bind_ok h; exact ⟨x, Or.inl ⟨hc, hx⟩, ht⟩
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨x0, Or.inr ⟨hcf, rfl⟩, h⟩

private theorem peel_ite_let_jp_ok {α β γ : Type} {P : Prop} [Decidable P]
    {jp : Unit → α → β → Except String γ}
    {thenBr : (Unit → α → β → Except String γ) → Except String γ}
    {a0 : α} {b0 : β} {y : γ}
    (h : (if P then thenBr jp else jp () a0 b0) = Except.ok y)
    (Q : α → β → Prop)
    (hthen : P → ∀ f, thenBr f = Except.ok y → ∃ a b, Q a b ∧ f () a b = Except.ok y)
    (hQ0 : ¬P → Q a0 b0) :
    ∃ a b, Q a b ∧ jp () a b = Except.ok y := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h
    exact hthen hp jp h
  · simp only [hp, ↓reduceIte] at h
    exact ⟨a0, b0, hQ0 hp, h⟩

private theorem checkSliceNativeGuards_unpack {bun : Online.K4RawBundle}
    {sl : Online.K4RawSlice}
    (hg : checkSliceNativeGuards bun sl = true) :
    let p := nkSliceAutoParams bun sl
    let isD1Prune := sl.d == 1 && p.pruneD1
    let sigs := Online.buildSigmas p
    let psiSigs := if isD1Prune then #[] else sigs.filter (fun s => s.xb == 2)
    let svKeys := (psiSigs.foldl (init := Online.FastSet.empty 16) fun acc s =>
      acc.add (if sl.a == 1 then s.sv else s.svStd)).toSorted Online.cmpVKey
    checkU30Scale bun.uNum bun.uDen = true ∧
    ((sl.a == 1) = true → sl.ooCutSep = 0) ∧
    ((sl.maxC2 == 1) = true → (sl.factoredC6 == 1) = true →
      (Online.getPairs sl.e1 sl.e2 sl.a).size ≤ (if sl.e1 + sl.e2 == 1 then 3 else 4)) ∧
    (svKeys.size = 0 → psiSigs = #[]) ∧
    (∀ skMap, svKeys.size > 0 →
      Online.buildSortedMap svKeys ((List.range svKeys.size).toArray.map Int.ofNat) = some skMap →
      isD1Prune = false ∧
      (∀ bi < svKeys.size, skMap.getOpt (svKeys.getD bi default) = some (Int.ofNat bi)) ∧
      (∀ s ∈ psiSigs.toList,
        let sk := if sl.a == 1 then s.sv else s.svStd
        ∃ bi < svKeys.size, skMap.getOpt sk = some (Int.ofNat bi) ∧ svKeys.getD bi default = sk)) := by
  unfold checkSliceNativeGuards at hg
  rcases (Bool.and_eq_true _ _).mp hg with ⟨h123, hbij⟩
  rcases (Bool.and_eq_true _ _).mp h123 with ⟨h12, hnp⟩
  rcases (Bool.and_eq_true _ _).mp h12 with ⟨hu30, hsep⟩
  dsimp only
  refine ⟨hu30, ?_, ?_, ?_, ?_⟩
  · intro ha1; simp only [ha1, ↓reduceIte, beq_iff_eq] at hsep; exact hsep
  · intro hc2 hfc
    have hboth : (sl.maxC2 == 1 && sl.factoredC6 == 1) = true := by rw [hc2, hfc]; rfl
    simp only [hboth, ↓reduceIte, decide_eq_true_eq] at hnp
    exact hnp
  · intro hsz0
    unfold checkSliceSkMapBijection at hbij
    dsimp only at hbij
    rw [hsz0] at hbij; simp only [beq_self_eq_true, ↓reduceIte, Array.isEmpty_iff] at hbij
    exact hbij
  · intro skMap hpos hmap
    unfold checkSliceSkMapBijection at hbij
    dsimp only at hbij
    set psiSigs := if sl.d == 1 && (nkSliceAutoParams bun sl).pruneD1 then #[]
      else (Online.buildSigmas (nkSliceAutoParams bun sl)).filter (fun s => s.xb == 2)
    set svKeys := (psiSigs.foldl (init := Online.FastSet.empty 16) fun acc s =>
      acc.add (if sl.a == 1 then s.sv else s.svStd)).toSorted Online.cmpVKey
    have hne0 : (svKeys.size == 0) = false := by rw [beq_eq_false_iff_ne]; omega
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hbij
    have hprF : (sl.d == 1 && (nkSliceAutoParams bun sl).pruneD1) = false := by
      cases hpr : (sl.d == 1 && (nkSliceAutoParams bun sl).pruneD1) with
      | false => rfl
      | true => rw [hpr] at hbij; simp only [↓reduceIte, Bool.false_eq_true] at hbij
    simp only [hprF, Bool.false_eq_true, ↓reduceIte, hmap] at hbij
    rcases (Bool.and_eq_true _ _).mp hbij with ⟨hInvB, hAllB⟩
    rw [List.all_eq_true] at hInvB
    rw [Array.all_eq_true] at hAllB
    refine ⟨hprF, fun bi hbi => eq_of_beq (hInvB bi (List.mem_range.mpr hbi)), fun s hs => ?_⟩
    obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hs
    have hj' : j < psiSigs.size := by simpa using hj
    have h2 := hAllB j hj'
    have hslot : psiSigs[j]'hj' = s := by simpa using heq
    rw [hslot] at h2
    cases hget : skMap.getOpt (if sl.a == 1 then s.sv else s.svStd) with
    | none => rw [hget] at h2; cases h2
    | some biVal =>
      rw [hget] at h2
      rcases (Bool.and_eq_true _ _).mp h2 with ⟨h2a, h2b⟩
      rcases (Bool.and_eq_true _ _).mp h2a with ⟨h2nn, h2lt⟩
      have hnn : 0 ≤ biVal := of_decide_eq_true h2nn
      refine ⟨biVal.toNat, of_decide_eq_true h2lt, ?_, eq_of_beq h2b⟩
      exact congrArg some (Int.toNat_of_nonneg hnn).symm

private theorem checkHeaderGuards_unpack {c : Online.SliceCtx}
    (h : Online.checkHeaderGuards c = true) :
    (∃ knd : DiskCovering.N30.Lower.Energy.FlowDuality.K4Kind, decodeK4KindNat c.kind = some knd) ∧
    0 < c.den ∧ c.fLo ≤ c.fHi ∧
    ((c.a == 1) = true → c.mTau = false) ∧
    (c.useIc = true → c.fHi - c.fLo + 1 ≤ c.dCore.size) := by
  unfold Online.checkHeaderGuards at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hden, _⟩, _⟩, _⟩, hfLoHi⟩, _⟩, hk⟩, _⟩, _⟩, hmt⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hic⟩
  refine ⟨?_, of_decide_eq_true hden, of_decide_eq_true hfLoHi, ?_, ?_⟩
  · by_cases h1 : (c.kind == 101) = true
    · exact ⟨.v4f, by rw [eq_of_beq h1]; rfl⟩
    · by_cases h2 : (c.kind == 102) = true
      · exact ⟨.v5Excl, by rw [eq_of_beq h2]; rfl⟩
      · by_cases h3 : (c.kind == 103) = true
        · exact ⟨.v4fCm4, by rw [eq_of_beq h3]; rfl⟩
        · simp [h1, h2, h3] at hk
  · intro ha1
    cases hcm : c.mTau with
    | false => rfl
    | true =>
      simp only [hcm, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hmt
      have ha0 : c.a = 0 := hmt.1.1.1.2
      have ha1' : c.a = 1 := eq_of_beq ha1
      omega
  · intro hu
    simp only [hu, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hic
    exact hic.2

private theorem nk_a3Ear2_fc6Build_eq (c : Online.SliceCtx)
    (cMap : Online.FastMap Online.BSpec)
    (bsBase : Array Online.BBase) (gCnt : Nat) :
    forIn (m := Except String) bsBase (Array.emptyWithCapacity gCnt, #[Int.ofNat gCnt])
      (fun b __s => do
        let edgeW := __s.1; let sigEW := __s.2
        let mut sigEW := sigEW
        let mut tbl : Array (Array (Array Int)) := Array.emptyWithCapacity 3
        for kd in #[0, 1, 2] do
          let mut m00 := c.negInf; let mut m01 := c.negInf; let mut m10 := c.negInf; let mut m11 := c.negInf
          if !((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)) then
            let be : Int := if kd > 0 then 1 else 0
            let mPen := if kd == 1 then c.M else if kd == 2 then c.Me2 else 0
            for bp in #[0, 1] do
              if (c.e1 + c.e2 == 1) && be == 1 && bp == 1 then continue
              for bn in #[0, 1] do
                if (c.e1 + c.e2 == 1) && ((be == 1 && bn == 1) || (bp == 1 && bn == 1)) then continue
                if c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0) then continue
                match cMap.getOpt ⟨b, kd, be - Int.ofNat bp, be - Int.ofNat bn⟩ with
                | some cv =>
                  let wv := cv - mPen
                  if bp == 0 && bn == 0 then m00 := wv
                  else if bp == 0 then m01 := wv
                  else if bn == 0 then m10 := wv
                  else m11 := wv
                | none => pure ()
          tbl := tbl.push #[#[m00, m01], #[m10, m11]]
          sigEW := (((sigEW.push m00).push m01).push m10).push m11
        pure (.yield (edgeW.push tbl, sigEW))) =
    Except.ok (nkFc6BuildEW c cMap gCnt bsBase) := by
  unfold nkFc6BuildEW
  refine forIn_array_except_pure_eq bsBase _ _ _ (fun b stEW => ?_)
  have h1 : forIn (m := Except String) #[0, 1, 2] (Array.emptyWithCapacity 3, stEW.2)
      (fun kd stK => do
        let mut m00 := c.negInf; let mut m01 := c.negInf; let mut m10 := c.negInf; let mut m11 := c.negInf
        if !((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)) then
          let be : Int := if kd > 0 then 1 else 0
          let mPen := if kd == 1 then c.M else if kd == 2 then c.Me2 else 0
          for bp in #[0, 1] do
            if (c.e1 + c.e2 == 1) && be == 1 && bp == 1 then continue
            for bn in #[0, 1] do
              if (c.e1 + c.e2 == 1) && ((be == 1 && bn == 1) || (bp == 1 && bn == 1)) then continue
              if c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0) then continue
              match cMap.getOpt ⟨b, kd, be - Int.ofNat bp, be - Int.ofNat bn⟩ with
              | some cv =>
                let wv := cv - mPen
                if bp == 0 && bn == 0 then m00 := wv
                else if bp == 0 then m01 := wv
                else if bn == 0 then m10 := wv
                else m11 := wv
              | none => pure ()
        pure (ForInStep.yield (stK.1.push #[#[m00, m01], #[m10, m11]],
          (((stK.2.push m00).push m01).push m10).push m11))) =
      Except.ok (Id.run (forIn (m := Id) #[0, 1, 2] (Array.emptyWithCapacity 3, stEW.2) (nkFc6KdStep c cMap b))) := by
    refine forIn_array_except_pure_eq #[0, 1, 2] _ _ _ (fun kd stK => ?_)
    unfold nkFc6KdStep
    by_cases hskip : (!((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0))) = true
    · simp only [hskip, ↓reduceIte]
      set be : Int := if kd > 0 then 1 else 0
      set mPen : Int := if kd == 1 then c.M else if kd == 2 then c.Me2 else 0
      refine (congrArg (· >>= _) (forIn_array_except_pure_eq #[0, 1] _ _ _ fun bp stBP => ?_)).trans rfl
      by_cases hc1 : ((c.e1 + c.e2 == 1) && be == 1 && bp == 1) = true
      · simp only [hc1, ↓reduceIte]; rfl
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
        refine (congrArg (· >>= _) (forIn_array_except_pure_eq #[0, 1] _ _ _ fun bn stBN => ?_)).trans rfl
        by_cases ha : ((c.e1 + c.e2 == 1) && ((be == 1 && bn == 1) || (bp == 1 && bn == 1))) = true
        · simp only [ha, ↓reduceIte]; rfl
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]
          by_cases hb : (c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) = true
          · simp only [hb, ↓reduceIte]; rfl
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]
            cases cMap.getOpt _ with
            | none => rfl
            | some cv =>
              by_cases h1 : (bp == 0 && bn == 0) = true
              · simp only [h1, ↓reduceIte]; rfl
              · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                by_cases h2 : (bp == 0) = true
                · simp only [h2, ↓reduceIte]; rfl
                · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                  by_cases h3 : (bn == 0) = true <;> (simp only [h3, Bool.false_eq_true, ↓reduceIte]; rfl)
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]; rfl
  change (forIn (m := Except String) #[0, 1, 2] _ _ >>= _) = _
  refine (congrArg (· >>= _) (forIn_array_except_map_state_ok Prod.swap h1 fun kd stK => ?_)).trans rfl
  by_cases hskip : (!((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0))) = true
  · simp only [hskip, ↓reduceIte]
    cases forIn (m := Except String) #[0, 1] (c.negInf, c.negInf, c.negInf, c.negInf) _ <;> rfl
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem array_any_map_vkey (xs : Array Online.VKey) (t : Online.VKey) :
    (xs.map toKBVKey).any (· == toKBVKey t) = xs.any (· == t) := by
  rw [Bool.eq_iff_iff]
  simp only [Array.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    have hi' : i < xs.size := by simpa using hi
    rw [Array.getElem_map] at h
    exact ⟨i, hi', toKBVKey_inj h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, by simpa using hi, by rw [Array.getElem_map, h]⟩

private theorem except_map_ite {ε α β : Type} (f : α → β) (P : Prop) [Decidable P] (a b : Except ε α) :
    Except.map f (if P then a else b) = if P then Except.map f a else Except.map f b := by split_ifs <;> rfl

private theorem nk_a3Ear2_swap_state
    (p : Online.AutoParams) (c : Online.SliceCtx) (dm : Online.DonorMaps)
    (hMap : Online.FastMap Online.FKey) (cMap : Online.FastMap Online.BSpec)
    (tauAllIdx : Online.FastMap Online.VKey)
    (qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat))
    (tauBnd activeTaus : Array Online.VKey) (sigs : Array Online.DPState)
    (isD1Prune : Bool) (pi0 pi2 : Array Int)
    (stA3E stFin : Online.OnlineStats)
    (memoFin : Array (Array Int × Array (Array Int)))
    (hc2 : c.maxC2 = true)
    (hL : ((do
      let activeTau (t : Online.VKey) : Bool := if !isD1Prune then true else activeTaus.any (· == t)
      let getTauAllI (t : Online.VKey) : Option Nat := (tauAllIdx.getOpt t).map Int.toNat
      let getQB (s : Online.DPState) (t : Online.VKey) (gb : Nat) : Option Nat := (qbMap.getOpt (s, t, gb)).map Int.toNat
      let effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
      let singleMode := c.e1 + c.e2 == 1
      let mut st := stA3E
      let mut fc6Memo : Array (Array Int × Array (Array Int)) := #[]
      for s1 in sigs do
        if isD1Prune && s1.xb != 0 then continue
        for s2 in sigs do
          if isD1Prune && s2.xb != 0 then continue
          for kindTag in #[Online.t2L, Online.t2R] do
            for gT in [1:p.gMax + 1] do
              let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
              for gM in [0:gMHi + 1] do
                let sh := Online.buildEar2Shape p s1 s2 kindTag gT gM
                let some psvT := dm.pMap.getOpt sh.svT | throw "a3e2_psvT"
                let some psvM := dm.pMap.getOpt sh.svM | throw "a3e2_psvM"
                let svPi := VoronoiK2.upperPiRat (-2 * (psvT + psvM)) c.den
                let gCnt := gT + gM
                let gBonus := if c.gThr > 0 && (gT ≥ c.gThr || gM ≥ c.gThr) then c.lamG else 0
                if p.factoredC6 == 1 then
                  let some fBase := Online.sumFArr hMap sh.fsBase | throw "fc6_fBase"
                  let mut edgeW : Array (Array (Array (Array Int))) := Array.emptyWithCapacity gCnt
                  let mut sigEW : Array Int := #[Int.ofNat gCnt]
                  for b in sh.bsBase do
                    let mut tbl : Array (Array (Array Int)) := Array.emptyWithCapacity 3
                    for kd in #[0, 1, 2] do
                      let mut m00 := c.negInf; let mut m01 := c.negInf; let mut m10 := c.negInf; let mut m11 := c.negInf
                      if !((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)) then
                        let be : Int := if kd > 0 then 1 else 0
                        let mPen := if kd == 1 then c.M else if kd == 2 then c.Me2 else 0
                        for bp in #[0, 1] do
                          if singleMode && be == 1 && bp == 1 then continue
                          for bn in #[0, 1] do
                            if singleMode && ((be == 1 && bn == 1) || (bp == 1 && bn == 1)) then continue
                            if c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0) then continue
                            match cMap.getOpt ⟨b, kd, be - Int.ofNat bp, be - Int.ofNat bn⟩ with
                            | some cv =>
                              let wv := cv - mPen
                              if bp == 0 && bn == 0 then m00 := wv
                              else if bp == 0 then m01 := wv
                              else if bn == 0 then m10 := wv
                              else m11 := wv
                            | none => pure ()
                      tbl := tbl.push #[#[m00, m01], #[m10, m11]]
                      sigEW := (((sigEW.push m00).push m01).push m10).push m11
                    edgeW := edgeW.push tbl
                  if !Online.fc6EdgeWNoUnderflow gCnt c.halfNeg edgeW then throw "fc6_underflow"
                  let mut dpM : Array (Array Int) := #[]
                  match fc6Memo.find? (fun (sg, _) => sg == sigEW) with
                  | some (_, mat) => dpM := mat
                  | none =>
                    let mat := VoronoiK4.evalK4Fc6OutMax gCnt c.e1 c.e2 c.halfNeg edgeW
                    fc6Memo := fc6Memo.push (sigEW, mat)
                    dpM := mat
                  let baseW := svPi + fBase + gBonus - (2 * c.A + Int.ofNat gCnt * c.Bp + c.M2)
                  for tau in tauBnd do
                    if !activeTau tau then continue
                    let some ti := getTauAllI tau | throw "fc6_ti"
                    let some dssV := Online.getF hMap (Online.mkDSSFace p s1 s2 tau sh.ekRoot) | throw "fc6_dss"
                    let tW := baseW + dssV - c.X.getD ti 0
                    let some q3b := getQB s1 tau sh.ga1 | throw "fc6_q3"
                    let some q1b := getQB s2 tau sh.gb2 | throw "fc6_q1"
                    for pLi in [0:c.nP] do
                      for pRi in [0:c.nP] do
                        let dvm := VoronoiK4.matGet dpM pLi pRi c.negInf
                        if c.halfNeg < dvm then
                          let w := tW + dvm
                          let q3 := q3b * c.nP + pLi; let q1 := q1b * c.nP + pRi
                          for pb in [0:c.nPB] do
                            if pi2.getD (pb * c.nQ + q3) 0 + w > pi0.getD (pb * c.nQ + q1) 0 then throw "fc6"
                    st := { st with nFc6Taus := st.nFc6Taus + 1 }
                else
                  let pats := Online.expandNormPats sh.bsBase.size c.e1 c.e2 0
                  for pat in pats do
                    let some fSum := Online.sumFArrOO hMap p.ooCutSep 5 sh.fsBase sh.bsBase pat | throw "a3e2_f"
                    let some bSum := Online.sumBPat cMap p.ooCutSep sh.bsBase pat | throw "a3e2_b"
                    let pLi := Online.pairIdxOf c.pairs pat.pL; let pRi := Online.pairIdxOf c.pairs pat.pR
                    let basePat := svPi + fSum + bSum + gBonus -
                      (2 * c.A + Int.ofNat gCnt * c.Bp + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2 + c.M2)
                    for tau in tauBnd do
                      if !activeTau tau then continue
                      let some ti := getTauAllI tau | throw "a3e2_ti"
                      let some dssV := Online.getF hMap (Online.mkDSSFace p s1 s2 tau sh.ekRoot) | throw "a3e2_dss"
                      let w := basePat + dssV - c.X.getD ti 0
                      let some q3b := getQB s1 tau sh.ga1 | throw "a3e2_q3"
                      let some q1b := getQB s2 tau sh.gb2 | throw "a3e2_q1"
                      let q3 := q3b * c.nP + pLi; let q1 := q1b * c.nP + pRi
                      for pb in [0:c.nPB] do
                        if pi2.getD (pb * c.nQ + q3) 0 + w > pi0.getD (pb * c.nQ + q1) 0 then throw "a3e2"
                        st := { st with nEdges := st.nEdges + 1 }
      pure (st, fc6Memo)) : Except String _) = Except.ok (stFin, memoFin)) :
    (if c.maxC2 then do
        let effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
        let (fc6Memo, stA) ← forIn (m := Except String) sigs ((#[] : Array (Array Int × Array (Array Int))), stA3E) (fun s1 stS1 => do
          if isD1Prune && s1.xb != 0 then pure (.yield stS1)
          else
            let stS2 ← forIn (m := Except String) sigs stS1 (fun s2 stS2 => do
              if isD1Prune && s2.xb != 0 then pure (.yield stS2)
              else
                let stK ← forIn (m := Except String) #[Online.t2L, Online.t2R] stS2 (fun kindTag stK => do
                  let stGT ← forIn (m := Except String) [1:p.gMax + 1] stK (fun gT stGT => do
                    let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
                    let stGM ← forIn (m := Except String) [0:gMHi + 1] stGT (fun gM (fc6Memo, stGM) =>
                      nkA3Ear2GMStep p c dm hMap cMap tauAllIdx qbMap tauBnd activeTaus isD1Prune pi0 pi2 s1 s2 kindTag gT gM fc6Memo stGM)
                    pure (.yield stGM))
                  pure (.yield stGT))
                pure (.yield stK))
            pure (.yield stS2))
        pure { stA with nFc6Caps := fc6Memo.size }
      else pure stA3E) = Except.ok { stFin with nFc6Caps := memoFin.size } := by
  simp only [hc2, ↓reduceIte]
  obtain ⟨⟨stF', memoF'⟩, hL', hEq'⟩ := except_bind_ok hL
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hEq'
  rcases hEq' with ⟨rfl, rfl⟩
  have hbind : ∀ {α β : Type} {x : Except String α} {f : α → Except String β} {a : α} {b : β},
      x = Except.ok a → f a = Except.ok b → (x >>= f) = Except.ok b := fun hx hf => by rw [hx]; exact hf
  refine hbind (a := (memoF', stF')) ?_ rfl
  refine forIn_array_except_map_state_ok Prod.swap hL' (fun s1 stS1 => ?_)
  by_cases h1 : (isD1Prune && s1.xb != 0) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    refine except_map_bind_yield Prod.swap (forIn_array_except_map_state Prod.swap sigs stS1 _ _ fun s2 stS2 => ?_)
    by_cases h2 : (isD1Prune && s2.xb != 0) = true
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      refine except_map_bind_yield Prod.swap (forIn_array_except_map_state Prod.swap #[Online.t2L, Online.t2R] stS2 _ _ fun kindTag stK => ?_)
      refine except_map_bind_yield Prod.swap (forIn_range_except_map_state Prod.swap 1 (p.gMax + 1) stK _ _ fun gT stGT => ?_)
      refine except_map_bind_yield Prod.swap (forIn_range_except_map_state Prod.swap 0 _ stGT _ _ fun gM ⟨stGM, fc6Memo⟩ => ?_)
      dsimp only [Prod.swap, nkA3Ear2GMStep, Bind.bind, Except.bind]
      cases dm.pMap.getOpt (Online.buildEar2Shape p s1 s2 kindTag gT gM).svT with
      | none => rfl
      | some psvT =>
        cases dm.pMap.getOpt (Online.buildEar2Shape p s1 s2 kindTag gT gM).svM with
        | none => rfl
        | some psvM =>
          by_cases hfc : (p.factoredC6 == 1) = true
          · simp only [hfc, ↓reduceIte]
            cases Online.sumFArr hMap (Online.buildEar2Shape p s1 s2 kindTag gT gM).fsBase with
            | none => rfl
            | some fBase =>
              have hfc6 := nk_a3Ear2_fc6Build_eq c cMap (Online.buildEar2Shape p s1 s2 kindTag gT gM).bsBase (gT + gM)
              dsimp only [Bind.bind, Except.bind] at hfc6
              dsimp only
              rw [hfc6]
              dsimp only
              by_cases huf : (!Online.fc6EdgeWNoUnderflow (gT + gM) c.halfNeg (nkFc6BuildEW c cMap (gT + gM) (Online.buildEar2Shape p s1 s2 kindTag gT gM).bsBase).1) = true
              · simp only [huf, ↓reduceIte]; rfl
              · simp only [huf, Bool.false_eq_true, ↓reduceIte]
                cases fc6Memo.find? _ <;>
                  (dsimp only
                   apply except_map_yield_pair _ (fun _ => rfl)
                   refine forIn_array_except_congr tauBnd stGM fun tau stT => ?_
                   by_cases hta : (!if !isD1Prune then true else activeTaus.any (· == tau)) = true
                   · simp only [hta, ↓reduceIte]
                   · simp only [hta, Bool.false_eq_true, ↓reduceIte]
                     cases (tauAllIdx.getOpt tau).map Int.toNat; · rfl
                     cases Online.getF hMap (Online.mkDSSFace p s1 s2 tau (Online.buildEar2Shape p s1 s2 kindTag gT gM).ekRoot); · rfl
                     cases (qbMap.getOpt (s1, tau, (Online.buildEar2Shape p s1 s2 kindTag gT gM).ga1)).map Int.toNat; · rfl
                     cases (qbMap.getOpt (s2, tau, (Online.buildEar2Shape p s1 s2 kindTag gT gM).gb2)).map Int.toNat; · rfl
                     dsimp only
                     apply except_bind_const_map stT (fun (v : Online.OnlineStats) => ForInStep.yield ({ v with nFc6Taus := v.nFc6Taus + 1 } : Online.OnlineStats))
                     refine forIn_range_except_map_state (fun _ => stT) 0 c.nP PUnit.unit _ _ (fun pLi _ => ?_)
                     apply except_match_map_yield (fun _ => stT) (fun _ => rfl)
                     refine forIn_range_except_map_state (fun _ => stT) 0 c.nP PUnit.unit _ _ (fun pRi _ => ?_)
                     split
                     · apply except_match_map_yield (fun _ => stT) (fun _ => rfl)
                       refine forIn_range_except_map_state (fun _ => stT) 0 c.nPB PUnit.unit _ _ (fun pb _ => ?_)
                       rw [except_map_ite]; split <;> rfl
                     · rfl)
          · simp only [hfc, Bool.false_eq_true, ↓reduceIte]
            cases forIn (m := Except String) (Online.expandNormPats (Online.buildEar2Shape p s1 s2 kindTag gT gM).bsBase.size c.e1 c.e2 0) stGM _ <;> rfl

set_option maxHeartbeats 1600000 in
/-- Core slice bridge: whenever `Online.checkK4OnlineSliceDiag` returns `.ok st`
under a certified K2 cache and lightweight `checkSliceNativeGuards`, there exists
a `SliceEnv` satisfying both `SliceEnvWF (nkK2Evaluator hK2) env`
and `checkK4OnlineSliceEnv env = true` with exact header agreement. -/
theorem nk_checkK4OnlineSliceDiag_to_sliceEnv
    (hK2 : VoronoiK2FastSound)
    {nkCache : Online.K2VerifiedCache} {kbCache : K2VerifiedCache}
    (hcache : K2CacheVerified (nkK2Evaluator hK2) kbCache)
    (htamp : nkCache.tamperDelta = 0)
    (hFMap : ∀ k, kbCache.faceMap.getOpt (toKBFaceKey k) = nkCache.faceMap.getOpt k)
    (hPMap : ∀ k, kbCache.padMap.getOpt (toKBPadKey k) = nkCache.padMap.getOpt k)
    (hBMap : ∀ k, kbCache.bndMap.getOpt (toKBBndKey k) = nkCache.bndMap.getOpt k)
    {bun : Online.K4RawBundle} {sl : Online.K4RawSlice} {pot : VoronoiK4.K4PotSlice}
    {bFullOverride : Option Nat}
    (hGuards : checkSliceNativeGuards bun sl = true)
    (hExcl : bun.kind ≠ 102 → sl.exclCore = #[])
    {stOut : Online.OnlineStats}
    (hdiag : Online.checkK4OnlineSliceDiag nkCache bun sl pot bFullOverride = Except.ok stOut) :
    ∃ env : SliceEnv,
      SliceEnvWF (nkK2Evaluator hK2) env ∧
      checkK4OnlineSliceEnv env = true ∧
      env.bun = toKBRawBundle bun ∧
      env.sl = toKBRawSlice sl ∧
      env.pot = toKBPotSlice pot ∧
      env.c.BFull = bFullOverride.getD (sl.B + (if bun.kind == 103 then 1 else 0)) ∧
      env.c.B = sl.B ∧ env.c.K = sl.K ∧ env.c.d = sl.d ∧ env.c.e1 = sl.e1 ∧
      env.c.a = sl.a ∧ env.c.e2 = sl.e2 ∧ env.c.fLo = sl.fLo ∧ env.c.fHi = sl.fHi ∧
      env.c.sMin = sl.sMin ∧ env.c.exactS = (sl.exactS == 1) ∧
      env.c.allowS1 = (sl.allowS1 == 1) ∧ env.c.maxC2 = (sl.maxC2 == 1) ∧
      env.c.gThr = sl.gThrPrice ∧ env.c.nTarget = bun.nTarget := by
  obtain ⟨hu30, ha1Sep, hnPExpRaw, hsvZero, hsvPos⟩ := checkSliceNativeGuards_unpack hGuards
  unfold Online.checkK4OnlineSliceDiag at hdiag
  obtain ⟨_, hdiag⟩ := ite_throw_jp_ok hdiag
  obtain ⟨dm, hdm, hdiag⟩ := except_bind_ok hdiag
  obtain ⟨kbDm, hdmL, hdmCp, hdmPt, hdmP, hdmLx, hdmLe, hdmP1, hdmP2⟩ := buildDonorMapsDiag_to_kb hdm
  set p : Online.AutoParams := {
    B := sl.B, K := sl.K, d := sl.d, e1 := sl.e1, a := sl.a, e2 := sl.e2,
    gMax := sl.gMax, gLpMax := sl.gLpMax, s1gMax := sl.s1gMax, degCap := sl.degCap,
    reg := sl.reg, allowS1 := sl.allowS1, fLo := sl.fLo, fHi := sl.fHi,
    degDMin := sl.degDMin, degDMax := sl.degDMax, maxD4 := sl.maxD4,
    twoD4AdjGe8 := sl.twoD4AdjGe8, maxC2 := sl.maxC2, maxMp := sl.maxMp,
    etp := sl.etp, ees := sl.ees, e2tp := sl.e2tp, e2es := sl.e2es,
    useIc := sl.useIc, kOff := sl.kOff, icLe := sl.icLe, ooCutSep := sl.ooCutSep,
    no00 := sl.no00, mTauMode := sl.mTauMode, gThrPrice := sl.gThrPrice,
    factoredC6 := sl.factoredC6, exclCore := sl.exclCore, pruneD1 := bun.kind != 103
  }
  set nFic : Nat := if (sl.useIc == 1) = true then sl.fHi - sl.fLo + 1 else 0
  set halfNeg : Int := -10 ^ 27 / 2
  set negInf : Int := halfNeg * 2
  set pairs : Array (Nat × Nat) := Online.getPairs sl.e1 sl.e2 sl.a
  set nP : Nat := pairs.size
  set tauBnd : Array Online.VKey := Online.buildTauBnd p
  set tauInt : Array Online.VKey := Online.buildTauInt p
  set sigs : Array Online.DPState := Online.buildSigmas p
  set gbs : Array Nat := Online.buildGbs p
  set isD1Prune : Bool := sl.d == 1 && p.pruneD1
  set loK : Nat := sl.degDMin
  set hiK : Nat := if sl.degDMax > 0 then sl.degDMax else min sl.K sl.degCap
  set activeTaus : Array Online.VKey :=
    if (!isD1Prune) = true then tauBnd
    else
      have s :=
        List.foldl (fun acc dt => acc.add (Online.mkV1 Online.tD (min (loK + dt) p.degCap)))
          (Online.FastSet.empty 16) (List.range (hiK - loK + 1))
      s.toSorted Online.cmpVKey
  set activeTau : Online.VKey → Bool := fun t =>
    if (!isD1Prune) = true then true else activeTaus.any (· == t)
  set tauAll : Array Online.VKey := if isD1Prune = true then activeTaus else tauBnd ++ tauInt
  set keptQBs : Array (Online.DPState × Online.VKey × Nat) :=
    sigs.foldl (init := #[]) fun a1 s =>
      if (isD1Prune && s.xb != 0) = true then a1
      else tauBnd.foldl (init := a1) fun a2 t =>
        if (!activeTau t) = true then a2
        else gbs.foldl (init := a2) fun a3 gb => a3.push (s, t, gb)
  set nQ : Nat := keptQBs.size * nP
  set nPB : Nat := if (sl.useN3 == 1) = true then 2 else 1
  set nT : Nat := if isD1Prune = true then (tauBnd.filter activeTau).size else tauBnd.size
  set bFull : Nat := bFullOverride.getD (sl.B + if (bun.kind == 103) = true then 1 else 0)
  set c : Online.SliceCtx := {
    kind := bun.kind, nTarget := bun.nTarget, den := bun.den, L := dm.L,
    B := sl.B, BFull := bFull, K := sl.K, d := sl.d, e1 := sl.e1, a := sl.a, e2 := sl.e2,
    sMin := sl.sMin, exactS := sl.exactS == 1, allowS1 := sl.allowS1 == 1, maxC2 := sl.maxC2 == 1,
    fLo := sl.fLo, fHi := sl.fHi, useN3 := sl.useN3 == 1, useIc := sl.useIc == 1,
    kOff := sl.kOff, no00 := sl.no00 == 1, mTau := decide (sl.mTauMode > 0), gThr := sl.gThrPrice,
    mOrig := if (bun.kind == 103) = true then 3 else 0,
    A := Online.scaleFla sl.A bun.denF, Bp := Online.scaleFla sl.Bp bun.denF,
    Cs := Online.scaleFla sl.Cs bun.denF, Fd := Online.scaleFla sl.Fd bun.denF,
    Dd := Online.scaleFla sl.Dd bun.denF,
    dCore := (sl.dCoreArr.extract 0 nFic).map (fun v => Online.scaleFla v bun.denF),
    M := Online.scaleFla sl.M bun.denF,
    mAlpha := sl.mAlphaArr.map (fun v => Online.scaleFla v bun.denF),
    Leaf := Online.scaleFla sl.Leaf bun.denF, Me2 := Online.scaleFla sl.Me2 bun.denF,
    M2 := Online.scaleFla sl.M2 bun.denF, lamEar := Online.scaleFla sl.lamEar bun.denF,
    lamG := Online.scaleFla sl.lamG bun.denF, mu2Lo := Online.scaleFla sl.mu2Lo bun.denF,
    mu2Hi := Online.scaleFla sl.mu2Hi bun.denF, mu3Lo := Online.scaleFla sl.mu3Lo bun.denF,
    mu3Hi := Online.scaleFla sl.mu3Hi bun.denF,
    X := sl.X.map (fun v => Online.scaleFla v bun.denF),
    Y := sl.Y.map (fun v => Online.scaleFla v bun.denF),
    Z := sl.Z.map (fun v => Online.scaleFla v bun.denF),
    halfNeg := halfNeg, negInf := negInf, nPB := nPB, nQ := nQ, nT := nT, nP := nP, pairs := pairs
  }
  obtain ⟨hhdr, hdiag⟩ := ite_throw_jp_ok hdiag
  have hhdrOk : Online.checkHeaderGuards c = true := eq_true_of_not_eq_false hhdr
  obtain ⟨⟨knd, hknd⟩, hdenPos, hfLoLeHi, ha1MTau, hdCoreSz⟩ := checkHeaderGuards_unpack hhdrOk
  obtain ⟨hdim, hdiag⟩ := ite_throw_jp_ok hdiag
  have hdimEq : pot.nPB = nPB ∧ pot.nQ = nQ ∧ pot.nT = nT := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hdim
    exact ⟨hdim.1.1, hdim.1.2, hdim.2⟩
  rcases hcol : Online.collectUsedSets p with ⟨fSet, bSet⟩
  rw [hcol] at hdiag
  set fKeys := fSet.toSorted Online.cmpFKey
  set bKeys := bSet.toSorted Online.cmpBSpec
  obtain ⟨fShifted, hfSh, hdiag⟩ := except_bind_ok hdiag
  obtain ⟨bShifted, hbSh, hdiag⟩ := except_bind_ok hdiag
  cases hhMap : Online.buildSortedMap fKeys fShifted with
  | none => rw [hhMap] at hdiag; cases hdiag
  | some hMap =>
    rw [hhMap] at hdiag
    cases hcMap : Online.buildSortedMap bKeys bShifted with
    | none => rw [hcMap] at hdiag; cases hdiag
    | some cMap =>
      rw [hcMap] at hdiag
      cases htauIdx : Online.buildSortedMap tauAll ((List.range tauAll.size).toArray.map Int.ofNat) with
      | none => rw [htauIdx] at hdiag; cases hdiag
      | some tauAllIdx =>
        rw [htauIdx] at hdiag
        obtain ⟨hqbCap, hdiag⟩ := ite_throw_jp_ok hdiag
        have hqbLt : keptQBs.size < 2 ^ 65 := by
          simp only [Bool.not_eq_false', decide_eq_true_eq] at hqbCap
          exact hqbCap
        set qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat) :=
          (List.range keptQBs.size).foldl (init := Online.FastMap.empty keptQBs.size) fun m i =>
            m.insertRaw keptQBs[i]! (Int.ofNat i)
        obtain ⟨fShSz, hfShGet⟩ := array_mapM_except_ok hfSh
        obtain ⟨bShSz, hbShGet⟩ := array_mapM_except_ok hbSh
        obtain ⟨faceIdxMap, padIdxMap, hfaceSz, hpadSz, hfaceWF, hpadWF,
          hfaceOrig, hpadOrig, hFaceMap, hPadMap⟩ := partition_fMap_to_kb hhMap
        obtain ⟨bndIdxMap, hbndSz, hbndWF, hBndMap, hBndNone⟩ := bndMap_to_kb hcMap
        obtain ⟨tauAllIdxKB, htauIdxWF, htauIdxEq⟩ := vKeyIndexMap_to_kb htauIdx
        obtain ⟨qbIdxMapKB, hqbIdxWF, hqbIdxEq⟩ := qbMap_to_kb keptQBs hqbLt
        have hdiag_peel_dummy : True := trivial; clear hdiag_peel_dummy
        set psiSigs := if isD1Prune = true then #[] else sigs.filter (fun s => s.xb == 2)
        set svKeys := (psiSigs.foldl (init := Online.FastSet.empty 16) fun acc s =>
          acc.add (if (c.a == 1) = true then s.sv else s.svStd)).toSorted Online.cmpVKey
        change svKeys.size = 0 → psiSigs = #[] at hsvZero
        change ∀ skMap, svKeys.size > 0 →
          Online.buildSortedMap svKeys ((List.range svKeys.size).toArray.map Int.ofNat) = some skMap →
          isD1Prune = false ∧
          (∀ bi < svKeys.size, skMap.getOpt (svKeys.getD bi default) = some (Int.ofNat bi)) ∧
          (∀ s ∈ psiSigs.toList,
            let sk := if c.a == 1 then s.sv else s.svStd
            ∃ bi < svKeys.size, skMap.getOpt sk = some (Int.ofNat bi) ∧ svKeys.getD bi default = sk) at hsvPos
        set faceIdxs := (List.range fKeys.size).filter (fun i => (fKeys.getD i default).tag != Online.tPAD)
        set padIdxs := (List.range fKeys.size).filter (fun i => (fKeys.getD i default).tag == Online.tPAD)
        let mkEnv (skMapKB : FastMap VKey)
            (psiBlksOut : Array VoronoiK4.K4PsiBlock) (pi0 pi2 : Array Int) : SliceEnv := {
          bun := toKBRawBundle bun
          sl := toKBRawSlice sl
          pot := toKBPotSlice pot
          knd := knd
          dm := kbDm
          p := toKBAutoParams p
          c := toKBSliceCtx c (sl.icLe == 1)
          isD1Prune := isD1Prune
          tauBnd := tauBnd.map toKBVKey
          tauInt := tauInt.map toKBVKey
          activeTaus := activeTaus.map toKBVKey
          tauAll := tauAll.map toKBVKey
          sigs := sigs.map toKBDPState
          gbs := gbs
          keptQBs := keptQBs.map toKBQB
          faceKeys := (faceIdxs.map fun i => toKBFKey (fKeys.getD i default)).toArray
          padKeys := (padIdxs.map fun i => toKBFKey (fKeys.getD i default)).toArray
          bndKeys := bKeys.map toKBBSpec
          faceBounds := (faceIdxs.map fun i => fShifted.getD i 0).toArray
          padBounds := (padIdxs.map fun i => fShifted.getD i 0).toArray
          bndBounds := bShifted
          faceIdxMap := faceIdxMap
          padIdxMap := padIdxMap
          bndIdxMap := bndIdxMap
          tauAllIdx := tauAllIdxKB
          qbIdxMap := qbIdxMapKB
          certPTau := (tauAll.map toKBVKey).map (fun t => (kbDm.pMap.getOpt t).getD 0)
          certX := (List.range tauAll.size).toArray.map (fun i => c.X.getD i 0)
          certY := (List.range tauAll.size).toArray.map (fun i => c.Y.getD i 0)
          certZ := (List.range tauAll.size).toArray.map (fun i => c.Z.getD i 0)
          svKeys := svKeys.map toKBVKey
          skMap := skMapKB
          psiBlks := psiBlksOut.map toFDPsiBlock
          pi0 := pi0
          pi2 := pi2
        }
        have hgetTauFull : ∀ skM pB p0 p2 t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti →
            (mkEnv skM pB p0 p2).getTauAllI (toKBVKey t) = some ti ∧
            ti < (mkEnv skM pB p0 p2).tauAll.size ∧
            (mkEnv skM pB p0 p2).tauAll.getD ti default = toKBVKey t := by
          intro skM pB p0 p2 t ti hg
          cases hopt : tauAllIdx.getOpt t with
          | none => rw [hopt] at hg; cases hg
          | some v =>
            rw [hopt] at hg; simp only [Option.map_some, Option.some.injEq] at hg
            subst hg
            have hkb : (mkEnv skM pB p0 p2).tauAllIdx.getOpt (toKBVKey t) = some v := by
              dsimp only [mkEnv]; rw [htauIdxEq, hopt]
            obtain ⟨hnn, hlt, heq⟩ := htauIdxWF.getOpt_sound hkb
            refine ⟨?_, hlt, heq⟩
            unfold SliceEnv.getTauAllI; dsimp only [Bind.bind, Option.bind]
            rw [hkb]; dsimp only [mkEnv]
            simp only [hnn, hlt, decide_true, Bool.and_self, ↓reduceIte]
        have hgetTauEq : ∀ skM pB p0 p2 t,
            (mkEnv skM pB p0 p2).getTauAllI (toKBVKey t) = (tauAllIdx.getOpt t).map Int.toNat := by
          intro skM pB p0 p2 t
          cases hopt : tauAllIdx.getOpt t with
          | none =>
            unfold SliceEnv.getTauAllI; dsimp only [Bind.bind, Option.bind]
            have : (mkEnv skM pB p0 p2).tauAllIdx.getOpt (toKBVKey t) = none := by
              dsimp only [mkEnv]; rw [htauIdxEq, hopt]
            rw [this]; rfl
          | some v => exact (hgetTauFull skM pB p0 p2 t v.toNat (by rw [hopt]; rfl)).1
        have hgetQBFull : ∀ skM pB p0 p2 s t gb qb, (qbMap.getOpt (s, t, gb)).map Int.toNat = some qb →
            (mkEnv skM pB p0 p2).getQB (toKBDPState s) (toKBVKey t) gb = some qb ∧
            qb < (mkEnv skM pB p0 p2).keptQBs.size := by
          intro skM pB p0 p2 s t gb qb hg
          cases hopt : qbMap.getOpt (s, t, gb) with
          | none => rw [hopt] at hg; cases hg
          | some v =>
            rw [hopt] at hg; simp only [Option.map_some, Option.some.injEq] at hg
            subst hg
            have hkb : (mkEnv skM pB p0 p2).qbIdxMap.getOpt (toKBDPState s, toKBVKey t, gb) = some v := by
              dsimp only [mkEnv]; exact (hqbIdxEq (s, t, gb)).trans hopt
            obtain ⟨hnn, hlt, _⟩ := hqbIdxWF.getOpt_sound hkb
            refine ⟨?_, hlt⟩
            unfold SliceEnv.getQB; dsimp only [Bind.bind, Option.bind]
            rw [hkb]; dsimp only [mkEnv]
            simp only [hnn, hlt, decide_true, Bool.and_self, ↓reduceIte]
        have hFaceSlot : ∀ skM pB p0 p2 fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v →
            ∃ idx < (mkEnv skM pB p0 p2).faceBounds.size,
              (mkEnv skM pB p0 p2).faceSlotOpt (toKBFKey fk) = some (idx, v) ∧
              (mkEnv skM pB p0 p2).faceBounds.getD idx 0 = v := by
          intro skM pB p0 p2 fk v hne hg
          obtain ⟨idx, hlt, hidx, hval⟩ := hFaceMap fk v hne hg
          have hlt' : idx < (faceIdxs.map fun i => fShifted.getD i 0).toArray.size := hlt
          have hval' : (faceIdxs.map fun i => fShifted.getD i 0).toArray.getD idx 0 = v := hval
          refine ⟨idx, hlt', ?_, hval'⟩
          unfold SliceEnv.faceSlotOpt; dsimp only [Bind.bind, Option.bind, mkEnv]
          rw [hidx]; simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, Int.toNat_natCast, hlt', hval', decide_true, Bool.and_self, ↓reduceIte]
        have hPadSlot : ∀ skM pB p0 p2 fk v, fk.tag = Online.tPAD → hMap.getOpt fk = some v →
            ∃ idx, (mkEnv skM pB p0 p2).padSlotOpt (toKBFKey fk) = some (idx, v) := by
          intro skM pB p0 p2 fk v heq hg
          obtain ⟨idx, hlt, hidx, hval⟩ := hPadMap fk v heq hg
          have hlt' : idx < (padIdxs.map fun i => fShifted.getD i 0).toArray.size := hlt
          have hval' : (padIdxs.map fun i => fShifted.getD i 0).toArray.getD idx 0 = v := hval
          refine ⟨idx, ?_⟩
          unfold SliceEnv.padSlotOpt; dsimp only [Bind.bind, Option.bind, mkEnv]
          rw [hidx]; simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, Int.toNat_natCast, hlt', hval', decide_true, Bool.and_self, ↓reduceIte]
        have hBndSlotEq : ∀ skM pB p0 p2 sp,
            ((mkEnv skM pB p0 p2).bndSlotOpt (toKBBSpec sp)).map Prod.snd = cMap.getOpt sp := by
          intro skM pB p0 p2 sp
          cases hg : cMap.getOpt sp with
          | none =>
            have hn := hBndNone sp hg
            unfold SliceEnv.bndSlotOpt; dsimp only [Bind.bind, Option.bind, mkEnv]
            rw [hn]; rfl
          | some v =>
            obtain ⟨idx, hlt, hidx, hval⟩ := hBndMap sp v hg
            unfold SliceEnv.bndSlotOpt; dsimp only [Bind.bind, Option.bind, mkEnv]
            rw [hidx]; simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, Int.toNat_natCast, hlt, hval, decide_true, Bool.and_self, ↓reduceIte]; rfl
        have hBndSlot : ∀ skM pB p0 p2 sp v, cMap.getOpt sp = some v →
            ∃ idx, (mkEnv skM pB p0 p2).bndSlotOpt (toKBBSpec sp) = some (idx, v) := by
          intro skM pB p0 p2 sp v hg
          obtain ⟨idx, hlt, hidx, hval⟩ := hBndMap sp v hg
          refine ⟨idx, ?_⟩
          unfold SliceEnv.bndSlotOpt; dsimp only [Bind.bind, Option.bind, mkEnv]
          rw [hidx]; simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, Int.toNat_natCast, hlt, hval, decide_true, Bool.and_self, ↓reduceIte]
        have hact : ∀ skM pB p0 p2 t,
            isActiveTau (mkEnv skM pB p0 p2).p (mkEnv skM pB p0 p2).activeTaus (toKBVKey t) =
            if !isD1Prune then true else activeTaus.any (· == t) := by
          intro skM pB p0 p2 t
          unfold isActiveTau
          change (if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (fun x => x == toKBVKey t)) = _
          rw [array_any_map_vkey]
        have hPTauSz : ∀ skM pB p0 p2, (mkEnv skM pB p0 p2).certPTau.size = (mkEnv skM pB p0 p2).tauAll.size := by
          intro skM pB p0 p2; simp [mkEnv]
        have hPTauGet : ∀ skM pB p0 p2 i (hi : i < (mkEnv skM pB p0 p2).tauAll.size),
            (mkEnv skM pB p0 p2).certPTau.getD i 0 =
              ((mkEnv skM pB p0 p2).dm.pMap.getOpt ((mkEnv skM pB p0 p2).tauAll.getD i default)).getD 0 := by
          intro skM pB p0 p2 i hi
          have hi' : i < tauAll.size := by simpa [mkEnv] using hi
          simp [mkEnv, Array.getD, hi']
        have hXSz : ∀ skM pB p0 p2, (mkEnv skM pB p0 p2).certX.size = (mkEnv skM pB p0 p2).tauAll.size := by
          intro skM pB p0 p2; simp [mkEnv]
        have hXGet : ∀ skM pB p0 p2 i (hi : i < (mkEnv skM pB p0 p2).tauAll.size),
            (mkEnv skM pB p0 p2).certX.getD i 0 = (mkEnv skM pB p0 p2).c.X.getD i 0 := by
          intro skM pB p0 p2 i hi
          have hi' : i < tauAll.size := by simpa [mkEnv] using hi
          simp [mkEnv, Array.getD, hi', toKBSliceCtx]
        have hYSz : ∀ skM pB p0 p2, (mkEnv skM pB p0 p2).certY.size = (mkEnv skM pB p0 p2).tauAll.size := by
          intro skM pB p0 p2; simp [mkEnv]
        have hYGet : ∀ skM pB p0 p2 i (hi : i < (mkEnv skM pB p0 p2).tauAll.size),
            (mkEnv skM pB p0 p2).certY.getD i 0 = (mkEnv skM pB p0 p2).c.Y.getD i 0 := by
          intro skM pB p0 p2 i hi
          have hi' : i < tauAll.size := by simpa [mkEnv] using hi
          simp [mkEnv, Array.getD, hi', toKBSliceCtx]
        have hZSz : ∀ skM pB p0 p2, (mkEnv skM pB p0 p2).certZ.size = (mkEnv skM pB p0 p2).tauAll.size := by
          intro skM pB p0 p2; simp [mkEnv]
        have hZGet : ∀ skM pB p0 p2 i (hi : i < (mkEnv skM pB p0 p2).tauAll.size),
            (mkEnv skM pB p0 p2).certZ.getD i 0 = (mkEnv skM pB p0 p2).c.Z.getD i 0 := by
          intro skM pB p0 p2 i hi
          have hi' : i < tauAll.size := by simpa [mkEnv] using hi
          simp [mkEnv, Array.getD, hi', toKBSliceCtx]
        let PsiSpec (env : SliceEnv) : Prop :=
          env.psiBlks.size = env.svKeys.size ∧ env.psiBlks.toList.all DiskCovering.N30.Lower.Energy.FlowDuality.checkK4PsiBlock = true ∧
          ∀ bi < env.svKeys.size,
            let sk := env.svKeys.getD bi default
            let blk := env.psiBlks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
            let psiSigs := if env.isD1Prune then #[] else env.sigs.filter (fun s => s.xb == 2)
            let getFaceVal (f : FKey) : Option Int := (env.faceSlotOpt f).map Prod.snd
            ∃ fe me le,
              buildPsiStageEdges env.p env.c env.tauBnd env.getTauAllI getFaceVal psiSigs sk tSD_L tSD_M = some fe ∧
              buildPsiStageEdges env.p env.c env.tauBnd env.getTauAllI getFaceVal psiSigs sk tSD_M tSD_M = some me ∧
              buildPsiStageEdges env.p env.c env.tauBnd env.getTauAllI getFaceVal psiSigs sk tSD_M tSD_R = some le ∧
              blk.firstEdges = fe ∧ blk.midEdges = me ∧ blk.lastEdges = le ∧ blk.nT = env.c.nT ∧ blk.halfNeg = env.c.halfNeg
        have hMkWF : ∀ (skMapKB : FastMap VKey)
            (psiBlksOut : Array VoronoiK4.K4PsiBlock) (pi0 pi2 : Array Int),
            let env := mkEnv skMapKB psiBlksOut pi0 pi2
            FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < env.svKeys.size ∧
              env.svKeys.getD v.toNat default = k) env.skMap →
            VoronoiK4.expandK4Pi02 pot = some (pi0, pi2) →
            Online.checkBudget c = true →
            PsiSpec env →
            SliceEnvWF (nkK2Evaluator hK2) env := by
          intro skMapKB psiBlksOut pi0 pi2 env hskMapWF hexp hbgtOk hPsiAll
          have hpiSz : pi0.size = env.nL ∧ pi2.size = env.nL := by
            have h1 := expandK4Pi02_size (by rw [expandK4Pi02_eq]; exact hexp)
            dsimp only [SliceEnv.nL, env, mkEnv, toKBPotSlice, toKBSliceCtx] at h1 ⊢
            rw [hdimEq.1, hdimEq.2.1] at h1; exact h1
          exact {
            u30 := hu30
            kind_eq := hknd
            ckind_eq := rfl
            excl_non102 := fun hne => by
              dsimp only [env, mkEnv, toKBRawSlice, toKBRawBundle] at hne ⊢
              rw [hExcl hne]
            hdr_ok := by dsimp only [env, mkEnv]; rw [checkHeaderGuards_eq]; exact hhdrOk
            bgt_ok := by dsimp only [env, mkEnv]; rw [checkBudget_eq]; exact hbgtOk
            pot_dims := hdimEq
            pi0_sz := hpiSz.1
            pi2_sz := hpiSz.2
            nPB_eq := rfl
            nQ_eq := by dsimp only [env, mkEnv, toKBSliceCtx, c, nQ]; simp
            nP_eq := rfl
            pairs_eq := by dsimp only [env, mkEnv, toKBSliceCtx, c, pairs]; exact (getPairs_eq ..).symm
            p_a_eq := rfl
            sigs_eq := by dsimp only [env, mkEnv, sigs]; exact (buildSigmas_eq p).symm
            nT_eq_not_prune := fun hprF => by
              dsimp only [env, mkEnv, toKBSliceCtx, c, nT] at hprF ⊢; simp [hprF]
            halfNeg_eq := rfl
            negInf_eq := rfl
            face_sz := hfaceSz
            pad_sz := hpadSz
            bnd_sz := hbndSz
            face_cert := fun i hi => by
              obtain ⟨j, hj, hne, hfkEq, hfvEq⟩ := hfaceOrig i (by rw [← hfaceSz]; exact hi)
              have h1 := lookupFaceVerified_to_kb htamp hFMap hPMap hdmP hdmLx hdmLe (hfShGet j hj)
              have h2 := lookupFaceVerified_face_sound hcache hdenPos hne h1
              dsimp only [env, mkEnv] at hfkEq hfvEq ⊢
              rw [hfkEq, hfvEq]; exact h2
            pad_cert := fun i hi => by
              obtain ⟨j, hj, heq, hfkEq, hfvEq⟩ := hpadOrig i (by rw [← hpadSz]; exact hi)
              have h1 := lookupFaceVerified_to_kb htamp hFMap hPMap hdmP hdmLx hdmLe (hfShGet j hj)
              have h2 := lookupFaceVerified_pad_sound hcache heq h1
              dsimp only [env, mkEnv] at hfkEq hfvEq ⊢
              rw [hfkEq, hfvEq]; exact h2
            bnd_cert := fun i hi => by
              have hi' : i < bKeys.size := by rw [← bShSz]; exact hi
              have h1 := lookupBndVerified_to_kb htamp hBMap hdmL hdmCp hdmPt hdmP hdmLx hdmLe hdmP1 hdmP2 (hbShGet i hi')
              have h2 := lookupBndVerified_sound hcache hdenPos hu30 h1
              have hdefB : toKBBSpec default = default := rfl
              have hbk : env.bndKeys.getD i default = toKBBSpec (bKeys.getD i default) := by
                dsimp only [env, mkEnv]; rw [array_getD_eq_getBang, array_getD_eq_getBang, array_getBang_map toKBBSpec hdefB]
              dsimp only [env, mkEnv] at hbk ⊢
              rw [hbk]; exact h2
            pTau_sz := hPTauSz skMapKB psiBlksOut pi0 pi2
            pTau_getD := hPTauGet skMapKB psiBlksOut pi0 pi2
            x_sz := hXSz skMapKB psiBlksOut pi0 pi2
            x_getD := hXGet skMapKB psiBlksOut pi0 pi2
            y_sz := hYSz skMapKB psiBlksOut pi0 pi2
            y_getD := hYGet skMapKB psiBlksOut pi0 pi2
            z_sz := hZSz skMapKB psiBlksOut pi0 pi2
            z_getD := hZGet skMapKB psiBlksOut pi0 pi2
            tauAllIdx_wf := htauIdxWF
            qbIdxMap_wf := hqbIdxWF
            skMap_wf := hskMapWF
            psi_sz := hPsiAll.1
            psi_ok := hPsiAll.2.1
            psi_spec := hPsiAll.2.2
          }
        have hMkSkPsi : ∀ (skToIdx : Online.FastMap Online.VKey)
            (skMapKB : FastMap VKey)
            (psiBlksOut : Array VoronoiK4.K4PsiBlock) (pi0 pi2 : Array Int),
            Online.buildSortedMap svKeys ((List.range svKeys.size).toArray.map Int.ofNat) = some skToIdx →
            (∀ k, skMapKB.getOpt (toKBVKey k) = skToIdx.getOpt k) →
            psiBlksOut.size = svKeys.size →
            ∀ s ∈ sigs.toList, !isD1Prune = true → s.xb = 2 →
              let sk := if c.a == 1 then s.sv else s.svStd
              ∃ bi < psiBlksOut.size, skToIdx.getOpt sk = some (Int.ofNat bi) ∧
                (mkEnv skMapKB psiBlksOut pi0 pi2).getSkIdx (toKBVKey sk) = some bi := by
          intro skToIdx skMapKB psiBlksOut pi0 pi2 hskTo hskMapEq hpsiSz s hs hprF hxb2
          have hprF' : isD1Prune = false := by cases hpr : isD1Prune <;> simp [hpr] at hprF ⊢
          have hsPsi : s ∈ psiSigs.toList := by
            dsimp only [psiSigs]; simp only [hprF', Bool.false_eq_true, ↓reduceIte]
            rw [Array.toList_filter, List.mem_filter]; exact ⟨hs, by simp [hxb2]⟩
          have hpos : svKeys.size > 0 := by
            by_contra h0
            have h0' : svKeys.size = 0 := by omega
            have hemp := hsvZero h0'
            rw [hemp] at hsPsi; cases hsPsi
          obtain ⟨_, _, hskBij⟩ := hsvPos skToIdx hpos hskTo
          obtain ⟨bi, hbiLt, hbiGet, _⟩ := hskBij s hsPsi
          refine ⟨bi, by omega, hbiGet, ?_⟩
          unfold SliceEnv.getSkIdx; dsimp only [Bind.bind, Option.bind, mkEnv]
          rw [hskMapEq, hbiGet]; simp [hpsiSz, hbiLt]
        have hClose : ∀ (skMapKB : FastMap VKey)
            (psiBlksOut : Array VoronoiK4.K4PsiBlock) (pi0 pi2 : Array Int) (pi1Out : Array Int),
            let env := mkEnv skMapKB psiBlksOut pi0 pi2
            SliceEnvWF (nkK2Evaluator hK2) env →
            (if env.c.useIc then checkOnlineIntCore env
              else checkOnlineCondB env && checkOnlineCondC env) = true →
            streamRelaxA1 env.nL env.c.halfNeg env.pi0
              (a1Items env) (a1EdgeOf env)
              (Array.replicate env.nL env.c.negInf) = some pi1Out →
            (streamAllOpt (a2Xb0Items env) (a2Xb0EdgeOf env) (a2EdgeOk env pi1Out) = true ∧
             streamAllOpt (a2Xb1Items env) (a2Xb1EdgeOf env) (a2EdgeOk env pi1Out) = true ∧
             streamAllOptSkip (a2PsiItems env) (a2PsiEdgeOf env) (a2EdgeOk env pi1Out) = true) →
            streamAllOpt (a3Items env) (a3EdgeOf env) (a3EdgeOk env) = true →
            (if env.c.allowS1 then streamAllOpt (a3EarItems env) (a3EarEdgeOf env) (a3EdgeOk env) else true) = true →
            (if !env.c.maxC2 then true
             else if env.p.factoredC6 == 1 then
               match buildFc6Entries env with
               | none => false
               | some entries =>
                 streamAllOpt (a3Ear2FacItems env entries) (a3Ear2FacEdgeOf env entries) (a3EdgeOk env)
             else
               streamAllOpt (a3Ear2UnfacItems env) (a3Ear2UnfacEdgeOf env) (a3EdgeOk env)) = true →
            ∃ env : SliceEnv,
              SliceEnvWF (nkK2Evaluator hK2) env ∧
              checkK4OnlineSliceEnv env = true ∧
              env.bun = toKBRawBundle bun ∧
              env.sl = toKBRawSlice sl ∧
              env.pot = toKBPotSlice pot ∧
              env.c.BFull = bFullOverride.getD (sl.B + (if bun.kind == 103 then 1 else 0)) ∧
              env.c.B = sl.B ∧ env.c.K = sl.K ∧ env.c.d = sl.d ∧ env.c.e1 = sl.e1 ∧
              env.c.a = sl.a ∧ env.c.e2 = sl.e2 ∧ env.c.fLo = sl.fLo ∧ env.c.fHi = sl.fHi ∧
              env.c.sMin = sl.sMin ∧ env.c.exactS = (sl.exactS == 1) ∧
              env.c.allowS1 = (sl.allowS1 == 1) ∧ env.c.maxC2 = (sl.maxC2 == 1) ∧
              env.c.gThr = sl.gThrPrice ∧ env.c.nTarget = bun.nTarget := by
          intro skMapKB psiBlksOut pi0 pi2 pi1Out env hwf hCoreOk hA1Eq hA2Ok hA3Ok hA3EarOk hA3Ear2Ok
          have hSliceEnvOk : checkK4OnlineSliceEnv env = true := by
            unfold checkK4OnlineSliceEnv
            simp only [hCoreOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hA1Eq,
              hA2Ok.1, hA2Ok.2.1, hA2Ok.2.2, hA3Ok, hA3EarOk, Bool.and_self, Bool.true_and]
            exact hA3Ear2Ok
          exact ⟨env, hwf, hSliceEnvOk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        -- Peel the 4 sequential `if` stages linearly (1x instead of 3x2x2x2=24x proof duplication).
        obtain ⟨stCore0, hCoreBr, hdiag⟩ := peel_core_ite hdiag
        have hCoreOk : ∀ skM pB p0 p2,
            (if (mkEnv skM pB p0 p2).c.useIc then checkOnlineIntCore (mkEnv skM pB p0 p2)
             else checkOnlineCondB (mkEnv skM pB p0 p2) &&
                  checkOnlineCondC (mkEnv skM pB p0 p2)) = true := by
          intro skM pB p0 p2
          rcases hCoreBr with ⟨huF, _, hCondB, hCondC⟩ | ⟨huF, hbF, hCondC⟩ | ⟨huT, hIntCore⟩
          · have huFalse : (mkEnv skM pB p0 p2).c.useIc = false := eq_false_of_not_eq_true huF
            simp only [huFalse, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
            exact ⟨nk_condB_loop_to_kb (c := c) (env := mkEnv skM pB p0 p2) rfl rfl rfl rfl rfl
                (hZSz skM pB p0 p2) (hZGet skM pB p0 p2) (hFaceSlot skM pB p0 p2) (fun _ => hCondB),
              nk_condC_loop_to_kb (p := p) (c := c) (env := mkEnv skM pB p0 p2) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                hdmP htauIdxEq (hgetTauFull skM pB p0 p2) (hPTauSz skM pB p0 p2) (hPTauGet skM pB p0 p2)
                (hXSz skM pB p0 p2) (hXGet skM pB p0 p2) (hYSz skM pB p0 p2) (hYGet skM pB p0 p2)
                (hZSz skM pB p0 p2) (hZGet skM pB p0 p2) (fun _ => hCondC)⟩
          · have huFalse : (mkEnv skM pB p0 p2).c.useIc = false := eq_false_of_not_eq_true huF
            simp only [huFalse, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
            exact ⟨nk_condB_loop_to_kb (c := c) (env := mkEnv skM pB p0 p2) rfl rfl rfl rfl rfl
                (hZSz skM pB p0 p2) (hZGet skM pB p0 p2) (hFaceSlot skM pB p0 p2) (fun hg => by
                  dsimp only [mkEnv, toKBSliceCtx] at hg
                  simp only [Bool.and_eq_true] at hg
                  have h1 : (c.a == 0 || decide (c.fHi ≥ 1)) = true := hg.1.2
                  have : ((c.a == 0 || decide (c.fHi ≥ 1)) && !isD1Prune) = true := by
                    rw [h1, hg.2]; rfl
                  rw [hbF] at this; cases this),
              nk_condC_loop_to_kb (p := p) (c := c) (env := mkEnv skM pB p0 p2) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                hdmP htauIdxEq (hgetTauFull skM pB p0 p2) (hPTauSz skM pB p0 p2) (hPTauGet skM pB p0 p2)
                (hXSz skM pB p0 p2) (hXGet skM pB p0 p2) (hYSz skM pB p0 p2) (hYGet skM pB p0 p2)
                (hZSz skM pB p0 p2) (hZGet skM pB p0 p2) (fun _ => hCondC)⟩
          · have huTrue : (mkEnv skM pB p0 p2).c.useIc = true := eq_true_of_not_eq_false huT
            simp only [huTrue, ↓reduceIte]
            exact nk_intCore_loop_to_kb (p := p) (c := c) (env := mkEnv skM pB p0 p2) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              rfl rfl rfl rfl hfLoLeHi hdCoreSz hdmP (hgetTauFull skM pB p0 p2)
              (hFaceSlot skM pB p0 p2) (hPadSlot skM pB p0 p2)
              (hPTauSz skM pB p0 p2) (hPTauGet skM pB p0 p2)
              (hXSz skM pB p0 p2) (hXGet skM pB p0 p2) (hYSz skM pB p0 p2) (hYGet skM pB p0 p2)
              (fun _ => ⟨{}, stCore0, hIntCore⟩)
        clear hCoreBr
        obtain ⟨_, hdiag⟩ := ite_throw_jp_ok hdiag
        run_tac do
          Lean.Elab.Tactic.withMainContext do
            let some d := (← Lean.getLCtx).findFromUserName? `hdiag | throwError "no hdiag"
            let rhs := d.type.getArg! 2
            let y := rhs.appArg!
            let mut e := d.type.getArg! 1
            if e.isApp && e.appFn!.isLambda then
              e := e.appFn!.bindingBody!.instantiate1 e.appArg!
            -- Instantiate psiBlks, gScale, mStride; keep __do_jp abstract.
            for _ in [0:3] do
              match e with
              | .letE _ _ v b _ => e := b.instantiate1 v
              | _ => throwError "expected letE"
            let (jpT, jpVal, iteE) ← match e with
              | .letE _ t v b _ => pure (t, v, b)
              | _ => throwError "expected __do_jp letE"
            let iteArgs := iteE.getAppArgs
            let P := iteArgs[1]!
            let instP := iteArgs[2]!
            let thenE := iteArgs[3]!
            let elseArgs := iteArgs[4]!.getAppArgs
            let a0 := elseArgs[1]!
            let b0 := elseArgs[2]!
            let thenBr := Lean.Expr.lam `f jpT thenE .default
            let pf ← Lean.Meta.mkAppOptM ``peel_ite_let_jp_ok
              #[none, none, none, some P, some instP, some jpVal, some thenBr, some a0, some b0, some y, some d.toExpr]
            let ty ← Lean.Meta.inferType pf
            let g ← Lean.Elab.Tactic.getMainGoal
            let (_, g') ← (← g.assert `hPsiStep ty pf).intro `hPsiStep
            Lean.Elab.Tactic.replaceMainGoal [g']
        obtain ⟨stPsi, psiBlksOut, hPsiAll, hdiag⟩ :=
          hPsiStep
            (fun _ psiBlksOut => ∀ skMapKB p0 p2, PsiSpec (mkEnv skMapKB psiBlksOut p0 p2))
            (fun hpos' f hf => by
              cases hskM : Online.buildSortedMap svKeys ((List.range svKeys.size).toArray.map Int.ofNat); · rw [hskM] at hf; cases hf
              rename_i skM; rw [hskM] at hf
              obtain ⟨⟨fe1, me1, le1⟩, hL1, hf⟩ := except_bind_ok hf
              obtain ⟨⟨stPsi, psiBlksOut⟩, hL2, hf⟩ := except_bind_ok hf
              refine ⟨stPsi, psiBlksOut, fun skMapKB p0 p2 => ?_, hf⟩
              obtain ⟨hprF, hskInv, hskBij⟩ := hsvPos skM hpos' hskM
              have hnTBnd : c.nT = tauBnd.size := by dsimp only [c, nT]; simp [hprF]
              exact nk_psiLoops_to_kb (env := mkEnv skMapKB psiBlksOut p0 p2) (skMap := skM)
                (fe1 := fe1) (me1 := me1) (le1 := le1) (st0 := stCore0) (st1 := stPsi) (psiBlksOut := psiBlksOut)
                rfl rfl rfl rfl rfl rfl hnTBnd rfl rfl rfl rfl rfl (hgetTauEq skMapKB psiBlksOut p0 p2)
                (fun fk v hne hg => let ⟨idx, _, hs, _⟩ := hFaceSlot skMapKB psiBlksOut p0 p2 fk v hne hg; ⟨idx, hs⟩)
                hskBij hskInv (fun _ => hL1)
                (fun _ => forIn_range_except_map_state_ok Prod.swap hL2 (fun bi ⟨stB, blksB⟩ => by
                  cases VoronoiK4.reconstructK4PsiBlock _ _ _ _ _ _ _ _ _ with
                  | none => rfl
                  | some blk => by_cases hchk : (!VoronoiK4.checkK4PsiBlock blk) = true <;> (simp only [hchk, Bool.false_eq_true, ↓reduceIte]; rfl)))
                (fun h0 => by have hps : svKeys.size > 0 := hpos'; omega))
            (fun hzero skMapKB p0 p2 => by
              have hz : ¬(svKeys.size > 0) := hzero
              have hsz0 : svKeys.size = 0 := by omega
              exact ⟨by simp [mkEnv, hsz0, Array.emptyWithCapacity],
                by simp [mkEnv, Array.emptyWithCapacity],
                fun bi hbi => by simp [mkEnv, hsz0] at hbi⟩)
        cases hskTo : Online.buildSortedMap svKeys ((List.range svKeys.size).toArray.map Int.ofNat); · rw [hskTo] at hdiag; cases hdiag
        rename_i skToIdx; rw [hskTo] at hdiag
        obtain ⟨skMapKB, hskMapWF, hskMapEq⟩ := vKeyIndexMap_to_kb hskTo
        cases hexp : VoronoiK4.expandK4Pi02 pot; · rw [hexp] at hdiag; cases hdiag
        rename_i pi02; rcases pi02 with ⟨pi0, pi2⟩; rw [hexp] at hdiag
        obtain ⟨⟨stA1, pi1Out⟩, hA1, hdiag⟩ := except_bind_ok hdiag
        obtain ⟨stA2, hA2, hdiag⟩ := except_bind_ok hdiag
        obtain ⟨stA3, hA3, hdiag⟩ := except_bind_ok hdiag
        let env := mkEnv skMapKB psiBlksOut pi0 pi2
        have hpsiSz : psiBlksOut.size = svKeys.size := by have h1 := (hPsiAll skMapKB pi0 pi2).1; simpa [mkEnv] using h1
        have hnQEq : c.nQ = env.keptQBs.size * env.c.nP := by dsimp only [env, mkEnv, toKBSliceCtx, c, nQ]; simp
        have hTGet : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti →
            env.getTauAllI (toKBVKey t) = some ti ∧ ti < env.tauAll.size :=
          fun t ti h => ⟨(hgetTauFull skMapKB psiBlksOut pi0 pi2 t ti h).1, (hgetTauFull skMapKB psiBlksOut pi0 pi2 t ti h).2.1⟩
        have hFSl : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v →
            ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v) :=
          fun fk v hne hg => let ⟨idx, _, hs, _⟩ := hFaceSlot skMapKB psiBlksOut pi0 pi2 fk v hne hg; ⟨idx, hs⟩
        have hA1Eq := nk_a1Loop_to_kb (p := p) (c := c) (env := env) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl rfl rfl rfl hnQEq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (hact skMapKB psiBlksOut pi0 pi2) hdmP (fun t ti h => (hTGet t ti h).1) (hgetQBFull skMapKB psiBlksOut pi0 pi2)
          hFSl (hPadSlot skMapKB psiBlksOut pi0 pi2) (hBndSlot skMapKB psiBlksOut pi0 pi2) hA1
        have hA2Ok := nk_a2Loop_to_kb (p := p) (c := c) (env := env) (pi1 := pi1Out) rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl hnQEq rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (fun bi hbi => by
            have hbi' : bi < env.svKeys.size := by rw [← (hPsiAll skMapKB pi0 pi2).1]; exact hbi
            obtain ⟨_, _, _, _, _, _, _, _, _, hnt, hhn⟩ := (hPsiAll skMapKB pi0 pi2).2.2 bi hbi'
            exact ⟨hnt, hhn⟩)
          (hact skMapKB psiBlksOut pi0 pi2) (fun t ti h => (hTGet t ti h).1) (hYGet skMapKB psiBlksOut pi0 pi2)
          (fun t ti h => (hTGet t ti h).2) (hgetQBFull skMapKB psiBlksOut pi0 pi2) hFSl
          (hMkSkPsi skToIdx skMapKB psiBlksOut pi0 pi2 hskTo hskMapEq hpsiSz) hA2
        have hA3Ok := nk_a3Loop_to_kb (p := p) (c := c) (env := env) rfl rfl rfl rfl rfl rfl rfl rfl rfl
          hnQEq rfl rfl rfl rfl rfl (hact skMapKB psiBlksOut pi0 pi2) hTGet
          (hXGet skMapKB psiBlksOut pi0 pi2) (hgetQBFull skMapKB psiBlksOut pi0 pi2) hFSl hA3
        obtain ⟨stAfterS1, hS1Br, hdiag⟩ := peel_ite_opt_bind_ok hdiag
        have hA3EarOk : (if env.c.allowS1 then streamAllOpt (a3EarItems env) (a3EarEdgeOf env) (a3EdgeOk env) else true) = true := by
          rcases hS1Br with ⟨hS1T, hA3E⟩ | ⟨hS1F, _⟩
          · exact nk_a3EarLoop_to_kb (p := p) (c := c) (env := env) (st0 := stA3) (st1 := stAfterS1) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hnQEq rfl rfl rfl
              (by dsimp only [env, mkEnv, toKBSliceCtx, c, pairs]; exact (getPairs_eq ..).symm)
              rfl rfl rfl rfl ha1Sep ha1MTau (hact skMapKB psiBlksOut pi0 pi2) hdmP hTGet
              (hXGet skMapKB psiBlksOut pi0 pi2) (hgetQBFull skMapKB psiBlksOut pi0 pi2) hFSl
              (hPadSlot skMapKB psiBlksOut pi0 pi2) (hBndSlot skMapKB psiBlksOut pi0 pi2)
              (by simp only [show c.allowS1 = true from hS1T, ↓reduceIte]; exact hA3E)
          · have hS1F' : env.c.allowS1 = false := hS1F
            simp [hS1F']
        clear hS1Br
        rcases split_ite_ok hdiag with ⟨hC2T, hdiag⟩ | ⟨hC2F, hdiag⟩
        · have hC2T' : c.maxC2 = true := hC2T
          obtain ⟨⟨stFin, memoFin⟩, hA3E2, hdiag⟩ := except_bind_ok hdiag
          obtain ⟨hbgt, _⟩ := ite_throw_jp_ok hdiag
          have hwf := hMkWF skMapKB psiBlksOut pi0 pi2 hskMapWF hexp (eq_true_of_not_eq_false hbgt) (hPsiAll skMapKB pi0 pi2)
          have hA3Ear2Ok := nk_a3Ear2Loop_to_kb (p := p) (c := c) (env := env) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            rfl rfl rfl rfl rfl rfl rfl rfl hwf.nQ_eq rfl rfl rfl hwf.pairs_eq rfl rfl rfl rfl
            (hact skMapKB psiBlksOut pi0 pi2) hdmP hTGet (hXGet skMapKB psiBlksOut pi0 pi2)
            (hgetQBFull skMapKB psiBlksOut pi0 pi2) hFSl (hPadSlot skMapKB psiBlksOut pi0 pi2)
            (hBndSlotEq skMapKB psiBlksOut pi0 pi2) (fun hc2 hfc => hnPExpRaw hc2 hfc)
            (nk_a3Ear2_swap_state p c dm hMap cMap tauAllIdx qbMap tauBnd activeTaus sigs isD1Prune pi0 pi2 stAfterS1 stFin memoFin hC2T'
              (congrArg (fun x : Except String (Online.OnlineStats × Array (Array Int × Array (Array Int))) => x >>= fun v => pure (v.1, v.2)) hA3E2))
          exact hClose skMapKB psiBlksOut pi0 pi2 pi1Out hwf (hCoreOk skMapKB psiBlksOut pi0 pi2) hA1Eq hA2Ok hA3Ok hA3EarOk hA3Ear2Ok
        · obtain ⟨hbgt, _⟩ := ite_throw_jp_ok hdiag
          have hwf := hMkWF skMapKB psiBlksOut pi0 pi2 hskMapWF hexp (eq_true_of_not_eq_false hbgt) (hPsiAll skMapKB pi0 pi2)
          have hC2F' : (mkEnv skMapKB psiBlksOut pi0 pi2).c.maxC2 = false := hC2F
          exact hClose skMapKB psiBlksOut pi0 pi2 pi1Out hwf (hCoreOk skMapKB psiBlksOut pi0 pi2) hA1Eq hA2Ok hA3Ok hA3EarOk (by simp only [hC2F', Bool.not_false, ↓reduceIte])

/-- **Slice-Level Native Kernel Equivalence & Soundness Theorem**:
every slice accepted by `NativeKernel.VoronoiK4.Online.checkK4OnlineSliceBool`
under a certified K2 cache and `checkSliceNativeGuards` yields the complete
`checkK4OnlineSliceBool_sound` certificate package. -/
theorem nk_checkK4OnlineSliceBool_sound
    (hK2 : VoronoiK2FastSound)
    {nkCache : Online.K2VerifiedCache} {kbCache : K2VerifiedCache}
    (hcache : K2CacheVerified (nkK2Evaluator hK2) kbCache)
    (htamp : nkCache.tamperDelta = 0)
    (hFMap : ∀ k, kbCache.faceMap.getOpt (toKBFaceKey k) = nkCache.faceMap.getOpt k)
    (hPMap : ∀ k, kbCache.padMap.getOpt (toKBPadKey k) = nkCache.padMap.getOpt k)
    (hBMap : ∀ k, kbCache.bndMap.getOpt (toKBBndKey k) = nkCache.bndMap.getOpt k)
    {bun : Online.K4RawBundle} {sl : Online.K4RawSlice} {pot : VoronoiK4.K4PotSlice}
    {bFullOverride : Option Nat}
    (hGuards : checkSliceNativeGuards bun sl = true)
    (hExcl : bun.kind ≠ 102 → sl.exclCore = #[])
    (hok : Online.checkK4OnlineSliceBool nkCache bun sl pot bFullOverride = true) :
    ∃ (env : SliceEnv) (entries : List Fc6PortEntry)
      (cert : K4SliceCert) (S : K4AutomatonSchema),
      SliceEnvWF (nkK2Evaluator hK2) env ∧
      checkK4Slice cert = true ∧
      K4OnlineTransitionComplete cert S env entries ∧
      Nonempty (CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds) ∧
      (∀ box : DomainBox,
        checkK4SliceMatchesBox cert box =
          checkRawSliceMatchesBox (toKBRawBundle bun) (toKBRawSlice sl) box bFullOverride) ∧
      cert.BFull = bFullOverride.getD (sl.B + (if bun.kind == 103 then 1 else 0)) ∧
      cert.B = sl.B ∧ cert.K = sl.K ∧ cert.d = sl.d ∧ cert.e1 = sl.e1 ∧
      cert.a = sl.a ∧ cert.e2 = sl.e2 ∧ cert.fLo = sl.fLo ∧ cert.fHi = sl.fHi ∧
      cert.sMin = sl.sMin ∧ cert.exactS = (sl.exactS == 1) ∧
      cert.allowS1 = (sl.allowS1 == 1) ∧ cert.maxC2 = (sl.maxC2 == 1) ∧
      cert.gThrPrice = sl.gThrPrice ∧ cert.nTarget = bun.nTarget ∧
      cert.exclCoreTuples = decodeExclCoreTuples sl.d sl.exclCore := by
  unfold Online.checkK4OnlineSliceBool at hok
  cases hdiag : Online.checkK4OnlineSliceDiag nkCache bun sl pot bFullOverride with
  | error _ => rw [hdiag] at hok; cases hok
  | ok stOut =>
    obtain ⟨env, hwf, hSliceOk, hbun, hsl, _, hBF, hB, hK, hd, he1, ha, he2,
      hfLo, hfHi, hsMin, hexS, hallowS1, hmaxC2, hgThr, hnTgt⟩ :=
      nk_checkK4OnlineSliceDiag_to_sliceEnv hK2 hcache htamp hFMap hPMap hBMap hGuards hExcl hdiag
    obtain ⟨pi1, entries, hpi1, hentSpec, hchk⟩ :=
      checkK4OnlineSliceEnv_checkK4Slice hwf hSliceOk
    have hcomp := checkK4OnlineSliceEnv_complete hwf hSliceOk hpi1 hentSpec
    have hbox : ∀ box : DomainBox,
        checkK4SliceMatchesBox (materializeK4SliceCert env pi1 entries) box =
          checkRawSliceMatchesBox (toKBRawBundle bun) (toKBRawSlice sl) box bFullOverride := by
      intro box
      unfold checkK4SliceMatchesBox checkRawSliceMatchesBox
        materializeK4SliceCert baseCertOfEnv
      have hknd := hwf.kind_eq
      rw [hbun] at hknd
      rw [hknd]
      dsimp only [toKBRawBundle, toKBRawSlice]
      rw [hnTgt, hBF, hK, hd, he1, he2, ha, hfLo, hfHi, hmaxC2, hsMin, hexS, hallowS1, hgThr]
      rfl
    refine ⟨env, entries, materializeK4SliceCert env pi1 entries,
      onlineAutomatonSchema env entries, hwf, hchk, hcomp,
      ⟨sliceCertifiedK2Oracle hwf⟩, hbox, hBF, hB, hK, hd, he1, ha, he2,
      hfLo, hfHi, hsMin, hexS, hallowS1, hmaxC2, hgThr, hnTgt, ?_⟩
    change decodeExclCoreTuples env.c.d env.sl.exclCore =
      decodeExclCoreTuples sl.d sl.exclCore
    rw [hd, hsl]; rfl

/-- Bundle-level native soundness across all slices of one bundle. -/
theorem nk_checkK4OnlineBundleBool_sound
    (hK2 : VoronoiK2FastSound)
    {nkCache : Online.K2VerifiedCache} {kbCache : K2VerifiedCache}
    (hcache : K2CacheVerified (nkK2Evaluator hK2) kbCache)
    (htamp : nkCache.tamperDelta = 0)
    (hFMap : ∀ k, kbCache.faceMap.getOpt (toKBFaceKey k) = nkCache.faceMap.getOpt k)
    (hPMap : ∀ k, kbCache.padMap.getOpt (toKBPadKey k) = nkCache.padMap.getOpt k)
    (hBMap : ∀ k, kbCache.bndMap.getOpt (toKBBndKey k) = nkCache.bndMap.getOpt k)
    {bun : Online.K4RawBundle} {pots : Array VoronoiK4.K4PotSlice}
    (hGuards : checkBundleNativeGuards bun = true)
    (hExcl : ∀ si < bun.slices.size, bun.kind ≠ 102 → (bun.slices.getD si default).exclCore = #[])
    (hok : Online.checkK4OnlineBundleBool nkCache bun pots = true) :
    bun.slices.size = pots.size ∧
    ∀ si < bun.slices.size,
      let sl := bun.slices.getD si default
      ∃ (env : SliceEnv) (entries : List Fc6PortEntry)
        (cert : K4SliceCert) (S : K4AutomatonSchema),
        SliceEnvWF (nkK2Evaluator hK2) env ∧
        checkK4Slice cert = true ∧
        K4OnlineTransitionComplete cert S env entries ∧
        Nonempty (CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds) ∧
        (∀ box : DomainBox,
          checkK4SliceMatchesBox cert box =
            checkRawSliceMatchesBox (toKBRawBundle bun) (toKBRawSlice sl) box none) ∧
        cert.BFull = sl.B + (if bun.kind == 103 then 1 else 0) ∧
        cert.B = sl.B ∧ cert.K = sl.K ∧ cert.d = sl.d ∧ cert.e1 = sl.e1 ∧
        cert.a = sl.a ∧ cert.e2 = sl.e2 ∧ cert.fLo = sl.fLo ∧ cert.fHi = sl.fHi ∧
        cert.sMin = sl.sMin ∧ cert.exactS = (sl.exactS == 1) ∧
        cert.allowS1 = (sl.allowS1 == 1) ∧ cert.maxC2 = (sl.maxC2 == 1) ∧
        cert.gThrPrice = sl.gThrPrice ∧ cert.nTarget = bun.nTarget ∧
        cert.exclCoreTuples = decodeExclCoreTuples sl.d sl.exclCore := by
  unfold Online.checkK4OnlineBundleBool at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  refine ⟨hok.1, fun si hsi => ?_⟩
  have h1 : Online.checkK4OnlineSliceBool nkCache bun (bun.slices.getD si default) (pots.getD si default) = true := by
    rw [allIdx_eq] at hok
    exact (allIdx_iff _ _).mp hok.2 si hsi
  have hg1 : checkSliceNativeGuards bun (bun.slices.getD si default) = true := by
    unfold checkBundleNativeGuards at hGuards
    have := Array.all_eq_true.mp hGuards si hsi
    simpa [Array.getD, hsi] using this
  exact nk_checkK4OnlineSliceBool_sound hK2 hcache htamp hFMap hPMap hBMap hg1 (hExcl si hsi) h1

/-- **Shard-Level Native Kernel Equivalence & Soundness Theorem** (raw integer streams):
bridges `NativeKernel.VoronoiK4.Online.checkK4OnlineShard` directly to `Bridges.FlowDualityOnline`
soundness across every bundle and every slice of a shard. -/
theorem nk_checkK4OnlineShard_sound
    (hK2 : VoronoiK2FastSound)
    (rawBuns rawPots : Array (Array Int)) (hintArr : Array Int)
    (hok : Online.checkK4OnlineShard rawBuns rawPots hintArr = true)
    (hGuards : checkShardNativeGuards rawBuns = true) :
    rawBuns.size = rawPots.size ∧
    ∃ hints buns potArrs kbCache,
      decodeK2HintTable hintArr = some hints ∧
      rawBuns.mapM decodeK4RawBundle = some buns ∧
      rawPots.mapM DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4Pot = some potArrs ∧
      K2CacheVerified (nkK2Evaluator hK2) kbCache ∧
      buns.size = rawBuns.size ∧
      potArrs.size = rawPots.size ∧
      ∀ bi < buns.size,
        let bun := buns.getD bi default
        let pots := potArrs.getD bi default
        bun.slices.size = pots.size ∧
        ∀ si < bun.slices.size,
          let sl := bun.slices.getD si default
          ∃ (env : SliceEnv) (entries : List Fc6PortEntry)
            (cert : K4SliceCert) (S : K4AutomatonSchema),
            SliceEnvWF (nkK2Evaluator hK2) env ∧
            checkK4Slice cert = true ∧
            K4OnlineTransitionComplete cert S env entries ∧
            Nonempty (CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds) ∧
            (∀ box : DomainBox,
              checkK4SliceMatchesBox cert box =
                checkRawSliceMatchesBox bun sl box none) ∧
            cert.BFull = sl.B + (if bun.kind == 103 then 1 else 0) ∧
            cert.B = sl.B ∧ cert.K = sl.K ∧ cert.d = sl.d ∧ cert.e1 = sl.e1 ∧
            cert.a = sl.a ∧ cert.e2 = sl.e2 ∧ cert.fLo = sl.fLo ∧ cert.fHi = sl.fHi ∧
            cert.sMin = sl.sMin ∧ cert.exactS = (sl.exactS == 1) ∧
            cert.allowS1 = (sl.allowS1 == 1) ∧ cert.maxC2 = (sl.maxC2 == 1) ∧
            cert.gThrPrice = sl.gThrPrice ∧ cert.nTarget = bun.nTarget ∧
            cert.exclCoreTuples = decodeExclCoreTuples sl.d sl.exclCore := by
  unfold Online.checkK4OnlineShard at hok
  by_cases hne : (rawBuns.size != rawPots.size) = true
  · simp only [hne, ↓reduceIte] at hok; cases hok
  · have hszEq : rawBuns.size = rawPots.size := by
      cases heq : rawBuns.size == rawPots.size <;> simp_all
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok
    cases hH : Online.decodeK2HintTable hintArr with
    | none => rw [hH] at hok; cases hok
    | some nkHints =>
      cases hB : rawBuns.mapM Online.decodeK4RawBundle with
      | none => rw [hH, hB] at hok; cases hok
      | some nkBuns =>
        cases hP : rawPots.mapM VoronoiK4.decodeK4Pot with
        | none => rw [hH, hB, hP] at hok; cases hok
        | some nkPotArrs =>
          rw [hH, hB, hP] at hok; dsimp only at hok
          cases hC : Online.verifyShardK2Hints nkBuns nkHints with
          | error _ => rw [hC] at hok; cases hok
          | ok nkCache =>
            rw [hC] at hok; dsimp only at hok
            unfold checkShardNativeGuards at hGuards
            rw [hB] at hGuards
            obtain ⟨kbCache, hcache, htamp, hFMap, hPMap, hBMap, _⟩ :=
              nk_verifyShardK2Hints_sound hK2 hC
            obtain ⟨hBsz, hBget⟩ := array_mapM_option_ok hB
            obtain ⟨hPsz, _⟩ := array_mapM_option_ok hP
            have hHkb : decodeK2HintTable hintArr = some (toKBHintTable nkHints) := by
              rw [← decodeK2HintTable_eq, hH]; rfl
            have hBkb : rawBuns.mapM decodeK4RawBundle = some (nkBuns.map toKBRawBundle) := by
              have hfun : decodeK4RawBundle = fun d => (Online.decodeK4RawBundle d).map toKBRawBundle :=
                funext fun d => (decodeK4RawBundle_eq d).symm
              rw [hfun, array_mapM_option_map Online.decodeK4RawBundle toKBRawBundle rawBuns, hB]; rfl
            have hPkb : rawPots.mapM DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4Pot =
                some (nkPotArrs.map (fun ps => ps.map toKBPotSlice)) := by
              have hfun : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4Pot = fun d => (VoronoiK4.decodeK4Pot d).map (Array.map toKBPotSlice) :=
                funext fun d => (decodeK4Pot_eq d).symm
              rw [hfun, array_mapM_option_map VoronoiK4.decodeK4Pot (Array.map toKBPotSlice) rawPots, hP]; rfl
            refine ⟨hszEq, toKBHintTable nkHints, nkBuns.map toKBRawBundle,
              nkPotArrs.map (fun ps => ps.map toKBPotSlice), kbCache,
              hHkb, hBkb, hPkb, hcache, by simp [hBsz], by simp [hPsz], fun bi hbi => ?_⟩
            have hbi' : bi < nkBuns.size := by simpa using hbi
            have hbiR : bi < rawBuns.size := by omega
            have hbiP : bi < nkPotArrs.size := by omega
            have hbiOk : Online.checkK4OnlineBundleBool nkCache (nkBuns.getD bi default) (nkPotArrs.getD bi default) = true := by
              rw [allIdx_eq] at hok
              exact (allIdx_iff _ _).mp hok bi hbi'
            have hbiG : checkBundleNativeGuards (nkBuns.getD bi default) = true := by
              have := Array.all_eq_true.mp hGuards bi hbi'
              simpa [Array.getD, hbi'] using this
            have hbiExcl : ∀ si < (nkBuns.getD bi default).slices.size,
                (nkBuns.getD bi default).kind ≠ 102 →
                ((nkBuns.getD bi default).slices.getD si default).exclCore = #[] := by
              have hdec : Online.decodeK4RawBundle (rawBuns[bi]'hbiR) = some (nkBuns.getD bi default) := by
                have := hBget bi hbiR
                simpa [Array.getD, hbi'] using this
              intro si hsi hne102
              exact decodeK4RawBundle_excl_non102 hdec hne102 si hsi
            obtain ⟨hSlSz, hSlAll⟩ :=
              nk_checkK4OnlineBundleBool_sound hK2 hcache htamp hFMap hPMap hBMap hbiG hbiExcl hbiOk
            have hbunEq : (nkBuns.map toKBRawBundle).getD bi default = toKBRawBundle (nkBuns.getD bi default) := by
              simp [Array.getD, hbi']
            have hpotEq : (nkPotArrs.map (fun ps => ps.map toKBPotSlice)).getD bi default =
                (nkPotArrs.getD bi default).map toKBPotSlice := by
              simp [Array.getD, hbiP]
            dsimp only
            rw [hbunEq, hpotEq]
            refine ⟨by simp only [toKBRawBundle, Array.size_map]; exact hSlSz, fun si hsi => ?_⟩
            have hsi' : si < (nkBuns.getD bi default).slices.size := by simpa [toKBRawBundle] using hsi
            have hslEq : (toKBRawBundle (nkBuns.getD bi default)).slices.getD si default =
                toKBRawSlice ((nkBuns.getD bi default).slices.getD si default) := by
              set bun0 := nkBuns.getD bi default
              dsimp only [toKBRawBundle]
              rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
                Array.getElem?_map, Array.getElem?_eq_getElem hsi']; rfl
            rw [hslEq]
            exact hSlAll si hsi'

/-- **Top-Level `CompactStream.Payload`-Parameterized Native Shard Soundness Theorem**:
parameterized strictly over abstract `CompactStream.Payload` arrays (never unfolds
concrete Base85 payloads in proof terms). -/
theorem nk_checkK4OnlineShardPayloads_sound
    (hK2 : VoronoiK2FastSound)
    (bunPayloads potPayloads : Array Payload) (hintPayload : Payload)
    (hok : (match bunPayloads.mapM Payload.decode, potPayloads.mapM Payload.decode, hintPayload.decode with
      | some rawBuns, some rawPots, some hintArr =>
        Online.checkK4OnlineShard rawBuns rawPots hintArr
      | _, _, _ => false) = true)
    (hGuards : checkShardNativeGuardsPayloads bunPayloads = true) :
    bunPayloads.size = potPayloads.size ∧
    ∃ rawBuns rawPots hintArr hints buns potArrs kbCache,
      bunPayloads.mapM Payload.decode = some rawBuns ∧
      potPayloads.mapM Payload.decode = some rawPots ∧
      hintPayload.decode = some hintArr ∧
      decodeK2HintTable hintArr = some hints ∧
      rawBuns.mapM decodeK4RawBundle = some buns ∧
      rawPots.mapM DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4Pot = some potArrs ∧
      K2CacheVerified (nkK2Evaluator hK2) kbCache ∧
      buns.size = bunPayloads.size ∧
      potArrs.size = potPayloads.size ∧
      ∀ bi < buns.size,
        let bun := buns.getD bi default
        let pots := potArrs.getD bi default
        bun.slices.size = pots.size ∧
        ∀ si < bun.slices.size,
          let sl := bun.slices.getD si default
          ∃ (env : SliceEnv) (entries : List Fc6PortEntry)
            (cert : K4SliceCert) (S : K4AutomatonSchema),
            SliceEnvWF (nkK2Evaluator hK2) env ∧
            checkK4Slice cert = true ∧
            K4OnlineTransitionComplete cert S env entries ∧
            Nonempty (CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds) ∧
            (∀ box : DomainBox,
              checkK4SliceMatchesBox cert box =
                checkRawSliceMatchesBox bun sl box none) ∧
            cert.BFull = sl.B + (if bun.kind == 103 then 1 else 0) ∧
            cert.B = sl.B ∧ cert.K = sl.K ∧ cert.d = sl.d ∧ cert.e1 = sl.e1 ∧
            cert.a = sl.a ∧ cert.e2 = sl.e2 ∧ cert.fLo = sl.fLo ∧ cert.fHi = sl.fHi ∧
            cert.sMin = sl.sMin ∧ cert.exactS = (sl.exactS == 1) ∧
            cert.allowS1 = (sl.allowS1 == 1) ∧ cert.maxC2 = (sl.maxC2 == 1) ∧
            cert.gThrPrice = sl.gThrPrice ∧ cert.nTarget = bun.nTarget ∧
            cert.exclCoreTuples = decodeExclCoreTuples sl.d sl.exclCore := by
  cases hRB : bunPayloads.mapM Payload.decode with
  | none => rw [hRB] at hok; cases hok
  | some rawBuns =>
    cases hRP : potPayloads.mapM Payload.decode with
    | none => rw [hRB, hRP] at hok; cases hok
    | some rawPots =>
      cases hHA : hintPayload.decode with
      | none => rw [hRB, hRP, hHA] at hok; cases hok
      | some hintArr =>
        rw [hRB, hRP, hHA] at hok; dsimp only at hok
        unfold checkShardNativeGuardsPayloads at hGuards
        rw [hRB] at hGuards
        obtain ⟨hRBsz, _⟩ := array_mapM_option_ok hRB
        obtain ⟨hRPsz, _⟩ := array_mapM_option_ok hRP
        obtain ⟨hszEq, hints, buns, potArrs, kbCache, hH, hB, hP, hcache, hBsz, hPsz, hAll⟩ :=
          nk_checkK4OnlineShard_sound hK2 rawBuns rawPots hintArr hok hGuards
        exact ⟨by omega, rawBuns, rawPots, hintArr, hints, buns, potArrs, kbCache,
          rfl, rfl, rfl, hH, hB, hP, hcache, by omega, by omega, hAll⟩

/-! ## Section 6: Per-Bundle Extraction Interface (No Payload Unfolding) -/

/-- Exact shard-verification contract matching every `FlowDuality/Part00..19`
shard's `checkShard` (`Online.checkK4OnlineShard`) together with the lightweight
computable side-guard check `checkShardNativeGuardsPayloads`. -/
structure FlowShardVerified (bundlePayloads potPayloads : Array Payload)
    (hintPayload : Payload) : Prop where
  shardOk :
    (match bundlePayloads.mapM Payload.decode, potPayloads.mapM Payload.decode, hintPayload.decode with
     | some rawBuns, some rawPots, some hintArr =>
       Online.checkK4OnlineShard rawBuns rawPots hintArr
     | _, _, _ => false) = true
  guardsOk : checkShardNativeGuardsPayloads bundlePayloads = true

/-- Per-bundle extraction lemma (avoids unfolding irreducible payload literals):
given any `FlowShardVerified` shard (e.g. `Part00.checked` + `guardsOk`),
any index `i < bundlePayloads.size`, and shallow array-slot equalities
`heqB: bundlePayloads[i] = bPay` and `heqP: potPayloads[i] = pPay` (proved by `rfl`
on `#[...]` without ever unfolding irreducible Base85 `Payload` literals!), extracts
the exact `checkK4OnlineBundlePayload_sound` conclusion for `(bPay, pPay)`. -/
theorem extract_flow_bundle_sound
    (hK2 : VoronoiK2FastSound)
    {bundlePayloads potPayloads : Array Payload} {hintPayload : Payload}
    (hShard : FlowShardVerified bundlePayloads potPayloads hintPayload)
    (i : Nat) (hiB : i < bundlePayloads.size) (hiP : i < potPayloads.size)
    {bPay pPay : Payload}
    (heqB : bundlePayloads[i] = bPay) (heqP : potPayloads[i] = pPay) :
    ∃ rawBun rawPot bun pots,
      bPay.decode = some rawBun ∧
      pPay.decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4Pot rawPot = some pots ∧
      bun.slices.size = pots.size ∧
      ∀ si < bun.slices.size,
        let sl := bun.slices.getD si default
        ∃ (env : SliceEnv) (entries : List Fc6PortEntry)
          (cert : K4SliceCert) (S : K4AutomatonSchema),
          SliceEnvWF (nkK2Evaluator hK2) env ∧
          checkK4Slice cert = true ∧
          K4OnlineTransitionComplete cert S env entries ∧
          Nonempty (CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds) ∧
          (∀ box : DomainBox,
            checkK4SliceMatchesBox cert box =
              checkRawSliceMatchesBox bun sl box none) ∧
          cert.BFull = sl.B + (if bun.kind == 103 then 1 else 0) ∧
          cert.B = sl.B ∧ cert.K = sl.K ∧ cert.d = sl.d ∧ cert.e1 = sl.e1 ∧
          cert.a = sl.a ∧ cert.e2 = sl.e2 ∧ cert.fLo = sl.fLo ∧ cert.fHi = sl.fHi ∧
          cert.sMin = sl.sMin ∧ cert.exactS = (sl.exactS == 1) ∧
          cert.allowS1 = (sl.allowS1 == 1) ∧ cert.maxC2 = (sl.maxC2 == 1) ∧
          cert.gThrPrice = sl.gThrPrice ∧ cert.nTarget = bun.nTarget ∧
          cert.exclCoreTuples = decodeExclCoreTuples sl.d sl.exclCore := by
  obtain ⟨hsz, rawBuns, rawPots, _, _, buns, potArrs, _,
    hRB, hRP, _, _, hB, hP, _, hBsz, hPsz, hAll⟩ :=
    nk_checkK4OnlineShardPayloads_sound hK2 bundlePayloads potPayloads hintPayload
      hShard.shardOk hShard.guardsOk
  obtain ⟨hRBsz, hRBget⟩ := array_mapM_option_ok hRB
  obtain ⟨hRPsz, hRPget⟩ := array_mapM_option_ok hRP
  obtain ⟨hBsz', hBget⟩ := array_mapM_option_ok hB
  obtain ⟨hPsz', hPget⟩ := array_mapM_option_ok hP
  have hiRB : i < rawBuns.size := hRBsz ▸ hiB
  have hiRP : i < rawPots.size := hRPsz ▸ hiP
  have hiBun : i < buns.size := hBsz' ▸ hiRB
  have hiPot : i < potArrs.size := hPsz' ▸ hiRP
  have hdecB : bPay.decode = some (rawBuns[i]'hiRB) := by
    rw [← heqB]; exact hRBget i hiB
  have hdecP : pPay.decode = some (rawPots[i]'hiRP) := by
    rw [← heqP]; exact hRPget i hiP
  have hbunD : decodeK4RawBundle (rawBuns[i]'hiRB) = some (buns.getD i default) := by
    have := hBget i hiRB; simpa [Array.getD, hiBun] using this
  have hpotD : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4Pot (rawPots[i]'hiRP) = some (potArrs.getD i default) := by
    have := hPget i hiRP; simpa [Array.getD, hiPot] using this
  obtain ⟨hSlSz, hSlAll⟩ := hAll i hiBun
  exact ⟨rawBuns[i]'hiRB, rawPots[i]'hiRP, buns.getD i default, potArrs.getD i default,
    hdecB, hdecP, hbunD, hpotD, hSlSz, hSlAll⟩

end DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
