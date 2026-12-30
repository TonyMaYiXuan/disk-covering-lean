module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
public import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
import Mathlib.Tactic

@[expose] public section

/-!
Direct kernel-proved parity theorem bridging `Bridges.NativeFlowDuality.FlowShardVerified`
(i.e. `NativeKernel.VoronoiK4.Online.checkK4OnlineShard` + `checkShardNativeGuardsPayloads`)
directly to `Bridges.FlowDualityOnline.checkK4OnlineShardPayloads (nkK2Evaluator hK2) ... = true`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity

open DiskCovering.Exact.Certificate.CompactStream
open DiskCovering.N30.Lower.NativeKernel
open DiskCovering.N30.Lower.NativeKernel.VoronoiK4
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert K4CondB K4CondC K4IntCoreRow
  K4TransEdge K4FactoredC6Cert matGet checkK4PsiBlock)

/-! ## Section 1: `LawfulBEq`, `mergeSort_map_eq`, Hash-Independent `FastSetRel` & Loop Toolkit -/

scoped instance : LawfulBEq Online.VKey where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp [BEq.beq, Online.instBEqVKey.beq] at h
    simp [h]
  rfl {a} := by
    cases a
    simp [BEq.beq, Online.instBEqVKey.beq]

scoped instance : LawfulBEq Online.EAtom where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp [BEq.beq, Online.instBEqEAtom.beq] at h
    · exact congrArg _ h
    · exact congrArg _ h
    · exact congrArg _ (eq_of_beq (α := Online.VKey) h)
  rfl {a} := by
    cases a <;> simp [BEq.beq, Online.instBEqEAtom.beq]
    exact beq_self_eq_true (α := Online.VKey) _

scoped instance : LawfulBEq Online.EKey where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp only [BEq.beq, Online.instBEqEKey.beq, Bool.and_eq_true] at h
    rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
    simp [of_decide_eq_true h0,
      eq_of_beq (α := Option Online.EAtom) h1,
      eq_of_beq (α := Option Online.EAtom) h2,
      eq_of_beq (α := Option Online.EAtom) h3,
      eq_of_beq (α := Option Online.EAtom) h4,
      eq_of_beq (α := Option Online.EAtom) h5]
  rfl {a} := by
    cases a
    simp only [BEq.beq, Online.instBEqEKey.beq, Bool.and_eq_true]
    exact ⟨decide_eq_true trivial,
      beq_self_eq_true (α := Option Online.EAtom) _,
      beq_self_eq_true (α := Option Online.EAtom) _,
      beq_self_eq_true (α := Option Online.EAtom) _,
      beq_self_eq_true (α := Option Online.EAtom) _,
      beq_self_eq_true (α := Option Online.EAtom) _⟩

scoped instance : LawfulBEq Online.FCorner where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp only [BEq.beq, Online.instBEqFCorner.beq, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2, h3⟩
    simp [eq_of_beq (α := Online.VKey) h1,
      eq_of_beq (α := Option Online.EKey) h2,
      of_decide_eq_true h3]
  rfl {a} := by
    cases a
    simp only [BEq.beq, Online.instBEqFCorner.beq, Bool.and_eq_true]
    exact ⟨beq_self_eq_true (α := Online.VKey) _,
      beq_self_eq_true (α := Option Online.EKey) _,
      decide_eq_true trivial⟩

scoped instance : LawfulBEq Online.FKey where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp only [BEq.beq, Online.instBEqFKey.beq, Bool.and_eq_true] at h
    rcases h with ⟨h0, h1, h2, h3⟩
    simp [of_decide_eq_true h0,
      eq_of_beq (α := Online.FCorner) h1,
      eq_of_beq (α := Online.FCorner) h2,
      eq_of_beq (α := Online.FCorner) h3]
  rfl {a} := by
    cases a
    simp only [BEq.beq, Online.instBEqFKey.beq, Bool.and_eq_true]
    exact ⟨decide_eq_true trivial,
      beq_self_eq_true (α := Online.FCorner) _,
      beq_self_eq_true (α := Online.FCorner) _,
      beq_self_eq_true (α := Online.FCorner) _⟩

scoped instance : LawfulBEq Online.BBase where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp only [BEq.beq, Online.instBEqBBase.beq, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2, h3, h4, h5⟩
    simp [eq_of_beq (α := Online.VKey) h1,
      eq_of_beq (α := Online.VKey) h2,
      eq_of_beq (α := Online.EKey) h3,
      of_decide_eq_true h4,
      of_decide_eq_true h5]
  rfl {a} := by
    cases a
    simp only [BEq.beq, Online.instBEqBBase.beq, Bool.and_eq_true]
    exact ⟨beq_self_eq_true (α := Online.VKey) _,
      beq_self_eq_true (α := Online.VKey) _,
      beq_self_eq_true (α := Online.EKey) _,
      decide_eq_true trivial,
      decide_eq_true trivial⟩

scoped instance : LawfulBEq Online.BSpec where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp only [BEq.beq, Online.instBEqBSpec.beq, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2, h3, h4⟩
    simp [eq_of_beq (α := Online.BBase) h1,
      of_decide_eq_true h2,
      of_decide_eq_true h3,
      of_decide_eq_true h4]
  rfl {a} := by
    cases a
    simp only [BEq.beq, Online.instBEqBSpec.beq, Bool.and_eq_true]
    exact ⟨beq_self_eq_true (α := Online.BBase) _,
      decide_eq_true trivial, decide_eq_true trivial, decide_eq_true trivial⟩

scoped instance : LawfulBEq Online.DPState where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp [BEq.beq, Online.instBEqDPState.beq] at h
    simp [h]
  rfl {a} := by
    cases a
    simp [BEq.beq, Online.instBEqDPState.beq]

scoped instance : LawfulBEq Online.K2FaceKey where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp [BEq.beq, Online.instBEqK2FaceKey.beq] at h
    simp [h]
  rfl {a} := by
    cases a
    simp [BEq.beq, Online.instBEqK2FaceKey.beq]

scoped instance : LawfulBEq Online.K2PadKey where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp [BEq.beq, Online.instBEqK2PadKey.beq] at h
    simp [h]
  rfl {a} := by
    cases a
    simp [BEq.beq, Online.instBEqK2PadKey.beq]

scoped instance : LawfulBEq Online.K2BndKey where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp [BEq.beq, Online.instBEqK2BndKey.beq] at h
    simp [h]
  rfl {a} := by
    cases a
    simp [BEq.beq, Online.instBEqK2BndKey.beq]

theorem toKBQBKey_inj : Function.Injective toKBQBKey := by
  rintro ⟨s1, t1, g1⟩ ⟨s2, t2, g2⟩ h
  simp only [toKBQBKey, Prod.mk.injEq] at h
  exact Prod.ext (toKBDPState_inj h.1) (Prod.ext (toKBVKey_inj h.2.1) h.2.2)

theorem beq_of_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (a b : α) : (f a == f b) = (a == b) := by
  rw [Bool.eq_iff_iff]; simp [hf.eq_iff]

private theorem nextPow2Aux_parity (fuel target cur : Nat) :
    Online.nextPow2Aux fuel target cur = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.nextPow2Aux fuel target cur := by
  induction fuel generalizing cur with
  | zero => rfl
  | succ f ih =>
    unfold Online.nextPow2Aux DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.nextPow2Aux
    split_ifs <;> simp [ih]

private theorem nextPow2_parity (target : Nat) :
    Online.nextPow2 target = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.nextPow2 target := by
  unfold Online.nextPow2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.nextPow2
  exact nextPow2Aux_parity 64 _ 8

theorem array_getD_set!_self' {α : Type} (a : Array α) {i : Nat} (hi : i < a.size) (v d : α) :
    (a.set! i v).getD i d = v := by
  have hi' : i < (a.set! i v).size := by simp [hi]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
  simp [Array.set!_eq_setIfInBounds]

theorem array_getD_set!_ne' {α : Type} (a : Array α) {i j : Nat} (hne : j ≠ i) (v d : α) :
    (a.set! i v).getD j d = a.getD j d := by
  by_cases hj : j < a.size
  · have hj' : j < (a.set! i v).size := by simp [hj]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj', Option.getD_some,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds]
    simp [Ne.symm hne]
    exact hj
  · have hj' : ¬ j < (a.set! i v).size := by simp [hj]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hj'),
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hj)]

theorem array_set!_map {α β : Type} (f : α → β) (a : Array α) (i : Nat) (v : α) :
    (a.map f).set! i (f v) = (a.set! i v).map f := by
  simp only [Array.set!_eq_setIfInBounds]
  apply Array.ext
  · simp
  · intro j hj1 hj2
    have hj : j < a.size := by simpa using hj1
    by_cases hji : i = j
    · subst hji; simp
    · simp [hji, hj]

/-! ### `mergeSort_map_eq` (via pure `Init.Data.Array.Sort`) -/

theorem mergeSort_map_eq {α β : Type} (f : α → β)
    (lt1 : α → α → Bool) (lt2 : β → β → Bool)
    (hlt : ∀ x y, lt2 (f x) (f y) = lt1 x y)
    (as : Array α) :
    (as.mergeSort lt1).map f = (as.map f).mergeSort lt2 := by
  apply Array.toList_inj.mp
  rw [Array.toList_map, Array.toList_mergeSort, Array.toList_mergeSort, Array.toList_map]
  exact List.map_mergeSort (fun a _ b _ => (hlt a b).symm)

theorem array_mergeSort_size {α : Type} (as : Array α) (lt : α → α → Bool) :
    (as.mergeSort lt).size = as.size :=
  Array.size_mergeSort

private theorem except_bind_pure_eq' {α β : Type} (m : Except String α)
    (f : α → Except String β) :
    ((m >>= pure) >>= f) = (m >>= f) := by
  cases m <;> rfl

/-! ### Hash-Independent Open-Addressing `FastSet` Membership & `FastSetRel` -/

def HasKey {K : Type} (keys : Array (Option K)) (k : K) : Prop :=
  ∃ i < keys.size, keys.getD i none = some k

def UniqueKeys {K : Type} (keys : Array (Option K)) : Prop :=
  ∀ i j, i < keys.size → j < keys.size → ∀ k,
    keys.getD i none = some k → keys.getD j none = some k → i = j

def NoGap {K : Type} [Hashable K] (keys : Array (Option K)) (mask : Nat) : Prop :=
  ∀ i < keys.size, ∀ k, keys.getD i none = some k →
    ∃ d < keys.size, (((hash k).toNat &&& mask) + d) % keys.size = i ∧
      ∀ e < d, keys.getD ((((hash k).toNat &&& mask) + e) % keys.size) none ≠ none

private theorem probeSlotAux_chain {K : Type} [BEq K] [LawfulBEq K]
    (keys : Array (Option K)) (p : Nat) (_hsz : keys.size = 2 ^ p) (k : K) :
    ∀ (d fuel slot : Nat), d < fuel → slot < 2 ^ p →
      (keys.getD ((slot + d) % 2 ^ p) none = none ∨ keys.getD ((slot + d) % 2 ^ p) none = some k) →
      (∀ e < d, keys.getD ((slot + e) % 2 ^ p) none ≠ none ∧
        keys.getD ((slot + e) % 2 ^ p) none ≠ some k) →
      probeSlotAux keys (2 ^ p - 1) k fuel slot = (slot + d) % 2 ^ p := by
  intro d
  induction d with
  | zero =>
    intro fuel slot hlt hslot hend _
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hslot] at hend ⊢
      rw [probeSlotAux]
      rcases hend with hnone | hsome
      · rw [hnone]
      · rw [hsome]; simp
  | succ d' ih =>
    intro fuel slot hlt hslot hend hmid
    cases fuel with
    | zero => omega
    | succ f =>
      have h0 := hmid 0 (by omega)
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hslot] at h0
      rw [probeSlotAux]
      cases hcur : keys.getD slot none with
      | none => exact absurd hcur h0.1
      | some k' =>
        have hne : k' ≠ k := fun heq => h0.2 (by rw [hcur, heq])
        have hbeq : (k' == k) = false := beq_false_of_ne hne
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hpos : 0 < 2 ^ p := Nat.pow_pos (by omega)
        have hnext : (slot + 1) &&& (2 ^ p - 1) = (slot + 1) % 2 ^ p := by
          simp [Nat.and_two_pow_sub_one_eq_mod]
        rw [hnext]
        have hmodEq : ∀ t, ((slot + 1) % 2 ^ p + t) % 2 ^ p = (slot + (t + 1)) % 2 ^ p := by
          intro t; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show slot + 1 + t = slot + (t + 1) by omega]
        have hstep := ih f ((slot + 1) % 2 ^ p) (by omega) (Nat.mod_lt _ hpos)
          (by rwa [hmodEq])
          (fun e he => by rw [hmodEq]; exact hmid (e + 1) (by omega))
        rwa [hmodEq] at hstep

private theorem probeSlotAux_nogap_hit {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    (keys : Array (Option K)) (p : Nat) (hsz : keys.size = 2 ^ p)
    (hng : NoGap keys (2 ^ p - 1)) (huniq : UniqueKeys keys)
    (k : K) (i : Nat) (hi : i < keys.size) (hki : keys.getD i none = some k) :
    probeSlotAux keys (2 ^ p - 1) k keys.size ((hash k).toNat &&& (2 ^ p - 1)) = i := by
  obtain ⟨d, hdLt, hdEq, hdNoNone⟩ := hng i hi k hki
  have hpos : 0 < 2 ^ p := Nat.pow_pos (by omega)
  have hslotLt : ((hash k).toNat &&& (2 ^ p - 1)) < 2 ^ p := by
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ hpos
  rw [hsz] at hdLt hdEq hdNoNone ⊢
  generalize hs0 : ((hash k).toNat &&& (2 ^ p - 1)) = slot0 at hslotLt ⊢
  have hdEq' : (slot0 + d) % 2 ^ p = i := by rw [← hs0]; exact hdEq
  have hdNN' : ∀ e < d, keys.getD ((slot0 + e) % 2 ^ p) none ≠ none := by intro e he; rw [← hs0]; exact hdNoNone e he
  rw [← hdEq']
  exact probeSlotAux_chain keys p hsz k d (2 ^ p) slot0 hdLt hslotLt (Or.inr (by rwa [hdEq']))
    (fun e he => ⟨hdNN' e he, fun hsome => by
      have heq := huniq _ i (by rw [hsz]; exact Nat.mod_lt _ hpos) hi k hsome hki
      have hmod : (slot0 + e) % 2 ^ p = (slot0 + d) % 2 ^ p := heq.trans hdEq'.symm
      have hde : (slot0 + e) % 2 ^ p = if slot0 + e < 2 ^ p then slot0 + e else slot0 + e - 2 ^ p := by
        split_ifs with h1
        · exact Nat.mod_eq_of_lt h1
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hdd : (slot0 + d) % 2 ^ p = if slot0 + d < 2 ^ p then slot0 + d else slot0 + d - 2 ^ p := by
        split_ifs with h1
        · exact Nat.mod_eq_of_lt h1
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      split_ifs at hde hdd <;> omega⟩)

private theorem probeSlotAux_nogap_miss {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    (keys : Array (Option K)) (p : Nat) (hsz : keys.size = 2 ^ p)
    (hspace : occupiedCount keys < keys.size) (k : K) (hmiss : ¬ HasKey keys k) :
    let res := probeSlotAux keys (2 ^ p - 1) k keys.size ((hash k).toNat &&& (2 ^ p - 1))
    res < keys.size ∧ keys.getD res none = none ∧
    ∃ d < keys.size, (((hash k).toNat &&& (2 ^ p - 1)) + d) % keys.size = res ∧
      ∀ e < d, keys.getD ((((hash k).toNat &&& (2 ^ p - 1)) + e) % keys.size) none ≠ none := by
  have hpos : 0 < 2 ^ p := Nat.pow_pos (by omega)
  let slot0 := (hash k).toNat &&& (2 ^ p - 1)
  have hslotLt : slot0 < 2 ^ p := by
    dsimp only [slot0]; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ hpos
  have hexNone : ∃ d < 2 ^ p, keys.getD ((slot0 + d) % 2 ^ p) none = none := by
    by_contra hall; push Not at hall
    have hocc : occupiedCount keys = keys.size := by
      unfold occupiedCount
      have hmem : ∀ j ∈ List.range keys.size, (keys.getD j none).isSome = true := by
        intro j hj
        have hj' : j < 2 ^ p := by rw [← hsz]; exact List.mem_range.mp hj
        let d := (j + 2 ^ p - slot0) % 2 ^ p
        have hdEq : (slot0 + d) % 2 ^ p = j := by
          dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show slot0 + (j + 2 ^ p - slot0) = j + 2 ^ p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj']
        have hne := hall d (Nat.mod_lt _ hpos)
        rw [hdEq] at hne
        cases hg : keys.getD j none <;> simp_all
      rw [List.countP_eq_length.mpr hmem, List.length_range]
    omega
  have hfirst : ∀ (fuel : Nat), (∃ d < fuel, keys.getD ((slot0 + d) % 2 ^ p) none = none) →
      ∃ d < fuel, keys.getD ((slot0 + d) % 2 ^ p) none = none ∧
        ∀ e < d, keys.getD ((slot0 + e) % 2 ^ p) none ≠ none := by
    intro fuel; induction fuel with
    | zero => rintro ⟨_, h, _⟩; cases h
    | succ r ih =>
      rintro ⟨d, hd, hnd⟩
      by_cases hex' : ∃ d' < r, keys.getD ((slot0 + d') % 2 ^ p) none = none
      · obtain ⟨d', hd', h1, h2⟩ := ih hex'
        exact ⟨d', by omega, h1, h2⟩
      · have hdeq : d = r := by
          by_contra hne; exact hex' ⟨d, by omega, hnd⟩
        subst hdeq
        exact ⟨d, by omega, hnd, fun e he h => hex' ⟨e, he, h⟩⟩
  obtain ⟨d, hdLt, hdNone, hdPrev⟩ := hfirst (2 ^ p) hexNone
  have hres : probeSlotAux keys (2 ^ p - 1) k keys.size slot0 = (slot0 + d) % 2 ^ p := by
    rw [hsz]
    exact probeSlotAux_chain keys p hsz k d (2 ^ p) slot0 hdLt hslotLt (Or.inl hdNone)
      (fun e he => ⟨hdPrev e he, fun hsome => hmiss ⟨_, by rw [hsz]; exact Nat.mod_lt _ hpos, hsome⟩⟩)
  exact ⟨by rw [hres, hsz]; exact Nat.mod_lt _ hpos,
    by rw [hres]; exact hdNone, d, by rwa [hsz],
    by rw [hres, hsz],
    fun e he => by rw [hsz]; exact hdPrev e he⟩

private theorem nogap_set_none {K : Type} [Hashable K]
    (keys : Array (Option K)) (p : Nat) (hsz : keys.size = 2 ^ p)
    (hng : NoGap keys (2 ^ p - 1)) (k : K) (res : Nat) (hresLt : res < keys.size)
    (_hresNone : keys.getD res none = none)
    (hchain : ∃ d < keys.size, (((hash k).toNat &&& (2 ^ p - 1)) + d) % keys.size = res ∧
      ∀ e < d, keys.getD ((((hash k).toNat &&& (2 ^ p - 1)) + e) % keys.size) none ≠ none) :
    NoGap (keys.set! res (some k)) (2 ^ p - 1) := by
  intro i hi k' hki
  have hi' : i < keys.size := by simpa using hi
  by_cases hri : i = res
  · subst i
    rw [array_getD_set!_self' keys hresLt] at hki
    cases hki
    obtain ⟨d, hdLt, hdEq, hdPrev⟩ := hchain
    refine ⟨d, by simpa using hdLt, by simpa using hdEq, fun e he => ?_⟩
    have hne : (((hash k).toNat &&& (2 ^ p - 1)) + e) % keys.size ≠ res := by
      intro hEq
      have hslotLt : ((hash k).toNat &&& (2 ^ p - 1)) < keys.size := by
        rw [hsz, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.pow_pos (by omega))
      set s0 := (hash k).toNat &&& (2 ^ p - 1)
      have hmod : (s0 + e) % keys.size = (s0 + d) % keys.size := hEq.trans hdEq.symm
      have hde : (s0 + e) % keys.size = if s0 + e < keys.size then s0 + e else s0 + e - keys.size := by
        split_ifs with h1
        · exact Nat.mod_eq_of_lt h1
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hdd : (s0 + d) % keys.size = if s0 + d < keys.size then s0 + d else s0 + d - keys.size := by
        split_ifs with h1
        · exact Nat.mod_eq_of_lt h1
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      split_ifs at hde hdd <;> omega
    have hszSet : (keys.set! res (some k)).size = keys.size := by simp
    rw [hszSet, array_getD_set!_ne' keys hne]
    exact hdPrev e he
  · rw [array_getD_set!_ne' keys hri] at hki
    obtain ⟨d, hdLt, hdEq, hdPrev⟩ := hng i hi' k' hki
    have hszSet : (keys.set! res (some k)).size = keys.size := by simp
    refine ⟨d, by simpa using hdLt, by simpa using hdEq, fun e he => ?_⟩
    rw [hszSet]
    by_cases hEq : (((hash k').toNat &&& (2 ^ p - 1)) + e) % keys.size = res
    · rw [hEq, array_getD_set!_self' keys hresLt]; simp
    · rw [array_getD_set!_ne' keys hEq]; exact hdPrev e he

private theorem uniqueKeys_set_none {K : Type}
    (keys : Array (Option K)) (k : K) (res : Nat) (hresLt : res < keys.size)
    (huniq : UniqueKeys keys) (hmiss : ¬ HasKey keys k) :
    UniqueKeys (keys.set! res (some k)) := by
  intro i j hi hj x hix hjx
  have hi' : i < keys.size := by simpa using hi
  have hj' : j < keys.size := by simpa using hj
  by_cases hri : i = res <;> by_cases hrj : j = res
  · omega
  · subst hri; rw [array_getD_set!_self' keys hresLt] at hix; cases hix
    rw [array_getD_set!_ne' keys hrj] at hjx
    exact absurd ⟨j, hj', hjx⟩ hmiss
  · subst hrj; rw [array_getD_set!_self' keys hresLt] at hjx; cases hjx
    rw [array_getD_set!_ne' keys hri] at hix
    exact absurd ⟨i, hi', hix⟩ hmiss
  · rw [array_getD_set!_ne' keys hri] at hix
    rw [array_getD_set!_ne' keys hrj] at hjx
    exact huniq i j hi' hj' x hix hjx

private theorem hasKey_set_none {K : Type}
    (keys : Array (Option K)) (k : K) (res : Nat) (hresLt : res < keys.size)
    (hresNone : keys.getD res none = none) (x : K) :
    HasKey (keys.set! res (some k)) x ↔ x = k ∨ HasKey keys x := by
  constructor
  · rintro ⟨i, hi, hix⟩
    have hi' : i < keys.size := by simpa using hi
    by_cases hri : i = res
    · subst hri; rw [array_getD_set!_self' keys hresLt] at hix; cases hix; exact Or.inl rfl
    · rw [array_getD_set!_ne' keys hri] at hix; exact Or.inr ⟨i, hi', hix⟩
  · rintro (rfl | ⟨i, hi, hix⟩)
    · exact ⟨res, by simp [hresLt], array_getD_set!_self' keys hresLt (some x) none⟩
    · have hne : i ≠ res := fun heq => by subst heq; rw [hresNone] at hix; cases hix
      exact ⟨i, by simp [hi], by rw [array_getD_set!_ne' keys hne]; exact hix⟩

private theorem occupiedCount_set_none {K : Type} (keys : Array (Option K))
    {idx : Nat} (hidx : idx < keys.size) (hnone : keys.getD idx none = none) (k : K) :
    occupiedCount (keys.set! idx (some k)) = occupiedCount keys + 1 := by
  unfold occupiedCount
  have hsz : (keys.set! idx (some k)).size = keys.size := by simp
  rw [hsz]
  have hstep : ∀ n (hn : n ≤ keys.size),
      (List.range n).countP (fun i => ((keys.set! idx (some k)).getD i none).isSome) =
      (List.range n).countP (fun i => (keys.getD i none).isSome) + (if idx < n then 1 else 0) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.countP_append, List.countP_append, ih (by omega)]
      by_cases hmi : m = idx
      · subst m
        have hs0 : (keys.set! idx (some k)).getD idx none = some k := array_getD_set!_self' keys hidx (some k) none
        have h1 : idx < idx + 1 := Nat.lt_succ_self idx
        rw [List.countP_cons, List.countP_nil, List.countP_cons, List.countP_nil,
            hs0, hnone, ite_eq_left h1, ite_eq_right (Nat.lt_irrefl idx)]
        simp [Option.isSome_some, Option.isSome_none]
      · simp only [List.countP_cons, List.countP_nil]
        rw [array_getD_set!_ne' keys hmi (some k) none]
        by_cases hlt : idx < m
        · have hlt' : idx < m + 1 := by omega
          rw [ite_eq_left hlt, ite_eq_left hlt']; omega
        · have hlt' : ¬ idx < m + 1 := by omega
          rw [ite_eq_right hlt, ite_eq_right hlt']; omega
  simpa [hidx] using hstep keys.size (Nat.le_refl _)

private theorem occupiedCount_empty {K : Type} (n : Nat) :
    occupiedCount (Array.replicate n (none : Option K)) = 0 := by
  unfold occupiedCount
  rw [Array.size_replicate, List.countP_eq_zero]
  intro i hi
  simp [Array.getD, List.mem_range.mp hi]

private theorem nextPow2Aux_ge_pow2 (fuel target cur : Nat)
    (hcur : ∃ p, cur = 2 ^ p ∧ 3 ≤ p) :
    ∃ p, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.nextPow2Aux fuel target cur = 2 ^ p ∧ 3 ≤ p := by
  induction fuel generalizing cur with
  | zero =>
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.nextPow2Aux
    exact hcur
  | succ r ih =>
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.nextPow2Aux
    by_cases h : target ≤ cur
    · rw [ite_eq_left h]; exact hcur
    · rw [ite_eq_right h]
      obtain ⟨p, hp, h3⟩ := hcur
      exact ih (cur * 2) ⟨p + 1, by rw [hp, Nat.pow_succ], by omega⟩

structure MapTableWF {K : Type} [Hashable K] (keys : Array (Option K)) (mask count : Nat) : Prop where
  pow2 : ∃ p, keys.size = 2 ^ p ∧ mask = 2 ^ p - 1 ∧ 3 ≤ p
  count_eq : count = occupiedCount keys
  has_space : count < keys.size
  nogap : NoGap keys mask
  uniq : UniqueKeys keys

private theorem MapTableWF_insert_eq {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    (keys : Array (Option K)) (mask count : Nat) (h : MapTableWF keys mask count)
    (hcap : count + 1 < keys.size) (k : K) :
    let res := probeSlotAux keys mask k keys.size ((hash k).toNat &&& mask)
    (HasKey keys k → keys.getD res none = some k) ∧
    (¬ HasKey keys k →
      res < keys.size ∧ keys.getD res none = none ∧
      MapTableWF (keys.set! res (some k)) mask (count + 1) ∧
      ∀ x, HasKey (keys.set! res (some k)) x ↔ x = k ∨ HasKey keys x) := by
  obtain ⟨p, hsz, hmask, h3⟩ := h.pow2
  subst hmask
  constructor
  · rintro ⟨i, hi, hki⟩
    rw [probeSlotAux_nogap_hit keys p hsz h.nogap h.uniq k i hi hki]
    exact hki
  · intro hmiss
    obtain ⟨hresLt, hresNone, hchain⟩ := probeSlotAux_nogap_miss keys p hsz
      (h.count_eq ▸ h.has_space) k hmiss
    refine ⟨hresLt, hresNone, ?_, hasKey_set_none keys k _ hresLt hresNone⟩
    exact {
      pow2 := ⟨p, by simp [hsz], rfl, h3⟩
      count_eq := by rw [occupiedCount_set_none keys hresLt hresNone, ← h.count_eq]
      has_space := by simpa using hcap
      nogap := nogap_set_none keys p hsz h.nogap k _ hresLt hresNone hchain
      uniq := uniqueKeys_set_none keys k _ hresLt h.uniq hmiss
    }

private theorem probeSlotAux_parity {K : Type} [BEq K]
    (keys : Array (Option K)) (mask : Nat) (k : K) (fuel slot : Nat) :
    Online.probeSlotAux keys mask k fuel slot =
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.probeSlotAux keys mask k fuel slot := by
  induction fuel generalizing slot with
  | zero => rfl
  | succ r ih =>
    unfold Online.probeSlotAux DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.probeSlotAux
    cases keys.getD slot none with
    | none => rfl
    | some k' =>
      by_cases h : (k' == k) = true
      · simp [h]
      · simp [Bool.eq_false_iff.mpr h, ih]

private theorem rehash_go_wf {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    (src : Array (Option K)) (vals : Array Int) (i : Nat)
    (acc : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap K) (hacc : MapTableWF acc.keys acc.mask acc.count)
    (hrem : acc.count + (List.range' i (src.size - i)).countP (fun j => (src.getD j none).isSome) < acc.keys.size) :
    let out := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.rehash.go ⟨src, vals, 0, 0⟩ i acc
    MapTableWF out.keys out.mask out.count ∧
    out.keys.size = acc.keys.size ∧
    out.mask = acc.mask ∧
    ∀ x, HasKey out.keys x ↔ HasKey acc.keys x ∨ ∃ j, i ≤ j ∧ j < src.size ∧ src.getD j none = some x := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.rehash.go
  by_cases hlt : i < src.size
  · simp only [hlt, ↓reduceDIte]
    have hsplit : (List.range' i (src.size - i)) = i :: List.range' (i + 1) (src.size - (i + 1)) := by
      have : src.size - i = (src.size - (i + 1)) + 1 := by omega
      rw [this]; rfl
    have hgi : src[i]'hlt = src.getD i none := by simp [Array.getD, hlt]
    rw [hgi]
    cases hs : src.getD i none with
    | none =>
      rw [hsplit, List.countP_cons, hs] at hrem
      dsimp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hrem
      obtain ⟨h1, h2, h3, h4⟩ := rehash_go_wf src vals (i + 1) acc hacc hrem
      refine ⟨h1, h2, h3, fun x => ?_⟩
      rw [h4]
      constructor
      · rintro (ha | ⟨j, hj1, hj2, hjx⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨j, by omega, hj2, hjx⟩
      · rintro (ha | ⟨j, hj1, hj2, hjx⟩)
        · exact Or.inl ha
        · by_cases hji : j = i
          · subst hji; rw [hs] at hjx; cases hjx
          · exact Or.inr ⟨j, by omega, hj2, hjx⟩
    | some k =>
      rw [hsplit, List.countP_cons, hs] at hrem
      have hrem' : acc.count + (List.range' (i + 1) (src.size - (i + 1))).countP (fun j => (src.getD j none).isSome) + 1 < acc.keys.size := by
        have h' : acc.count + (1 + (List.range' (i + 1) (src.size - (i + 1))).countP (fun j => (src.getD j none).isSome)) < acc.keys.size := by
          simpa [Nat.add_comm] using hrem
        omega
      have hcap : acc.count + 1 < acc.keys.size := by omega
      have hins := MapTableWF_insert_eq acc.keys acc.mask acc.count hacc hcap k
      have hacc' : MapTableWF (acc.insertRaw k (vals.getD i 0)).keys
          (acc.insertRaw k (vals.getD i 0)).mask (acc.insertRaw k (vals.getD i 0)).count ∧
          (acc.insertRaw k (vals.getD i 0)).count ≤ acc.count + 1 ∧
          (acc.insertRaw k (vals.getD i 0)).keys.size = acc.keys.size ∧
          (acc.insertRaw k (vals.getD i 0)).mask = acc.mask ∧
          ∀ x, HasKey (acc.insertRaw k (vals.getD i 0)).keys x ↔ x = k ∨ HasKey acc.keys x := by
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.insertRaw
        dsimp only
        by_cases hk : HasKey acc.keys k
        · have hsome := hins.1 hk
          rw [hsome]
          exact ⟨hacc, Nat.le_succ _, rfl, rfl, fun x => ⟨Or.inr, fun h => h.elim (fun he => he ▸ hk) id⟩⟩
        · obtain ⟨_, hnone, hwf', hiff⟩ := hins.2 hk
          rw [hnone]
          exact ⟨hwf', Nat.le_refl _, by simp, rfl, hiff⟩
      obtain ⟨h1, h2, h3, h4⟩ := rehash_go_wf src vals (i + 1) (acc.insertRaw k (vals.getD i 0)) hacc'.1
        (by rw [hacc'.2.2.1]; have := hacc'.2.1; omega)
      refine ⟨h1, h2.trans hacc'.2.2.1, h3.trans hacc'.2.2.2.1, fun x => ?_⟩
      rw [h4, hacc'.2.2.2.2]
      constructor
      · rintro ((rfl | ha) | ⟨j, hj1, hj2, hjx⟩)
        · exact Or.inr ⟨i, Nat.le_refl _, hlt, hs⟩
        · exact Or.inl ha
        · exact Or.inr ⟨j, by omega, hj2, hjx⟩
      · rintro (ha | ⟨j, hj1, hj2, hjx⟩)
        · exact Or.inl (Or.inr ha)
        · by_cases hji : j = i
          · subst hji; rw [hs] at hjx; cases hjx; exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨j, by omega, hj2, hjx⟩
  · simp only [hlt, ↓reduceDIte]
    exact ⟨hacc, trivial, trivial, fun x => ⟨Or.inl, fun h => h.elim id (fun ⟨_, _, hj2, _⟩ => absurd hj2 (by omega))⟩⟩
termination_by src.size - i

private theorem rehash_wf {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    (m : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap K) (h : MapTableWF m.keys m.mask m.count) :
    let out := m.rehash (m.keys.size * 2)
    MapTableWF out.keys out.mask out.count ∧
    out.keys.size = m.keys.size * 2 ∧
    ∀ x, HasKey out.keys x ↔ HasKey m.keys x := by
  obtain ⟨p, hsz, _, h3⟩ := h.pow2
  have hinit : MapTableWF (Array.replicate (m.keys.size * 2) (none : Option K)) (m.keys.size * 2 - 1) 0 := {
    pow2 := ⟨p + 1, by simp [hsz, Nat.pow_succ], by simp [hsz, Nat.pow_succ], by omega⟩
    count_eq := by rw [occupiedCount_empty]
    has_space := by simp; have := Nat.pow_pos (a := 2) (n := p) (by omega); omega
    nogap := fun i hi k hki => by
      have hi' : i < m.keys.size * 2 := by simpa using hi
      simp [Array.getD, hi'] at hki
    uniq := fun i j hi hj k hki _ => by
      have hi' : i < m.keys.size * 2 := by simpa using hi
      simp [Array.getD, hi'] at hki
  }
  have hcpEq : (List.range' 0 (m.keys.size - 0)).countP (fun j => (m.keys.getD j none).isSome) = m.count := by
    rw [h.count_eq]; unfold occupiedCount; simp [List.range'_eq_map_range]
  have hgo := rehash_go_wf m.keys m.vals 0
    { keys := Array.replicate (m.keys.size * 2) none, vals := Array.replicate (m.keys.size * 2) 0,
      mask := m.keys.size * 2 - 1, count := 0 } hinit
    (by
      change 0 + (List.range' 0 (m.keys.size - 0)).countP (fun j => (m.keys.getD j none).isSome) <
        (Array.replicate (m.keys.size * 2) (none : Option K)).size
      rw [Nat.zero_add, hcpEq, Array.size_replicate]; have := h.has_space; omega)
  have hgoEq : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.rehash.go ⟨m.keys, m.vals, 0, 0⟩ 0
      { keys := Array.replicate (m.keys.size * 2) none, vals := Array.replicate (m.keys.size * 2) 0,
        mask := m.keys.size * 2 - 1, count := 0 } = m.rehash (m.keys.size * 2) := by
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.rehash
    have aux : ∀ (d i : Nat) (acc : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap K), m.keys.size - i = d →
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.rehash.go ⟨m.keys, m.vals, 0, 0⟩ i acc =
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.rehash.go m i acc := by
      intro d; induction d with
      | zero =>
        intro i acc hd
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.rehash.go
        have hn : ¬ i < m.keys.size := by omega
        simp [hn]
      | succ d' ih =>
        intro i acc hd
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.rehash.go
        have hlt : i < m.keys.size := by omega
        simp only [hlt, ↓reduceDIte]
        cases m.keys[i] <;> exact ih (i + 1) _ (by omega)
    exact aux m.keys.size 0 _ (by omega)
  rw [hgoEq] at hgo
  refine ⟨hgo.1, by simpa using hgo.2.1, fun x => ?_⟩
  rw [hgo.2.2.2]
  constructor
  · rintro (⟨i, hi, hki⟩ | ⟨j, _, hj, hjx⟩)
    · have hi' : i < m.keys.size * 2 := by simpa using hi
      simp [Array.getD, hi'] at hki
    · exact ⟨j, hj, hjx⟩
  · rintro ⟨j, hj, hjx⟩; exact Or.inr ⟨j, Nat.zero_le _, hj, hjx⟩

private theorem nk_rehash_go_eq {K : Type} [BEq K] [Hashable K]
    (m : Online.FastMap K) (i : Nat) (acc : Online.FastMap K) :
    nkFastMapToKB (Online.FastMap.rehash.go m i acc) =
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.rehash.go (nkFastMapToKB m) i (nkFastMapToKB acc) := by
  unfold Online.FastMap.rehash.go DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.rehash.go
  by_cases hlt : i < m.keys.size
  · have hlt' : i < (nkFastMapToKB m).keys.size := hlt
    simp only [hlt, hlt', ↓reduceDIte]
    change nkFastMapToKB (match m.keys[i] with | none => _ | some k => _) =
      match m.keys[i] with | none => _ | some k => _
    cases m.keys[i] with
    | none => exact nk_rehash_go_eq m (i + 1) acc
    | some k =>
      rw [nk_rehash_go_eq m (i + 1)]
      congr 1
      unfold nkFastMapToKB Online.FastMap.insertRaw DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.insertRaw
      dsimp only; rw [probeSlotAux_parity]; cases acc.keys.getD _ none <;> rfl
  · have hlt' : ¬ i < (nkFastMapToKB m).keys.size := hlt
    simp only [hlt, hlt', ↓reduceDIte]
termination_by m.keys.size - i

private theorem nk_rehash_eq {K : Type} [BEq K] [Hashable K]
    (m : Online.FastMap K) (newCap : Nat) :
    nkFastMapToKB (m.rehash newCap) = (nkFastMapToKB m).rehash newCap :=
  nk_rehash_go_eq m 0 _

structure FastSetWF {K : Type} [Hashable K] (s : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet K) : Prop where
  tbl : MapTableWF s.map.keys s.map.mask s.map.count
  mem_iff : ∀ k, HasKey s.map.keys k ↔ k ∈ s.items.toList

private theorem fastSet_empty_wf {K : Type} [Hashable K] (n : Nat) :
    FastSetWF (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty (K := K) n) := by
  let m := n * 2 + 8
  obtain ⟨p, hp, h3⟩ := nextPow2Aux_ge_pow2 64 (if m < 8 then 8 else m) 8
    ⟨3, rfl, Nat.le_refl 3⟩
  have hnp : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.nextPow2 m = 2 ^ p := by
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.nextPow2; exact hp
  exact {
    tbl := {
      pow2 := ⟨p, by simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.empty, m, hnp],
        by simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.empty, m, hnp], h3⟩
      count_eq := by simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.empty, occupiedCount_empty]
      has_space := by simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.empty, m, hnp]
      nogap := fun i _ k hki => by
        simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.empty, Array.getD] at hki
      uniq := fun i j _ _ k hki _ => by
        simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.empty, Array.getD] at hki
    }
    mem_iff := fun k => by
      simp only [HasKey, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.empty,
        Array.size_replicate, Array.getD_eq_getD_getElem?]
      constructor
      · rintro ⟨i, hi, hki⟩
        have hi' : i < (Array.replicate (nextPow2 (n * 2 + 8)) (none : Option K)).size := by simpa using hi
        simp [Array.getElem?_eq_getElem hi'] at hki
      · simp
  }

private theorem fastSet_add_wf {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    (s : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet K) (h : FastSetWF s) (k : K) :
    FastSetWF (s.add k) ∧
    (s.add k).items = (if k ∈ s.items.toList then s.items else s.items.push k) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.add
  dsimp only
  have hm : MapTableWF
      (if (s.map.count + 1) * 2 > s.map.keys.size then s.map.rehash (s.map.keys.size * 2) else s.map).keys
      (if (s.map.count + 1) * 2 > s.map.keys.size then s.map.rehash (s.map.keys.size * 2) else s.map).mask
      (if (s.map.count + 1) * 2 > s.map.keys.size then s.map.rehash (s.map.keys.size * 2) else s.map).count ∧
      (if (s.map.count + 1) * 2 > s.map.keys.size then s.map.rehash (s.map.keys.size * 2) else s.map).count + 1 <
      (if (s.map.count + 1) * 2 > s.map.keys.size then s.map.rehash (s.map.keys.size * 2) else s.map).keys.size ∧
      ∀ x, HasKey (if (s.map.count + 1) * 2 > s.map.keys.size then s.map.rehash (s.map.keys.size * 2) else s.map).keys x ↔
        HasKey s.map.keys x := by
    by_cases hrh : (s.map.count + 1) * 2 > s.map.keys.size
    · simp only [hrh, ↓reduceIte]
      have hr := rehash_wf s.map h.tbl
      refine ⟨hr.1, ?_, hr.2.2⟩
      have hcnt : (s.map.rehash (s.map.keys.size * 2)).count ≤ s.map.count := by
        -- count is unchanged since rehash preserves occupied keys and uniqueness
        have : ∀ (k1 : Array (Option K)) (c1 : Nat) (k2 : Array (Option K)) (c2 : Nat),
            UniqueKeys k1 → UniqueKeys k2 → c1 = occupiedCount k1 → c2 = occupiedCount k2 →
            (∀ x, HasKey k2 x ↔ HasKey k1 x) → c2 = c1 := by
          intro k1 c1 k2 c2 hu1 hu2 hc1 hc2 hiff
          subst hc1; subst hc2; unfold occupiedCount
          -- Simple injection via Classical.choose between occupied indices
          have hle : ∀ (a b : Array (Option K)), UniqueKeys a → UniqueKeys b →
              (∀ x, HasKey a x → HasKey b x) →
              (List.range a.size).countP (fun i => (a.getD i none).isSome) ≤
              (List.range b.size).countP (fun i => (b.getD i none).isSome) := by
            intro a b hua hub hsub
            let S1 := (List.range a.size).filter (fun i => (a.getD i none).isSome)
            let S2 := (List.range b.size).filter (fun i => (b.getD i none).isSome)
            rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
            have hnodup1 : S1.Nodup := (List.nodup_range).filter _
            have hmap : ∀ i ∈ S1, ∃ j ∈ S2, ∃ x, a.getD i none = some x ∧ b.getD j none = some x := by
              intro i hi
              obtain ⟨hiR, hiS⟩ := List.mem_filter.mp hi
              have hiLt := List.mem_range.mp hiR
              cases hx : a.getD i none with
              | none => simp [hx] at hiS
              | some x =>
                obtain ⟨j, hjLt, hjx⟩ := hsub x ⟨i, hiLt, hx⟩
                exact ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjLt, by simp [hjx]⟩, x, rfl, hjx⟩
            let f : Nat → Nat := fun i =>
              let := Classical.propDecidable
              if hi : ∃ j ∈ S2, ∃ x, a.getD i none = some x ∧ b.getD j none = some x then hi.choose else 0
            have hsubL : S1.map f ⊆ S2 := by
              intro j hj
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
              have hci := hmap i hi
              let := Classical.propDecidable
              dsimp only [f]; rw [dite_eq_left hci]; exact hci.choose_spec.1
            have hndM : (S1.map f).Nodup := by
              refine List.Nodup.map_on ?_ hnodup1
              intro i1 hi1 i2 hi2 hfeq
              have h1 := hmap i1 hi1; have h2 := hmap i2 hi2
              let := Classical.propDecidable
              dsimp only [f] at hfeq; rw [dite_eq_left h1, dite_eq_left h2] at hfeq
              obtain ⟨x1, ha1, hb1⟩ := h1.choose_spec.2
              obtain ⟨x2, ha2, hb2⟩ := h2.choose_spec.2
              have hi1' := List.mem_range.mp (List.mem_filter.mp hi1).1
              have hi2' := List.mem_range.mp (List.mem_filter.mp hi2).1
              rw [hfeq, hb2] at hb1; cases hb1
              exact hua i1 i2 hi1' hi2' x1 ha1 ha2
            have hlen : S1.length ≤ S2.length := by simpa using hndM.length_le_of_subset hsubL
            exact hlen
          exact Nat.le_antisymm (hle k2 k1 hu2 hu1 (fun x hx => (hiff x).mp hx))
            (hle k1 k2 hu1 hu2 (fun x hx => (hiff x).mpr hx))
        have hEq := this s.map.keys s.map.count _ _ h.tbl.uniq hr.1.uniq h.tbl.count_eq hr.1.count_eq hr.2.2
        have hlt := h.tbl.has_space
        omega
      rw [hr.2.1]; have hlt := h.tbl.has_space; omega
    · simp only [hrh, ↓reduceIte]
      obtain ⟨p, hsz, _, h3⟩ := h.tbl.pow2
      have hge8 : 8 ≤ s.map.keys.size := by
        rw [hsz]; exact Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) h3)
      have hle2 : (s.map.count + 1) * 2 ≤ s.map.keys.size := Nat.le_of_not_lt hrh
      exact ⟨h.tbl, by omega, fun _ => trivial⟩
  set m := if (s.map.count + 1) * 2 > s.map.keys.size then s.map.rehash (s.map.keys.size * 2) else s.map
  have hins := MapTableWF_insert_eq m.keys m.mask m.count hm.1 hm.2.1 k
  by_cases hmem : k ∈ s.items.toList
  · have hkM : HasKey m.keys k := (hm.2.2 k).mpr ((h.mem_iff k).mpr hmem)
    rw [hins.1 hkM]
    refine ⟨⟨hm.1, fun x => (hm.2.2 x).trans (h.mem_iff x)⟩, by simp [hmem]⟩
  · have hkM : ¬ HasKey m.keys k := fun hx => hmem ((h.mem_iff k).mp ((hm.2.2 k).mp hx))
    obtain ⟨_, hnone, hwf', hiff⟩ := hins.2 hkM
    rw [hnone]
    refine ⟨⟨hwf', fun x => ?_⟩, by simp [hmem]⟩
    rw [hiff, hm.2.2, h.mem_iff, Array.toList_push, List.mem_append, List.mem_singleton, or_comm]

structure FastSetRel {α β : Type} [Hashable α] [Hashable β] (f : α → β)
    (s1 : Online.FastSet α) (s2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet β) : Prop where
  wf1 : FastSetWF (nkFastSetToKB s1)
  wf2 : FastSetWF s2
  items_eq : s2.items = s1.items.map f

theorem fastSetRel_empty {α β : Type} [Hashable α] [Hashable β] (f : α → β) (n : Nat) :
    FastSetRel f (Online.FastSet.empty (K := α) n) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty n) := by
  have heq : nkFastSetToKB (Online.FastSet.empty (K := α) n) = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty n := by
    unfold nkFastSetToKB Online.FastSet.empty DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty
      nkFastMapToKB Online.FastMap.empty DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.empty
    simp [nextPow2_parity]
  exact ⟨heq ▸ fastSet_empty_wf n, fastSet_empty_wf n, by simp [Online.FastSet.empty, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty]⟩

private theorem nkFastSetToKB_add_eq {K : Type} [BEq K] [Hashable K]
    (s : Online.FastSet K) (k : K) :
    nkFastSetToKB (s.add k) = (nkFastSetToKB s).add k := by
  unfold nkFastSetToKB Online.FastSet.add DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.add
  dsimp only
  have hm : nkFastMapToKB (if (s.map.count + 1) * 2 > s.map.keys.size then s.map.rehash (s.map.keys.size * 2) else s.map) =
      (if ((nkFastMapToKB s.map).count + 1) * 2 > (nkFastMapToKB s.map).keys.size then
        (nkFastMapToKB s.map).rehash ((nkFastMapToKB s.map).keys.size * 2) else nkFastMapToKB s.map) := by
    by_cases h : (s.map.count + 1) * 2 > s.map.keys.size
    · simp only [h, show ((nkFastMapToKB s.map).count + 1) * 2 > (nkFastMapToKB s.map).keys.size from h, ↓reduceIte]
      exact nk_rehash_eq s.map (s.map.keys.size * 2)
    · simp only [h, show ¬ ((nkFastMapToKB s.map).count + 1) * 2 > (nkFastMapToKB s.map).keys.size from h, ↓reduceIte]
  rw [← hm]; dsimp only [nkFastMapToKB]; rw [probeSlotAux_parity]
  cases (if (s.map.count + 1) * 2 > s.map.keys.size then s.map.rehash (s.map.keys.size * 2) else s.map).keys.getD _ none <;> rfl

theorem fastSetRel_add {α β : Type}
    [BEq α] [LawfulBEq α] [Hashable α] [BEq β] [LawfulBEq β] [Hashable β]
    {f : α → β} (hf : Function.Injective f)
    {s1 : Online.FastSet α} {s2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet β}
    (hr : FastSetRel f s1 s2) (k : α) :
    FastSetRel f (s1.add k) (s2.add (f k)) := by
  have h1 := fastSet_add_wf (nkFastSetToKB s1) hr.wf1 k
  have h2 := fastSet_add_wf s2 hr.wf2 (f k)
  rw [← nkFastSetToKB_add_eq] at h1
  refine ⟨h1.1, h2.1, ?_⟩
  rw [h2.2, show (s1.add k).items = (nkFastSetToKB (s1.add k)).items from rfl, h1.2]
  have hmem : f k ∈ s2.items.toList ↔ k ∈ s1.items.toList := by
    rw [hr.items_eq, Array.toList_map, List.mem_map]
    exact ⟨fun ⟨a, ha, hfa⟩ => hf hfa ▸ ha, fun hk => ⟨k, hk, rfl⟩⟩
  change (if f k ∈ s2.items.toList then s2.items else s2.items.push (f k)) =
    (if k ∈ s1.items.toList then s1.items else s1.items.push k).map f
  by_cases hk : k ∈ s1.items.toList
  · rw [ite_eq_left (hmem.mpr hk), ite_eq_left hk, hr.items_eq]
  · rw [ite_eq_right (mt hmem.mp hk), ite_eq_right hk, Array.map_push, hr.items_eq]

theorem fastSetRel_toSorted {α β : Type} [Hashable α] [Hashable β]
    {f : α → β} {cmp1 : α → α → Ordering} {cmp2 : β → β → Ordering}
    (hcmp : ∀ x y, cmp2 (f x) (f y) = cmp1 x y)
    {s1 : Online.FastSet α} {s2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet β}
    (hr : FastSetRel f s1 s2) :
    (s1.toSorted cmp1).map f = s2.toSorted cmp2 := by
  unfold Online.FastSet.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.toSorted
  rw [hr.items_eq]
  exact mergeSort_map_eq f _ _ (fun x y => by rw [hcmp]) s1.items

/-! ### Common Array / Loop Helpers -/

private theorem forIn_range_except_prop {lo hi : Nat} {σ : Type} {s0 s1 : σ}
    {f : Nat → σ → Except String (ForInStep σ)}
    (Q : Nat → Prop)
    (hstep : ∀ i, lo ≤ i → i < hi → ∀ s,
      match f i s with
      | .ok (.yield _) => Q i
      | .ok (.done _) => False
      | .error _ => True)
    (hok : forIn (m := Except String) [lo:hi] s0 f = .ok s1) :
    ∀ i, lo ≤ i → i < hi → Q i :=
  (forIn_range_except_forall (I := fun _ => True) (Q := Q) trivial
    (fun i h1 h2 s _ => by
      have hs := hstep i h1 h2 s
      cases hf : f i s with
      | error _ => trivial
      | ok st =>
        rw [hf] at hs
        cases st with
        | yield _ => exact ⟨trivial, hs⟩
        | done _ => cases hs) hok).2

private theorem forIn_range0_except_prop {hi : Nat} {σ : Type} {s0 s1 : σ}
    {f : Nat → σ → Except String (ForInStep σ)}
    (Q : Nat → Prop)
    (hstep : ∀ i < hi, ∀ s,
      match f i s with
      | .ok (.yield _) => Q i
      | .ok (.done _) => False
      | .error _ => True)
    (hok : forIn (m := Except String) [0:hi] s0 f = .ok s1) :
    ∀ i < hi, Q i :=
  fun i hi' => forIn_range_except_prop Q (fun j _ hj => hstep j hj) hok i (Nat.zero_le _) hi'

private theorem forIn_array_except_prop {α σ : Type} {xs : Array α} {s0 s1 : σ}
    {f : α → σ → Except String (ForInStep σ)}
    (Q : α → Prop)
    (hstep : ∀ x ∈ xs.toList, ∀ s,
      match f x s with
      | .ok (.yield _) => Q x
      | .ok (.done _) => False
      | .error _ => True)
    (hok : forIn (m := Except String) xs s0 f = .ok s1) :
    ∀ x ∈ xs.toList, Q x :=
  (forIn_array_except_forall (I := fun _ => True) (Q := Q) trivial
    (fun x hx s _ => by
      have hs := hstep x hx s
      cases hf : f x s with
      | error _ => trivial
      | ok st =>
        rw [hf] at hs
        cases st with
        | yield _ => exact ⟨trivial, hs⟩
        | done _ => cases hs) hok).2

theorem array_getD_eq_getBang {α : Type} [Inhabited α] (xs : Array α) (i : Nat) :
    xs.getD i default = xs[i]! := by
  by_cases h : i < xs.size <;> simp [Array.getD, h]

theorem array_getD_map_def {α β : Type} [Inhabited α] [Inhabited β]
    (f : α → β) (hf : f default = default) (xs : Array α) (i : Nat) :
    (xs.map f).getD i default = f (xs.getD i default) := by
  by_cases h : i < xs.size <;> simp [Array.getD, h, hf]

theorem array_foldl_map {α β σ : Type} (f : α → β) (g : σ → β → σ)
    (xs : Array α) (init : σ) :
    (xs.map f).foldl g init = xs.foldl (fun acc x => g acc (f x)) init := by
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]

theorem list_foldl_rel {α₁ α₂ β : Type} (R : α₁ → α₂ → Prop)
    (f₁ : α₁ → β → α₁) (f₂ : α₂ → β → α₂)
    (hstep : ∀ a₁ a₂ b, R a₁ a₂ → R (f₁ a₁ b) (f₂ a₂ b))
    (l : List β) (i₁ : α₁) (i₂ : α₂) (h0 : R i₁ i₂) :
    R (l.foldl f₁ i₁) (l.foldl f₂ i₂) := by
  induction l generalizing i₁ i₂ with
  | nil => exact h0
  | cons b rest ih => exact ih (f₁ i₁ b) (f₂ i₂ b) (hstep i₁ i₂ b h0)

private theorem array_mapM_opt_congr {α β γ : Type}
    (f : α → β) (g1 : α → Option γ) (g2 : β → Option γ)
    (h : ∀ x, g2 (f x) = g1 x) (xs : Array α) :
    (xs.map f).mapM g2 = xs.mapM g1 := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList, Array.toList_map]
  have aux : ∀ l : List α, (l.map f).mapM g2 = l.mapM g1 := by
    intro l; induction l with
    | nil => rfl
    | cons a rest ih => simp only [List.map_cons, List.mapM_cons, h a, ih]
  rw [aux]

theorem array_mapM_opt_map {α β γ : Type}
    (f : α → Option β) (g : β → γ) (xs : Array α) :
    xs.mapM (fun x => (f x).map g) = (xs.mapM f).map (Array.map g) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList]
  have aux : ∀ l : List α, l.mapM (fun x => (f x).map g) = (l.mapM f).map (List.map g) := by
    intro l; induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.mapM_cons]
      cases f a with
      | none => rfl
      | some y =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ih]
        cases rest.mapM f <;> rfl
  rw [aux]
  cases xs.toList.mapM f <;> simp

theorem array_mapM_except_ok_ex {α β : Type} [Inhabited α] [Inhabited β]
    {f : α → Except String β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧ ∀ i < xs.size, f (xs.getD i default) = .ok (ys.getD i default) := by
  have hL : xs.toList.mapM f = .ok ys.toList := by
    rw [Array.mapM_eq_mapM_toList] at h
    cases hm : xs.toList.mapM f with
    | error _ => simp [hm] at h
    | ok l => simp only [hm, Functor.map, Except.map, Except.ok.injEq] at h; subst h; simp
  have hgo : ∀ (l : List α) (r : List β), l.mapM f = .ok r →
      r.length = l.length ∧ ∀ i < l.length, f (l.getD i default) = .ok (r.getD i default) := by
    intro l; induction l with
    | nil => intro r hr; simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hr; subst hr; exact ⟨rfl, fun _ h => by cases h⟩
    | cons a rest ih =>
      intro r hr
      simp only [List.mapM_cons, Bind.bind, Except.bind] at hr
      cases hfa : f a with
      | error _ => rw [hfa] at hr; cases hr
      | ok b =>
        rw [hfa] at hr
        cases hrest : rest.mapM f with
        | error _ => rw [hrest] at hr; cases hr
        | ok rs =>
          rw [hrest] at hr; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hr; subst hr
          obtain ⟨hlen, hpt⟩ := ih rs hrest
          exact ⟨by simp [hlen], fun i hi => by cases i with | zero => simpa using hfa | succ k => exact hpt k (by simpa using hi)⟩
  obtain ⟨hlen, hpt⟩ := hgo xs.toList ys.toList hL
  have hszEq : ys.size = xs.size := by rw [← Array.length_toList, hlen, Array.length_toList]
  refine ⟨hszEq, fun i hi => ?_⟩
  have h1 := hpt i (by simpa using hi)
  have hx : xs.toList.getD i default = xs.getD i default := by
    rw [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem (by simpa using hi), Array.getElem?_eq_getElem hi]; rfl
  have hy : ys.toList.getD i default = ys.getD i default := by
    have hyi : i < ys.size := by rw [hszEq]; exact hi
    rw [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem (by simpa using hyi), Array.getElem?_eq_getElem hyi]; rfl
  rwa [hx, hy] at h1

theorem fastSet_contains_iff {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    (s : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet K) (h : FastSetWF s) (k : K) :
    s.map.contains k = decide (k ∈ s.items.toList) := by
  obtain ⟨p, hsz, hmask, _⟩ := h.tbl.pow2
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.contains DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.getOpt
  dsimp only
  rw [hmask]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← h.mem_iff]
  have hng : NoGap s.map.keys (2 ^ p - 1) := hmask ▸ h.tbl.nogap
  by_cases hk : HasKey s.map.keys k
  · obtain ⟨i, hi, hki⟩ := hk
    rw [probeSlotAux_nogap_hit s.map.keys p hsz hng h.tbl.uniq k i hi hki, hki]
    exact ⟨fun _ => ⟨i, hi, hki⟩, fun _ => rfl⟩
  · obtain ⟨_, hnone, _⟩ := probeSlotAux_nogap_miss s.map.keys p hsz
      (h.tbl.count_eq ▸ h.tbl.has_space) k hk
    rw [hnone]
    simp [hk]

theorem nkFastSet_contains_iff {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    (s : Online.FastSet K) (h : FastSetWF (nkFastSetToKB s)) (k : K) :
    s.map.contains k = decide (k ∈ s.items.toList) := by
  have hc : (nkFastSetToKB s).map.contains k = s.map.contains k := by
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap.contains Online.FastMap.contains nkFastSetToKB
    rw [nkFastMapToKB_getOpt]
  rw [← hc]
  exact fastSet_contains_iff (nkFastSetToKB s) h k


end DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity
