module

import DiskCovering.N24.Lower.Exact.SortedArraySearch
public import DiskCovering.N24.Lower.B13.CoreDirectory
public import DiskCovering.N24.Lower.NativeKernel
meta import DiskCovering.N24.Lower.B13.CoreDirectory
meta import DiskCovering.N24.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N24.Lower.B13.CoreCatalogue
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B13.CoreExtension DiskCovering.N24.Lower.B13.CoreLabels DiskCovering.N24.Lower.B13.CoreBounds DiskCovering.N24.Lower.B13.CoreDirectory
open DiskCovering.N24.Lower.NativeKernel
open scoped BigOperators

/-! ### Bitmask and edge-order helpers -/

private theorem toUInt64_mod64_fin :
    ∀ k : Fin 64, k.val.toUInt64.toBitVec % 64 = BitVec.ofNat 64 k.val := by
  decide

private theorem toUInt64_mod64 {k : Nat} (hk : k < 64) :
    k.toUInt64.toBitVec % 64 = BitVec.ofNat 64 k :=
  toUInt64_mod64_fin ⟨k, hk⟩

private theorem bitVec_ofNat64_toNat {k : Nat} (hk : k < 64) :
    (BitVec.ofNat 64 k).toNat = k := by
  simp only [BitVec.toNat_ofNat]
  omega

private theorem bit_eq_getLsbD (x : UInt64) {k : Nat} (hk : k < 64) :
    (((x >>> k.toUInt64) &&& 1) == 1) = x.toBitVec.getLsbD k := by
  have hk_mod := toUInt64_mod64 hk
  have hk_bv := bitVec_ofNat64_toNat hk
  have hlsb : (((x >>> k.toUInt64) &&& 1).toBitVec.getLsbD 0) = x.toBitVec.getLsbD k := by
    rw [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, hk_mod]
    simp only [BitVec.getLsbD_and]
    have h1 : (1 : UInt64).toBitVec.getLsbD 0 = true := by decide
    have hshift : (x.toBitVec >>> BitVec.ofNat 64 k).getLsbD 0 = x.toBitVec.getLsbD k := by
      change (x.toBitVec >>> (BitVec.ofNat 64 k).toNat).getLsbD 0 = x.toBitVec.getLsbD k
      rw [hk_bv, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    rw [hshift, h1, Bool.and_true]
  have hmod2 : ∀ y : UInt64, ((y &&& 1) == 1) = (y &&& 1).toBitVec.getLsbD 0 := by
    intro y
    have hlt : (y &&& 1).toNat < 2 := by
      rw [UInt64.toNat_and]
      have : (1 : UInt64).toNat = 1 := rfl
      rw [this, Nat.and_one_is_mod]
      exact Nat.mod_lt _ (by decide)
    have hget : (y &&& 1).toBitVec.getLsbD 0 = ((y &&& 1).toNat % 2 == 1) := by
      simp only [BitVec.getLsbD, UInt64.toNat_toBitVec, Nat.testBit_zero]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, beq_iff_eq]
    rw [hget]
    have hbeq : ((y &&& 1) == 1) = ((y &&& 1).toNat == 1) := by
      cases h : ((y &&& 1) == 1)
      · symm
        rw [beq_eq_false_iff_ne]
        intro hEq
        have : (y &&& 1) = 1 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hEq)
        simp [this] at h
      · have hEq : (y &&& 1) = 1 := beq_iff_eq.mp h
        simp [hEq]
    rw [hbeq, Nat.mod_eq_of_lt hlt]
  rw [hmod2, hlsb]

private theorem b13HasBit_eq_getLsbD (lo hi : UInt64) {idx : Nat} (hidx : idx < 121) :
    b13HasBit lo hi idx =
      if idx < 64 then lo.toBitVec.getLsbD idx else hi.toBitVec.getLsbD (idx - 64) := by
  unfold b13HasBit
  split
  · next h => exact bit_eq_getLsbD lo h
  · next h => exact bit_eq_getLsbD hi (by omega)

private theorem shiftLeft_one_getLsbD {i k : Nat} (hi : i < 64) (hk : k < 64) :
    ((1 : UInt64) <<< k.toUInt64).toBitVec.getLsbD i = decide (i = k) := by
  have hk_mod := toUInt64_mod64 hk
  have hk_bv := bitVec_ofNat64_toNat hk
  rw [UInt64.toBitVec_shiftLeft, hk_mod]
  change ((1 : UInt64).toBitVec <<< (BitVec.ofNat 64 k).toNat).getLsbD i = decide (i = k)
  rw [hk_bv, BitVec.getLsbD_shiftLeft]
  have h1 : ∀ m, (1 : UInt64).toBitVec.getLsbD m = decide (m = 0) := by
    intro m
    cases m with
    | zero => decide
    | succ m =>
        simp [BitVec.getLsbD, Nat.testBit_succ]
  rw [h1]
  by_cases hik : i = k
  · subst hik; simp [hi]
  · by_cases hlt : i < k
    · simp [hi, hlt, hik]
    · have hne : i - k ≠ 0 := by omega
      simp [hi, hlt, hik, hne]

private theorem b13HasBit_setBit (lo hi : UInt64) {j idx : Nat}
    (hj : j < 121) (hidx : idx < 121) :
    b13HasBit (b13SetBit lo hi j).1 (b13SetBit lo hi j).2 idx =
      (decide (idx = j) || b13HasBit lo hi idx) := by
  rw [b13HasBit_eq_getLsbD _ _ hidx, b13HasBit_eq_getLsbD lo hi hidx]
  unfold b13SetBit
  by_cases hj64 : j < 64
  · simp only [hj64, ↓reduceIte]
    by_cases hi64 : idx < 64
    · simp only [hi64, ↓reduceIte, UInt64.toBitVec_or, BitVec.getLsbD_or,
        shiftLeft_one_getLsbD hi64 hj64, Bool.or_comm]
    · have hne : idx ≠ j := by omega
      simp [hi64, hne]
  · simp only [hj64, ↓reduceIte]
    by_cases hi64 : idx < 64
    · have hne : idx ≠ j := by omega
      simp [hi64, hne]
    · simp only [hi64, ↓reduceIte, UInt64.toBitVec_or, BitVec.getLsbD_or,
        shiftLeft_one_getLsbD (by omega : idx - 64 < 64) (by omega : j - 64 < 64)]
      have heq : (idx - 64 = j - 64) ↔ (idx = j) := by omega
      simp [heq, Bool.or_comm]

private theorem b13HasBit_zero {idx : Nat} (hidx : idx < 121) :
    b13HasBit 0 0 idx = false := by
  rw [b13HasBit_eq_getLsbD 0 0 hidx]
  simp

private theorem b13RimMask_spec :
    ∀ a b : Fin 11,
      b13HasBit b13RimMask.1 b13RimMask.2 (b13EdgeIdx a.val b.val) = decide ((a, b) ∈ nineRim) := by
  decide

private theorem b13RevRimMask_spec :
    ∀ a b : Fin 11,
      b13HasBit b13RevRimMask.1 b13RevRimMask.2 (b13EdgeIdx a.val b.val) =
        decide ((b, a) ∈ nineRim) := by
  decide

private theorem b13HiMask_getLsbD :
    ∀ i : Fin 57, b13HiMask.toBitVec.getLsbD i.val = true := by
  decide

private theorem b13HasBit_pending (usedLo usedHi revLo revHi : UInt64) (P : Family (Fin 11))
    (hUsed : ∀ a b : Fin 11,
      b13HasBit usedLo usedHi (b13EdgeIdx a.val b.val) = decide ((a, b) ∈ edges P))
    (hRev : ∀ a b : Fin 11,
      b13HasBit revLo revHi (b13EdgeIdx a.val b.val) = decide ((b, a) ∈ edges P))
    (a b : Fin 11) :
    b13HasBit (b13PendingMasks usedLo usedHi revLo revHi).1
      (b13PendingMasks usedLo usedHi revLo revHi).2 (b13EdgeIdx a.val b.val) =
        decide ((a, b) ∈ pending nineRim P) := by
  have hidx : b13EdgeIdx a.val b.val < 121 := by unfold b13EdgeIdx; omega
  have hRim := b13RimMask_spec a b
  have hRevRim := b13RevRimMask_spec a b
  have hU := hUsed a b
  have hR := hRev a b
  rw [b13HasBit_eq_getLsbD _ _ hidx] at hRim hRevRim hU hR ⊢
  have hmem :
      ((a, b) ∈ pending nineRim P) ↔
        (((a, b) ∈ nineRim ∨ (b, a) ∈ edges P) ∧ (a, b) ∉ edges P ∧ (b, a) ∉ nineRim) := by
    simp only [pending, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
      Prod.swap_prod_mk]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, h2, h3⟩
      rcases h1 with h1 | ⟨⟨x, y⟩, hxy, heq⟩
      · exact Or.inl h1
      · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact Or.inr hxy
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨?_, h2⟩, h3⟩
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨(b, a), h1, rfl⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, hmem]
  unfold b13PendingMasks
  by_cases hlt : b13EdgeIdx a.val b.val < 64
  · simp only [hlt, ↓reduceIte] at hRim hRevRim hU hR ⊢
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_not,
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hlt, decide_true,
      Bool.true_and, hRim, hRevRim, hU, hR, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    tauto
  · simp only [hlt, ↓reduceIte] at hRim hRevRim hU hR ⊢
    have hlt57 : b13EdgeIdx a.val b.val - 64 < 57 := by omega
    have hlt64 : b13EdgeIdx a.val b.val - 64 < 64 := by omega
    have hHi : b13HiMask.toBitVec.getLsbD (b13EdgeIdx a.val b.val - 64) = true :=
      b13HiMask_getLsbD ⟨b13EdgeIdx a.val b.val - 64, hlt57⟩
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_not,
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hlt64, decide_true,
      Bool.true_and, hHi, Bool.and_true, hRim, hRevRim, hU, hR, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    tauto

/-! ### Edge-order, bit count, first pending bit, keep, eligible -/

private def idxToEdge (idx : Nat) : Edge (Fin 11) :=
  if h : idx < 121 then (⟨idx / 11, by omega⟩, ⟨idx % 11, by omega⟩) else (0, 0)

private theorem edgeOrder_eq_map_range :
    edgeOrder (List.finRange 11) = (List.range 121).map idxToEdge := by
  decide

private theorem edgeOrder_nodup : (edgeOrder (List.finRange 11)).Nodup := by
  decide

private theorem edgeOrder_mem_all (e : Edge (Fin 11)) : e ∈ edgeOrder (List.finRange 11) := by
  unfold edgeOrder
  exact List.mem_flatMap.mpr ⟨e.1, List.mem_finRange _, List.mem_map.mpr ⟨e.2, List.mem_finRange _, rfl⟩⟩

private theorem idxToEdge_b13EdgeIdx (idx : Nat) (h : idx < 121) :
    b13EdgeIdx (idxToEdge idx).1.val (idxToEdge idx).2.val = idx := by
  simp only [idxToEdge, h, ↓reduceDIte, b13EdgeIdx]
  omega

private theorem edgeOrder_drop_step {r : Nat} (hr : r + 1 ≤ 121) :
    (edgeOrder (List.finRange 11)).drop (121 - (r + 1)) =
      idxToEdge (121 - (r + 1)) :: (edgeOrder (List.finRange 11)).drop (121 - r) := by
  have hlen : 121 - (r + 1) < (edgeOrder (List.finRange 11)).length := by
    rw [edgeOrder_eq_map_range, List.length_map, List.length_range]; omega
  rw [List.drop_eq_getElem_cons hlen]
  have hget : (edgeOrder (List.finRange 11))[121 - (r + 1)] = idxToEdge (121 - (r + 1)) := by
    simp [edgeOrder_eq_map_range]
  have hnext : 121 - (r + 1) + 1 = 121 - r := by omega
  rw [hget, hnext]

private theorem b13CountBitsAux_eq (lo hi : UInt64) (S : Finset (Edge (Fin 11)))
    (hS : ∀ a b : Fin 11, b13HasBit lo hi (b13EdgeIdx a.val b.val) = decide ((a, b) ∈ S))
    (r : Nat) (hr : r ≤ 121) (acc : Nat) :
    b13CountBitsAux lo hi r acc =
      acc + ((edgeOrder (List.finRange 11)).drop (121 - r)).countP (fun e => decide (e ∈ S)) := by
  induction r generalizing acc with
  | zero =>
      have hdrop : (edgeOrder (List.finRange 11)).drop 121 = [] := by
        rw [List.drop_eq_nil_iff, edgeOrder_eq_map_range, List.length_map, List.length_range]
      simp [b13CountBitsAux, hdrop]
  | succ r ih =>
      unfold b13CountBitsAux
      dsimp only
      rw [ih (by omega), edgeOrder_drop_step hr, List.countP_cons]
      have hlt : 121 - (r + 1) < 121 := by omega
      have hbit : b13HasBit lo hi (121 - (r + 1)) = decide (idxToEdge (121 - (r + 1)) ∈ S) := by
        have h := hS (idxToEdge (121 - (r + 1))).1 (idxToEdge (121 - (r + 1))).2
        rwa [idxToEdge_b13EdgeIdx _ hlt] at h
      rw [hbit]
      cases decide (idxToEdge (121 - (r + 1)) ∈ S)
      · simp
      · simp; omega

private theorem b13CountBits_eq (lo hi : UInt64) (S : Finset (Edge (Fin 11)))
    (hS : ∀ a b : Fin 11, b13HasBit lo hi (b13EdgeIdx a.val b.val) = decide ((a, b) ∈ S)) :
    b13CountBits lo hi = S.card := by
  unfold b13CountBits
  rw [b13CountBitsAux_eq lo hi S hS 121 (le_refl _) 0, Nat.zero_add, Nat.sub_self, List.drop_zero]
  rw [List.countP_eq_length_filter]
  have hnodup : ((edgeOrder (List.finRange 11)).filter (fun e => decide (e ∈ S))).Nodup :=
    edgeOrder_nodup.filter _
  have htoFinset : ((edgeOrder (List.finRange 11)).filter (fun e => decide (e ∈ S))).toFinset = S := by
    ext e
    simp [List.mem_toFinset, edgeOrder_mem_all]
  have hcard := List.toFinset_card_of_nodup hnodup
  rw [htoFinset] at hcard
  exact hcard.symm

private theorem b13FirstBitAux_eq (lo hi : UInt64) (S : Finset (Edge (Fin 11)))
    (hS : ∀ a b : Fin 11, b13HasBit lo hi (b13EdgeIdx a.val b.val) = decide ((a, b) ∈ S))
    (r : Nat) (hr : r ≤ 121) :
    b13FirstBitAux lo hi r =
      Option.map (fun e : Edge (Fin 11) => (e.1.val, e.2.val))
        (((edgeOrder (List.finRange 11)).drop (121 - r)).find? (fun e => decide (e ∈ S))) := by
  induction r with
  | zero =>
      have hdrop : (edgeOrder (List.finRange 11)).drop 121 = [] := by
        rw [List.drop_eq_nil_iff, edgeOrder_eq_map_range, List.length_map, List.length_range]
      simp [b13FirstBitAux, hdrop]
  | succ r ih =>
      unfold b13FirstBitAux
      dsimp only
      rw [edgeOrder_drop_step hr, List.find?_cons]
      have hlt : 121 - (r + 1) < 121 := by omega
      have hbit : b13HasBit lo hi (121 - (r + 1)) = decide (idxToEdge (121 - (r + 1)) ∈ S) := by
        have h := hS (idxToEdge (121 - (r + 1))).1 (idxToEdge (121 - (r + 1))).2
        rwa [idxToEdge_b13EdgeIdx _ hlt] at h
      rw [hbit]
      cases decide (idxToEdge (121 - (r + 1)) ∈ S)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (by omega)
      · simp only [↓reduceIte, Option.map_some]
        have hlt' : 120 - r < 121 := by omega
        simp [idxToEdge, hlt']

private theorem b13FirstBit_eq (lo hi : UInt64) (S : Finset (Edge (Fin 11)))
    (hS : ∀ a b : Fin 11, b13HasBit lo hi (b13EdgeIdx a.val b.val) = decide ((a, b) ∈ S)) :
    b13FirstBit lo hi =
      Option.map (fun e : Edge (Fin 11) => (e.1.val, e.2.val))
        ((edgeOrder (List.finRange 11)).find? (fun e => decide (e ∈ S))) := by
  unfold b13FirstBit
  have h121 := b13FirstBitAux_eq lo hi S hS 121 (le_refl _)
  rw [Nat.sub_self, List.drop_zero] at h121
  split
  · next hzero =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hzero
      rcases hzero with ⟨rfl, rfl⟩
      rw [← h121]
      suffices ∀ r ≤ 121, b13FirstBitAux 0 0 r = none by exact (this 121 (le_refl _)).symm
      intro r hr
      induction r with
      | zero => rfl
      | succ r ih =>
          unfold b13FirstBitAux
          dsimp only
          rw [b13HasBit_zero (by omega)]
          exact ih (by omega)
  · exact h121

private theorem b13Keep_checkUpper_iff (inc : Array Nat) :
    ∀ r ≤ 11,
      b13Keep.checkUpper inc r = true ↔
        ∀ i : Fin 11, 11 - r ≤ i.val → inc.getD i.val 0 ≤ (if i.val < 9 then 5 else 6) := by
  intro r hr
  induction r with
  | zero =>
      simp only [b13Keep.checkUpper, Nat.sub_zero, true_iff]
      intro i hi; omega
  | succ r ih =>
      unfold b13Keep.checkUpper
      dsimp only
      rw [Bool.and_eq_true, decide_eq_true_eq, ih (by omega)]
      constructor
      · rintro ⟨hhead, htail⟩ i hi
        by_cases heq : i.val = 11 - (r + 1)
        · rwa [heq]
        · exact htail i (by omega)
      · intro hall
        refine ⟨hall ⟨11 - (r + 1), by omega⟩ (le_refl _), fun i hi => hall i (by omega)⟩

private theorem b13Keep_eq (pL pH : UInt64) (inc : Array Nat) (P : Family (Fin 11)) (left : Nat)
    (hPend : ∀ a b : Fin 11,
      b13HasBit pL pH (b13EdgeIdx a.val b.val) = decide ((a, b) ∈ pending nineRim P))
    (hInc : ∀ i : Fin 11, inc.getD i.val 0 = (incident P i).card) :
    b13Keep pL pH inc left = keep P left := by
  have hCount := b13CountBits_eq pL pH (pending nineRim P) hPend
  have h9 : Fin.natAdd 9 (0 : Fin 2) = ⟨9, by decide⟩ := rfl
  have h10 : Fin.natAdd 9 (1 : Fin 2) = ⟨10, by decide⟩ := rfl
  apply Bool.eq_iff_iff.mpr
  unfold b13Keep keep
  rw [hCount, decide_eq_true_eq]
  by_cases hgt : (pending nineRim P).card > 3 * left
  · simp only [hgt, ↓reduceIte, Bool.false_eq_true, false_iff]
    omega
  · simp only [hgt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      b13Keep_checkUpper_iff inc 11 (le_refl _), Nat.sub_self, Nat.zero_le, true_implies]
    constructor
    · rintro ⟨⟨hU, hi9⟩, hi10⟩
      refine ⟨by omega, fun i => ?_, fun j => ?_⟩
      · simpa only [hInc i] using hU i
      · fin_cases j
        · change 5 ≤ (incident P ⟨9, by decide⟩).card + left
          simpa only [hInc ⟨9, by decide⟩] using hi9
        · change 5 ≤ (incident P ⟨10, by decide⟩).card + left
          simpa only [hInc ⟨10, by decide⟩] using hi10
    · rintro ⟨_, hU, hL⟩
      refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
      · simpa only [hInc i] using hU i
      · have h := hL 0
        rw [h9] at h
        simpa only [hInc ⟨9, by decide⟩] using h
      · have h := hL 1
        rw [h10] at h
        simpa only [hInc ⟨10, by decide⟩] using h

private theorem b13HasBit_bad (usedLo usedHi : UInt64) (P : Family (Fin 11))
    (hUsed : ∀ a b : Fin 11,
      b13HasBit usedLo usedHi (b13EdgeIdx a.val b.val) = decide ((a, b) ∈ edges P))
    (a b : Fin 11) :
    b13HasBit (usedLo ||| b13RevRimMask.1) (usedHi ||| b13RevRimMask.2) (b13EdgeIdx a.val b.val) =
      decide ((a, b) ∈ edges P ∪ nineRim.image Prod.swap) := by
  have hidx : b13EdgeIdx a.val b.val < 121 := by unfold b13EdgeIdx; omega
  have hU := hUsed a b
  have hRR := b13RevRimMask_spec a b
  rw [b13HasBit_eq_getLsbD _ _ hidx] at hU hRR ⊢
  have hmem :
      ((a, b) ∈ edges P ∪ nineRim.image Prod.swap) ↔ ((a, b) ∈ edges P ∨ (b, a) ∈ nineRim) := by
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨⟨x, y⟩, hxy, heq⟩)
      · exact Or.inl h
      · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact Or.inr hxy
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨(b, a), h, rfl⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, hmem]
  by_cases hlt : b13EdgeIdx a.val b.val < 64
  · simp only [hlt, ↓reduceIte] at hU hRR ⊢
    simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, hU, hRR, Bool.or_eq_true, decide_eq_true_eq]
  · simp only [hlt, ↓reduceIte] at hU hRR ⊢
    simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, hU, hRR, Bool.or_eq_true, decide_eq_true_eq]

private theorem b13Eligible_eq (usedLo usedHi : UInt64) (P : Family (Fin 11))
    (hUsed : ∀ a b : Fin 11,
      b13HasBit usedLo usedHi (b13EdgeIdx a.val b.val) = decide ((a, b) ∈ edges P))
    (a b v : Fin 11) :
    b13Eligible usedLo usedHi a.val b.val v.val = eligible nineRim P (a, b) v := by
  apply Bool.eq_iff_iff.mpr
  unfold b13Eligible eligible
  rw [decide_eq_true_eq]
  have hbad1 := b13HasBit_bad usedLo usedHi P hUsed a b
  have hbad2 := b13HasBit_bad usedLo usedHi P hUsed b v
  have hbad3 := b13HasBit_bad usedLo usedHi P hUsed v a
  have hdisj :
      Disjoint (triangle (a, b) v) (edges P ∪ nineRim.image Prod.swap) ↔
        ((a, b) ∉ edges P ∪ nineRim.image Prod.swap ∧
         (b, v) ∉ edges P ∪ nineRim.image Prod.swap ∧
         (v, a) ∉ edges P ∪ nineRim.image Prod.swap) := by
    rw [Finset.disjoint_left]
    constructor
    · intro h
      exact ⟨h (by simp [triangle]), h (by simp [triangle]), h (by simp [triangle])⟩
    · rintro ⟨h1, h2, h3⟩ x hx
      simp only [triangle, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
  rw [hdisj]
  by_cases hdup : (a.val == b.val || a.val == v.val || b.val == v.val) = true
  · simp only [hdup, ↓reduceIte, Bool.false_eq_true, false_iff]
    simp only [Bool.or_eq_true, beq_iff_eq] at hdup
    rintro ⟨hab, hav, hbv, _⟩
    rcases hdup with (h | h) | h
    · exact hab (Fin.ext h)
    · exact hav (Fin.ext h)
    · exact hbv (Fin.ext h)
  · have hdupF : (a.val == b.val || a.val == v.val || b.val == v.val) = false :=
      Bool.eq_false_iff.mpr hdup
    have hneq : a ≠ b ∧ a ≠ v ∧ b ≠ v := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hdup
      exact ⟨fun h => hdup.1.1 (congrArg Fin.val h),
             fun h => hdup.1.2 (congrArg Fin.val h),
             fun h => hdup.2 (congrArg Fin.val h)⟩
    simp only [hdupF, Bool.false_eq_true, ↓reduceIte, hbad1, hbad2, hbad3, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    tauto

private theorem b13AllV_eq_true_iff (f : Nat → Bool) :
    ∀ r ≤ 11, b13AllV f r = true ↔ ∀ v : Fin 11, 11 - r ≤ v.val → f v.val = true := by
  intro r hr
  induction r with
  | zero =>
      simp only [b13AllV, Nat.sub_zero, true_iff]
      intro v hv; omega
  | succ r ih =>
      unfold b13AllV
      dsimp only
      rw [Bool.and_eq_true, ih (by omega)]
      constructor
      · rintro ⟨hhead, htail⟩ v hv
        by_cases heq : v.val = 11 - (r + 1)
        · rwa [heq]
        · exact htail v (by omega)
      · intro hall
        refine ⟨hall ⟨11 - (r + 1), by omega⟩ (le_refl _), fun v hv => hall v (by omega)⟩

/-! ### Rank, face bitmasks, group action, binary search, and lookup -/

private theorem vertices_triangle (a b v : Fin 11) :
    vertices (triangle (a, b) v) = ({a, b, v} : Finset (Fin 11)) := by
  ext x
  simp [vertices, triangle]

private theorem choose3_eq {n : Nat} (hn : n < 11) :
    n.choose 3 = n * (n - 1) * (n - 2) / 6 := by
  interval_cases n <;> decide

private theorem b13Rank3_eq (a b c : Fin 11) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    b13Rank3 a.val b.val c.val = DiskCovering.N24.Lower.B13.CoreDirectory.rank (triangle (a, b) c) := by
  have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have h3 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have hsup : ({a, b, c} : Finset (Fin 11)).sup Fin.val = max a.val (max b.val c.val) := by
    simp [Finset.sup_insert, Finset.sup_singleton]
  have hsupInv : ({a, b, c} : Finset (Fin 11)).sup (fun v => 10 - v.val) =
      max (10 - a.val) (max (10 - b.val) (10 - c.val)) := by
    simp [Finset.sup_insert, Finset.sup_singleton]
  have hsum : ∑ v ∈ ({a, b, c} : Finset (Fin 11)), v.val = a.val + b.val + c.val := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, Nat.add_assoc]
  unfold DiskCovering.N24.Lower.B13.CoreDirectory.rank b13Rank3
  dsimp only
  rw [vertices_triangle, hsup, hsupInv, hsum]
  have ha10 : a.val ≤ 10 := by omega
  have hb10 : b.val ≤ 10 := by omega
  have hc10 : c.val ≤ 10 := by omega
  have hch2 : ∀ m, m.choose 2 = m * (m - 1) / 2 := Nat.choose_two_right
  split
  · next hle1 =>
      split
      · next hle2 =>
          have hlo : 10 - max (10 - a.val) (max (10 - b.val) (10 - c.val)) = c.val := by omega
          have hhi : max a.val (max b.val c.val) = b.val := by omega
          have hmid : a.val + b.val + c.val - b.val - c.val = a.val := by omega
          rw [hlo, hhi, hmid, hch2, choose3_eq b.isLt]
      · next hle2 =>
          split
          · next hle3 =>
              have hlo : 10 - max (10 - a.val) (max (10 - b.val) (10 - c.val)) = a.val := by omega
              have hhi : max a.val (max b.val c.val) = b.val := by omega
              have hmid : a.val + b.val + c.val - b.val - a.val = c.val := by omega
              rw [hlo, hhi, hmid, hch2, choose3_eq b.isLt]
          · next hle3 =>
              have hlo : 10 - max (10 - a.val) (max (10 - b.val) (10 - c.val)) = a.val := by omega
              have hhi : max a.val (max b.val c.val) = c.val := by omega
              have hmid : a.val + b.val + c.val - c.val - a.val = b.val := by omega
              rw [hlo, hhi, hmid, hch2, choose3_eq c.isLt]
  · next hle1 =>
      split
      · next hle2 =>
          have hlo : 10 - max (10 - a.val) (max (10 - b.val) (10 - c.val)) = c.val := by omega
          have hhi : max a.val (max b.val c.val) = a.val := by omega
          have hmid : a.val + b.val + c.val - a.val - c.val = b.val := by omega
          rw [hlo, hhi, hmid, hch2, choose3_eq a.isLt]
      · next hle2 =>
          split
          · next hle3 =>
              have hlo : 10 - max (10 - a.val) (max (10 - b.val) (10 - c.val)) = b.val := by omega
              have hhi : max a.val (max b.val c.val) = a.val := by omega
              have hmid : a.val + b.val + c.val - a.val - b.val = c.val := by omega
              rw [hlo, hhi, hmid, hch2, choose3_eq a.isLt]
          · next hle3 =>
              have hlo : 10 - max (10 - a.val) (max (10 - b.val) (10 - c.val)) = b.val := by omega
              have hhi : max a.val (max b.val c.val) = c.val := by omega
              have hmid : a.val + b.val + c.val - c.val - b.val = a.val := by omega
              rw [hlo, hhi, hmid, hch2, choose3_eq c.isLt]

private def toFace (t : Nat × Nat × Nat) : Face (Fin 11) :=
  if h : t.1 < 11 ∧ t.2.1 < 11 ∧ t.2.2 < 11 then
    triangle (⟨t.1, h.1⟩, ⟨t.2.1, h.2.1⟩) ⟨t.2.2, h.2.2⟩
  else ∅

private def FaceListOk (faces : List (Nat × Nat × Nat)) (P : Family (Fin 11)) : Prop :=
  (∀ t ∈ faces, t.1 < 11 ∧ t.2.1 < 11 ∧ t.2.2 < 11 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧
  (faces.map toFace).Nodup ∧
  (faces.map toFace).toFinset = P

private theorem foldl_add_eq_sum {α : Type*} (l : List α) (f : α → Nat) (acc : Nat) :
    l.foldl (fun s x => s + f x) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega

private theorem b13KeyOfFaces_eq {faces : List (Nat × Nat × Nat)} {P : Family (Fin 11)}
    (hF : FaceListOk faces P) :
    b13KeyOfFaces faces = DiskCovering.N24.Lower.B13.CoreDirectory.key P := by
  rcases hF with ⟨hValid, hNodup, hSet⟩
  unfold b13KeyOfFaces DiskCovering.N24.Lower.B13.CoreDirectory.key
  rw [foldl_add_eq_sum, Nat.zero_add]
  have hmap :
      faces.map (fun t => 1 <<< b13Rank3 t.1 t.2.1 t.2.2) =
        (faces.map toFace).map (fun f => 2 ^ DiskCovering.N24.Lower.B13.CoreDirectory.rank f) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    obtain ⟨h1, h2, h3, h12, h13, h23⟩ := hValid t ht
    simp only [Function.comp_apply, toFace, h1, h2, h3, and_self, ↓reduceDIte]
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    congr 1
    exact b13Rank3_eq ⟨t.1, h1⟩ ⟨t.2.1, h2⟩ ⟨t.2.2, h3⟩
      (fun h => h12 (congrArg Fin.val h))
      (fun h => h13 (congrArg Fin.val h))
      (fun h => h23 (congrArg Fin.val h))
  rw [hmap, ← hSet, List.sum_toFinset _ hNodup]

private def maskOfSet (s : Finset (Fin 11)) : Nat :=
  (List.finRange 11).foldl (fun acc v => if v ∈ s then acc ||| (1 <<< v.val) else acc) 0

private theorem foldl_or_testBit (s : Finset (Fin 11)) (j : Nat) :
    ∀ (l : List (Fin 11)) (acc : Nat),
      (l.foldl (fun a v => if v ∈ s then a ||| (1 <<< v.val) else a) acc).testBit j = true ↔
        (acc.testBit j = true ∨ ∃ v ∈ l, v ∈ s ∧ v.val = j) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases hxs : x ∈ s
      · simp only [hxs, ↓reduceIte, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
          Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ((ha | hxj) | ⟨v, hv, hvs, hvj⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨x, Or.inl rfl, hxs, hxj⟩
          · exact Or.inr ⟨v, Or.inr hv, hvs, hvj⟩
        · rintro (ha | ⟨v, (rfl | hv), hvs, hvj⟩)
          · exact Or.inl (Or.inl ha)
          · exact Or.inl (Or.inr hvj)
          · exact Or.inr ⟨v, hv, hvs, hvj⟩
      · simp only [hxs, ↓reduceIte]
        constructor
        · rintro (ha | ⟨v, hv, hvs, hvj⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨v, Or.inr hv, hvs, hvj⟩
        · rintro (ha | ⟨v, (rfl | hv), hvs, hvj⟩)
          · exact Or.inl ha
          · exact False.elim (hxs hvs)
          · exact Or.inr ⟨v, hv, hvs, hvj⟩

private theorem maskOfSet_testBit_iff (s : Finset (Fin 11)) (j : Nat) :
    (maskOfSet s).testBit j = true ↔ ∃ v : Fin 11, v ∈ s ∧ v.val = j := by
  unfold maskOfSet
  rw [foldl_or_testBit]
  simp [List.mem_finRange]

private theorem maskOfSet_injective : Function.Injective maskOfSet := by
  intro s₁ s₂ hEq
  ext v
  have hbit : (maskOfSet s₁).testBit v.val = true ↔ (maskOfSet s₂).testBit v.val = true := by
    rw [hEq]
  rw [maskOfSet_testBit_iff, maskOfSet_testBit_iff] at hbit
  constructor
  · intro hv
    obtain ⟨w, hw, hval⟩ := hbit.mp ⟨v, hv, rfl⟩
    exact (Fin.ext hval) ▸ hw
  · intro hv
    obtain ⟨w, hw, hval⟩ := hbit.mpr ⟨v, hv, rfl⟩
    exact (Fin.ext hval) ▸ hw

private theorem b13FaceMask_eq (a b c : Fin 11) :
    b13FaceMask a.val b.val c.val = maskOfSet (vertices (triangle (a, b) c)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [maskOfSet_testBit_iff, vertices_triangle]
  unfold b13FaceMask
  simp only [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((rfl | rfl) | rfl)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩
  · rintro ⟨v, (rfl | rfl | rfl), rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl

private theorem b13Act_eq (code : Fin 36) (v : Fin 11) :
    b13Act code.val v.val = (act code v).val := by
  unfold b13Act act
  dsimp only
  by_cases hlt : v.val < 9
  · simp only [hlt, ↓reduceIte, ↓reduceDIte]
    by_cases hf : code.val / 18 = 0 <;> simp [hf]
  · simp only [hlt, ↓reduceIte, ↓reduceDIte]
    by_cases hm : code.val % 2 = 0 <;> simp [hm]

private theorem b13MoveWord_go_testBit_iff (actCode : Fin 36) (raw : Nat) (j : Nat) :
    ∀ r ≤ 11, ∀ acc : Nat,
      (b13MoveWord.go actCode.val raw r acc).testBit j = true ↔
        (acc.testBit j = true ∨
          ∃ v : Fin 11, 11 - r ≤ v.val ∧ raw.testBit v.val = true ∧ (act actCode v).val = j) := by
  intro r hr
  induction r with
  | zero =>
      intro acc
      unfold b13MoveWord.go
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨v, hv, _, _⟩)
        · exact h
        · omega
  | succ r ih =>
      intro acc
      unfold b13MoveWord.go
      dsimp only
      rw [ih (by omega)]
      let v0 : Fin 11 := ⟨11 - (r + 1), by omega⟩
      have hv0 : b13Act actCode.val (11 - (r + 1)) = (act actCode v0).val := b13Act_eq actCode v0
      by_cases htb : raw.testBit (11 - (r + 1)) = true
      · simp only [htb, ↓reduceIte, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
          Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, hv0]
        constructor
        · rintro ((ha | hj0) | ⟨v, hv, hrb, ha⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨v0, le_refl _, htb, hj0⟩
          · exact Or.inr ⟨v, by omega, hrb, ha⟩
        · rintro (ha | ⟨v, hv, hrb, ha⟩)
          · exact Or.inl (Or.inl ha)
          · by_cases heq : v.val = 11 - (r + 1)
            · have hvEq : v = v0 := Fin.ext heq
              subst hvEq
              exact Or.inl (Or.inr ha)
            · exact Or.inr ⟨v, by omega, hrb, ha⟩
      · simp only [htb]
        constructor
        · rintro (ha | ⟨v, hv, hrb, ha⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨v, by omega, hrb, ha⟩
        · rintro (ha | ⟨v, hv, hrb, ha⟩)
          · exact Or.inl ha
          · by_cases heq : v.val = 11 - (r + 1)
            · rw [heq] at hrb; exact False.elim (htb hrb)
            · exact Or.inr ⟨v, by omega, hrb, ha⟩

private theorem b13MoveWord_eq (actCode : Fin 36) (raw : Nat) :
    b13MoveWord actCode.val raw =
      maskOfSet (((Finset.univ : Finset (Fin 11)).filter (fun v => raw.testBit v.val)).image (act actCode)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  unfold b13MoveWord
  rw [b13MoveWord_go_testBit_iff actCode raw j 11 (le_refl _) 0, maskOfSet_testBit_iff]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, Nat.sub_self, Nat.zero_le, true_and,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ]
  constructor
  · rintro ⟨v, hrb, ha⟩
    exact ⟨act actCode v, ⟨v, hrb, rfl⟩, ha⟩
  · rintro ⟨w, ⟨v, hrb, rfl⟩, ha⟩
    exact ⟨v, hrb, ha⟩

private theorem b13PatternMasks_go_mem (patIdx : Fin 52) (actCode : Fin 36) (m : Nat) :
    ∀ r ≤ 11,
      m ∈ b13PatternMasks.go DiskCovering.N24.Lower.B13.CoreData.patterns patIdx.val actCode.val r ↔
        ∃ j : Fin 11, 11 - r ≤ j.val ∧
          m = maskOfSet (((Finset.univ : Finset (Fin 11)).filter (fun v =>
            (DiskCovering.N24.Lower.B13.CoreData.patterns.getD (patIdx.val * 11 + j.val) 0).toNat.testBit v.val)).image (act actCode)) := by
  intro r hr
  induction r with
  | zero =>
      simp only [b13PatternMasks.go, List.not_mem_nil, Nat.sub_zero, false_iff, not_exists]
      intro j hj; omega
  | succ r ih =>
      unfold b13PatternMasks.go
      dsimp only
      rw [List.mem_cons, ih (by omega), b13MoveWord_eq actCode]
      let j0 : Fin 11 := ⟨11 - (r + 1), by omega⟩
      constructor
      · rintro (rfl | ⟨j, hj, hm⟩)
        · exact ⟨j0, le_refl _, rfl⟩
        · exact ⟨j, by omega, hm⟩
      · rintro ⟨j, hj, hm⟩
        by_cases heq : j.val = 11 - (r + 1)
        · have hjEq : j = j0 := Fin.ext heq
          subst hjEq
          exact Or.inl hm
        · exact Or.inr ⟨j, by omega, hm⟩

private theorem b13BinSearch_go_some (dir : Array Int) (target : Nat) :
    ∀ fuel lo hi row, hi < dir.size →
      b13BinSearch.go dir target lo hi fuel = some row →
        ∃ idx : Nat, ∃ hidx : idx < dir.size, dir[idx] = row ∧ row.toNat / 4096 = target := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [b13BinSearch.go] at h
  | succ fuel ih =>
      intro lo hi row hhi h
      unfold b13BinSearch.go at h
      split at h
      · contradiction
      · next hle =>
          dsimp only at h
          have hmid : (lo + hi) / 2 < dir.size := by omega
          have hget : dir.getD ((lo + hi) / 2) 0 = dir[(lo + hi) / 2] := by
            simp [Array.getD, hmid]
          rw [hget] at h
          split at h
          · next heq =>
              injection h with hrow
              subst hrow
              exact ⟨(lo + hi) / 2, hmid, rfl, beq_iff_eq.mp heq⟩
          · split at h
            · exact ih ((lo + hi) / 2 + 1) hi row hhi h
            · split at h
              · contradiction
              · exact ih lo ((lo + hi) / 2 - 1) row (by omega) h

private theorem b13BinSearch_some (dir : Array Int) (target : Nat) (row : Int)
    (h : b13BinSearch dir target = some row) :
    ∃ idx : Nat, ∃ hidx : idx < dir.size, dir[idx] = row ∧ row.toNat / 4096 = target := by
  unfold b13BinSearch at h
  split at h
  · contradiction
  · next hne =>
      have hpos : 0 < dir.size := Nat.pos_of_ne_zero (by simpa using hne)
      exact b13BinSearch_go_some dir target 20 0 (dir.size - 1) row (by omega) h

private theorem array_binSearchAux_eq_some_of_mem {α : Type} (keyOf : α → Nat)
    (as : Array α) (target : α)
    (hStrict : ∀ i j, (hij : i < j) → (hj : j < as.size) → keyOf (as[i]'(by omega)) < keyOf as[j])
    (idx : Nat) (hidx : idx < as.size) (hKey : keyOf as[idx] = keyOf target)
    (lo : Fin (as.size + 1)) (hi : Fin as.size) (hle : lo.val ≤ hi.val)
    (hLo : lo.val ≤ idx) (hHi : idx ≤ hi.val) :
    DiskCovering.N24.Lower.Exact.SortedArraySearch.searchRange (fun x y => decide (keyOf x < keyOf y)) as target lo hi hle =
      some as[idx] := by
  induction hd : hi.val - lo.val using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
      rw [DiskCovering.N24.Lower.Exact.SortedArraySearch.searchRange.eq_1]
      split
      · next hltD =>
          have hlt : keyOf as[(lo.val + hi.val) / 2] < keyOf target := of_decide_eq_true hltD
          have hm_lt : (lo.val + hi.val) / 2 < as.size := by omega
          have hmid_lt : (lo.val + hi.val) / 2 < idx := by
            by_contra hge
            have hle' : idx ≤ (lo.val + hi.val) / 2 := Nat.le_of_not_lt hge
            rcases Nat.eq_or_lt_of_le hle' with heq | hlt'
            · simp only [← heq] at hlt; rw [hKey] at hlt; exact Nat.lt_irrefl _ hlt
            · have hst := hStrict idx ((lo.val + hi.val) / 2) hlt' hm_lt
              rw [hKey] at hst
              exact Nat.lt_asymm hlt hst
          have h' : (lo.val + hi.val) / 2 + 1 ≤ hi.val := by omega
          simp only [h', ↓reduceDIte]
          exact ih (hi.val - ((lo.val + hi.val) / 2 + 1)) (by omega)
            ⟨(lo.val + hi.val) / 2 + 1, by omega⟩ hi h' (by dsimp only; omega) hHi rfl
      · next hnotlt =>
          have hle1 : keyOf target ≤ keyOf as[(lo.val + hi.val) / 2] :=
            Nat.le_of_not_lt (fun h => hnotlt (decide_eq_true h))
          have hm_lt : (lo.val + hi.val) / 2 < as.size := by omega
          split
          · next hgtD =>
              have hgt : keyOf target < keyOf as[(lo.val + hi.val) / 2] := of_decide_eq_true hgtD
              have hidx_lt : idx < (lo.val + hi.val) / 2 := by
                by_contra hge
                have hle' : (lo.val + hi.val) / 2 ≤ idx := Nat.le_of_not_lt hge
                rcases Nat.eq_or_lt_of_le hle' with heq | hlt'
                · simp only [heq] at hgt; rw [hKey] at hgt; exact Nat.lt_irrefl _ hgt
                · have hst := hStrict ((lo.val + hi.val) / 2) idx hlt' hidx
                  rw [hKey] at hst
                  exact Nat.lt_asymm hgt hst
              have hnot : ¬ ((lo.val + hi.val) / 2 = 0 ∨ (lo.val + hi.val) / 2 - 1 < lo.val) := by omega
              simp only [hnot, ↓reduceDIte]
              exact ih (((lo.val + hi.val) / 2 - 1) - lo.val) (by omega)
                lo ⟨(lo.val + hi.val) / 2 - 1, by omega⟩ (by dsimp only; omega) hLo (by dsimp only; omega) rfl
          · next hnotgt =>
              have hle2 : keyOf as[(lo.val + hi.val) / 2] ≤ keyOf target :=
                Nat.le_of_not_lt (fun h => hnotgt (decide_eq_true h))
              have hEqKey : keyOf as[(lo.val + hi.val) / 2] = keyOf as[idx] := by omega
              have hEqIdx : (lo.val + hi.val) / 2 = idx := by
                rcases Nat.lt_trichotomy ((lo.val + hi.val) / 2) idx with hlt' | heq | hgt'
                · exact False.elim (Nat.ne_of_lt (hStrict _ idx hlt' hidx) hEqKey)
                · exact heq
                · exact False.elim (Nat.ne_of_gt (hStrict idx _ hgt' hm_lt) hEqKey)
              congr 1
              simp only [hEqIdx]

private theorem directory_strict_adj :
    (List.range (DiskCovering.N24.Lower.B13.CoreData.directory.size - 1)).all (fun i =>
      decide ((DiskCovering.N24.Lower.B13.CoreData.directory.getD i 0).toNat / 4096 <
              (DiskCovering.N24.Lower.B13.CoreData.directory.getD (i + 1) 0).toNat / 4096)) = true := by
  native_decide

private theorem directory_strict_sorted :
    ∀ i j, (hij : i < j) → (hj : j < DiskCovering.N24.Lower.B13.CoreData.directory.size) →
      (DiskCovering.N24.Lower.B13.CoreData.directory[i]'(by omega)).toNat / 4096 < DiskCovering.N24.Lower.B13.CoreData.directory[j].toNat / 4096 := by
  have hadj : ∀ k, (hk : k + 1 < DiskCovering.N24.Lower.B13.CoreData.directory.size) →
      (DiskCovering.N24.Lower.B13.CoreData.directory[k]'(by omega)).toNat / 4096 < DiskCovering.N24.Lower.B13.CoreData.directory[k + 1].toNat / 4096 := by
    intro k hk
    have hmem : k ∈ List.range (DiskCovering.N24.Lower.B13.CoreData.directory.size - 1) := List.mem_range.mpr (by omega)
    have h := of_decide_eq_true (List.all_eq_true.mp directory_strict_adj k hmem)
    simpa [Array.getD, show k < DiskCovering.N24.Lower.B13.CoreData.directory.size by omega, hk] using h
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
      by_cases hEq : i = j
      · subst hEq; exact hadj i hj
      · exact Nat.lt_trans (ih (by omega) (by omega)) (hadj j hj)

private theorem b13Lookup_sound {faces : List (Nat × Nat × Nat)} {P : Family (Fin 11)}
    (hF : FaceListOk faces P)
    (hL : b13Lookup DiskCovering.N24.Lower.B13.CoreData.patterns DiskCovering.N24.Lower.B13.CoreData.routing DiskCovering.N24.Lower.B13.CoreData.directory faces = true) :
    DiskCovering.N24.Lower.B13.CoreDirectory.lookup P = true := by
  unfold b13Lookup at hL
  dsimp only at hL
  rw [b13KeyOfFaces_eq hF] at hL
  cases hbs : b13BinSearch DiskCovering.N24.Lower.B13.CoreData.directory (DiskCovering.N24.Lower.B13.CoreDirectory.key P) with
  | none =>
      rw [hbs] at hL; contradiction
  | some row =>
      rw [hbs] at hL
      obtain ⟨idx, hidx, hdirEq, hrowKey⟩ := b13BinSearch_some DiskCovering.N24.Lower.B13.CoreData.directory _ row hbs
      have hArrBin :
          DiskCovering.N24.Lower.Exact.SortedArraySearch.search DiskCovering.N24.Lower.B13.CoreData.directory (Int.ofNat (4096 * DiskCovering.N24.Lower.B13.CoreDirectory.key P))
            (fun x y => decide (x.toNat / 4096 < y.toNat / 4096)) = some row := by
        unfold DiskCovering.N24.Lower.Exact.SortedArraySearch.search
        have hpos : 0 < DiskCovering.N24.Lower.B13.CoreData.directory.size := by omega
        simp only [hpos, ↓reduceDIte]
        have hkeyEq : DiskCovering.N24.Lower.B13.CoreData.directory[idx].toNat / 4096 =
            (Int.ofNat (4096 * DiskCovering.N24.Lower.B13.CoreDirectory.key P)).toNat / 4096 := by
          rw [hdirEq, hrowKey]
          change DiskCovering.N24.Lower.B13.CoreDirectory.key P = (4096 * DiskCovering.N24.Lower.B13.CoreDirectory.key P) / 4096
          omega
        rw [array_binSearchAux_eq_some_of_mem (fun x : Int => x.toNat / 4096)
          DiskCovering.N24.Lower.B13.CoreData.directory (Int.ofNat (4096 * DiskCovering.N24.Lower.B13.CoreDirectory.key P))
          directory_strict_sorted idx hidx hkeyEq _ _ _
          (by dsimp only; omega) (by dsimp only; omega), hdirEq]
      unfold DiskCovering.N24.Lower.B13.CoreDirectory.lookup
      rw [hArrBin]
      dsimp only at hL
      split at hL
      · next hk =>
          unfold DiskCovering.N24.Lower.B13.CoreDirectory.matchRow
          simp only [hk, ↓reduceDIte, decide_eq_true_eq]
          simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hL
          rcases hL with ⟨hfp, hpf⟩
          let r := (DiskCovering.N24.Lower.B13.CoreData.routing.getD (row.toNat % 4096) 0).toNat
          let patIdx : Fin 52 := ⟨r / 36 % 52, Nat.mod_lt _ (by decide)⟩
          let actCode : Fin 36 := ⟨r % 36, Nat.mod_lt _ (by decide)⟩
          have hfMasks : ∀ m,
              m ∈ faces.map (fun t => b13FaceMask t.1 t.2.1 t.2.2) ↔
                m ∈ (P.image vertices).image maskOfSet := by
            intro m
            rcases hF with ⟨hValid, _, hSet⟩
            simp only [List.mem_map, Finset.mem_image]
            constructor
            · rintro ⟨t, ht, rfl⟩
              obtain ⟨h1, h2, h3, _, _, _⟩ := hValid t ht
              have hmemP : toFace t ∈ P := by
                rw [← hSet, List.mem_toFinset]
                exact List.mem_map_of_mem ht
              refine ⟨vertices (toFace t), ⟨toFace t, hmemP, rfl⟩, ?_⟩
              simp only [toFace, h1, h2, h3, and_self, ↓reduceDIte]
              exact (b13FaceMask_eq ⟨t.1, h1⟩ ⟨t.2.1, h2⟩ ⟨t.2.2, h3⟩).symm
            · rintro ⟨s, ⟨f, hfP, rfl⟩, rfl⟩
              rw [← hSet, List.mem_toFinset, List.mem_map] at hfP
              rcases hfP with ⟨t, ht, rfl⟩
              obtain ⟨h1, h2, h3, _, _, _⟩ := hValid t ht
              refine ⟨t, ht, ?_⟩
              simp only [toFace, h1, h2, h3, and_self, ↓reduceDIte]
              exact b13FaceMask_eq ⟨t.1, h1⟩ ⟨t.2.1, h2⟩ ⟨t.2.2, h3⟩
          have hpMasks : ∀ m,
              m ∈ b13PatternMasks DiskCovering.N24.Lower.B13.CoreData.patterns patIdx.val actCode.val ↔
                m ∈ (DiskCovering.N24.Lower.B13.CoreDirectory.shapeAt ⟨row.toNat % 4096, hk⟩).image maskOfSet := by
            intro m
            unfold b13PatternMasks
            rw [b13PatternMasks_go_mem patIdx actCode m 11 (le_refl _)]
            simp only [Nat.sub_self, Nat.zero_le, true_and, DiskCovering.N24.Lower.B13.CoreDirectory.shapeAt,
              DiskCovering.N24.Lower.B13.CoreDirectory.pattern, DiskCovering.N24.Lower.B13.CoreDirectory.route, Finset.mem_image, Finset.mem_univ,
              true_and]
            constructor
            · rintro ⟨j, rfl⟩
              exact ⟨_, ⟨j, rfl⟩, rfl⟩
            · rintro ⟨s, ⟨j, rfl⟩, rfl⟩
              exact ⟨j, rfl⟩
          have himgEq : (P.image vertices).image maskOfSet =
              (DiskCovering.N24.Lower.B13.CoreDirectory.shapeAt ⟨row.toNat % 4096, hk⟩).image maskOfSet := by
            ext m
            constructor
            · intro hm
              exact (hpMasks m).mp (hfp m ((hfMasks m).mpr hm))
            · intro hm
              exact (hfMasks m).mp (hpf m ((hpMasks m).mpr hm))
          exact Finset.image_injective maskOfSet_injective himgEq
      · contradiction

/-! ### State invariant and main search soundness theorem -/

private structure B13Inv (usedLo usedHi revLo revHi : UInt64) (inc : Array Nat)
    (faces : List (Nat × Nat × Nat)) (P : Family (Fin 11)) : Prop where
  used : ∀ a b : Fin 11, b13HasBit usedLo usedHi (b13EdgeIdx a.val b.val) = decide ((a, b) ∈ edges P)
  rev : ∀ a b : Fin 11, b13HasBit revLo revHi (b13EdgeIdx a.val b.val) = decide ((b, a) ∈ edges P)
  incSize : inc.size = 11
  incVal : ∀ i : Fin 11, inc.getD i.val 0 = (incident P i).card
  facesOk : FaceListOk faces P

private theorem setBang_size (arr : Array Nat) (i v : Nat) : (arr.set! i v).size = arr.size := by
  exact Array.size_setIfInBounds

private theorem setBang_getD (arr : Array Nat) {i j : Nat} (_hi : i < arr.size) (hj : j < arr.size) (v : Nat) :
    (arr.set! i v).getD j 0 = if j = i then v else arr.getD j 0 := by
  have hj' : j < (arr.setIfInBounds i v).size := by rw [Array.size_setIfInBounds]; exact hj
  change (arr.setIfInBounds i v).getD j 0 = if j = i then v else arr.getD j 0
  simp only [Array.getD, hj', hj, ↓reduceDIte]
  change (arr.setIfInBounds i v)[j]'hj' = if j = i then v else arr[j]'hj
  rw [Array.getElem_setIfInBounds (hj := hj)]
  by_cases hji : j = i
  · subst hji; simp
  · have hij : i ≠ j := Ne.symm hji
    simp [hji, hij]

private theorem b13AddTriangle_inv {usedLo usedHi revLo revHi : UInt64} {inc : Array Nat}
    {faces : List (Nat × Nat × Nat)} {P : Family (Fin 11)}
    (hInv : B13Inv usedLo usedHi revLo revHi inc faces P)
    {a b v : Fin 11} (hElig : eligible nineRim P (a, b) v = true) :
    let (uL', uH', rL', rH', inc') := b13AddTriangle usedLo usedHi revLo revHi inc a.val b.val v.val
    B13Inv uL' uH' rL' rH' inc' ((a.val, b.val, v.val) :: faces) (insert (triangle (a, b) v) P) := by
  have hEligP := of_decide_eq_true hElig
  rcases hEligP with ⟨hab, hav, hbv, hdisj⟩
  have hNotMem : triangle (a, b) v ∉ P := by
    intro hmem
    have he : (a, b) ∈ edges P := Finset.mem_biUnion.mpr ⟨triangle (a, b) v, hmem, by simp [triangle]⟩
    exact Finset.disjoint_left.mp hdisj (by simp [triangle]) (Finset.mem_union_left _ he)
  have hedges : ∀ x y : Fin 11,
      ((x, y) ∈ edges (insert (triangle (a, b) v) P)) ↔
        ((x, y) = (v, a) ∨ (x, y) = (b, v) ∨ (x, y) = (a, b) ∨ (x, y) ∈ edges P) := by
    intro x y
    simp only [edges, Finset.biUnion_insert, Finset.mem_union, id_eq, triangle, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hedgeIdxEq : ∀ x y p q : Fin 11,
      (b13EdgeIdx x.val y.val = b13EdgeIdx p.val q.val) ↔ (x, y) = (p, q) := by
    intro x y p q
    unfold b13EdgeIdx
    constructor
    · intro h
      have hx : x.val = p.val := by omega
      have hy : y.val = q.val := by omega
      exact Prod.ext (Fin.ext hx) (Fin.ext hy)
    · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
  dsimp only [b13AddTriangle, b13AddEdgePair]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [b13HasBit_setBit _ _ (by unfold b13EdgeIdx; omega) (by unfold b13EdgeIdx; omega),
        b13HasBit_setBit _ _ (by unfold b13EdgeIdx; omega) (by unfold b13EdgeIdx; omega),
        b13HasBit_setBit _ _ (by unfold b13EdgeIdx; omega) (by unfold b13EdgeIdx; omega),
        hInv.used x y]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, hedgeIdxEq, hedges]
  · intro x y
    rw [b13HasBit_setBit _ _ (by unfold b13EdgeIdx; omega) (by unfold b13EdgeIdx; omega),
        b13HasBit_setBit _ _ (by unfold b13EdgeIdx; omega) (by unfold b13EdgeIdx; omega),
        b13HasBit_setBit _ _ (by unfold b13EdgeIdx; omega) (by unfold b13EdgeIdx; omega),
        hInv.rev x y]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, hedgeIdxEq, hedges]
    have hs1 : ((x, y) = (a, v)) ↔ ((y, x) = (v, a)) := by simp [Prod.mk.injEq, and_comm]
    have hs2 : ((x, y) = (v, b)) ↔ ((y, x) = (b, v)) := by simp [Prod.mk.injEq, and_comm]
    have hs3 : ((x, y) = (b, a)) ↔ ((y, x) = (a, b)) := by simp [Prod.mk.injEq, and_comm]
    simp only [hs1, hs2, hs3]
  · simp [hInv.incSize]
  · intro i
    have hs0 : inc.size = 11 := hInv.incSize
    have hs1 : (inc.set! a.val (inc.getD a.val 0 + 1)).size = 11 := by rw [setBang_size, hs0]
    have hs2 : ((inc.set! a.val (inc.getD a.val 0 + 1)).set! b.val
        ((inc.set! a.val (inc.getD a.val 0 + 1)).getD b.val 0 + 1)).size = 11 := by
      rw [setBang_size, hs1]
    rw [setBang_getD _ (by omega) (by omega),
        setBang_getD _ (by omega) (by omega),
        setBang_getD _ (by omega) (by omega),
        setBang_getD _ (by omega) (by omega),
        setBang_getD _ (by omega) (by omega),
        setBang_getD _ (by omega) (by omega)]
    have hincCard : (incident (insert (triangle (a, b) v) P) i).card =
        if i = a ∨ i = b ∨ i = v then (incident P i).card + 1 else (incident P i).card := by
      unfold incident
      rw [Finset.filter_insert]
      have hvmem : (i ∈ (triangle (a, b) v).image Prod.fst) ↔ (i = a ∨ i = b ∨ i = v) := by
        change (i ∈ vertices (triangle (a, b) v)) ↔ _
        rw [vertices_triangle]; simp
      split
      · next hin =>
          have hnotInc : triangle (a, b) v ∉ P.filter (fun f => i ∈ f.image Prod.fst) :=
            fun h => hNotMem (Finset.mem_filter.mp h).1
          rw [Finset.card_insert_of_notMem hnotInc]
          simp [hvmem.mp hin]
      · next hnin =>
          simp [mt hvmem.mpr hnin]
    rw [hincCard]
    have hab' : b.val ≠ a.val := fun h => hab (Fin.ext h.symm)
    have hav' : v.val ≠ a.val := fun h => hav (Fin.ext h.symm)
    have hbv' : v.val ≠ b.val := fun h => hbv (Fin.ext h.symm)
    by_cases hiv : i = v
    · subst hiv; simp [hInv.incVal, hav', hbv']
    · have hiv' : i.val ≠ v.val := fun h => hiv (Fin.ext h)
      by_cases hib : i = b
      · subst hib; simp [hInv.incVal, hab', hiv']
      · have hib' : i.val ≠ b.val := fun h => hib (Fin.ext h)
        by_cases hia : i = a
        · subst hia; simp [hInv.incVal, hiv', hib']
        · have hia' : i.val ≠ a.val := fun h => hia (Fin.ext h)
          simp [hInv.incVal, hiv', hib', hia', hiv, hib, hia]
  · rcases hInv.facesOk with ⟨hValid, hNodup, hSet⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨a.isLt, b.isLt, v.isLt,
          fun h => hab (Fin.ext h), fun h => hav (Fin.ext h), fun h => hbv (Fin.ext h)⟩
      · exact hValid t ht'
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hNodup⟩
      have htf : toFace (a.val, b.val, v.val) = triangle (a, b) v := by
        simp [toFace, a.isLt, b.isLt, v.isLt]
      rw [htf]
      intro hmem
      exact hNotMem (by rw [← hSet, List.mem_toFinset]; exact hmem)
    · rw [List.map_cons, List.toFinset_cons, hSet]
      have htf : toFace (a.val, b.val, v.val) = triangle (a, b) v := by
        simp [toFace, a.isLt, b.isLt, v.isLt]
      rw [htf]

private theorem b13Search_sound :
    ∀ n usedLo usedHi revLo revHi inc faces P,
      B13Inv usedLo usedHi revLo revHi inc faces P →
      b13Search DiskCovering.N24.Lower.B13.CoreData.patterns DiskCovering.N24.Lower.B13.CoreData.routing DiskCovering.N24.Lower.B13.CoreData.directory
        n usedLo usedHi revLo revHi inc faces = true →
      check (List.finRange 11) nineRim keep lookup n P = true := by
  intro n
  induction n with
  | zero =>
      intro usedLo usedHi revLo revHi inc faces P hInv hSearch
      unfold b13Search at hSearch
      dsimp only at hSearch
      have hPend := b13HasBit_pending usedLo usedHi revLo revHi P hInv.used hInv.rev
      have hKeep := b13Keep_eq _ _ inc P 0 hPend hInv.incVal
      unfold check
      rw [← hKeep]
      by_cases hk : b13Keep (b13PendingMasks usedLo usedHi revLo revHi).1
          (b13PendingMasks usedLo usedHi revLo revHi).2 inc 0 = true
      · simp only [hk, ↓reduceIte] at hSearch ⊢
        exact b13Lookup_sound hInv.facesOk hSearch
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
  | succ n ih =>
      intro usedLo usedHi revLo revHi inc faces P hInv hSearch
      unfold b13Search at hSearch
      dsimp only at hSearch
      have hPend := b13HasBit_pending usedLo usedHi revLo revHi P hInv.used hInv.rev
      have hKeep := b13Keep_eq _ _ inc P (n + 1) hPend hInv.incVal
      have hFirst := b13FirstBit_eq _ _ (pending nineRim P) hPend
      unfold check
      rw [← hKeep]
      by_cases hk : b13Keep (b13PendingMasks usedLo usedHi revLo revHi).1
          (b13PendingMasks usedLo usedHi revLo revHi).2 inc (n + 1) = true
      · simp only [hk, ↓reduceIte] at hSearch ⊢
        cases hCh : choice (List.finRange 11) nineRim P with
        | none => rfl
        | some e =>
            have hCh' : ((edgeOrder (List.finRange 11)).find?
                (fun x => decide (x ∈ pending nineRim P))) = some e := hCh
            rw [hCh', Option.map_some] at hFirst
            rw [hFirst] at hSearch
            dsimp only at hSearch
            rw [b13AllV_eq_true_iff _ 11 (le_refl _)] at hSearch
            rw [List.all_eq_true]
            intro v _
            have hv := hSearch v (Nat.zero_le _)
            have hEl := b13Eligible_eq usedLo usedHi P hInv.used e.1 e.2 v
            rw [hEl] at hv
            by_cases hElT : eligible nineRim P e v = true
            · simp only [hElT, ↓reduceIte] at hv ⊢
              exact ih _ _ _ _ _ _ _ (b13AddTriangle_inv hInv hElT) hv
            · simp only [hElT, Bool.false_eq_true, ↓reduceIte]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]

private theorem b13CheckAll_native :
    b13CheckAll DiskCovering.N24.Lower.B13.CoreData.patterns DiskCovering.N24.Lower.B13.CoreData.routing DiskCovering.N24.Lower.B13.CoreData.directory = true := by
  native_decide

theorem checked : check (List.finRange 11) nineRim keep lookup 11 ∅ = true := by
  have hInit : B13Inv 0 0 0 0 (Array.replicate 11 0) [] (∅ : Family (Fin 11)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      rw [b13HasBit_zero (by unfold b13EdgeIdx; omega)]
      simp [edges]
    · intro a b
      rw [b13HasBit_zero (by unfold b13EdgeIdx; omega)]
      simp [edges]
    · simp
    · intro i
      simp [Array.getD, i.isLt, incident]
    · refine ⟨by simp, by simp, by simp⟩
  exact b13Search_sound 11 0 0 0 0 (Array.replicate 11 0) [] ∅ hInit b13CheckAll_native

theorem actual {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : DiskCovering.N24.Lower.B13.Central.Patch D)
    (L : Labels D C) (hu : R ≤ comparisonRadius) (hb : D.B = 13) (hm : D.m = 24) :
    ∃ i : Fin 52, ∃ a : Fin 36, (family D C L).image vertices = pattern i a := by
  exact lookup_sound (transfers D C L hu hb hm lookup checked)

theorem actual_index {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : DiskCovering.N24.Lower.B13.Central.Patch D)
    (L : Labels D C) (hu : R ≤ comparisonRadius) (hb : D.B = 13) (hm : D.m = 24) :
    ∃ k : Fin 1728, (family D C L).image vertices = shapeAt k :=
  lookup_index (transfers D C L hu hb hm lookup checked)

end DiskCovering.N24.Lower.B13.CoreCatalogue
