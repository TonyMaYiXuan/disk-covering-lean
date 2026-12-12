module

public import DiskCovering.N29.Lower.Residual.Bridge.Census
public import DiskCovering.N29.Lower.Residual.Bridge.RealAll
public import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Residual.Bridge.Census
meta import DiskCovering.N29.Lower.Residual.Bridge.RealAll
meta import DiskCovering.N29.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Census
open DiskCovering.N29.Lower.Residual.Receiver (edges offset route)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification
open scoped BigOperators Classical
noncomputable section

def population := (List.finRange 9).all family

@[no_expose] def familyMissOnly (miss : Fin 9) : Bool :=
  (choices 11 (17 - ∑ j, ordinaryIndex miss j)).all fun l =>
    let a := l.toArray
    if miss.val < 8 && a.getD (miss.val + 3) 0 != 0 then true
    else checkWordFast (asWordArr miss a)

@[no_expose] def populationFast : Bool :=
  family 8 && (List.finRange 8).all fun m => familyMissOnly ⟨m.val, by omega⟩

@[csimp] theorem population_eq_fast : population = populationFast := by
  apply Bool.eq_iff_iff.mpr
  unfold population populationFast
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const]
  constructor
  · intro hall
    refine ⟨hall 8, fun m => ?_⟩
    unfold familyMissOnly
    rw [List.all_eq_true]
    intro l hl
    dsimp only
    split_ifs
    · rfl
    · rw [asWordArr_eq, ← checkWord_eq_fast (asWord_sum_eq_17 ⟨m.val, by omega⟩ hl)]
      exact List.all_eq_true.mp (hall ⟨m.val, by omega⟩) l hl
  · rintro ⟨h8, hrest⟩ miss
    by_cases hlt : miss.val < 8
    · have hm := List.all_eq_true.mp (hrest ⟨miss.val, hlt⟩)
      unfold family
      rw [List.all_eq_true]
      intro l hl
      have hspec := hm l hl
      dsimp only at hspec
      by_cases hz : l.toArray.getD (miss.val + 3) 0 = 0
      · have hcond : (miss.val < 8 && (l.toArray.getD (miss.val + 3) 0 != 0)) = false := by
          simp [hlt, hz]
        simp only [hcond, Bool.false_eq_true, ite_false] at hspec
        rw [asWordArr_eq, ← checkWord_eq_fast (asWord_sum_eq_17 miss hl)] at hspec
        exact hspec
      · have hpos : 1 ≤ l[miss.val + 3]?.getD 0 := by
          have : l.toArray.getD (miss.val + 3) 0 = l[miss.val + 3]?.getD 0 := by
            rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
          omega
        have hsum17 := asWord_sum_eq_17 miss hl
        have hlow : ∀ j : Run, ordinaryIndex 8 j ≤ asWord miss l j := by
          intro j
          unfold asWord ordinaryIndex
          by_cases hj1 : j = 1
          · subst hj1; simp
          · by_cases hj3 : 3 ≤ j.val
            · by_cases hjm : j.val = miss.val + 3
              · simp only [hj1, ite_false, hjm, ne_eq, not_true_eq_false, and_false, zero_add]
                split_ifs <;> omega
              · have hne8 : j.val ≠ (8 : Fin 9).val + 3 := by omega
                simp only [hj1, ite_false, hj3, hne8, hjm, ne_eq, not_false_eq_true,
                  and_self, ite_true]
                omega
            · simp [hj1, hj3]
        let l' := List.ofFn (fun j : Run => asWord miss l j - ordinaryIndex 8 j)
        have hcopy : asWord 8 l' = asWord miss l := by
          funext j
          unfold asWord
          dsimp only [l']
          rw [List.getElem?_ofFn]
          simp only [j.isLt, dite_true, Option.getD_some]
          exact Nat.add_sub_of_le (hlow j)
        have hsum' : l'.sum = 17 - ∑ j, ordinaryIndex 8 j := by
          have hs : l'.sum = ∑ j, (asWord miss l j - ordinaryIndex 8 j) := List.sum_ofFn
          have hadd : l'.sum + ∑ j, ordinaryIndex 8 j = 17 := by
            rw [hs, ← Finset.sum_add_distrib]
            simpa only [Nat.sub_add_cancel (hlow _)] using hsum17
          omega
        have hmem : l' ∈ choices 11 (17 - ∑ j, ordinaryIndex 8 j) := by
          have hc : l' ∈ choices l'.length l'.sum := by
            clear hcopy hsum'
            induction l' with
            | nil => simp [choices]
            | cons x xs ih =>
              simp only [List.length_cons, List.sum_cons, choices, List.mem_flatMap]
              refine ⟨x, List.mem_range.mpr (by omega), ?_⟩
              rw [show x + xs.sum - x = xs.sum by omega]
              exact List.mem_map.mpr ⟨xs, ih, rfl⟩
          have hlen' : l'.length = 11 := by simp [l']
          rwa [hlen', hsum'] at hc
        rw [← hcopy]
        exact List.all_eq_true.mp h8 l' hmem
    · have h8eq : miss = 8 := Fin.ext (by omega)
      subst h8eq; exact h8

/-! ### Native `N29Native.Census.checkPopulation` soundness bridge -/

private theorem nk_allRangeFrom_iff (lo len : Nat) (p : Nat → Bool) :
    DiskCovering.N29.Lower.NativeKernel.Simplex.allRangeFrom lo len p = true ↔
      ∀ i, lo ≤ i → i < lo + len → p i = true := by
  induction len generalizing lo with
  | zero =>
    simp only [DiskCovering.N29.Lower.NativeKernel.Simplex.allRangeFrom, true_iff]
    intro i h1 h2; omega
  | succ k ih =>
    simp only [DiskCovering.N29.Lower.NativeKernel.Simplex.allRangeFrom, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hrest⟩ i hlo hhi
      by_cases heq : i = lo
      · subst heq; exact h0
      · exact hrest i (by omega) (by omega)
    · intro h
      exact ⟨h lo le_rfl (by omega), fun i h1 h2 => h i (by omega) (by omega)⟩

private theorem nk_walkNat_eq : ∀ j : Run, DiskCovering.N29.Lower.NativeKernel.Census.walkNat j.val = (walk j).val := by decide
private theorem nk_flipRunNat_eq : ∀ j : Run, DiskCovering.N29.Lower.NativeKernel.Census.flipRunNat j.val = (flipRun j).val := by decide
private theorem nk_pow18_eq (k : Nat) (hk : k ≤ 10) : DiskCovering.N29.Lower.NativeKernel.Census.pow18 k = 18 ^ k := by
  interval_cases k <;> decide

private theorem nk_wordKey_eq {g : Run → ℕ} {ga : Array Nat} (hga : ∀ j : Run, ga.getD j.val 0 = g j) :
    DiskCovering.N29.Lower.NativeKernel.Census.wordKey ga = key g := by
  unfold DiskCovering.N29.Lower.NativeKernel.Census.wordKey key
  have haux : ∀ n (hn : n ≤ 11), DiskCovering.N29.Lower.NativeKernel.Census.wordKeyAux ga n = ∑ j ∈ Finset.range n, g (Fin.ofNat 11 j) * 18 ^ (10 - j) := by
    intro n hn
    induction n with
    | zero => simp [DiskCovering.N29.Lower.NativeKernel.Census.wordKeyAux]
    | succ k ih =>
      rw [DiskCovering.N29.Lower.NativeKernel.Census.wordKeyAux, ih (by omega), Finset.sum_range_succ, nk_pow18_eq (10 - k) (by omega)]
      have hlt : k < 11 := by omega
      have hfin : (Fin.ofNat 11 k : Run) = ⟨k, hlt⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hlt])
      rw [hfin, hga ⟨k, hlt⟩]
  rw [haux 11 le_rfl, ← Fin.sum_univ_eq_sum_range (fun i => g (Fin.ofNat 11 i) * 18 ^ (10 - i)) 11]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : Fin.ofNat 11 j.val = j := Fin.ext (by simp)
  rw [this]

private theorem nk_reflectedKey_eq {g : Run → ℕ} {ga : Array Nat} (hga : ∀ j : Run, ga.getD j.val 0 = g j) :
    DiskCovering.N29.Lower.NativeKernel.Census.reflectedKey ga = key (reflected g) := by
  unfold DiskCovering.N29.Lower.NativeKernel.Census.reflectedKey key reflected
  have haux : ∀ n (hn : n ≤ 11),
      DiskCovering.N29.Lower.NativeKernel.Census.reflectedKeyAux ga n = ∑ j ∈ Finset.range n, g (flipRun (Fin.ofNat 11 j)) * 18 ^ (10 - j) := by
    intro n hn
    induction n with
    | zero => simp [DiskCovering.N29.Lower.NativeKernel.Census.reflectedKeyAux]
    | succ k ih =>
      rw [DiskCovering.N29.Lower.NativeKernel.Census.reflectedKeyAux, ih (by omega), Finset.sum_range_succ, nk_pow18_eq (10 - k) (by omega)]
      have hlt : k < 11 := by omega
      have hfin : (Fin.ofNat 11 k : Run) = ⟨k, hlt⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hlt])
      rw [hfin, nk_flipRunNat_eq ⟨k, hlt⟩, hga (flipRun ⟨k, hlt⟩)]
  rw [haux 11 le_rfl, ← Fin.sum_univ_eq_sum_range (fun i => g (flipRun (Fin.ofNat 11 i)) * 18 ^ (10 - i)) 11]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : Fin.ofNat 11 j.val = j := Fin.ext (by simp)
  rw [this]; rfl

private theorem nk_testBit_one_shiftLeft (k x : Nat) : (1 <<< k).testBit x = (x == k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : x = k
  · subst h; simp
  · have h' : k ≠ x := Ne.symm h
    simp [h, h']

private theorem nk_set_getD_27 (arr : Array Nat) (hsz : arr.size = 27) (idx : Nat) (hidx : idx < 27)
    (val y : Nat) :
    (arr.set! idx val).size = 27 ∧
      (arr.set! idx val).getD y 0 = if y = idx then val else arr.getD y 0 := by
  constructor
  · simp [Array.set!, hsz]
  · rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds]
    by_cases hy : y = idx
    · subst hy
      rw [ite_eq_left rfl, ite_eq_left (by omega), Option.getD_some, ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm hy), ite_eq_right hy]

private theorem nk_addTri27_spec (adj : Array Nat) (hsz : adj.size = 27)
    (a b c : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) :
    (DiskCovering.N29.Lower.NativeKernel.Census.addTri27 adj a.val b.val c.val).size = 27 ∧
      ∀ x y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site,
        DiskCovering.N29.Lower.NativeKernel.Census.edge27 (DiskCovering.N29.Lower.NativeKernel.Census.addTri27 adj a.val b.val c.val) x.val y.val =
          (DiskCovering.N29.Lower.NativeKernel.Census.edge27 adj x.val y.val ||
            decide (x ∈ ({a, b, c} : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) ∧ y ∈ ({a, b, c} : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site))) := by
  unfold DiskCovering.N29.Lower.NativeKernel.Census.addTri27 DiskCovering.N29.Lower.NativeKernel.Census.edge27
  dsimp only
  set m := (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val)
  have hm : ∀ z : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site, m.testBit z.val = decide (z ∈ ({a, b, c} : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site)) := by
    intro z
    simp only [m, Nat.testBit_or, nk_testBit_one_shiftLeft, Finset.mem_insert, Finset.mem_singleton]
    have hiff : ∀ u v : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site, (u.val == v.val) = decide (u = v) := fun u v => by
      by_cases h : u = v
      · subst h; simp
      · have h' : u.val ≠ v.val := fun e => h (Fin.ext e); simp [h, h']
    rw [hiff z a, hiff z b, hiff z c]
    by_cases ha : z = a <;> by_cases hb : z = b <;> by_cases hc : z = c <;> simp [ha, hb, hc]
  set adj1 := adj.set! a.val (adj.getD a.val 0 ||| m)
  have h1 := nk_set_getD_27 adj hsz a.val a.isLt (adj.getD a.val 0 ||| m)
  set adj2 := adj1.set! b.val (adj1.getD b.val 0 ||| m)
  have h2 := nk_set_getD_27 adj1 (h1 0).1 b.val b.isLt (adj1.getD b.val 0 ||| m)
  set adj3 := adj2.set! c.val (adj2.getD c.val 0 ||| m)
  have h3 := nk_set_getD_27 adj2 (h2 0).1 c.val c.isLt (adj2.getD c.val 0 ||| m)
  refine ⟨(h3 0).1, fun x y => ?_⟩
  rw [(h3 x.val).2]
  have hstep : ∀ (u : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) (A : Array Nat),
      ((if x.val = u.val then A.getD u.val 0 ||| m else A.getD x.val 0).testBit y.val) =
        ((A.getD x.val 0).testBit y.val || (decide (x = u) && decide (y ∈ ({a, b, c} : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site)))) := by
    intro u A
    by_cases hxu : x = u
    · subst hxu; simp [Nat.testBit_or, hm]
    · have hxu' : x.val ≠ u.val := fun e => hxu (Fin.ext e)
      simp [hxu, hxu']
  rw [hstep c adj2, (h2 x.val).2, hstep b adj1, (h1 x.val).2, hstep a adj]
  by_cases ha : x = a <;> by_cases hb : x = b <;> by_cases hc : x = c <;>
    by_cases hy : y ∈ ({a, b, c} : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) <;>
    simp [ha, hb, hc, hy, Finset.mem_insert, Finset.mem_singleton]

open scoped Fin.NatCast in
private theorem nk_addSideLoop_spec (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.S) (s : Nat) :
    ∀ n adj, adj.size = 27 →
      let res := DiskCovering.N29.Lower.NativeKernel.Census.addSideLoop w.val s n adj
      res.size = 27 ∧ ∀ x y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site,
        DiskCovering.N29.Lower.NativeKernel.Census.edge27 res x.val y.val = true ↔
          (DiskCovering.N29.Lower.NativeKernel.Census.edge27 adj x.val y.val = true ∨
            ∃ k < n,
              let u : Slot := ((s + k : Nat) : Slot)
              x ∈ ({DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner w, DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer u, DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (u + 1)} : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) ∧
              y ∈ ({DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner w, DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer u, DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (u + 1)} : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site))
  | 0, adj, hsz => ⟨hsz, fun _ _ => by simp [DiskCovering.N29.Lower.NativeKernel.Census.addSideLoop]⟩
  | n + 1, adj, hsz => by
    dsimp only [DiskCovering.N29.Lower.NativeKernel.Census.addSideLoop]
    have ih := nk_addSideLoop_spec w s n adj hsz
    set adj' := DiskCovering.N29.Lower.NativeKernel.Census.addSideLoop w.val s n adj
    set u : Slot := ((s + n : Nat) : Slot)
    have hu : (s + n) % 17 = u.val := (Fin.val_natCast (n := 17) (s + n)).symm
    have hu1 : ((s + n) % 17 + 1) % 17 = (u + 1).val := by
      rw [Fin.val_add, ← hu]; rfl
    have h1 : w.val = (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner w).val := rfl
    have h2 : 10 + (s + n) % 17 = (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer u).val := by simp [DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer, hu]
    have h3 : 10 + ((s + n) % 17 + 1) % 17 = (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (u + 1)).val := by simp [DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer, hu1]
    rw [h1, h2, h3]
    have htri := nk_addTri27_spec adj' ih.1 (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner w) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer u) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (u + 1))
    refine ⟨htri.1, fun x y => ?_⟩
    rw [htri.2 x y, Bool.or_eq_true, decide_eq_true_eq, ih.2 x y]
    constructor
    · rintro ((h0 | ⟨k, hk, hxy⟩) | hxy)
      · exact Or.inl h0
      · exact Or.inr ⟨k, by omega, hxy⟩
      · exact Or.inr ⟨n, by omega, hxy⟩
    · rintro (h0 | ⟨k, hk, hxy⟩)
      · exact Or.inl (Or.inl h0)
      · by_cases hkn : k = n
        · subst hkn; exact Or.inr hxy
        · exact Or.inl (Or.inr ⟨k, by omega, hxy⟩)

open scoped Fin.NatCast in
private theorem nk_buildAdjSides_spec {g : Run → ℕ} {ga : Array Nat}
    (hga : ∀ j : Run, ga.getD j.val 0 = g j) :
    ∀ n j s adj, j + n = 11 → s = ∑ i ∈ Finset.range j, g (i : Run) → adj.size = 27 →
      let res := DiskCovering.N29.Lower.NativeKernel.Census.buildAdjSides ga j s adj n
      res.size = 27 ∧ ∀ x y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site,
        DiskCovering.N29.Lower.NativeKernel.Census.edge27 res x.val y.val = true ↔
          (DiskCovering.N29.Lower.NativeKernel.Census.edge27 adj x.val y.val = true ∨
            ∃ r : Run, j ≤ r.val ∧ ∃ k < g r,
              let u : Slot := ((startAt g r + k : Nat) : Slot)
              x ∈ ({DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk r), DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer u, DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (u + 1)} : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) ∧
              y ∈ ({DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk r), DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer u, DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (u + 1)} : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site))
  | 0, j, s, adj, hjn, _, hsz =>
    ⟨hsz, fun _ _ => by simp [DiskCovering.N29.Lower.NativeKernel.Census.buildAdjSides]; intro r hr; omega⟩
  | n + 1, j, s, adj, hjn, hs, hsz => by
    dsimp only [DiskCovering.N29.Lower.NativeKernel.Census.buildAdjSides]
    set jr : Run := ⟨j, by omega⟩
    have hgj : ga.getD j 0 = g jr := hga jr
    have hsj : s = startAt g jr := hs
    have hwj : DiskCovering.N29.Lower.NativeKernel.Census.walkNat j = (walk jr).val := nk_walkNat_eq jr
    rw [hgj, hwj]
    have hside := nk_addSideLoop_spec (walk jr) s (g jr) adj hsz
    have hs' : s + g jr = ∑ i ∈ Finset.range (j + 1), g (i : Run) := by
      rw [Finset.sum_range_succ, ← hs]
      have hcast : ((j : Nat) : Run) = jr := Fin.ext (by simp [jr, Nat.mod_eq_of_lt jr.isLt])
      rw [hcast]
    have ih := nk_buildAdjSides_spec hga n (j + 1) (s + g jr) _ (by omega) hs' hside.1
    refine ⟨ih.1, fun x y => ?_⟩
    rw [ih.2 x y, hside.2 x y]
    constructor
    · rintro ((h0 | ⟨k, hk, hxy⟩) | ⟨r, hr, k, hk, hxy⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨jr, le_rfl, k, hk, by simpa [hsj] using hxy⟩
      · exact Or.inr ⟨r, by omega, k, hk, hxy⟩
    · rintro (h0 | ⟨r, hr, k, hk, hxy⟩)
      · exact Or.inl (Or.inl h0)
      · by_cases hrj : r.val = j
        · have heq : r = jr := Fin.ext hrj
          subst heq
          exact Or.inl (Or.inr ⟨k, hk, by simpa [hsj] using hxy⟩)
        · exact Or.inr ⟨r, by omega, k, hk, hxy⟩

open scoped Fin.NatCast in
private theorem nk_buildAdjSwitches_spec {g : Run → ℕ} {ga : Array Nat}
    (hga : ∀ j : Run, ga.getD j.val 0 = g j) :
    ∀ n j s adj, j + n = 11 → s = ∑ i ∈ Finset.range j, g (i : Run) → adj.size = 27 →
      let res := DiskCovering.N29.Lower.NativeKernel.Census.buildAdjSwitches ga j s adj n
      res.size = 27 ∧ ∀ x y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site,
        DiskCovering.N29.Lower.NativeKernel.Census.edge27 res x.val y.val = true ↔
          (DiskCovering.N29.Lower.NativeKernel.Census.edge27 adj x.val y.val = true ∨
            ∃ r : Run, j ≤ r.val ∧
              let u : Slot := ((startAt g r + g r : Nat) : Slot)
              x ∈ ({DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk r), DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk (r + 1)), DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer u} : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) ∧
              y ∈ ({DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk r), DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk (r + 1)), DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer u} : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site))
  | 0, j, s, adj, hjn, _, hsz =>
    ⟨hsz, fun _ _ => by simp [DiskCovering.N29.Lower.NativeKernel.Census.buildAdjSwitches]; intro r hr; omega⟩
  | n + 1, j, s, adj, hjn, hs, hsz => by
    dsimp only [DiskCovering.N29.Lower.NativeKernel.Census.buildAdjSwitches]
    set jr : Run := ⟨j, by omega⟩
    have hgj : ga.getD j 0 = g jr := hga jr
    have hsj : s = startAt g jr := hs
    have hw1 : DiskCovering.N29.Lower.NativeKernel.Census.walkNat j = (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk jr)).val := nk_walkNat_eq jr
    have hsucc : (j + 1) % 11 = (jr + 1).val := by simp [jr, Fin.val_add]
    have hw2 : DiskCovering.N29.Lower.NativeKernel.Census.walkNat ((j + 1) % 11) = (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk (jr + 1))).val := by
      rw [hsucc]; exact nk_walkNat_eq (jr + 1)
    set u : Slot := ((startAt g jr + g jr : Nat) : Slot)
    have hu : 10 + (s + g jr) % 17 = (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer u).val := by
      rw [DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer, hsj, (Fin.val_natCast (n := 17) (startAt g jr + g jr)).symm]
    rw [hgj, hw1, hw2, hu]
    have htri := nk_addTri27_spec adj hsz (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk jr)) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk (jr + 1))) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer u)
    have hs' : s + g jr = ∑ i ∈ Finset.range (j + 1), g (i : Run) := by
      rw [Finset.sum_range_succ, ← hs]
      have hcast : ((j : Nat) : Run) = jr := Fin.ext (by simp [jr, Nat.mod_eq_of_lt jr.isLt])
      rw [hcast]
    have ih := nk_buildAdjSwitches_spec hga n (j + 1) (s + g jr) _ (by omega) hs' htri.1
    refine ⟨ih.1, fun x y => ?_⟩
    rw [ih.2 x y, htri.2 x y, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((h0 | hxy) | ⟨r, hr, hxy⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨jr, le_rfl, hxy⟩
      · exact Or.inr ⟨r, by omega, hxy⟩
    · rintro (h0 | ⟨r, hr, hxy⟩)
      · exact Or.inl (Or.inl h0)
      · by_cases hrj : r.val = j
        · have heq : r = jr := Fin.ext hrj
          subst heq
          exact Or.inl (Or.inr hxy)
        · exact Or.inr ⟨r, by omega, hxy⟩

private theorem nk_buildAdj27_iff {g : Run → ℕ} {ga : Array Nat}
    (hga : ∀ j : Run, ga.getD j.val 0 = g j) (x y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) :
    DiskCovering.N29.Lower.NativeKernel.Census.edge27 (DiskCovering.N29.Lower.NativeKernel.Census.buildAdj27 ga) x.val y.val = true ↔ DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.edge (centers g) x y := by
  unfold DiskCovering.N29.Lower.NativeKernel.Census.buildAdj27
  dsimp only
  have h0sz : (Array.replicate 27 (0 : Nat)).size = 27 := by simp
  have h1 := nk_buildAdjSides_spec hga 11 0 0 (Array.replicate 27 0) rfl (by simp) h0sz
  have h2 := nk_buildAdjSwitches_spec hga 11 0 0 _ rfl (by simp) h1.1
  rw [h2.2 x y, h1.2 x y]
  have h0e : DiskCovering.N29.Lower.NativeKernel.Census.edge27 (Array.replicate 27 0) x.val y.val = false := by
    unfold DiskCovering.N29.Lower.NativeKernel.Census.edge27
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left x.isLt, Option.getD_some,
      Nat.zero_testBit]
  rw [h0e]
  simp only [Bool.false_eq_true, false_or, Nat.zero_le, true_and]
  unfold DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.edge centers
  constructor
  · rintro (⟨r, k, hk, hx, hy⟩ | ⟨r, hx, hy⟩)
    · refine ⟨⟨_, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩)⟩, hx, hy⟩
    · refine ⟨⟨_, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)⟩, hx, hy⟩
  · rintro ⟨⟨f, hf⟩, hx, hy⟩
    rcases Finset.mem_union.mp hf with hside | hsw
    · obtain ⟨r, _, hk⟩ := Finset.mem_biUnion.mp hside
      obtain ⟨k, hkr, rfl⟩ := Finset.mem_image.mp hk
      exact Or.inl ⟨r, k, Finset.mem_range.mp hkr, hx, hy⟩
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hsw
      exact Or.inr ⟨r, hx, hy⟩

private theorem nk_binarySearch_eq (code : Nat) :
    ∀ n lo hi, DiskCovering.N29.Lower.NativeKernel.Census.binarySearch routes code n lo hi = binary code n lo hi
  | 0, _, _ => rfl
  | n + 1, lo, hi => by
    unfold DiskCovering.N29.Lower.NativeKernel.Census.binarySearch binary
    by_cases hlt : lo < hi
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      dsimp only
      have hf0 : (routes.getD (2 * ((lo + hi) / 2) / 2048) #[]).getD (2 * ((lo + hi) / 2) % 2048) 0 =
          field (2 * ((lo + hi) / 2)) := rfl
      have hf1 : (routes.getD ((2 * ((lo + hi) / 2) + 1) / 2048) #[]).getD ((2 * ((lo + hi) / 2) + 1) % 2048) 0 =
          field (2 * ((lo + hi) / 2) + 1) := rfl
      rw [hf0]
      by_cases heq : (code : Int) = field (2 * ((lo + hi) / 2))
      · have hbeq : ((code : Int) == field (2 * ((lo + hi) / 2))) = true := by simp [heq]
        rw [hbeq, ite_eq_left heq]; simp only [ite_true]; exact hf1
      · have hbeq : ((code : Int) == field (2 * ((lo + hi) / 2))) = false := by simp [heq]
        rw [hbeq]; simp only [Bool.false_eq_true, ite_false, ite_eq_right heq]
        split_ifs
        · exact nk_binarySearch_eq code n lo ((lo + hi) / 2)
        · exact nk_binarySearch_eq code n ((lo + hi) / 2 + 1) hi
    · rw [ite_eq_right hlt, ite_eq_right hlt]

private theorem nk_endOwner_eq {g : Run → ℕ} {adj : Array Nat}
    (hadj : ∀ x y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site, DiskCovering.N29.Lower.NativeKernel.Census.edge27 adj x.val y.val = true ↔ DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.edge (centers g) x y)
    (s : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.S) (j : Slot) :
    DiskCovering.N29.Lower.NativeKernel.Census.endOwner27 adj s.val j.val = (endOwner (centers g) s j).val := by
  unfold DiskCovering.N29.Lower.NativeKernel.Census.endOwner27 endOwner
  have h := hadj (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner s) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer j)
  change DiskCovering.N29.Lower.NativeKernel.Census.edge27 adj s.val (10 + j.val) = true ↔ _ at h
  by_cases he : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.edge (centers g) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner s) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer j)
  · rw [h.mpr he, ite_eq_left he]; rfl
  · rw [Bool.eq_false_iff.mpr (mt h.mp he), ite_eq_right he]; simp only [Bool.false_eq_true, ite_false]
    have hp : ∀ u : Slot, (prevOwner u).val = (u.val + 16) % 17 := by decide
    exact (hp j).symm

private theorem nk_next17_val : ∀ u : Slot, (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.next17 u).val = (u.val + 1) % 17 := by decide

private theorem nk_finRotate_val : ∀ {n : Nat} (fi : Fin n),
    (finRotate n fi).val = if fi.val + 1 < n then fi.val + 1 else 0
  | 0, fi => Fin.elim0 fi
  | m + 1, fi => by
    by_cases h1 : fi.val < m
    · have hrot := finRotate_of_lt (n := m) h1
      have hfi : (⟨fi.val, h1.trans_le m.le_succ⟩ : Fin (m + 1)) = fi := Fin.ext rfl
      rw [hfi] at hrot
      rw [ite_eq_left (by omega)]
      exact congrArg Fin.val hrot
    · have him : fi.val = m := by omega
      have hfi : fi = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
      rw [hfi, ite_eq_right (by omega)]
      exact congrArg Fin.val (finRotate_last' (n := m))

private theorem nk_checkRejectLoop_sound {g : Run → ℕ} {adj : Array Nat}
    (hadj : ∀ x y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site, DiskCovering.N29.Lower.NativeKernel.Census.edge27 adj x.val y.val = true ↔ DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.edge (centers g) x y)
    (k : Nat) (i : Nat) (acc : Int)
    (h : DiskCovering.N29.Lower.NativeKernel.Census.checkRejectLoop edges adj (offset k) (width k) i acc = true) :
    (∀ fi : Fin (width k), i ≤ fi.val →
      DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Admissible (centers g) (slot k fi) (slot k (finRotate _ fi)) (guard (centers g) k fi)) ∧
    (acc : ℚ) / 1000000000 +
      (∑ fi : Fin (width k),
        if i ≤ fi.val then DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost (slot k fi) (slot k (finRotate _ fi)) (guard (centers g) k fi) else 0) < 0 := by
  induction hd : width k - i generalizing i acc with
  | zero =>
    have hge : ¬ i < width k := by omega
    unfold DiskCovering.N29.Lower.NativeKernel.Census.checkRejectLoop at h
    rw [ite_eq_right hge] at h
    have hneg : acc < 0 := of_decide_eq_true h
    refine ⟨fun fi hfi => by omega, ?_⟩
    have hsum0 : (∑ fi : Fin (width k),
        if i ≤ fi.val then DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost (slot k fi) (slot k (finRotate _ fi)) (guard (centers g) k fi) else 0) = 0 :=
      Finset.sum_eq_zero fun fi _ => ite_eq_right (by omega)
    rw [hsum0, add_zero]
    have : (acc : ℚ) < 0 := by exact_mod_cast hneg
    linarith
  | succ d ih =>
    have hlt : i < width k := by omega
    unfold DiskCovering.N29.Lower.NativeKernel.Census.checkRejectLoop at h
    rw [ite_eq_left hlt] at h
    dsimp only at h
    set fi : Fin (width k) := ⟨i, hlt⟩
    set fj : Fin (width k) := finRotate (width k) fi
    have hfj_val : fj.val = if i + 1 < width k then i + 1 else 0 := nk_finRotate_val fi
    have hci : (edges.getD (offset k + i) 0).toNat = code k fi := rfl
    have hcn : (edges.getD (offset k + (if i + 1 < width k then i + 1 else 0)) 0).toNat = code k fj := by
      rw [← hfj_val]; rfl
    have ha : (code k fi / 112) % 17 = (slot k fi).val := by simp [slot]
    have hb : (code k fj / 112) % 17 = (slot k fj).val := by simp [slot]
    set a := slot k fi
    set b := slot k fj
    set n := code k fi % 112
    have hsplit_sum :
        (∑ fx : Fin (width k),
          if i ≤ fx.val then DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost (slot k fx) (slot k (finRotate _ fx)) (guard (centers g) k fx) else 0) =
        DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost a b (guard (centers g) k fi) +
        (∑ fx : Fin (width k),
          if i + 1 ≤ fx.val then DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost (slot k fx) (slot k (finRotate _ fx)) (guard (centers g) k fx) else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fi)]
      simp only [fi, le_refl, ite_true]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fi)]
      simp only [fi, show ¬ (i + 1 ≤ i) by omega, ite_false, zero_add]
      refine Finset.sum_congr rfl fun fx hfx => ?_
      have hne : fx.val ≠ i := fun e => (Finset.mem_erase.mp hfx).1 (Fin.ext e)
      by_cases hle : i ≤ fx.val
      · rw [ite_eq_left hle, ite_eq_left (by omega)]
      · rw [ite_eq_right hle, ite_eq_right (by omega)]
    have hwrap : ∀ p q : Slot, ((if q.val < p.val then (1000000000 : Int) else 0 : Int) : ℚ) / 1000000000 = DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.wrap p q := by
      intro p q; unfold DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.wrap; split_ifs <;> norm_num
    rw [hci, hcn, ha, hb] at h
    by_cases hn0 : n = 0
    · have hgd : guard (centers g) k fi = .forward := by unfold guard; simp [n, hn0]
      have h0b : (n == 0) = true := by simp [hn0]
      rw [h0b] at h; simp only [ite_true] at h
      split at h
      next hba =>
        have hba' : b = DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.next17 a := Fin.ext (by rw [nk_next17_val]; exact beq_iff_eq.mp hba)
        obtain ⟨hadm_rest, hsum_rest⟩ := ih (i + 1) _ h (by omega)
        refine ⟨fun fx hfx => ?_, ?_⟩
        · by_cases heq : fx.val = i
          · have : fx = fi := Fin.ext heq; subst this
            rw [hgd]; exact hba'
          · exact hadm_rest fx (by omega)
        · rw [hsplit_sum, hgd]
          have hcost : ((71150021 - if b.val < a.val then (1000000000 : Int) else 0 : Int) : ℚ) / 1000000000 =
              DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost a b .forward := by
            rw [DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost, Int.cast_sub, sub_div, hwrap a b]; norm_num [arcTurnCap]
          rw [Int.cast_add, add_div, hcost] at hsum_rest
          linarith
      next => simp at h
    · have h0b : (n == 0) = false := by simp [hn0]
      rw [h0b] at h; simp only [Bool.false_eq_true, ite_false] at h
      by_cases hn1 : n = 1
      · have hgd : guard (centers g) k fi = .backward := by unfold guard; simp [n, hn1]
        have h1b : (n == 1) = true := by simp [hn1]
        rw [h1b] at h; simp only [ite_true] at h
        split at h
        next hab =>
          have hab' : a = DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.next17 b := Fin.ext (by rw [nk_next17_val]; exact beq_iff_eq.mp hab)
          obtain ⟨hadm_rest, hsum_rest⟩ := ih (i + 1) _ h (by omega)
          refine ⟨fun fx hfx => ?_, ?_⟩
          · by_cases heq : fx.val = i
            · have : fx = fi := Fin.ext heq; subst this
              rw [hgd]; exact hab'
            · exact hadm_rest fx (by omega)
          · rw [hsplit_sum, hgd]
            have hcost : ((if a.val < b.val then (1000000000 : Int) else 0 : Int) : ℚ) / 1000000000 =
                DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost a b .backward := by
              rw [DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost, hwrap b a]
            rw [Int.cast_add, add_div, hcost] at hsum_rest
            linarith
        next => simp at h
      · have h1b : (n == 1) = false := by simp [hn1]
        rw [h1b] at h; simp only [Bool.false_eq_true, ite_false] at h
        set wide : Bool := decide (12 ≤ n)
        set x : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.S := Fin.ofNat 10 (if n < 12 then n - 2 else (n - 12) / 10)
        set y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.S := if n < 12 then x else Fin.ofNat 10 (n - 12)
        have hx_val : (if n < 12 then n - 2 else (n - 12) / 10) % 10 = x.val := by simp [x]
        have hy_val : (if n < 12 then x.val else (n - 12) % 10) = y.val := by
          split_ifs with h12 <;> simp [x, y, h12]
        have hgd : guard (centers g) k fi = .rod wide x y (endOwner (centers g) x a) (endOwner (centers g) y b) := by
          unfold guard
          simp only [show ¬ (code k fi % 112 = 0) from hn0, show ¬ (code k fi % 112 = 1) from hn1, ite_false]
          rfl
        rw [hx_val, hy_val, nk_endOwner_eq hadj x a, nk_endOwner_eq hadj y b] at h
        set okCond : Bool :=
          DiskCovering.N29.Lower.NativeKernel.Census.edge27 adj x.val (10 + (endOwner (centers g) x a).val) &&
          ((endOwner (centers g) x a).val == a.val || ((endOwner (centers g) x a).val + 1) % 17 == a.val) &&
          DiskCovering.N29.Lower.NativeKernel.Census.edge27 adj y.val (10 + (endOwner (centers g) y b).val) &&
          ((endOwner (centers g) y b).val == b.val || ((endOwner (centers g) y b).val + 1) % 17 == b.val) &&
          (if wide = true then x.val != y.val && DiskCovering.N29.Lower.NativeKernel.Census.edge27 adj x.val y.val
           else x.val == y.val) &&
          decide ((((b.val + 17 - a.val) % 17 : Nat) : Int) * 71150021 <
            1000000000 - if wide = true then 346987971 else 231569790)
        cases hok : okCond with
        | false => simp [hok] at h
        | true =>
          simp only [hok, ite_true] at h
          obtain ⟨hadm_rest, hsum_rest⟩ := ih (i + 1) _ h (by omega)
          have hadm_cur : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Admissible (centers g) a b (guard (centers g) k fi) := by
            rw [hgd]
            unfold DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Admissible DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.CanSee
            dsimp only [okCond] at hok
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
            obtain ⟨⟨⟨⟨⟨he1, ha1⟩, he2⟩, hb1⟩, hxy⟩, hcut⟩ := hok
            refine ⟨⟨(hadj (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner x) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer _)).mp he1, ?_⟩,
                    ⟨(hadj (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner y) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer _)).mp he2, ?_⟩, ?_, ?_⟩
            · rcases ha1 with e | e
              · exact Or.inl (Fin.ext e)
              · exact Or.inr (Fin.ext (by rw [nk_next17_val]; exact e))
            · rcases hb1 with e | e
              · exact Or.inl (Fin.ext e)
              · exact Or.inr (Fin.ext (by rw [nk_next17_val]; exact e))
            · cases hw : wide
              · simp only [hw, Bool.false_eq_true, ite_false] at hxy ⊢
                exact Fin.ext (beq_iff_eq.mp hxy)
              · simp only [hw, ite_true, Bool.and_eq_true, bne_iff_ne] at hxy ⊢
                exact ⟨fun e => hxy.1 (congrArg Fin.val e), (hadj (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner x) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner y)).mp hxy.2⟩
            · have hcut' : (((steps a b : Nat) : ℚ) * (71150021 : ℚ)) < (1000000000 : ℚ) - (if wide then 346987971 else 231569790) := by
                have hst : (b.val + 17 - a.val) % 17 = steps a b := rfl
                rw [hst] at hcut
                cases hw : wide <;> simp only [hw, Bool.false_eq_true, ite_false, ite_true] at hcut ⊢ <;> exact_mod_cast hcut
              cases hw : wide <;> simp only [hw, Bool.false_eq_true, ite_false, ite_true] at hcut' ⊢ <;>
                unfold turnLimit arcTurnCap <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith
          refine ⟨fun fx hfx => ?_, ?_⟩
          · by_cases heq : fx.val = i
            · have : fx = fi := Fin.ext heq; subst this; exact hadm_cur
            · exact hadm_rest fx (by omega)
          · rw [hsplit_sum, hgd]
            have hcost : (((if wide then (346987971 : Int) else 231569790) -
                if b.val < a.val then (1000000000 : Int) else 0 : Int) : ℚ) / 1000000000 =
                DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost a b (.rod wide x y (endOwner (centers g) x a) (endOwner (centers g) y b)) := by
              rw [DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost, Int.cast_sub, sub_div, hwrap a b]
              cases wide <;> norm_num [turnLimit]
            rw [Int.cast_add, add_div, hcost] at hsum_rest
            linarith

private theorem nk_rejectWord_sound {g : Run → ℕ} {ga : Array Nat}
    (hga : ∀ j : Run, ga.getD j.val 0 = g j) (k : Nat)
    (h : DiskCovering.N29.Lower.NativeKernel.Census.rejectWord offsets edges ga k = true) : reject g k = true := by
  unfold DiskCovering.N29.Lower.NativeKernel.Census.rejectWord at h
  have hspec := nk_checkRejectLoop_sound (nk_buildAdj27_iff hga) k 0 0 h
  unfold reject DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Check
  apply decide_eq_true
  refine ⟨fun fi => hspec.1 fi (Nat.zero_le _), ?_⟩
  have hsum := hspec.2
  simp only [Int.cast_zero, zero_div, zero_add, Nat.zero_le, ite_true] at hsum
  exact hsum

private theorem nk_checkWord_sound {g : Run → ℕ} {ga : Array Nat}
    (hga : ∀ j : Run, ga.getD j.val 0 = g j) (hsum : ∑ j, g j = 17)
    (h : DiskCovering.N29.Lower.NativeKernel.Census.checkWord routes offsets edges DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.index ga = true) :
    checkWord g = true := by
  unfold DiskCovering.N29.Lower.NativeKernel.Census.checkWord at h
  unfold checkWord
  rw [nk_wordKey_eq hga, nk_reflectedKey_eq hga] at h
  by_cases hle : key g ≤ key (reflected g)
  · rw [ite_eq_left hle] at h ⊢
    rw [matches_false_eq_true g, matches_reflected_true g hsum, Bool.true_and, Bool.true_and]
    unfold destination address
    rw [nk_binarySearch_eq (key g) 18 0 106992] at h
    set ref := binary (key g) 18 0 106992
    by_cases hneg : ref < 0
    · rw [ite_eq_left hneg] at h ⊢
      exact nk_rejectWord_sound hga (-1 - ref).toNat h
    · rw [ite_eq_right hneg] at h ⊢
      by_cases hpos : 0 < ref ∧ ref.toNat ≤ 8204
      · have hposB : (decide (0 < ref) && decide (ref.toNat ≤ 8204)) = true := by simp [hpos]
        rw [dite_eq_left hpos]
        simp only [hposB, ite_true] at h
        apply decide_eq_true
        intro j
        have hall := (nk_allRangeFrom_iff 0 11 _).mp h j.val (Nat.zero_le _) (by omega)
        have heq := beq_iff_eq.mp hall
        rw [hga j, nk_pow18_eq (10 - j.val) (by omega)] at heq
        unfold DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.key
        exact heq
      · have hposB : (decide (0 < ref) && decide (ref.toNat ≤ 8204)) = false := by
          by_cases h1 : 0 < ref
          · have h2 : ¬ ref.toNat ≤ 8204 := fun h2 => hpos ⟨h1, h2⟩
            simp [h1, h2]
          · simp [h1]
        simp only [hposB, Bool.false_eq_true, ite_false] at h
  · rw [ite_eq_right hle]

private theorem nk_ordinaryIndexNat_eq (miss : Fin 9) (j : Run) :
    DiskCovering.N29.Lower.NativeKernel.Census.ordinaryIndexNat miss.val j.val = ordinaryIndex miss j := by
  unfold DiskCovering.N29.Lower.NativeKernel.Census.ordinaryIndexNat ordinaryIndex
  by_cases hj1 : j = 1
  · subst hj1; simp
  · have hj1v : j.val ≠ 1 := fun e => hj1 (Fin.ext e)
    have hbeq : (j.val == 1) = false := by simp [hj1v]
    rw [hbeq, ite_eq_right hj1]; simp only [Bool.false_eq_true, ite_false]
    by_cases h3 : 3 ≤ j.val ∧ j.val ≠ miss.val + 3
    · simp [h3]
    · have hf : (decide (3 ≤ j.val) && (j.val != miss.val + 3)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]; tauto
      rw [hf, ite_eq_right h3]; simp

private theorem nk_checkChoices_sound (miss : Fin 9) :
    ∀ k rem (ga : Array Nat), k ≤ 11 → ga.size = 11 →
      DiskCovering.N29.Lower.NativeKernel.Census.checkChoices routes offsets edges DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.index miss.val k rem ga = true →
      ∀ l ∈ choices k rem,
        (miss.val < 8 → ∀ j : Nat, j < k → (11 - k) + j = miss.val + 3 → l[j]?.getD 0 = 0) →
        ∀ g : Run → ℕ, (∑ j, g j = 17) →
          (∀ j : Run, j.val < 11 - k → ga.getD j.val 0 = g j) →
          (∀ j : Run, 11 - k ≤ j.val → g j = ordinaryIndex miss j + l[j.val - (11 - k)]?.getD 0) →
          checkWord g = true
  | 0, rem, ga, _, _, hchk, l, hl, _, g, hsum, hpre, _ => by
    unfold DiskCovering.N29.Lower.NativeKernel.Census.checkChoices at hchk
    unfold choices at hl
    split_ifs at hl with hrem
    · have hrb : (rem == 0) = true := by simp [hrem]
      rw [hrb] at hchk; simp only [ite_true] at hchk
      exact nk_checkWord_sound (fun j => hpre j (by omega)) hsum hchk
    · simp at hl
  | k + 1, rem, ga, hk, hsz, hchk, l, hl, hmiss, g, hsum, hpre, hsuf => by
    simp only [choices, List.mem_flatMap, List.mem_range, List.mem_map] at hl
    obtain ⟨a, ha, xs, hxs, rfl⟩ := hl
    unfold DiskCovering.N29.Lower.NativeKernel.Census.checkChoices at hchk
    dsimp only at hchk
    set idx := 10 - k
    have hidx_eq : idx = 11 - (k + 1) := by omega
    set gidx : Run := ⟨idx, by omega⟩
    have hgidx_val : gidx.val = idx := rfl
    have hga_idx : ordinaryIndex miss gidx + a = g gidx := by
      have := hsuf gidx (by omega)
      have hsub : gidx.val - (11 - (k + 1)) = 0 := by omega
      rw [hsub] at this
      simpa using this.symm
    have hbase : DiskCovering.N29.Lower.NativeKernel.Census.ordinaryIndexNat miss.val idx = ordinaryIndex miss gidx :=
      nk_ordinaryIndexNat_eq miss gidx
    have hpre_next : ∀ (val : Nat), val = g gidx →
        ∀ j : Run, j.val < 11 - k → (ga.set! idx val).getD j.val 0 = g j := by
      intro val hval j hj
      rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      by_cases hji : j.val = idx
      · rw [ite_eq_left hji.symm, ite_eq_left (by omega), Option.getD_some, hval]
        exact congrArg g (Fin.ext hji.symm)
      · rw [ite_eq_right (Ne.symm hji), ← Array.getD_eq_getD_getElem?]
        exact hpre j (by omega)
    have hsuf_next : ∀ j : Run, 11 - k ≤ j.val → g j = ordinaryIndex miss j + xs[j.val - (11 - k)]?.getD 0 := by
      intro j hj
      have := hsuf j (by omega)
      have hsub : j.val - (11 - (k + 1)) = (j.val - (11 - k)) + 1 := by omega
      rw [hsub] at this
      simpa using this
    have hmiss_next : miss.val < 8 → ∀ j : Nat, j < k → (11 - k) + j = miss.val + 3 → xs[j]?.getD 0 = 0 := by
      intro hm j hj heq
      have := hmiss hm (j + 1) (by omega) (by omega)
      simpa using this
    by_cases hguard : miss.val < 8 ∧ idx = miss.val + 3
    · have ha0 : a = 0 := by
        have := hmiss hguard.1 0 (by omega) (by omega)
        simpa using this
      have hgb : (decide (miss.val < 8) && (idx == miss.val + 3)) = true := by simp [hguard]
      rw [hgb] at hchk; simp only [ite_true] at hchk
      have hxs' : xs ∈ choices k rem := by simpa [ha0] using hxs
      have hval : DiskCovering.N29.Lower.NativeKernel.Census.ordinaryIndexNat miss.val idx = g gidx := by rw [hbase, ← hga_idx, ha0, add_zero]
      exact nk_checkChoices_sound miss k rem (ga.set! idx (DiskCovering.N29.Lower.NativeKernel.Census.ordinaryIndexNat miss.val idx))
        (by omega) (by simp [hsz]) hchk xs hxs' hmiss_next g hsum (hpre_next _ hval) hsuf_next
    · have hgb : (decide (miss.val < 8) && (idx == miss.val + 3)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; tauto
      rw [hgb] at hchk; simp only [Bool.false_eq_true, ite_false] at hchk
      have hstep := (nk_allRangeFrom_iff 0 (rem + 1) _).mp hchk a (Nat.zero_le _) (by omega)
      have hval : DiskCovering.N29.Lower.NativeKernel.Census.ordinaryIndexNat miss.val idx + a = g gidx := by rw [hbase, hga_idx]
      exact nk_checkChoices_sound miss k (rem - a) (ga.set! idx (DiskCovering.N29.Lower.NativeKernel.Census.ordinaryIndexNat miss.val idx + a))
        (by omega) (by simp [hsz]) hstep xs hxs hmiss_next g hsum (hpre_next _ hval) hsuf_next

private theorem nk_sum_ordinary_8 : 17 - ∑ j, ordinaryIndex 8 j = 7 := by decide
private theorem nk_sum_ordinary_lt : ∀ m : Fin 8, 17 - ∑ j, ordinaryIndex ⟨m.val, by omega⟩ j = 8 := by decide

private theorem population_of_native
    (h : DiskCovering.N29.Lower.NativeKernel.Census.checkPopulation routes offsets edges DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.index = true) :
    population = true := by
  rw [population_eq_fast]
  unfold DiskCovering.N29.Lower.NativeKernel.Census.checkPopulation at h
  obtain ⟨h8, hrest⟩ := Bool.and_eq_true_iff.mp h
  unfold populationFast
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · unfold family
    rw [List.all_eq_true]
    intro l hl
    have hsum := asWord_sum_eq_17 8 hl
    rw [nk_sum_ordinary_8] at hl
    exact nk_checkChoices_sound 8 11 7 (Array.replicate 11 0) le_rfl (by simp) h8 l hl
      (fun hm => by omega) (asWord 8 l) hsum (fun j hj => by omega) (fun j _ => by simp [asWord])
  · rw [List.all_eq_true]
    intro m _
    unfold familyMissOnly
    rw [List.all_eq_true]
    intro l hl
    dsimp only
    by_cases hz : l.toArray.getD (m.val + 3) 0 = 0
    · have hcond : (decide (m.val < 8) && (l.toArray.getD (m.val + 3) 0 != 0)) = false := by simp [hz]
      simp only [hcond, Bool.false_eq_true, ite_false]
      have hsum := asWord_sum_eq_17 ⟨m.val, by omega⟩ hl
      rw [nk_sum_ordinary_lt m] at hl
      rw [asWordArr_eq, ← checkWord_eq_fast hsum]
      have hm := (nk_allRangeFrom_iff 0 8 _).mp hrest m.val (Nat.zero_le _) (by omega)
      have hmiss : (⟨m.val, by omega⟩ : Fin 9).val < 8 →
          ∀ j : Nat, j < 11 → (11 - 11) + j = m.val + 3 → l[j]?.getD 0 = 0 := by
        intro _ j _ heq
        have hj : j = m.val + 3 := by omega
        subst hj
        rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray] at hz
        exact hz
      exact nk_checkChoices_sound ⟨m.val, by omega⟩ 11 8 (Array.replicate 11 0) le_rfl (by simp)
        hm l hl hmiss (asWord ⟨m.val, by omega⟩ l) hsum (fun j hj => by omega) (fun j _ => by simp [asWord])
    · have hcond : (decide (m.val < 8) && (l.toArray.getD (m.val + 3) 0 != 0)) = true := by
        rw [decide_eq_true m.isLt, bne_iff_ne.mpr hz]; rfl
      simp only [hcond, ite_true]

private theorem verified_native :
    DiskCovering.N29.Lower.NativeKernel.Census.checkPopulation routes offsets edges DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.index = true := by native_decide

theorem verified : population=true := population_of_native verified_native

private theorem twice (g : Run→ℕ) : reflected (reflected g)=g := by
  funext j;exact congrArg g ((by decide : ∀ j : Run,flipRun (flipRun j)=j) j)
private theorem mirror_size (g : Run→ℕ) :
    (∑ i,reflected g i)=∑ i,g i := by
  let e := Equiv.ofBijective flipRun (by decide : Function.Bijective flipRun)
  exact e.sum_comp g
private theorem missed (g : Run→ℕ) : (Finset.univ.filter (fun e : Fin 8 => reflected g (ordinary e)=0)).card=
    (Finset.univ.filter (fun e : Fin 8 => g (ordinary e)=0)).card := by
  let e := Equiv.ofBijective (fun i : Fin 8 => Fin.rev i) (by decide : Function.Bijective (fun i : Fin 8 => Fin.rev i))
  let F := Finset.univ.filter (fun i : Fin 8 => reflected g (ordinary i)=0)
  have same : F.image e=Finset.univ.filter (fun i : Fin 8 => g (ordinary i)=0) := by
    ext i
    rw [Finset.mem_image,Finset.mem_filter];simp only [Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,m,rfl⟩
      have got := (Finset.mem_filter.mp m).2
      simpa only [reflected,Function.comp_apply,(by decide : ∀ j : Fin 8,flipRun (ordinary j)=ordinary (e j))] using got
    · intro m;refine ⟨e.symm i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply i⟩
      have turn := (by decide : ∀ j : Fin 8,flipRun (ordinary j)=ordinary (e j)) (e.symm i)
      change g (flipRun (ordinary (e.symm i)))=0
      rw [turn,e.apply_symm_apply]
      exact m
  rw [←same,Finset.card_image_of_injective _ e.injective]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

private theorem hit {x : Fin n} {g : Run→ℕ} (R : Physical D x g) (f : Bool)
    (mirror : «matches» g f=true) (route : destination (sourceFor g f)=true)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : ∃ i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id,sourceFor g f=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i := by
  obtain ⟨u,H⟩ := feasible R f mirror hc hu
  unfold destination at route
  dsimp only at route
  split at route
  next bad => exact (reject_sound _ _ route u H).elim
  next =>
    split at route
    next => exact ⟨_,funext (of_decide_eq_true route)⟩
    next => contradiction

/-- Every original bridge belongs to one of the 8,204 actual source survivors.
After its 5,926 plain rows have been charged, only the original signed or area entries
remain, with both the word identity and the entire actual placement retained. -/
def SignedCode (D : PhysicalDiagram d mark r) (x : Fin n) := ∃ i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id,∃ g : Run→ℕ,∃ f : Bool,
  DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.signed i ∧ sourceFor g f=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i ∧ «matches» g f=true ∧ Nonempty (Physical D x g)

theorem original {x : Fin n} (S : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.RemainingCodes D x) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : SignedCode D x := by
  obtain ⟨g,len,leaf,zeros,⟨R⟩,unpaid⟩ := S
  have whole (m) := List.all_eq_true.mp verified m (List.mem_finRange m)
  by_cases direct : key g≤key (reflected g)
  · have ok := covered whole len leaf zeros
    rw [checkWord,ite_eq_left direct] at ok
    obtain ⟨fits,right⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,route⟩ := Bool.and_eq_true_iff.mp right
    obtain ⟨i,id⟩ := hit R false fits route hc hu
    exact ⟨i,g,false,unpaid i (Or.inl id),id,fits,⟨R⟩⟩
  · have canon : key (reflected g)≤key (reflected (reflected g)) := by rw [twice];omega
    have shape := covered whole ((mirror_size g).trans len) (g:=reflected g)
      (by change 2≤g (flipRun 1);simpa only [(by decide : flipRun 1=1)] using leaf)
      (by rw [missed];exact zeros)
    rw [checkWord,ite_eq_left canon] at shape
    obtain ⟨_,right⟩ := Bool.and_eq_true_iff.mp shape
    obtain ⟨fits,route⟩ := Bool.and_eq_true_iff.mp right
    rw [twice] at fits
    obtain ⟨i,id⟩ := hit R true fits route hc hu
    have orb : g=reflected (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i) := by change reflected g=_ at id;rw [←id,twice]
    exact ⟨i,g,true,unpaid i (Or.inr orb),id,fits,⟨R⟩⟩

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Census
