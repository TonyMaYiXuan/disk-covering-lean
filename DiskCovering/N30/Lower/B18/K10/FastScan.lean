module

public import DiskCovering.N30.Lower.B18.K10.Separator.Fast
public import DiskCovering.N30.Lower.B18.K10.Caps.Empty
public import DiskCovering.N30.Lower.B18.K10.FastMesh

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenReceiverScan
open DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget
open DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual
open DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorFast
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastMesh (interiorIdx interiorOfIdx)
open scoped BigOperators Classical Fin.NatCast

/-! ### 1. Precomputed center tables (`DegInfo`, `GateInfo`, `SepInfo`, `EmptyInfo`) -/

/-- Precomputed central-patch degree and adjacency bitmasks for O(1) incremental checking. -/
structure DegInfo where
  inner : Array Nat
  deepOk : Bool
  deepFourMask : Nat
  deepAdjBad : Bool
  adjMask : Array Nat

def degInfo (C : Finset (Finset Site)) : DegInfo :=
  let inn := Array.ofFn fun i : Fin 10 => TenPrefixDegree.inner C i
  let d0 := degree C (.inr false)
  let d1 := degree C (.inr true)
  let deepOk := decide (4 ≤ d0 ∧ 4 ≤ d1)
  let deepFourMask := (if d0 == 4 then 1 <<< 10 else 0) ||| (if d1 == 4 then 1 <<< 11 else 0)
  let deepAdjBad := decide (d0 = 4 ∧ d1 = 4 ∧ ∃ t ∈ C, (.inr (.inr false) : Site) ∈ t ∧ (.inr (.inr true) : Site) ∈ t)
  let adjMask := Array.ofFn fun i : Fin 10 =>
    (List.finRange 12).foldl (fun acc j =>
      let u := interiorOfIdx j
      let same := decide (Sum.inl i = u)
      let hitC := decide (∃ t ∈ C, shell i ∈ t ∧ Sum.inr u ∈ t)
      let hitRim := match u with
        | .inl s => decide (s = i + 1 ∨ i = s + 1)
        | .inr _ => false
      if !same && (hitC || hitRim) then acc ||| (1 <<< j.val) else acc) 0
  ⟨inn, deepOk, deepFourMask, deepAdjBad, adjMask⟩

/-- Precomputed central-patch shell-pair table for O(1) incremental `TenSeparator.gate` checks. -/
structure GateInfo where
  pairsAt : Array (List (Nat × Nat))

def cTriMask (C : Finset (Finset Site)) (a b : Fin 10) : Nat :=
  (List.range 18).foldl (fun mask j =>
    if decide (({.inl (Fin.ofNat 18 j), shell a, shell b} : Finset Site) ∈ C) then
      mask ||| (1 <<< j)
    else mask) 0

def gateInfo (C : Finset (Finset Site)) : GateInfo :=
  let arr := Array.ofFn fun b : Fin 10 =>
    (List.finRange 10).filterMap fun a =>
      if a.val < b.val && TenSeparator.side C (shell a) (shell b) then
        some (a.val, cTriMask C a b)
      else none
  ⟨arr⟩

/-- Precomputed `FastRule`s bucketed by `r.b ∈ 0..9` for early depth pruning. -/
structure SepInfo where
  rulesAt : Array (List FastRule)

def sepInfo (C : Finset (Finset Site)) : SepInfo :=
  let rs := fastRules C
  let arr := Array.ofFn fun b : Fin 10 => rs.filter fun r => r.b == b.val
  ⟨arr⟩

/-- Precomputed `TenCapEmpty` zero-slot constraints for O(1) incremental checks. -/
structure EmptyInfo where
  zero1Gain : Array (Option Nat)
  zero2Mask : Array Nat

def minOpt (a b : Option Nat) : Option Nat :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some (min x y)

def emptyInfo (cuts : List Caps.B18Actual.TenCapEmpty.Cut) : EmptyInfo :=
  let z1 := Array.ofFn fun i : Fin 10 =>
    cuts.foldl (fun best r =>
      if r.slots == [i] then minOpt best (some r.gain) else best) none
  let z2 := Array.ofFn fun j : Fin 10 =>
    cuts.foldl (fun mask r =>
      match r.slots with
      | [a, b] =>
        if b == j && a.val < j.val && r.gain == 0 then mask ||| (1 <<< a.val)
        else if a == j && b.val < j.val && r.gain == 0 then mask ||| (1 <<< b.val)
        else mask
      | _ => mask) 0
  ⟨z1, z2⟩

/-! ### 2. O(1) step predicates -/

def earOffAt (t : Tag) (idx : Nat) : Option Nat :=
  match t with
  | some (i, j) => if i == idx then some j else none
  | none => none

def rimMaskBit (p0 : Nat) (earOff : Option Nat) (k : Nat) : Option Nat :=
  match earOff with
  | some j0 => if k == j0 + 1 then none else some ((p0 + k) % 18)
  | none => some ((p0 + k) % 18)

def rimMaskStep (p0 d : Nat) (earOff : Option Nat) : Nat :=
  (List.range (d + 1)).foldl (fun mask k =>
    match rimMaskBit p0 earOff k with
    | some b => mask ||| (1 <<< b)
    | none => mask) 0

def rot9 (m : Nat) : Nat :=
  (m >>> 9) ||| ((m &&& 511) <<< 9)

def gateStepOk (gi : GateInfo) (idx : Nat) (prefs rimMasks : Array Nat) (mb : Nat) : Bool :=
  let mbR := rot9 mb
  (gi.pairsAt.getD idx []).all fun (a, cMask) =>
    let ma := rimMasks.getD a 0
    let ok1 := (ma &&& mbR) == 0
    let triOk := cMask |||
      (if idx == a + 1 then 1 <<< (prefs.getD (a + 1) 0 % 18) else 0) |||
      (if a == 0 && idx == 9 then 1 else 0)
    let ok2 := ((ma &&& mb) &&& (262143 ^^^ triOk)) == 0
    ok1 && ok2

def sepStepOk (si : SepInfo) (idx pref pref' : Nat) (prefs : Array Nat) : Bool :=
  (si.rulesAt.getD idx []).all fun r =>
    let m1 := pref - prefs.getD (r.a + 1) 0
    let m2 := pref' - prefs.getD r.a 0
    !r.mask.testBit m1 && !r.mask.testBit m2

/-! ### 3. Fast stateful trie walker -/

def okMinOpt (g : Nat) : Option Nat → Bool
  | none => true
  | some m => decide (g < m)

def allM {α : Type*} (f : α → StateM Book Bool) : List α → StateM Book Bool
  | [] => return true
  | x :: xs => do
    let ok ← f x
    if ok then allM f xs else return false

def walkFastStep
    (di : DegInfo) (gi : GateInfo) (si : SepInfo) (ei : EmptyInfo)
    (useGate useSep : Bool) (cap : Int) (t : Tag)
    (need idx gain : Nat) (minZ1 : Option Nat) (zeroMask fourMask : Nat)
    (prefs rimMasks : Array Nat) (acc : List Nat) (d : Nat)
    (next : Nat → Nat → Nat → Option Nat → Nat → Nat → Array Nat → Array Nat → List Nat → StateM Book Bool) :
    StateM Book Bool := do
  let earOff := earOffAt t idx
  let okEar := match earOff with
    | some j0 => decide (j0 + 2 ≤ d)
    | none => true
  if okEar then
    let gain' := gain + localGain t (Fin.ofNat 10 idx) d
    let minZ1' := if d == 0 then minOpt minZ1 (ei.zero1Gain.getD idx none) else minZ1
    let okZero2 := if d == 0 then (zeroMask &&& ei.zero2Mask.getD idx 0) == 0 else true
    if decide ((gain' : Int) < cap) && okMinOpt gain' minZ1' && okZero2 then
      let w_i := d - (if earOff.isSome then 1 else 0)
      let deg := di.inner.getD idx 0 + 2 + w_i
      let okDeg := decide (4 ≤ deg) && (deg != 4 || (fourMask &&& di.adjMask.getD idx 0) == 0)
      if okDeg then
        let pref := 18 - need
        let pref' := pref + d
        let prefs' := prefs.push pref'
        let okSep := !useSep || sepStepOk si idx pref pref' prefs
        if okSep then
          let mb := if useGate then rimMaskStep pref d earOff else 0
          let okGate := !useGate || gateStepOk gi idx prefs' rimMasks mb
          if okGate then
            let zeroMask' := if d == 0 then zeroMask ||| (1 <<< idx) else zeroMask
            let fourMask' := if deg == 4 then fourMask ||| (1 <<< idx) else fourMask
            let rimMasks' := if useGate then rimMasks.push mb else rimMasks
            next (need - d) (idx + 1) gain' minZ1' zeroMask' fourMask' prefs' rimMasks' (acc ++ [d])
          else return true
        else return true
      else return true
    else return true
  else return true

/-- Fast stateful DFS over `widths 10 18` with O(1) incremental pruning for degrees,
`TenCapEmpty`, `TenSeparator.gate`, and `TenSeparatorFast`. -/
def walkFast (buy : Fans.B18Actual.FanChart.Ring → Bool)
    (testLeaf : (r : Fans.B18Actual.FanChart.Ring) → StateM Book (Computed (buy r)))
    (di : DegInfo) (gi : GateInfo) (si : SepInfo) (ei : EmptyInfo)
    (useGate useSep : Bool) (cap : Int) (t : Tag) :
    Nat → Nat → Nat → Nat → Option Nat → Nat → Nat → Array Nat → Array Nat → List Nat → StateM Book Bool
  | 0, need, _, _, _, _, _, _, _, acc => do
    if need == 0 then
      let res ← testLeaf ⟨acc, t⟩
      return res.val
    else
      return true
  | rem + 1, need, idx, gain, minZ1, zeroMask, fourMask, prefs, rimMasks, acc => do
    if need > 4 * (rem + 1) then
      return true
    else
      let lo := if need > 4 * rem then need - 4 * rem else 0
      let hi := min need 4
      let cont := walkFast buy testLeaf di gi si ei useGate useSep cap t rem
      allM (fun off =>
        walkFastStep di gi si ei useGate useSep cap t
          need idx gain minZ1 zeroMask fourMask prefs rimMasks acc (lo + off) cont)
        (List.range (hi + 1 - lo))

def evalFast (buy : Fans.B18Actual.FanChart.Ring → Bool)
    (testLeaf : (r : Fans.B18Actual.FanChart.Ring) → StateM Book (Computed (buy r)))
    (di : DegInfo) (gi : GateInfo) (si : SepInfo) (ei : EmptyInfo)
    (useGate useSep : Bool) (cap : Int) (t : Tag) : StateM Book Bool := do
  if !di.deepOk || di.deepAdjBad then
    return true
  else
    walkFast buy testLeaf di gi si ei useGate useSep cap t
      10 18 0 0 none 0 di.deepFourMask #[0] #[] []

/-! ### 4. Pure correctness theorems for each incremental filter -/

private theorem mem_testBit_foldl_or {α : Type*} (l : List α) (f : α → Option Nat) (acc : Nat) (k : Nat) :
    (l.foldl (fun m x => match f x with | some b => m ||| (1 <<< b) | none => m) acc).testBit k = true ↔
      acc.testBit k = true ∨ ∃ x ∈ l, f x = some k := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih]
    cases hx : f x with
    | none => simp [hx]
    | some b =>
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ((hacc | ⟨hle, h1⟩) | ⟨y, hy, hfy⟩)
        · exact Or.inl hacc
        · have hkb : k = b := by
            cases hd : k - b with
            | zero => omega
            | succ d => rw [hd, Nat.testBit_succ] at h1; simp at h1
          exact Or.inr ⟨x, List.mem_cons_self, by simpa [hkb] using hx⟩
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hfy⟩
      · rintro (hacc | ⟨y, hy, hfy⟩)
        · exact Or.inl (Or.inl hacc)
        · rcases List.mem_cons.mp hy with rfl | hmem
          · have hbk : b = k := Option.some.inj (hx.symm.trans hfy)
            subst hbk
            exact Or.inl (Or.inr ⟨le_refl _, by simp⟩)
          · exact Or.inr ⟨y, hmem, hfy⟩

private theorem degree_deep_eq (C : Finset (Finset Site)) (w : Word) (b : Bool) :
    degree (region C w) (.inr b) = degree C (.inr b) := by
  unfold degree
  congr 1; ext t
  simp only [Finset.mem_filter, region, Caps.B18Actual.CapAnnulus.annulus, Finset.mem_union,
    Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hC | ⟨i, rfl⟩ | ⟨i, j, hj⟩, hmem⟩
    · exact ⟨hC, hmem⟩
    · simp [rimRow, shell, own] at hmem
    · unfold entryRows at hj
      split_ifs at hj
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp [earRow, skippedRow, shell, own] at hmem
      · simp only [Finset.mem_singleton] at hj; subst hj
        simp [singleRow, shell, own] at hmem
  · rintro ⟨hC, hmem⟩
    exact ⟨Or.inl hC, hmem⟩

private theorem adjMask_spec (C : Finset (Finset Site)) (i : Fin 10) (k : Nat)
    (hbit : ((degInfo C).adjMask.getD i.val 0).testBit k = true) :
    ∃ j : Fin 12, j.val = k ∧ Sum.inl i ≠ interiorOfIdx j ∧
      ((∃ t ∈ C, shell i ∈ t ∧ Sum.inr (interiorOfIdx j) ∈ t) ∨
        ∃ s : Fin 10, interiorOfIdx j = .inl s ∧ (s = i + 1 ∨ i = s + 1)) := by
  have hget : (degInfo C).adjMask.getD i.val 0 =
      (List.finRange 12).foldl (fun acc j =>
        let u := interiorOfIdx j
        let same := decide (Sum.inl i = u)
        let hitC := decide (∃ t ∈ C, shell i ∈ t ∧ Sum.inr u ∈ t)
        let hitRim := match u with
          | .inl s => decide (s = i + 1 ∨ i = s + 1)
          | .inr _ => false
        if !same && (hitC || hitRim) then acc ||| (1 <<< j.val) else acc) 0 := by
    unfold degInfo
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  rw [hget] at hbit
  let f : Fin 12 → Option Nat := fun j =>
    let u := interiorOfIdx j
    let same := decide (Sum.inl i = u)
    let hitC := decide (∃ t ∈ C, shell i ∈ t ∧ Sum.inr u ∈ t)
    let hitRim := match u with
      | .inl s => decide (s = i + 1 ∨ i = s + 1)
      | .inr _ => false
    if !same && (hitC || hitRim) then some j.val else none
  have heq : (List.finRange 12).foldl (fun acc j =>
      let u := interiorOfIdx j
      let same := decide (Sum.inl i = u)
      let hitC := decide (∃ t ∈ C, shell i ∈ t ∧ Sum.inr u ∈ t)
      let hitRim := match u with
        | .inl s => decide (s = i + 1 ∨ i = s + 1)
        | .inr _ => false
      if !same && (hitC || hitRim) then acc ||| (1 <<< j.val) else acc) 0 =
      (List.finRange 12).foldl (fun m x => match f x with | some b => m ||| (1 <<< b) | none => m) 0 := by
    have haux : ∀ (l : List (Fin 12)) (acc : Nat),
        l.foldl (fun acc j =>
          let u := interiorOfIdx j
          let same := decide (Sum.inl i = u)
          let hitC := decide (∃ t ∈ C, shell i ∈ t ∧ Sum.inr u ∈ t)
          let hitRim := match u with
            | .inl s => decide (s = i + 1 ∨ i = s + 1)
            | .inr _ => false
          if !same && (hitC || hitRim) then acc ||| (1 <<< j.val) else acc) acc =
        l.foldl (fun m x => match f x with | some b => m ||| (1 <<< b) | none => m) acc := by
      intro l; induction l with
      | nil => intros; rfl
      | cons x xs ih =>
        intro acc; simp only [List.foldl_cons, f]; split_ifs <;> exact ih _
    exact haux _ _
  rw [heq, mem_testBit_foldl_or] at hbit
  rcases hbit with h0 | ⟨j, _, hfj⟩
  · simp at h0
  · dsimp only [f] at hfj
    split_ifs at hfj with hc
    · have hjk := Option.some.inj hfj
      obtain ⟨hns, hhit⟩ := Bool.and_eq_true_iff.mp hc
      have hne : Sum.inl i ≠ interiorOfIdx j := by
        intro heq'; simp [heq'] at hns
      refine ⟨j, hjk, hne, ?_⟩
      rcases Bool.or_eq_true_iff.mp hhit with hC | hRim
      · exact Or.inl (of_decide_eq_true hC)
      · cases hu : interiorOfIdx j with
        | inl s => rw [hu] at hRim; exact Or.inr ⟨s, rfl, of_decide_eq_true hRim⟩
        | inr b => rw [hu] at hRim; simp at hRim

private theorem degInfo_physical (C : Finset (Finset Site)) (w : Word)
    (hpos : TenLocalDegrees.possible (region C w) = true) :
    (degInfo C).deepOk = true ∧ (degInfo C).deepAdjBad = false ∧
    (∀ i : Fin 10, 4 ≤ (degInfo C).inner.getD i.val 0 + 2 + w.width i) ∧
    (∀ (i : Fin 10) (fourMask : Nat),
      (∀ k, fourMask.testBit k = true → ∃ j : Fin 12, j.val = k ∧ degree (region C w) (interiorOfIdx j) = 4) →
      (degInfo C).inner.getD i.val 0 + 2 + w.width i = 4 →
      (fourMask &&& (degInfo C).adjMask.getD i.val 0) = 0 ∧
      (∀ k, (fourMask ||| (1 <<< i.val)).testBit k = true →
        ∃ j : Fin 12, j.val = k ∧ degree (region C w) (interiorOfIdx j) = 4)) := by
  obtain ⟨hmin, hfour⟩ := Bool.and_eq_true_iff.mp hpos
  have hge4 : ∀ u : Interior, 4 ≤ degree (region C w) u := of_decide_eq_true hmin
  have hno4 : ∀ u v : Interior, degree (region C w) u = 4 → degree (region C w) v = 4 → u ≠ v →
      ∀ t ∈ region C w, ¬(Sum.inr u ∈ t ∧ Sum.inr v ∈ t) := by
    intro u v hu hv hne t ht
    have hu' : u ∈ TenLocalDegrees.four (region C w) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    have hv' : v ∈ TenLocalDegrees.four (region C w) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    have h1 := (Finset.checkAll_eq_true _ _).mp ((Finset.checkAll_eq_true _ _).mp hfour u hu') v hv'
    have hneq : (u == v) = false := beq_false_of_ne hne
    rw [hneq, Bool.false_or] at h1
    exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp h1 t ht)
  have hdeep0 : 4 ≤ degree C (.inr false) := by rw [← degree_deep_eq C w false]; exact hge4 _
  have hdeep1 : 4 ≤ degree C (.inr true) := by rw [← degree_deep_eq C w true]; exact hge4 _
  have hinner : ∀ i : Fin 10, (degInfo C).inner.getD i.val 0 = TenPrefixDegree.inner C i := fun i => by
    unfold degInfo
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  refine ⟨decide_eq_true ⟨hdeep0, hdeep1⟩, ?_, ?_, ?_⟩
  · unfold degInfo; apply decide_eq_false
    rintro ⟨hd0, hd1, t, htC, h0, h1⟩
    rw [← degree_deep_eq C w false] at hd0
    rw [← degree_deep_eq C w true] at hd1
    exact hno4 (.inr false) (.inr true) hd0 hd1 (by decide) t (Finset.mem_union_left _ htC) ⟨h0, h1⟩
  · intro i; rw [hinner i]
    exact (hge4 (.inl i)).trans (TenPrefixDegree.upper C w i)
  · intro i fourMask hfm htop4
    rw [hinner i] at htop4
    have hdeg_i : degree (region C w) (.inl i) = 4 :=
      le_antisymm ((TenPrefixDegree.upper C w i).trans htop4.le) (hge4 (.inl i))
    constructor
    · apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases hf : fourMask.testBit k with
      | false => simp
      | true =>
        cases ha : ((degInfo C).adjMask.getD i.val 0).testBit k with
        | false => simp
        | true =>
          obtain ⟨j, rfl, hdj⟩ := hfm k hf
          obtain ⟨j', hj', hne, hhit⟩ := adjMask_spec C i j.val ha
          have hjj : j' = j := Fin.ext hj'
          subst hjj
          exfalso
          rcases hhit with ⟨t, htC, hti, htj⟩ | ⟨s, hus, hs⟩
          · exact hno4 (.inl i) (interiorOfIdx j') hdeg_i hdj hne t (Finset.mem_union_left _ htC) ⟨hti, htj⟩
          · rw [hus] at hdj hne
            rcases hs with rfl | rfl
            · have hrim : rimRow w i ∈ region C w :=
                Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
              exact hno4 (.inl i) (.inl (i + 1)) hdeg_i hdj hne (rimRow w i) hrim (by simp [rimRow, shell])
            · have hrim : rimRow w s ∈ region C w :=
                Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩))
              exact hno4 (.inl (s + 1)) (.inl s) hdeg_i hdj hne (rimRow w s) hrim (by simp [rimRow, shell])
    · intro k hk
      rw [Nat.testBit_or, Bool.or_eq_true] at hk
      rcases hk with h1 | h2
      · exact hfm k h1
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h2
        have hle : i.val ≤ k := of_decide_eq_true h2.1
        have hki : k = i.val := by
          cases hd : k - i.val with
          | zero => omega
          | succ d => rw [hd, Nat.testBit_succ] at h2; simp at h2
        subst hki
        refine ⟨⟨i.val, by omega⟩, rfl, ?_⟩
        have hio : interiorOfIdx ⟨i.val, by omega⟩ = .inl i := by
          simp [interiorOfIdx, i.isLt]
        rw [hio]; exact hdeg_i

private theorem deepFourMask_inv (C : Finset (Finset Site)) (w : Word) :
    ∀ k, (degInfo C).deepFourMask.testBit k = true →
      ∃ j : Fin 12, j.val = k ∧ degree (region C w) (interiorOfIdx j) = 4 := by
  intro k hk
  unfold degInfo at hk
  rw [Nat.testBit_or, Bool.or_eq_true] at hk
  rcases hk with h0 | h1
  · split_ifs at h0 with hd0
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h0
      have hle : 10 ≤ k := of_decide_eq_true h0.1
      have hk10 : k = 10 := by
        cases hd : k - 10 with
        | zero => omega
        | succ d => rw [hd, Nat.testBit_succ] at h0; simp at h0
      subst hk10
      refine ⟨⟨10, by decide⟩, rfl, ?_⟩
      rw [show interiorOfIdx ⟨10, by decide⟩ = .inr false by decide, degree_deep_eq]
      exact beq_iff_eq.mp hd0
    · simp at h0
  · split_ifs at h1 with hd1
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h1
      have hle : 11 ≤ k := of_decide_eq_true h1.1
      have hk11 : k = 11 := by
        cases hd : k - 11 with
        | zero => omega
        | succ d => rw [hd, Nat.testBit_succ] at h1; simp at h1
      subst hk11
      refine ⟨⟨11, by decide⟩, rfl, ?_⟩
      rw [show interiorOfIdx ⟨11, by decide⟩ = .inr true by decide, degree_deep_eq]
      exact beq_iff_eq.mp hd1
    · simp at h1

private theorem steps_fanWord (ws : List Nat) (t : Tag) (hlen : ws.length = 10)
    (htag : t ∈ Scalar.B18Actual.TenScalarDomain.tags ws) (a : Fin 10) :
    steps (Fans.B18Actual.FanChart.word ⟨ws, t⟩) a = ws.getD a.val 0 := by
  let d := ws.getD a.val 0
  cases t with
  | none =>
    let w := Fans.B18Actual.FanChart.word ⟨ws, none⟩
    have hw : w.width a = d := by simp [w, Fans.B18Actual.FanChart.word, d]
    have hsk : ∀ k : Fin (w.width a), w.skip a k = false := fun k => by
      simp [w, Fans.B18Actual.FanChart.word]
    change offset w a (w.width a) = d
    unfold offset; rw [hw]
    have hsum : ∀ k ∈ Finset.range d, cost w a k = 1 := fun k hk => by
      have hlt : k < w.width a := by rw [hw]; exact Finset.mem_range.mp hk
      simp [cost, hlt, hsk ⟨k, hlt⟩]
    rw [Finset.sum_congr rfl hsum]; simp
  | some p =>
    obtain ⟨i0, j0⟩ := p
    let w := Fans.B18Actual.FanChart.word ⟨ws, some (i0, j0)⟩
    by_cases hia : i0 = a.val
    · subst hia
      have hjlt : j0 + 2 ≤ d := by
        have hmem := (List.mem_cons.mp htag).resolve_left (by simp)
        obtain ⟨s, _, h2⟩ := List.mem_flatMap.mp hmem
        obtain ⟨v, hv, heq⟩ := List.mem_map.mp h2
        have hs : s = a.val := congrArg Prod.fst (Option.some.inj heq)
        have hve : v = j0 := congrArg Prod.snd (Option.some.inj heq)
        subst hs; subst hve
        have hlt := List.mem_range.mp hv
        have ha_len : a.val < ws.length := by omega
        rw [List.getD_eq_getElem ws 0 ha_len] at hlt
        dsimp only [d]; rw [List.getD_eq_getElem ws 0 ha_len]; omega
      have hw : w.width a = d - 1 := by simp [w, Fans.B18Actual.FanChart.word, d]
      change offset w a (w.width a) = d
      unfold offset; rw [hw]
      have hcost : ∀ k ∈ Finset.range (d - 1), cost w a k = if k = j0 then 2 else 1 := fun k hk => by
        have hlt : k < w.width a := by rw [hw]; exact Finset.mem_range.mp hk
        unfold cost; rw [dite_eq_left hlt]
        simp only [w, Fans.B18Actual.FanChart.word, Option.some.injEq, Prod.mk.injEq, true_and]
        by_cases hkj : k = j0
        · subst hkj; simp
        · simp [hkj, Ne.symm hkj]
      rw [Finset.sum_congr rfl hcost]
      have hsplit : (∑ k ∈ Finset.range (d - 1), if k = j0 then 2 else 1) =
          (∑ k ∈ Finset.range (d - 1), 1) + (∑ k ∈ Finset.range (d - 1), if k = j0 then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _; split_ifs <;> omega
      rw [hsplit, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, Finset.sum_ite_eq']
      rw [ite_eq_left (Finset.mem_range.mpr (by omega : j0 < d - 1))]
      omega
    · have hw : w.width a = d := by simp [w, Fans.B18Actual.FanChart.word, d, hia]
      have hsk : ∀ k : Fin (w.width a), w.skip a k = false := fun k => by
        simp [w, Fans.B18Actual.FanChart.word, hia]
      change offset w a (w.width a) = d
      unfold offset; rw [hw]
      have hsum : ∀ k ∈ Finset.range d, cost w a k = 1 := fun k hk => by
        have hlt : k < w.width a := by rw [hw]; exact Finset.mem_range.mp hk
        simp [cost, hlt, hsk ⟨k, hlt⟩]
      rw [Finset.sum_congr rfl hsum]; simp

private theorem earOffAt_eq_none {t : Tag} {idx : Nat} (h : earOffAt t idx = none) :
    t.map Prod.fst ≠ some idx := by
  cases t with
  | none => simp
  | some p =>
    obtain ⟨i0, j0⟩ := p
    dsimp only [earOffAt] at h
    by_cases hi : i0 = idx
    · rw [hi, beq_self_eq_true, ite_eq_left rfl] at h; cases h
    · simp [hi]

private theorem earOffAt_eq_some {t : Tag} {idx j0 : Nat} (h : earOffAt t idx = some j0) :
    t = some (idx, j0) := by
  cases t with
  | none => cases h
  | some p =>
    obtain ⟨i0, j0'⟩ := p
    dsimp only [earOffAt] at h
    by_cases hi : i0 = idx
    · rw [hi, beq_self_eq_true, ite_eq_left rfl] at h
      have hj := Option.some.inj h
      subst hi; subst hj; rfl
    · rw [beq_false_of_ne hi, ite_eq_right (by decide)] at h; cases h

private theorem rimMaskStep_sound (C : Finset (Finset Site)) (ws : List Nat) (t : Tag)
    (hlen : ws.length = 10) (hsum : ws.sum = 18)
    (htag : t ∈ Scalar.B18Actual.TenScalarDomain.tags ws) (a : Fin 10) (j : Fin 18) :
    let w := Fans.B18Actual.FanChart.word ⟨ws, t⟩
    (rimMaskStep («prefix» w a.val) (ws.getD a.val 0) (earOffAt t a.val)).testBit j.val = true →
    TenSeparator.side (region C w) (.inl j) (shell a) = true := by
  intro w hbit
  let p0 := «prefix» w a.val
  let d := ws.getD a.val 0
  have hsteps : steps w a = d := steps_fanWord ws t hlen htag a
  have htot : ∑ i : Fin 10, steps w i = 18 := by
    have hs : ∀ i : Fin 10, steps w i = ws.getD i.val 0 := steps_fanWord ws t hlen htag
    simp_rw [hs]
    have hlist : (∑ i : Fin 10, ws.getD i.val 0) = ws.sum := by
      have h1 : ws = List.ofFn (fun i : Fin 10 => ws.getD i.val 0) := by
        apply List.ext_getElem
        · simp [hlen]
        · intro k hk1 _
          simp only [List.getElem_ofFn, List.getD_eq_getElem ws 0 hk1]
      conv_rhs => rw [h1]
      rw [List.sum_ofFn]
    rw [hlist, hsum]
  have h10 : «prefix» w 10 = 18 := by
    change ∑ k ∈ Finset.range 10, steps w (Fin.ofNat 10 k) = 18
    rw [← Fin.sum_univ_eq_sum_range (fun k : Nat => steps w (Fin.ofNat 10 k))]
    have hc (k : Fin 10) : Fin.ofNat 10 k.val = k := by apply Fin.ext; simp [Fin.ofNat]
    simp_rw [hc]; exact htot
  have hmem_bit : ∃ k ≤ d, (∀ j0, earOffAt t a.val = some j0 → k ≠ j0 + 1) ∧ (p0 + k) % 18 = j.val := by
    unfold rimMaskStep at hbit
    rw [mem_testBit_foldl_or] at hbit
    rcases hbit with h0 | ⟨k, hk, hfk⟩
    · simp at h0
    · have hkd : k ≤ d := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
      unfold rimMaskBit at hfk
      cases hear : earOffAt t a.val with
      | none =>
        rw [hear] at hfk
        exact ⟨k, hkd, (fun _ h => by cases h), Option.some.inj hfk⟩
      | some j0 =>
        rw [hear] at hfk
        dsimp only at hfk
        by_cases hkj : k = j0 + 1
        · rw [hkj, beq_self_eq_true, ite_eq_left rfl] at hfk; cases hfk
        · rw [beq_false_of_ne hkj, ite_eq_right (by decide)] at hfk
          refine ⟨k, hkd, fun j0' hj => ?_, Option.some.inj hfk⟩
          have heqj : j0 = j0' := Option.some.inj hj
          subst heqj; exact hkj
  obtain ⟨k, hkd, hneq_skip, hmod⟩ := hmem_bit
  have hown_eq : own (p0 + k) = .inl j := by
    simp only [own]; congr 1; apply Fin.ext; simpa [Fin.ofNat] using hmod
  rw [← hown_eq]
  apply (Finset.checkAny_eq_true _ _).mpr
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨rimRow w (a - 1), Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a - 1, Finset.mem_univ _, rfl⟩)), decide_eq_true ⟨?_, ?_⟩⟩
    · have hprev : own («prefix» w ((a - 1).val + 1)) = own (p0 + 0) := by
        rw [Nat.add_zero]
        by_cases ha0 : a.val = 0
        · have ha : a = 0 := Fin.ext ha0
          subst ha
          have h9 : ((0 : Fin 10) - 1).val + 1 = 10 := by decide
          rw [h9, h10]
          simp [p0, «prefix», own, Fin.ofNat]
        · have hv_all : ∀ x : Fin 10, x.val ≠ 0 → (x - 1).val + 1 = x.val := by decide
          rw [hv_all a ha0]
          simp [p0]
      simp [rimRow, hprev]
    · simp [rimRow]
  · by_cases hkd_eq : k = d
    · subst hkd_eq
      have hp1 : «prefix» w (a.val + 1) = p0 + d := by
        simp only [p0, «prefix», Finset.sum_range_succ, ← hsteps]
        congr 2; apply Fin.ext; simp
      refine ⟨rimRow w a, Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)), decide_eq_true ⟨?_, ?_⟩⟩
      · simp [rimRow, hp1]
      · simp [rimRow]
    · have hlt_d : k < d := by omega
      cases hear : earOffAt t a.val with
      | none =>
        have hnot_ear : t.map Prod.fst ≠ some a.val := earOffAt_eq_none hear
        have hw : w.width a = d := by
          simp only [w, Fans.B18Actual.FanChart.word, d, hnot_ear, ite_false]
          exact Nat.sub_zero d
        have hsk : ∀ r : Fin (w.width a), w.skip a r = false := fun r => by
          simp only [w, Fans.B18Actual.FanChart.word]
          apply decide_eq_false; intro hteq
          have : t.map Prod.fst = some a.val := by rw [hteq]; rfl
          exact hnot_ear this
        have hoff : offset w a k = k := by
          unfold offset
          have h1 : ∀ r ∈ Finset.range k, cost w a r = 1 := fun r hr => by
            have hrlt : r < w.width a := by rw [hw]; have := Finset.mem_range.mp hr; omega
            simp [cost, hrlt, hsk ⟨r, hrlt⟩]
          rw [Finset.sum_congr rfl h1]; simp
        let kf : Fin (w.width a) := ⟨k, by rw [hw]; exact hlt_d⟩
        have hmem_S : singleRow a (p0 + k) ∈ region C w :=
          Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨kf, Finset.mem_univ _, by
              simp [entryRows, hsk kf, kf, hoff, p0]⟩⟩))
        exact ⟨singleRow a (p0 + k), hmem_S, decide_eq_true ⟨by simp [singleRow], by simp [singleRow]⟩⟩
      | some j0 =>
        have ht_eq : t = some (a.val, j0) := earOffAt_eq_some hear
        have hjlt : j0 + 2 ≤ d := by
          rw [ht_eq] at htag
          have hmem := (List.mem_cons.mp htag).resolve_left (by simp)
          obtain ⟨s, _, h2⟩ := List.mem_flatMap.mp hmem
          obtain ⟨v, hv, heq⟩ := List.mem_map.mp h2
          have hs : s = a.val := congrArg Prod.fst (Option.some.inj heq)
          have hve : v = j0 := congrArg Prod.snd (Option.some.inj heq)
          subst hs; subst hve
          have hlt := List.mem_range.mp hv
          have ha_len : a.val < ws.length := by omega
          rw [List.getD_eq_getElem ws 0 ha_len] at hlt
          dsimp only [d]; rw [List.getD_eq_getElem ws 0 ha_len]; omega
        have hw : w.width a = d - 1 := by simp [w, Fans.B18Actual.FanChart.word, ht_eq, d]
        have hne_j : k ≠ j0 + 1 := hneq_skip j0 hear
        have hcost_eq : ∀ r, r < d - 1 → cost w a r = if r = j0 then 2 else 1 := fun r hr => by
          have hr' : r < w.width a := by rw [hw]; exact hr
          unfold cost; rw [dite_eq_left hr']
          simp only [w, Fans.B18Actual.FanChart.word, ht_eq, Option.some.injEq, Prod.mk.injEq, true_and]
          by_cases h : r = j0
          · subst h; simp
          · simp [h, Ne.symm h]
        by_cases hkle : k ≤ j0
        · have hoff : offset w a k = k := by
            unfold offset
            have h1 : ∀ r ∈ Finset.range k, cost w a r = 1 := fun r hr => by
              have hrl := Finset.mem_range.mp hr
              rw [hcost_eq r (by omega)]; simp [show r ≠ j0 by omega]
            rw [Finset.sum_congr rfl h1]; simp
          let kf : Fin (w.width a) := ⟨k, by rw [hw]; omega⟩
          by_cases hkeq : k = j0
          · have hsk : w.skip a kf = true := by
              simp [w, Fans.B18Actual.FanChart.word, ht_eq, kf, hkeq]
            have hmem_S : skippedRow a (p0 + k) ∈ region C w :=
              Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨kf, Finset.mem_univ _, by
                  simp [entryRows, hsk, kf, hoff, p0]⟩⟩))
            exact ⟨skippedRow a (p0 + k), hmem_S, decide_eq_true ⟨by simp [skippedRow], by simp [skippedRow]⟩⟩
          · have hsk : w.skip a kf = false := by
              simp [w, Fans.B18Actual.FanChart.word, ht_eq, kf, show j0 ≠ k by omega]
            have hmem_S : singleRow a (p0 + k) ∈ region C w :=
              Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨kf, Finset.mem_univ _, by
                  simp [entryRows, hsk, kf, hoff, p0]⟩⟩))
            exact ⟨singleRow a (p0 + k), hmem_S, decide_eq_true ⟨by simp [singleRow], by simp [singleRow]⟩⟩
        · have hkgt : j0 + 2 ≤ k := by omega
          let idx' := k - 1
          have hidx_lt : idx' < d - 1 := by omega
          have hoff : offset w a idx' = k := by
            unfold offset
            have h1 : ∀ r ∈ Finset.range idx', cost w a r = if r = j0 then 2 else 1 := fun r hr =>
              hcost_eq r (by have := Finset.mem_range.mp hr; omega)
            rw [Finset.sum_congr rfl h1]
            have hsplit : (∑ r ∈ Finset.range idx', if r = j0 then 2 else 1) =
                (∑ r ∈ Finset.range idx', 1) + (∑ r ∈ Finset.range idx', if r = j0 then 1 else 0) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro r _; split_ifs <;> omega
            rw [hsplit, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, Finset.sum_ite_eq']
            rw [ite_eq_left (Finset.mem_range.mpr (by omega : j0 < idx'))]
            omega
          let kf : Fin (w.width a) := ⟨idx', by rw [hw]; exact hidx_lt⟩
          have hsk : w.skip a kf = false := by
            simp [w, Fans.B18Actual.FanChart.word, ht_eq, kf, show j0 ≠ idx' by omega]
          have hmem_S : singleRow a (p0 + k) ∈ region C w :=
            Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨kf, Finset.mem_univ _, by
                simp [entryRows, hsk, kf, hoff, p0]⟩⟩))
          exact ⟨singleRow a (p0 + k), hmem_S, decide_eq_true ⟨by simp [singleRow], by simp [singleRow]⟩⟩

private theorem tri_in_region_mask (C : Finset (Finset Site)) (w : Word)
    (htot : ∑ i : Fin 10, steps w i = 18) (a b : Fin 10) (hab : a.val < b.val) (j : Fin 18)
    (hmem : ({.inl j, shell a, shell b} : Finset Site) ∈ region C w) :
    ((cTriMask C a b) |||
      (if b.val == a.val + 1 then 1 <<< («prefix» w (a.val + 1) % 18) else 0) |||
      (if a.val == 0 && b.val == 9 then 1 else 0)).testBit j.val = true := by
  have h10 : «prefix» w 10 = 18 := by
    change ∑ k ∈ Finset.range 10, steps w (Fin.ofNat 10 k) = 18
    rw [← Fin.sum_univ_eq_sum_range (fun k : Nat => steps w (Fin.ofNat 10 k))]
    have hc (k : Fin 10) : Fin.ofNat 10 k.val = k := by apply Fin.ext; simp [Fin.ofNat]
    simp_rw [hc]; exact htot
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rcases Finset.mem_union.mp hmem with hC | hAnn
  · left; left
    unfold cTriMask
    let f : Nat → Option Nat := fun r =>
      if decide (({.inl (Fin.ofNat 18 r), shell a, shell b} : Finset Site) ∈ C) then some r else none
    have heq : (List.range 18).foldl (fun mask r =>
        if decide (({.inl (Fin.ofNat 18 r), shell a, shell b} : Finset Site) ∈ C) then
          mask ||| (1 <<< r)
        else mask) 0 =
        (List.range 18).foldl (fun m x => match f x with | some b => m ||| (1 <<< b) | none => m) 0 := by
      have haux : ∀ (l : List Nat) (acc : Nat),
          l.foldl (fun mask r =>
            if decide (({.inl (Fin.ofNat 18 r), shell a, shell b} : Finset Site) ∈ C) then
              mask ||| (1 <<< r)
            else mask) acc =
          l.foldl (fun m x => match f x with | some b => m ||| (1 <<< b) | none => m) acc := by
        intro l; induction l with
        | nil => intros; rfl
        | cons x xs ih => intro acc; simp only [List.foldl_cons, f]; split_ifs <;> exact ih _
      exact haux _ _
    rw [heq, mem_testBit_foldl_or]
    right; refine ⟨j.val, List.mem_range.mpr j.isLt, ?_⟩
    simp [f, hC]
  · rcases Finset.mem_union.mp hAnn with hRim | hEnt
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hRim
      have ha_in : shell a ∈ rimRow w k := hk.symm ▸ by simp
      have hb_in : shell b ∈ rimRow w k := hk.symm ▸ by simp
      have hj_in : (.inl j : Site) ∈ rimRow w k := hk.symm ▸ by simp
      have hj_eq : (.inl j : Site) = own («prefix» w (k.val + 1)) := by
        simp only [rimRow, shell, own, Finset.mem_insert, Finset.mem_singleton] at hj_in
        rcases hj_in with h1 | h2 | h3
        · cases h1
        · cases h2
        · exact h3
      have ha_k : a = k ∨ a = k + 1 := by
        simp only [rimRow, shell, own, Finset.mem_insert, Finset.mem_singleton] at ha_in
        rcases ha_in with h1 | h2 | h3
        · exact Or.inl (Sum.inl.inj (Sum.inr.inj h1))
        · exact Or.inr (Sum.inl.inj (Sum.inr.inj h2))
        · cases h3
      have hb_k : b = k ∨ b = k + 1 := by
        simp only [rimRow, shell, own, Finset.mem_insert, Finset.mem_singleton] at hb_in
        rcases hb_in with h1 | h2 | h3
        · exact Or.inl (Sum.inl.inj (Sum.inr.inj h1))
        · exact Or.inr (Sum.inl.inj (Sum.inr.inj h2))
        · cases h3
      have hab_ne : a ≠ b := fun h => by subst h; omega
      rcases ha_k with rfl | ha_succ <;> rcases hb_k with hbk | hbk
      · exact (hab_ne hbk.symm).elim
      · subst hbk
        have hlt9 : a.val < 9 := by
          by_contra hge
          have ha9 : a.val = 9 := by omega
          have hb0 : (a + 1).val = 0 := by change (a.val + 1) % 10 = 0; omega
          omega
        have hbval : (a + 1).val = a.val + 1 := by change (a.val + 1) % 10 = a.val + 1; omega
        have hjval : j.val = «prefix» w (a.val + 1) % 18 := by
          have := congrArg Fin.val (Sum.inl.inj hj_eq)
          simpa [own, Fin.ofNat] using this
        left; right
        rw [hbval, beq_self_eq_true, ite_eq_left rfl, hjval, Nat.testBit_shiftLeft]
        simp
      · subst hbk
        have hk9 : b.val = 9 := by
          by_contra hne
          have hkv : (b + 1).val = b.val + 1 := by change (b.val + 1) % 10 = b.val + 1; omega
          rw [ha_succ] at hab; omega
        have ha0 : a.val = 0 := by
          rw [ha_succ]; change (b.val + 1) % 10 = 0; omega
        have hj0 : j.val = 0 := by
          have := congrArg Fin.val (Sum.inl.inj hj_eq)
          rw [show b.val + 1 = 10 by omega, h10] at this
          simpa [own, Fin.ofNat] using this
        right
        rw [ha0, hk9, hj0]; decide
      · exact (hab_ne (ha_succ.trans hbk.symm)).elim
    · exfalso
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hEnt
      obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hi
      have hab_ne : a ≠ b := fun h => by subst h; omega
      have ha_in : shell a ∈ ({.inl j, shell a, shell b} : Finset Site) := by simp
      have hb_in : shell b ∈ ({.inl j, shell a, shell b} : Finset Site) := by simp
      unfold entryRows at hr
      split_ifs at hr
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with heq | heq
        · rw [heq] at ha_in; simp [earRow, shell, own] at ha_in
        · rw [heq] at ha_in hb_in
          simp only [skippedRow, shell, own, Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
          have ha : a = i := by
            rcases ha_in with h1 | h2 | h3
            · exact Sum.inl.inj (Sum.inr.inj h1)
            · cases h2
            · cases h3
          have hb : b = i := by
            rcases hb_in with h1 | h2 | h3
            · exact Sum.inl.inj (Sum.inr.inj h1)
            · cases h2
            · cases h3
          exact hab_ne (ha.trans hb.symm)
      · simp only [Finset.mem_singleton] at hr
        rw [hr] at ha_in hb_in
        simp only [singleRow, shell, own, Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
        have ha : a = i := by
          rcases ha_in with h1 | h2 | h3
          · exact Sum.inl.inj (Sum.inr.inj h1)
          · cases h2
          · cases h3
        have hb : b = i := by
          rcases hb_in with h1 | h2 | h3
          · exact Sum.inl.inj (Sum.inr.inj h1)
          · cases h2
          · cases h3
        exact hab_ne (ha.trans hb.symm)

private theorem gateStepOk_of_gate (C : Finset (Finset Site)) (ws : List Nat) (t : Tag)
    (hlen : ws.length = 10) (hsum : ws.sum = 18)
    (htag : t ∈ Scalar.B18Actual.TenScalarDomain.tags ws)
    (hgate : TenSeparator.gate (region C (Fans.B18Actual.FanChart.word ⟨ws, t⟩)) = true)
    (b : Fin 10) (prefs rimMasks : Array Nat)
    (hprefs : ∀ k ≤ b.val + 1, prefs.getD k 0 = «prefix» (Fans.B18Actual.FanChart.word ⟨ws, t⟩) k)
    (hrim : ∀ a : Fin 10, a.val < b.val → rimMasks.getD a.val 0 =
      rimMaskStep («prefix» (Fans.B18Actual.FanChart.word ⟨ws, t⟩) a.val) (ws.getD a.val 0) (earOffAt t a.val)) :
    let w := Fans.B18Actual.FanChart.word ⟨ws, t⟩
    gateStepOk (gateInfo C) b.val prefs rimMasks (rimMaskStep («prefix» w b.val) (ws.getD b.val 0) (earOffAt t b.val)) = true := by
  intro w
  have htot : ∑ i : Fin 10, steps w i = 18 := by
    have hs : ∀ i : Fin 10, steps w i = ws.getD i.val 0 := steps_fanWord ws t hlen htag
    simp_rw [hs]
    have h1 : ws = List.ofFn (fun i : Fin 10 => ws.getD i.val 0) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro k hk1 _
        simp only [List.getElem_ofFn, List.getD_eq_getElem ws 0 hk1]
    conv_rhs => rw [← hsum, h1, List.sum_ofFn]
  unfold gateStepOk
  have hget : (gateInfo C).pairsAt.getD b.val [] =
      (List.finRange 10).filterMap fun a =>
        if a.val < b.val && TenSeparator.side C (shell a) (shell b) then
          some (a.val, cTriMask C a b)
        else none := by
    unfold gateInfo
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left b.isLt, Option.getD_some]
  rw [hget]
  apply List.all_eq_true.mpr
  rintro ⟨aVal, cMask⟩ hmem
  obtain ⟨a, _, hf⟩ := List.mem_filterMap.mp hmem
  split_ifs at hf with hcond
  · have hpair := Option.some.inj hf
    have haVal : aVal = a.val := (congrArg Prod.fst hpair).symm
    have hcMask : cMask = cTriMask C a b := (congrArg Prod.snd hpair).symm
    subst haVal; subst hcMask
    obtain ⟨hab_dec, hsideC⟩ := Bool.and_eq_true_iff.mp hcond
    have hab : a.val < b.val := of_decide_eq_true hab_dec
    have hsideS : TenSeparator.side (region C w) (shell a) (shell b) = true := by
      obtain ⟨f, hfC, hfon⟩ := (Finset.checkAny_eq_true _ _).mp hsideC
      exact (Finset.checkAny_eq_true _ _).mpr ⟨f, Finset.mem_union_left _ hfC, hfon⟩
    have hgb := List.all_eq_true.mp (List.all_eq_true.mp hgate a (List.mem_finRange a)) b (List.mem_finRange b)
    have hcondS : (decide (a.val < b.val) && TenSeparator.side (region C w) (shell a) (shell b)) = true := by
      simp [hab, hsideS]
    rw [ite_eq_left hcondS] at hgb
    have hrim : ∀ a : Fin 10, a.val < b.val → rimMasks.getD a.val 0 =
      rimMaskStep («prefix» (Fans.B18Actual.FanChart.word ⟨ws, t⟩) a.val) (ws.getD a.val 0) (earOffAt t a.val) := hrim
    have hma_eq : rimMasks.getD a.val 0 =
        rimMaskStep («prefix» w a.val) (ws.getD a.val 0) (earOffAt t a.val) := hrim a hab
    have hpA1 : prefs.getD (a.val + 1) 0 = «prefix» w (a.val + 1) := hprefs (a.val + 1) (by omega)
    have hbound_mask : ∀ (p0 d : Nat) (eo : Option Nat) (k : Nat), 18 ≤ k → (rimMaskStep p0 d eo).testBit k = false := by
      intro p0 d eo k hk18
      apply Bool.eq_false_iff.mpr; intro hbt
      unfold rimMaskStep at hbt
      rw [mem_testBit_foldl_or] at hbt
      rcases hbt with h0 | ⟨r, _, hfr⟩
      · simp at h0
      · unfold rimMaskBit at hfr
        cases eo with
        | none => have := Option.some.inj hfr; have := Nat.mod_lt (p0 + r) (by decide : 0 < 18); omega
        | some j0 =>
          dsimp only at hfr
          by_cases hrj : r = j0 + 1
          · rw [hrj, beq_self_eq_true, ite_eq_left rfl] at hfr; cases hfr
          · rw [beq_false_of_ne hrj, ite_eq_right (by decide)] at hfr
            have := Option.some.inj hfr; have := Nat.mod_lt (p0 + r) (by decide : 0 < 18); omega
    dsimp only
    rw [hma_eq, hpA1, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    constructor
    · apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hk18 : k < 18
      · cases ha_bit : (rimMaskStep («prefix» w a.val) (ws.getD a.val 0) (earOffAt t a.val)).testBit k with
        | false => simp
        | true =>
          cases hb_bit : (rot9 (rimMaskStep («prefix» w b.val) (ws.getD b.val 0) (earOffAt t b.val))).testBit k with
          | false => simp
          | true =>
            exfalso
            let jf : Fin 18 := ⟨k, hk18⟩
            have hsa := rimMaskStep_sound C ws t hlen hsum htag a jf ha_bit
            have hj9 : (rimMaskStep («prefix» w b.val) (ws.getD b.val 0) (earOffAt t b.val)).testBit (jf + 9).val = true := by
              unfold rot9 at hb_bit
              rw [Nat.testBit_or, Bool.or_eq_true] at hb_bit
              rcases hb_bit with hhi | hlo
              · rw [Nat.testBit_shiftRight] at hhi
                by_cases hk9 : k < 9
                · have hv : (jf + 9).val = 9 + k := by change (k + 9) % 18 = 9 + k; omega
                  simpa [hv] using hhi
                · exfalso
                  have := hbound_mask («prefix» w b.val) (ws.getD b.val 0) (earOffAt t b.val) (9 + k) (by omega)
                  rw [this] at hhi; cases hhi
              · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hlo
                have hge9 : 9 ≤ k := of_decide_eq_true hlo.1
                rw [Nat.testBit_and, Bool.and_eq_true] at hlo
                have hv : (jf + 9).val = k - 9 := by change (k + 9) % 18 = k - 9; omega
                simpa [hv] using hlo.2.1
            have hsb := rimMaskStep_sound C ws t hlen hsum htag b (jf + 9) hj9
            have hgj := List.all_eq_true.mp hgb jf (List.mem_finRange jf)
            rw [ite_eq_left hsa] at hgj
            simp [hsb] at hgj
      · rw [hbound_mask _ _ _ k (by omega)]; simp
    · apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_and, Nat.zero_testBit]
      by_cases hk18 : k < 18
      · cases ha_bit : (rimMaskStep («prefix» w a.val) (ws.getD a.val 0) (earOffAt t a.val)).testBit k with
        | false => simp
        | true =>
          cases hb_bit : (rimMaskStep («prefix» w b.val) (ws.getD b.val 0) (earOffAt t b.val)).testBit k with
          | false => simp
          | true =>
            let jf : Fin 18 := ⟨k, hk18⟩
            have hsa := rimMaskStep_sound C ws t hlen hsum htag a jf ha_bit
            have hsb := rimMaskStep_sound C ws t hlen hsum htag b jf hb_bit
            have hgj := List.all_eq_true.mp hgb jf (List.mem_finRange jf)
            rw [ite_eq_left hsa] at hgj
            have htri_mem : ({.inl jf, shell a, shell b} : Finset Site) ∈ region C w := by
              have h2 := (Bool.and_eq_true_iff.mp hgj).2
              simp [hsb] at h2
              exact h2
            have htri_bit := tri_in_region_mask C w htot a b hab jf htri_mem
            have h262 : (262143 : Nat).testBit k = true := by
              have : ∀ m : Fin 18, (262143 : Nat).testBit m.val = true := by decide
              exact this ⟨k, hk18⟩
            rw [Nat.testBit_xor, h262, htri_bit]
            simp
      · rw [hbound_mask _ _ _ k (by omega)]; simp

private theorem emptyInfo_zero2_spec (cuts : List Caps.B18Actual.TenCapEmpty.Cut) (j : Fin 10) (k : Nat)
    (hbit : ((emptyInfo cuts).zero2Mask.getD j.val 0).testBit k = true) :
    ∃ r ∈ cuts, r.gain = 0 ∧ ∃ hk : k < j.val,
      r.slots = [⟨k, by omega⟩, j] ∨ r.slots = [j, ⟨k, by omega⟩] := by
  have hget : (emptyInfo cuts).zero2Mask.getD j.val 0 =
      cuts.foldl (fun mask r =>
        match r.slots with
        | [a, b] =>
          if b == j && a.val < j.val && r.gain == 0 then mask ||| (1 <<< a.val)
          else if a == j && b.val < j.val && r.gain == 0 then mask ||| (1 <<< b.val)
          else mask
        | _ => mask) 0 := by
    unfold emptyInfo
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some]
    rfl
  rw [hget] at hbit
  let f : Caps.B18Actual.TenCapEmpty.Cut → Option Nat := fun r =>
    match r.slots with
    | [a, b] =>
      if b == j && a.val < j.val && r.gain == 0 then some a.val
      else if a == j && b.val < j.val && r.gain == 0 then some b.val
      else none
    | _ => none
  have heq : cuts.foldl (fun mask r =>
      match r.slots with
      | [a, b] =>
        if b == j && a.val < j.val && r.gain == 0 then mask ||| (1 <<< a.val)
        else if a == j && b.val < j.val && r.gain == 0 then mask ||| (1 <<< b.val)
        else mask
      | _ => mask) 0 =
      cuts.foldl (fun m x => match f x with | some b => m ||| (1 <<< b) | none => m) 0 := by
    have haux : ∀ (l : List Caps.B18Actual.TenCapEmpty.Cut) (acc : Nat),
        l.foldl (fun mask r =>
          match r.slots with
          | [a, b] =>
            if b == j && a.val < j.val && r.gain == 0 then mask ||| (1 <<< a.val)
            else if a == j && b.val < j.val && r.gain == 0 then mask ||| (1 <<< b.val)
            else mask
          | _ => mask) acc =
        l.foldl (fun m x => match f x with | some b => m ||| (1 <<< b) | none => m) acc := by
      intro l; induction l with
      | nil => intros; rfl
      | cons x xs ih =>
        intro acc; simp only [List.foldl_cons, f]
        cases x.slots with
        | nil => exact ih _
        | cons a tl =>
          cases tl with
          | nil => exact ih _
          | cons b tl2 =>
            cases tl2 with
            | nil => dsimp only; split_ifs <;> exact ih _
            | cons _ _ => exact ih _
    exact haux _ _
  rw [heq, mem_testBit_foldl_or] at hbit
  rcases hbit with h0 | ⟨r, hr, hfr⟩
  · simp at h0
  · dsimp only [f] at hfr
    cases hsl : r.slots with
    | nil => rw [hsl] at hfr; simp at hfr
    | cons a tl =>
      cases tl with
      | nil => rw [hsl] at hfr; simp at hfr
      | cons b tl2 =>
        cases tl2 with
        | nil =>
          rw [hsl] at hfr; dsimp only at hfr
          split_ifs at hfr with h1 h2
          · obtain ⟨hab, hg0⟩ := Bool.and_eq_true_iff.mp h1
            obtain ⟨hbj, haj⟩ := Bool.and_eq_true_iff.mp hab
            have hbj' : b = j := beq_iff_eq.mp hbj; subst b
            have hg0' := beq_iff_eq.mp hg0
            have haj' := of_decide_eq_true haj
            have hak := Option.some.inj hfr
            have hklt : k < j.val := by omega
            have ha_eq : a = ⟨k, by omega⟩ := Fin.ext hak
            exact ⟨r, hr, hg0', hklt, Or.inl (by rw [hsl, ha_eq])⟩
          · obtain ⟨hab, hg0⟩ := Bool.and_eq_true_iff.mp h2
            obtain ⟨haj, hbj⟩ := Bool.and_eq_true_iff.mp hab
            have haj' : a = j := beq_iff_eq.mp haj; subst a
            have hg0' := beq_iff_eq.mp hg0
            have hbj' := of_decide_eq_true hbj
            have hbk := Option.some.inj hfr
            have hklt : k < j.val := by omega
            have hb_eq : b = ⟨k, by omega⟩ := Fin.ext hbk
            exact ⟨r, hr, hg0', hklt, Or.inr (by rw [hsl, hb_eq])⟩
        | cons _ _ => rw [hsl] at hfr; simp at hfr

private theorem emptyInfo_zero1_spec (cuts : List Caps.B18Actual.TenCapEmpty.Cut) (i : Fin 10) :
    ∀ m, (emptyInfo cuts).zero1Gain.getD i.val none = some m →
      ∃ r ∈ cuts, r.slots = [i] ∧ m = r.gain := by
  have hget : (emptyInfo cuts).zero1Gain.getD i.val none =
      cuts.foldl (fun best c => if c.slots == [i] then minOpt best (some c.gain) else best) none := by
    unfold emptyInfo
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  rw [hget]
  have hfold : ∀ (l : List Caps.B18Actual.TenCapEmpty.Cut) (acc : Option Nat),
      (∀ m, acc = some m → ∃ r ∈ cuts, r.slots = [i] ∧ m = r.gain) →
      (∀ c ∈ l, c ∈ cuts) →
      ∀ m, l.foldl (fun best c => if c.slots == [i] then minOpt best (some c.gain) else best) acc = some m →
        ∃ r ∈ cuts, r.slots = [i] ∧ m = r.gain := by
    intro l; induction l with
    | nil => intro acc h _; exact h
    | cons x xs ih =>
      intro acc h hsub
      simp only [List.foldl_cons]
      apply ih _ _ (fun c hc => hsub c (List.mem_cons_of_mem _ hc))
      intro m hm
      split_ifs at hm with hmatch
      · cases acc with
        | none =>
          simp only [minOpt, Option.some.injEq] at hm
          exact ⟨x, hsub x List.mem_cons_self, beq_iff_eq.mp hmatch, hm.symm⟩
        | some a =>
          simp only [minOpt, Option.some.injEq] at hm
          rcases le_total a x.gain with hle | hge
          · rw [Nat.min_eq_left hle] at hm; exact h m (congrArg some hm)
          · rw [Nat.min_eq_right hge] at hm
            exact ⟨x, hsub x List.mem_cons_self, beq_iff_eq.mp hmatch, hm.symm⟩
      · exact h m hm
  exact hfold cuts none (fun _ h => by cases h) (fun _ h => h)

theorem allM_mem {α : Type*} (f : α → StateM Book Bool) (xs : List α) (bk : Book)
    (hok : (allM f xs |>.run bk).1 = true) :
    ∀ x ∈ xs, ∃ bk', (f x |>.run bk').1 = true := by
  induction xs generalizing bk with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    unfold allM at hok
    dsimp only [Bind.bind, Pure.pure, StateT.bind, StateT.pure, StateT.run, Id.run] at hok
    cases hf : f a bk with
    | mk ok bk1 =>
      rw [hf] at hok; dsimp only at hok
      cases ok with
      | false =>
        simp [StateT.pure] at hok
      | true =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact ⟨bk, by change (f x bk).1 = true; rw [hf]⟩
        · exact ih bk1 hok x htail

/-! ### 5. Main soundness theorem for `evalFast` -/

private theorem walkFast_member (buy : Fans.B18Actual.FanChart.Ring → Bool)
    (testLeaf : (r : Fans.B18Actual.FanChart.Ring) → StateM Book (Computed (buy r)))
    (C : Finset (Finset Site)) (cuts : List Caps.B18Actual.TenCapEmpty.Cut)
    (useGate useSep : Bool) (cap : Int) (t : Tag)
    (ws : List Nat) (hlen : ws.length = 10) (hsum : ws.sum = 18)
    (htag : t ∈ Scalar.B18Actual.TenScalarDomain.tags ws)
    (hscore : (TenDegreeScore.score (Fans.B18Actual.FanChart.word ⟨ws, t⟩) : Int) < cap)
    (hdeg : TenLocalDegrees.possible (region C (Fans.B18Actual.FanChart.word ⟨ws, t⟩)) = true)
    (hempty : Caps.B18Actual.TenCapEmpty.check cuts t ws = true)
    (hgate : useGate = true → TenSeparator.gate (region C (Fans.B18Actual.FanChart.word ⟨ws, t⟩)) = true)
    (hsep : useSep = true → ∀ r ∈ fastRules C,
      r.a < r.b ∧ r.b < 10 ∧
      r.mask.testBit («prefix» (Fans.B18Actual.FanChart.word ⟨ws, t⟩) r.b -
        «prefix» (Fans.B18Actual.FanChart.word ⟨ws, t⟩) (r.a + 1)) = false ∧
      r.mask.testBit («prefix» (Fans.B18Actual.FanChart.word ⟨ws, t⟩) (r.b + 1) -
        «prefix» (Fans.B18Actual.FanChart.word ⟨ws, t⟩) r.a) = false) :
    let w := Fans.B18Actual.FanChart.word ⟨ws, t⟩
    ∀ (rem need idx gain : Nat) (minZ1 : Option Nat) (zeroMask fourMask : Nat) (prefs rimMasks : Array Nat) (acc rest : List Nat) (book : Book),
      acc ++ rest = ws →
      acc.length = idx →
      idx + rem = 10 →
      rest ∈ Scalar.B18Actual.TenScalarDomain.widths rem need →
      18 - need = «prefix» w idx →
      need ≤ 18 →
      gain = prefixGain t acc →
      (∀ m, minZ1 = some m → ∃ r ∈ cuts, (∀ s ∈ r.slots, ws.getD s.val 0 = 0) ∧ m = r.gain) →
      (∀ k, zeroMask.testBit k = true → k < idx ∧ ws.getD k 0 = 0) →
      (∀ k, fourMask.testBit k = true → ∃ j : Fin 12, j.val = k ∧ degree (region C w) (interiorOfIdx j) = 4) →
      prefs.size = idx + 1 →
      (∀ k ≤ idx, prefs.getD k 0 = «prefix» w k) →
      (useGate = true → rimMasks.size = idx ∧
        ∀ a : Fin 10, a.val < idx → rimMasks.getD a.val 0 =
          rimMaskStep («prefix» w a.val) (ws.getD a.val 0) (earOffAt t a.val)) →
      (walkFast buy testLeaf (degInfo C) (gateInfo C) (sepInfo C) (emptyInfo cuts) useGate useSep cap t
        rem need idx gain minZ1 zeroMask fourMask prefs rimMasks acc |>.run book).1 = true →
      buy ⟨ws, t⟩ = true := by
  intro w rem
  induction rem with
  | zero =>
    intro need idx gain minZ1 zeroMask fourMask prefs rimMasks acc rest book
      hsplit hacc_len hidx_rem hrest hpref hneed_le _ _ _ _ _ _ _ hwalk
    by_cases hn0 : need = 0
    · subst hn0
      have hrest_nil : rest = [] := by simpa [Scalar.B18Actual.TenScalarDomain.widths] using hrest
      subst hrest_nil
      have hacc_eq : acc = ws := by simpa using hsplit
      subst acc
      unfold walkFast at hwalk
      simp only [beq_self_eq_true] at hwalk
      dsimp only [Bind.bind, Pure.pure, StateT.bind, StateT.pure, StateT.run, Id.run] at hwalk
      exact (testLeaf ⟨ws, t⟩ |>.run book).1.property.symm.trans hwalk
    · simp [Scalar.B18Actual.TenScalarDomain.widths, hn0] at hrest
  | succ rem ih =>
    intro need idx gain minZ1 zeroMask fourMask prefs rimMasks acc rest book
      hsplit hacc_len hidx_rem hrest hpref hneed_le hgain hminZ1 hzero hfour hprefs_sz hprefs_val hrim hwalk
    have hmass := mass_bound (rem + 1) need rest hrest
    obtain ⟨v, hv_range, hv_rest⟩ := List.mem_flatMap.mp hrest
    obtain ⟨xs, hxs_mem, rfl⟩ := List.mem_map.mp hv_rest
    have hv_le : v ≤ min need 4 := Nat.lt_succ_iff.mp (List.mem_range.mp hv_range)
    have hv_le_need : v ≤ need := hv_le.trans (min_le_left _ _)
    have hv_le4 : v ≤ 4 := hv_le.trans (min_le_right _ _)
    have hrem_mass := mass_bound rem (need - v) xs hxs_mem
    have hidx10 : idx < 10 := by omega
    let idxF : Fin 10 := ⟨idx, hidx10⟩
    have hws_idx : ws.getD idx 0 = v := by
      have hlt : idx < ws.length := by omega
      rw [← hsplit, List.getD_eq_getElem _ 0 (by simp [hsplit, hlen]; omega)]
      rw [List.getElem_append_right (by omega)]
      simp [hacc_len]
    have hsteps_idx : steps w idxF = v := by
      rw [steps_fanWord ws t hlen htag idxF, hws_idx]
    let lo := if need > 4 * rem then need - 4 * rem else 0
    let hi := min need 4
    have hlo_le : lo ≤ v := by dsimp only [lo]; split_ifs <;> omega
    have hv_le_hi : v ≤ hi := hv_le
    unfold walkFast at hwalk
    rw [ite_eq_right (by omega : ¬(need > 4 * (rem + 1)))] at hwalk
    dsimp only at hwalk
    have hv_mem : v - lo ∈ List.range (hi + 1 - lo) := List.mem_range.mpr (by omega)
    obtain ⟨bk', hbody_raw⟩ := allM_mem _ (List.range (hi + 1 - lo)) book hwalk (v - lo) hv_mem
    have hlo_add : lo + (v - lo) = v := by omega
    rw [hlo_add] at hbody_raw
    -- Now verify the 5 physical guard conditions at `v`!
    let earOff := earOffAt t idx
    have h1_ear : (match earOff with | some j0 => decide (j0 + 2 ≤ v) | none => true) = true := by
      cases hear : earOff with
      | none => rfl
      | some j0 =>
        have ht_eq : t = some (idx, j0) := earOffAt_eq_some hear
        have hready := ready t (acc ++ [v]) xs (by simpa [List.append_assoc, hsplit] using htag)
        rw [ht_eq] at hready
        have hr := of_decide_eq_true hready
        have hlen_a : (acc ++ [v]).length = idx + 1 := by simp [hacc_len]
        have hget_a : (acc ++ [v]).getD idx 0 = v := by
          rw [List.getD_eq_getElem _ 0 (by omega), List.getElem_append_right (by omega)]
          simp [hacc_len]
        rcases hr with hbad | hok
        · omega
        · rw [hget_a] at hok; exact decide_eq_true hok
    have hgain' : gain + localGain t (Fin.ofNat 10 idx) v = prefixGain t (acc ++ [v]) := by
      rw [hgain]
      unfold prefixGain
      have hlen1 : (acc ++ [v]).length = idx + 1 := by simp [hacc_len]
      have hsum_eq : (∑ i : Fin 10, if i.val < idx + 1 then localGain t i ((acc ++ [v]).getD i.val 0) else 0) =
          (∑ i : Fin 10, if i.val < idx then localGain t i (acc.getD i.val 0) else 0) +
          localGain t idxF v := by
        have hpt : ∀ i : Fin 10,
            (if i.val < idx + 1 then localGain t i ((acc ++ [v]).getD i.val 0) else 0) =
            (if i.val < idx then localGain t i (acc.getD i.val 0) else 0) +
            (if i = idxF then localGain t idxF v else 0) := fun i => by
          by_cases hlt : i.val < idx
          · have hne : i ≠ idxF := fun h => by have := congrArg Fin.val h; dsimp [idxF] at this; omega
            have hlt1 : i.val < idx + 1 := by omega
            have hget : (acc ++ [v]).getD i.val 0 = acc.getD i.val 0 := by
              rw [List.getD_eq_getElem _ 0 (by rw [hlen1]; omega), List.getD_eq_getElem _ 0 (by rw [hacc_len]; omega),
                List.getElem_append_left (by rw [hacc_len]; omega)]
            rw [ite_eq_left hlt1, ite_eq_left hlt, ite_eq_right hne, add_zero, hget]
          · by_cases heq : i.val = idx
            · have hie : i = idxF := Fin.ext heq
              have hlt1 : i.val < idx + 1 := by omega
              have hget : (acc ++ [v]).getD i.val 0 = v := by
                rw [List.getD_eq_getElem _ 0 (by rw [hlen1]; omega), List.getElem_append_right (by rw [hacc_len]; omega)]
                simp [heq, hacc_len]
              rw [ite_eq_left hlt1, ite_eq_right hlt, ite_eq_left hie, zero_add, hget, hie]
            · have hne : i ≠ idxF := fun h => by have := congrArg Fin.val h; dsimp [idxF] at this; omega
              have hnlt1 : ¬(i.val < idx + 1) := by omega
              rw [ite_eq_right hnlt1, ite_eq_right hlt, ite_eq_right hne, add_zero]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hfin : Fin.ofNat 10 idx = idxF := by apply Fin.ext; simp [Fin.ofNat, idxF, Nat.mod_eq_of_lt hidx10]
      rw [hlen1, hacc_len, hfin, hsum_eq]
    have hgain'_le : prefixGain t (acc ++ [v]) ≤ TenDegreeScore.score w := by
      have hlow := lower t (acc ++ [v]) xs
      simpa [List.append_assoc, hsplit, w] using hlow
    have hminZ1'_inv : ∀ m, (if v == 0 then minOpt minZ1 ((emptyInfo cuts).zero1Gain.getD idx none) else minZ1) = some m →
        ∃ r ∈ cuts, (∀ s ∈ r.slots, ws.getD s.val 0 = 0) ∧ m = r.gain := by
      intro m hm
      split_ifs at hm with hv0
      · have hv_eq : v = 0 := beq_iff_eq.mp hv0
        cases hmz : minZ1 with
        | none =>
          rw [hmz, minOpt] at hm
          obtain ⟨r, hr, hsl, hrg⟩ := emptyInfo_zero1_spec cuts idxF m hm
          refine ⟨r, hr, fun s hs => ?_, hrg⟩
          rw [hsl, List.mem_singleton] at hs; subst hs; simpa [hv_eq] using hws_idx
        | some a =>
          cases hz : (emptyInfo cuts).zero1Gain.getD idx none with
          | none =>
            rw [hmz, hz] at hm
            simp only [minOpt] at hm
            exact hminZ1 m (hmz.trans hm)
          | some b =>
            rw [hmz, hz] at hm
            simp only [minOpt, Option.some.injEq] at hm
            rcases le_total a b with hle | hge
            · rw [Nat.min_eq_left hle] at hm
              exact hminZ1 m (hmz.trans (congrArg some hm))
            · rw [Nat.min_eq_right hge] at hm
              obtain ⟨r, hr, hsl, hrg⟩ := emptyInfo_zero1_spec cuts idxF m (hz.trans (congrArg some hm))
              refine ⟨r, hr, fun s hs => ?_, hrg⟩
              rw [hsl, List.mem_singleton] at hs; subst hs; simpa [hv_eq] using hws_idx
      · exact hminZ1 m hm
    have hgain'_okMin : okMinOpt (gain + localGain t (Fin.ofNat 10 idx) v)
        (if v == 0 then minOpt minZ1 ((emptyInfo cuts).zero1Gain.getD idx none) else minZ1) = true := by
      cases hm : (if v == 0 then minOpt minZ1 ((emptyInfo cuts).zero1Gain.getD idx none) else minZ1) with
      | none => rfl
      | some m =>
        obtain ⟨r, hr, hsl0, rfl⟩ := hminZ1'_inv m hm
        rw [okMinOpt, hgain']
        have hrc := List.all_eq_true.mp hempty r hr
        have hall0 : r.slots.all (Caps.B18Actual.TenCapEmpty.emptyAt ws) = true := by
          apply List.all_eq_true.mpr; intro s hs
          exact decide_eq_true ⟨by omega, hsl0 s hs⟩
        rw [hall0, Bool.not_true, Bool.false_or] at hrc
        have hlt_w : prefixGain t ws < r.gain := of_decide_eq_true hrc
        have hpg_le : prefixGain t (acc ++ [v]) ≤ prefixGain t ws := by
          unfold prefixGain
          apply Finset.sum_le_sum; intro i _
          by_cases hi : i.val < (acc ++ [v]).length
          · have hsplit2 : (acc ++ [v]) ++ xs = ws := by simpa [List.append_assoc] using hsplit
            have hiw : i.val < ws.length := by rw [← hsplit2, List.length_append]; omega
            have hget : ws.getD i.val 0 = (acc ++ [v]).getD i.val 0 := by
              rw [← hsplit2, List.getD_eq_getElem _ 0 (by rw [List.length_append]; omega),
                List.getD_eq_getElem _ 0 hi, List.getElem_append_left hi]
            rw [ite_eq_left hi, ite_eq_left hiw, hget]
          · rw [ite_eq_right hi]; exact Nat.zero_le _
        exact decide_eq_true (hpg_le.trans_lt hlt_w)
    have hokZero2 : (if v == 0 then (zeroMask &&& (emptyInfo cuts).zero2Mask.getD idx 0) == 0 else true) = true := by
      split_ifs with hv0
      · have hv_eq : v = 0 := beq_iff_eq.mp hv0
        rw [beq_iff_eq]
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.zero_testBit]
        cases hz : zeroMask.testBit k with
        | false => simp
        | true =>
          cases hm : ((emptyInfo cuts).zero2Mask.getD idx 0).testBit k with
          | false => simp
          | true =>
            exfalso
            obtain ⟨hk_lt, hwk0⟩ := hzero k hz
            obtain ⟨r, hr, hg0, hk_lt', hsl⟩ := emptyInfo_zero2_spec cuts idxF k hm
            have hrc := List.all_eq_true.mp hempty r hr
            have hall0 : r.slots.all (Caps.B18Actual.TenCapEmpty.emptyAt ws) = true := by
              apply List.all_eq_true.mpr; intro s hs
              rcases hsl with h | h <;> rw [h] at hs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              · rcases hs with rfl | rfl
                · exact decide_eq_true ⟨by omega, hwk0⟩
                · exact decide_eq_true ⟨by omega, by simpa [hv_eq] using hws_idx⟩
              · rcases hs with rfl | rfl
                · exact decide_eq_true ⟨by omega, by simpa [hv_eq] using hws_idx⟩
                · exact decide_eq_true ⟨by omega, hwk0⟩
            rw [hall0, Bool.not_true, Bool.false_or, hg0] at hrc
            have := of_decide_eq_true hrc
            omega
      · rfl
    have h2_guard : (decide (((gain + localGain t (Fin.ofNat 10 idx) v : Nat) : Int) < cap) &&
        okMinOpt (gain + localGain t (Fin.ofNat 10 idx) v)
          (if v == 0 then minOpt minZ1 ((emptyInfo cuts).zero1Gain.getD idx none) else minZ1) &&
        (if v == 0 then (zeroMask &&& (emptyInfo cuts).zero2Mask.getD idx 0) == 0 else true)) = true := by
      have hlt_cap : ((gain + localGain t (Fin.ofNat 10 idx) v : Nat) : Int) < cap := by
        rw [hgain']
        have hle_i : (prefixGain t (acc ++ [v]) : Int) ≤ (TenDegreeScore.score w : Int) := by exact_mod_cast hgain'_le
        exact hle_i.trans_lt hscore
      rw [decide_eq_true hlt_cap, hgain'_okMin, hokZero2]; rfl
    -- Guard 3: `okDeg`
    have hw_eq : v - (if earOff.isSome then 1 else 0) = w.width idxF := by
      cases hear : earOff with
      | none =>
        have hnot := earOffAt_eq_none hear
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Nat.sub_zero,
          w, Fans.B18Actual.FanChart.word, idxF, hws_idx, hnot]
      | some j0 =>
        have hteq := earOffAt_eq_some hear
        simp only [Option.isSome_some, ite_true, w, Fans.B18Actual.FanChart.word, idxF, hws_idx, hteq, Option.map_some]
    obtain ⟨_, _, hdeg_ge4, hdeg_no4⟩ := degInfo_physical C w hdeg
    have hdeg_ge : 4 ≤ (degInfo C).inner.getD idx 0 + 2 + (v - (if earOff.isSome then 1 else 0)) := by
      rw [hw_eq]; exact hdeg_ge4 idxF
    have h3_deg : (decide (4 ≤ (degInfo C).inner.getD idx 0 + 2 + (v - (if earOff.isSome then 1 else 0))) &&
        ((degInfo C).inner.getD idx 0 + 2 + (v - (if earOff.isSome then 1 else 0)) != 4 ||
          (fourMask &&& (degInfo C).adjMask.getD idx 0) == 0)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hdeg_ge, ?_⟩
      by_cases h4 : (degInfo C).inner.getD idx 0 + 2 + (v - (if earOff.isSome then 1 else 0)) = 4
      · rw [Bool.or_eq_true]; right; rw [beq_iff_eq]
        rw [hw_eq] at h4
        exact (hdeg_no4 idxF fourMask hfour h4).1
      · rw [Bool.or_eq_true]; left; exact bne_iff_ne.mpr h4
    -- Guard 4: `okSep`
    have hpref' : 18 - need + v = «prefix» w (idx + 1) := by
      rw [hpref]
      simp only [«prefix», Finset.sum_range_succ, ← hsteps_idx]
      congr 2; apply Fin.ext; simp [idxF, Nat.mod_eq_of_lt hidx10]
    have h4_sep : (!useSep || sepStepOk (sepInfo C) idx (18 - need) (18 - need + v) prefs) = true := by
      cases hus : useSep with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_or]
        unfold sepStepOk
        have hget : (sepInfo C).rulesAt.getD idx [] = (fastRules C).filter fun r => r.b == idx := by
          unfold sepInfo
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hidx10, Option.getD_some]
        rw [hget]
        apply List.all_eq_true.mpr; intro r hr
        obtain ⟨hr_mem, hrb⟩ := List.mem_filter.mp hr
        have hrb_eq : r.b = idx := beq_iff_eq.mp hrb
        obtain ⟨hrab, _, hm1, hm2⟩ := hsep hus r hr_mem
        dsimp only
        rw [hpref', hpref, hprefs_val (r.a + 1) (by omega), hprefs_val r.a (by omega), ← hrb_eq, hm1, hm2]
        rfl
    -- Guard 5: `okGate`
    have hprefs'_sz : (prefs.push (18 - need + v)).size = idx + 2 := by simp [hprefs_sz]
    have hprefs'_val : ∀ k ≤ idx + 1, (prefs.push (18 - need + v)).getD k 0 = «prefix» w k := fun k hk => by
      by_cases hkl : k ≤ idx
      · have hlt : k < prefs.size := by omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hlt, Option.getD_some]
        have hv := hprefs_val k hkl
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some] at hv
        exact hv
      · have hkeq : k = idx + 1 := by omega
        subst hkeq
        rw [Array.getD_eq_getD_getElem?]
        conv_lhs => rw [← hprefs_sz]
        rw [Array.getElem?_push_size, Option.getD_some]
        exact hpref'
    have h5_gate : (!useGate || gateStepOk (gateInfo C) idx (prefs.push (18 - need + v)) rimMasks
        (if useGate then rimMaskStep (18 - need) v earOff else 0)) = true := by
      cases hug : useGate with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_or, ite_true]
        have hgs := gateStepOk_of_gate C ws t hlen hsum htag (hgate hug) idxF (prefs.push (18 - need + v)) rimMasks
          hprefs'_val (hrim hug).2
        dsimp only at hgs
        simpa only [idxF, hpref, hws_idx] using hgs
    -- Apply induction hypothesis!
    have hsub_true : (walkFast buy testLeaf (degInfo C) (gateInfo C) (sepInfo C) (emptyInfo cuts) useGate useSep cap t
        rem (need - v) (idx + 1) (gain + localGain t (Fin.ofNat 10 idx) v)
        (if v == 0 then minOpt minZ1 ((emptyInfo cuts).zero1Gain.getD idx none) else minZ1)
        (if v == 0 then zeroMask ||| (1 <<< idx) else zeroMask)
        (if (degInfo C).inner.getD idx 0 + 2 + (v - (if earOff.isSome then 1 else 0)) == 4 then fourMask ||| (1 <<< idx) else fourMask)
        (prefs.push (18 - need + v))
        (if useGate then rimMasks.push (rimMaskStep (18 - need) v earOff) else rimMasks)
        (acc ++ [v]) |>.run bk').1 = true := by
      unfold walkFastStep at hbody_raw
      dsimp only at hbody_raw
      rw [ite_eq_left h1_ear, ite_eq_left h2_guard, ite_eq_left h3_deg, ite_eq_left h4_sep, ite_eq_left h5_gate] at hbody_raw
      by_cases hug : useGate = true <;> simpa [hug, earOff] using hbody_raw
    apply ih (need - v) (idx + 1) (gain + localGain t (Fin.ofNat 10 idx) v)
      (if v == 0 then minOpt minZ1 ((emptyInfo cuts).zero1Gain.getD idx none) else minZ1)
      (if v == 0 then zeroMask ||| (1 <<< idx) else zeroMask)
      (if (degInfo C).inner.getD idx 0 + 2 + (v - (if earOff.isSome then 1 else 0)) == 4 then fourMask ||| (1 <<< idx) else fourMask)
      (prefs.push (18 - need + v))
      (if useGate then rimMasks.push (rimMaskStep (18 - need) v earOff) else rimMasks)
      (acc ++ [v]) xs bk'
      (by simpa [List.append_assoc] using hsplit)
      (by simp [hacc_len])
      (by omega)
      hxs_mem
      (by rw [← hpref']; omega)
      (by omega)
      hgain'
      hminZ1'_inv
      (by
        intro k hk
        split_ifs at hk with hv0
        · rw [Nat.testBit_or, Bool.or_eq_true] at hk
          rcases hk with h1 | h2
          · obtain ⟨hl, hz⟩ := hzero k h1; exact ⟨by omega, hz⟩
          · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h2
            have hle := of_decide_eq_true h2.1
            have hki : k = idx := by
              cases hd : k - idx with
              | zero => omega
              | succ d => rw [hd, Nat.testBit_succ] at h2; simp at h2
            subst hki
            exact ⟨by omega, by simpa [beq_iff_eq.mp hv0] using hws_idx⟩
        · obtain ⟨hl, hz⟩ := hzero k hk; exact ⟨by omega, hz⟩)
      (by
        intro k hk
        by_cases h4 : ((degInfo C).inner.getD idx 0 + 2 + (v - (if earOff.isSome then 1 else 0)) == 4) = true
        · rw [ite_eq_left h4] at hk
          have h4' := beq_iff_eq.mp h4
          rw [hw_eq] at h4'
          exact (hdeg_no4 idxF fourMask hfour h4').2 k hk
        · rw [ite_eq_right h4] at hk
          exact hfour k hk)
      hprefs'_sz
      hprefs'_val
      (by
        intro hug
        rw [hug, ite_eq_left rfl]
        obtain ⟨hr_sz, hr_val⟩ := hrim hug
        refine ⟨by simp [hr_sz], fun a ha => ?_⟩
        by_cases halt : a.val < idx
        · have hlt : a.val < rimMasks.size := by omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hlt, Option.getD_some]
          have hv := hr_val a halt
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some] at hv
          exact hv
        · have ha_eq : a.val = idx := by omega
          rw [Array.getD_eq_getD_getElem?, ha_eq]
          conv_lhs => rw [← hr_sz]
          rw [Array.getElem?_push_size, Option.getD_some, hpref, hws_idx])
      hsub_true

theorem evalFast_member (buy : Fans.B18Actual.FanChart.Ring → Bool)
    (testLeaf : (r : Fans.B18Actual.FanChart.Ring) → StateM Book (Computed (buy r)))
    (C : Finset (Finset Site)) (cuts : List Caps.B18Actual.TenCapEmpty.Cut)
    (useGate useSep : Bool) (cap : Int) (t : Tag)
    (ws : List Nat) (hlen : ws.length = 10) (hsum : ws.sum = 18)
    (hmem : ws ∈ Scalar.B18Actual.TenScalarDomain.widths 10 18)
    (htag : t ∈ Scalar.B18Actual.TenScalarDomain.tags ws)
    (hscore : (TenDegreeScore.score (Fans.B18Actual.FanChart.word ⟨ws, t⟩) : Int) < cap)
    (hdeg : TenLocalDegrees.possible (region C (Fans.B18Actual.FanChart.word ⟨ws, t⟩)) = true)
    (hempty : Caps.B18Actual.TenCapEmpty.check cuts t ws = true)
    (hgate : useGate = true → TenSeparator.gate (region C (Fans.B18Actual.FanChart.word ⟨ws, t⟩)) = true)
    (hsep : useSep = true → ∀ r ∈ fastRules C,
      r.a < r.b ∧ r.b < 10 ∧
      r.mask.testBit («prefix» (Fans.B18Actual.FanChart.word ⟨ws, t⟩) r.b -
        «prefix» (Fans.B18Actual.FanChart.word ⟨ws, t⟩) (r.a + 1)) = false ∧
      r.mask.testBit («prefix» (Fans.B18Actual.FanChart.word ⟨ws, t⟩) (r.b + 1) -
        «prefix» (Fans.B18Actual.FanChart.word ⟨ws, t⟩) r.a) = false)
    (book : Book)
    (hok : (evalFast buy testLeaf (degInfo C) (gateInfo C) (sepInfo C) (emptyInfo cuts)
      useGate useSep cap t |>.run book).1 = true) :
    buy ⟨ws, t⟩ = true := by
  obtain ⟨hdok, hdbad, _, _⟩ := degInfo_physical C (Fans.B18Actual.FanChart.word ⟨ws, t⟩) hdeg
  unfold evalFast at hok
  rw [hdok, hdbad] at hok
  simp only [Bool.not_true, Bool.false_or] at hok
  rw [ite_eq_right (by decide : ¬(false = true))] at hok
  exact walkFast_member buy testLeaf C cuts useGate useSep cap t ws hlen hsum htag hscore hdeg hempty hgate hsep
    10 18 0 0 none 0 (degInfo C).deepFourMask #[0] #[] [] ws book
    rfl rfl rfl hmem (by simp [«prefix»]) (le_refl _) (by simp [prefixGain]) (fun _ h => by cases h)
    (fun k hk => by simp at hk) (deepFourMask_inv C _) rfl
    (fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0
      simp [Array.getD, «prefix»])
    (fun _ => ⟨rfl, fun a ha => by omega⟩) hok

end DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan
