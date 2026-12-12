module

public import DiskCovering.N30.Lower.B18.K10.FastMesh
public import DiskCovering.N30.Lower.B18.K10.FastScan
public import DiskCovering.N30.Lower.B18.K10.LayerFares

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.OneEarFast
open DiskCovering.N30.Lower.B18.K10.B18Actual
open DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarGeometry
open DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget
open DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarPorts
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastMesh
open DiskCovering.N30.Lower.B18.K10.Grades.B18Actual.TenGradeExit
open DiskCovering.N30.Lower.B17.FullStars.FullStarRates
open scoped BigOperators Classical Fin.NatCast

/-- Prefix sums of a 10-step word in one 10-step pass. -/
def prefixArr (ws : List Nat) : Array Nat :=
  ((List.range 10).foldl (fun (st : Array Nat × Nat) i =>
    let acc' := st.2 + ws.getD i 0
    (st.1.push acc', acc')) (#[0], 0)).1

/-- Find the shell `i : Fin 10` owning edge index `pos < 18`. -/
def ownerShell (prefs : Array Nat) (pos : Nat) : Fin 10 :=
  ((List.finRange 10).find? fun i => decide (pos < prefs.getD (i.val + 1) 0)).getD 0

/-- O(1) exact one-ear boundary expense using the 3 distinguished slots. -/
def expenseFast (ws : List Nat) (i₀ j₀ : Nat) (deg : Array Nat)
    (o n c : DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key → ℚ) : ℚ :=
  let prefs := prefixArr ws
  let eRaw := prefs.getD i₀ 0 + j₀
  let sEar : Fin 10 := Fin.ofNat 10 i₀
  let sBefore := ownerShell prefs ((eRaw + 17) % 18)
  let sAfter := ownerShell prefs ((eRaw + 2) % 18)
  let k := fun j : Fin 10 => Fin.ofNat 10 (deg.getD j.val 0 - 4)
  let base : ℚ := ((List.finRange 10).map fun i =>
    let wi := ws.getD i.val 0 - (if i.val == i₀ then 1 else 0)
    (wi : ℚ) * o (k i)).sum
  base + (c (k sEar) - o (k sEar)) + (n (k sBefore) - o (k sBefore)) + (n (k sAfter) - o (k sAfter))

/-! ### Prefix & slot-position geometry for a valid one-ear ring -/

abbrev fanW (ws : List Nat) (i₀ j₀ : Nat) : Word :=
  Fans.B18Actual.FanChart.word ⟨ws, some (i₀, j₀)⟩

private theorem width_eq (ws : List Nat) (i₀ j₀ : Nat) (i : Fin 10) :
    (fanW ws i₀ j₀).width i = ws.getD i.val 0 - (if i.val = i₀ then 1 else 0) := by
  unfold fanW Fans.B18Actual.FanChart.word
  dsimp only [Option.map_some]
  by_cases h : i.val = i₀
  · simp [h]
  · have h' : i₀ ≠ i.val := Ne.symm h
    simp [h, h']

private theorem skip_eq (ws : List Nat) (i₀ j₀ : Nat) (i : Fin 10)
    (k : Fin ((fanW ws i₀ j₀).width i)) :
    (fanW ws i₀ j₀).skip i k = decide (i.val = i₀ ∧ k.val = j₀) := by
  unfold fanW Fans.B18Actual.FanChart.word
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

private theorem offset_eq_val (ws : List Nat) (i₀ j₀ : Nat)
    (i : Fin 10) (r : Nat) (hr : r ≤ (fanW ws i₀ j₀).width i) :
    offset (fanW ws i₀ j₀) i r = r + (if i.val = i₀ ∧ j₀ < r then 1 else 0) := by
  unfold offset
  have hpt : ∀ k ∈ Finset.range r,
      cost (fanW ws i₀ j₀) i k = 1 + (if i.val = i₀ ∧ k = j₀ then 1 else 0) := fun k hk => by
    have hklt : k < (fanW ws i₀ j₀).width i := lt_of_lt_of_le (Finset.mem_range.mp hk) hr
    unfold cost; rw [dite_eq_left hklt, skip_eq]
    by_cases h : i.val = i₀ ∧ k = j₀ <;> simp [h]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  congr 1
  by_cases hi0 : i.val = i₀
  · simp [hi0, Finset.sum_ite_eq']
  · simp [hi0]

private theorem steps_eq_getD (ws : List Nat) (i₀ j₀ : Nat) (hj : j₀ + 2 ≤ ws.getD i₀ 0) (i : Fin 10) :
    steps (fanW ws i₀ j₀) i = ws.getD i.val 0 := by
  unfold steps
  rw [offset_eq_val ws i₀ j₀ i _ (le_refl _), width_eq]
  by_cases hi0 : i.val = i₀
  · simp only [hi0, ite_true, true_and]
    have hlt : j₀ < ws.getD i₀ 0 - 1 := by omega
    rw [ite_eq_left hlt]; omega
  · simp [hi0]

private theorem prefix_eq_take_sum (ws : List Nat) (i₀ j₀ : Nat) (hlen : ws.length = 10)
    (hj : j₀ + 2 ≤ ws.getD i₀ 0) (k : Nat) (hk : k ≤ 10) :
    «prefix» (fanW ws i₀ j₀) k = (ws.take k).sum := by
  induction k with
  | zero => simp [«prefix»]
  | succ k ih =>
    have hkl : k < 10 := by omega
    have htake : ws.take (k + 1) = ws.take k ++ [ws.getD k 0] := by
      have hlt : k < ws.length := by omega
      rw [List.take_succ_eq_append_getElem hlt, List.getD_eq_getElem ws 0 hlt]
    rw [htake, List.sum_append, List.sum_singleton, ← ih (by omega)]
    simp only [«prefix», Finset.sum_range_succ]
    congr 1
    have hfin : (k : Fin 10) = ⟨k, hkl⟩ := by apply Fin.ext; simp [Nat.mod_eq_of_lt hkl]
    rw [hfin]
    exact steps_eq_getD ws i₀ j₀ hj ⟨k, hkl⟩

private theorem prefix_ten (ws : List Nat) (i₀ j₀ : Nat) (hlen : ws.length = 10) (hsum : ws.sum = 18)
    (hj : j₀ + 2 ≤ ws.getD i₀ 0) :
    «prefix» (fanW ws i₀ j₀) 10 = 18 := by
  rw [prefix_eq_take_sum ws i₀ j₀ hlen hj 10 (le_refl _), ← hlen, List.take_length, hsum]

private theorem prefixArr_getD (ws : List Nat) (i₀ j₀ : Nat) (hlen : ws.length = 10)
    (hj : j₀ + 2 ≤ ws.getD i₀ 0) (k : Nat) (hk : k ≤ 10) :
    (prefixArr ws).getD k 0 = «prefix» (fanW ws i₀ j₀) k := by
  let step : Array Nat × Nat → Nat → Array Nat × Nat := fun st i =>
    let acc' := st.2 + ws.getD i 0
    (st.1.push acc', acc')
  have hloop : ∀ n ≤ 10,
      let res := (List.range n).foldl step (#[0], 0)
      res.1.size = n + 1 ∧ res.2 = (ws.take n).sum ∧
      ∀ m ≤ n, res.1.getD m 0 = (ws.take m).sum := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨rfl, rfl, fun m hm => ?_⟩
      have hm0 : m = 0 := by omega
      subst hm0; rfl
    | succ n ih =>
      intro hn
      obtain ⟨hsz1, hacc1, hget1⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [step]
      have htake : ws.take (n + 1) = ws.take n ++ [ws.getD n 0] := by
        have hlt : n < ws.length := by omega
        rw [List.take_succ_eq_append_getElem hlt, List.getD_eq_getElem ws 0 hlt]
      have hacc2 : ((List.range n).foldl step (#[0], 0)).2 + ws.getD n 0 = (ws.take (n + 1)).sum := by
        rw [hacc1, htake, List.sum_append, List.sum_singleton]
      refine ⟨by rw [Array.size_push, hsz1], hacc2, fun m hm => ?_⟩
      by_cases hml : m ≤ n
      · have hlt : m < ((List.range n).foldl step (#[0], 0)).1.size := by omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hlt, Option.getD_some]
        have hg := hget1 m hml
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some] at hg
        exact hg
      · have hmeq : m = n + 1 := by omega
        subst hmeq
        rw [Array.getD_eq_getD_getElem?]
        conv_lhs => rw [← hsz1]
        rw [Array.getElem?_push_size, Option.getD_some]
        exact hacc2
  rw [prefix_eq_take_sum ws i₀ j₀ hlen hj k hk]
  exact (hloop 10 (le_refl _)).2.2 k hk

/-- Raw position in `[0, 18)` of a slot `p : Slot w`. -/
private def rawPos (w : Word) (p : Slot w) : Nat := «prefix» w p.1.val + offset w p.1 p.2.val

private theorem first_eq_rawPos (w : Word) (p : Slot w) :
    first w p = Fin.ofNat 18 (rawPos w p) := rfl

private theorem first_val_of_lt (w : Word) (p : Slot w) (hlt : rawPos w p < 18) :
    (first w p).val = rawPos w p := by
  change rawPos w p % 18 = rawPos w p
  exact Nat.mod_eq_of_lt hlt

private theorem fin18_sub1_ne : ∀ x : Fin 18, x - 1 ≠ x := by decide
private theorem fin18_sub1_ne_add1 : ∀ x : Fin 18, x - 1 ≠ x + 1 := by decide
private theorem fin18_add2_ne : ∀ x : Fin 18, x + 2 ≠ x := by decide
private theorem fin18_add2_ne_add1 : ∀ x : Fin 18, x + 2 ≠ x + 1 := by decide
private theorem fin18_sub1_ne_add2 : ∀ x : Fin 18, x - 1 ≠ x + 2 := by decide
private theorem fin18_add2_eq : ∀ x : Fin 18, x + 2 = (x + 1) + 1 := by decide
private theorem fin18_sub1_val : ∀ x : Fin 18, (x - 1).val = (x.val + 17) % 18 := by decide
private theorem fin18_add2_val : ∀ x : Fin 18, (x + 2).val = (x.val + 2) % 18 := by decide

private theorem rawPos_lt (ws : List Nat) (i₀ j₀ : Nat) (hlen : ws.length = 10) (hsum : ws.sum = 18)
    (hj : j₀ + 2 ≤ ws.getD i₀ 0) (p : Slot (fanW ws i₀ j₀)) :
    rawPos (fanW ws i₀ j₀) p + (if cut (fanW ws i₀ j₀) p then 2 else 1) ≤ «prefix» (fanW ws i₀ j₀) (p.1.val + 1) ∧
      «prefix» (fanW ws i₀ j₀) (p.1.val + 1) ≤ 18 := by
  have h10 := prefix_ten ws i₀ j₀ hlen hsum hj
  have hle18 : «prefix» (fanW ws i₀ j₀) (p.1.val + 1) ≤ 18 := by
    rw [← h10]
    unfold «prefix»
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : p.1.val + 1 ≤ 10))
  refine ⟨?_, hle18⟩
  have hstep : «prefix» (fanW ws i₀ j₀) (p.1.val + 1) = «prefix» (fanW ws i₀ j₀) p.1.val + ws.getD p.1.val 0 := by
    simp only [«prefix», Finset.sum_range_succ]
    congr 1
    have hfin : (p.1.val : Fin 10) = p.1 := by apply Fin.ext; simp
    rw [hfin]; exact steps_eq_getD ws i₀ j₀ hj p.1
  rw [hstep, rawPos, offset_eq_val ws i₀ j₀ p.1 p.2.val p.2.isLt.le]
  have hcut : cut (fanW ws i₀ j₀) p = decide (p.1.val = i₀ ∧ p.2.val = j₀) := skip_eq ws i₀ j₀ p.1 p.2
  rw [hcut]
  have hlt : p.2.val < ws.getD p.1.val 0 - (if p.1.val = i₀ then 1 else 0) :=
    lt_of_lt_of_eq p.2.isLt (width_eq ws i₀ j₀ p.1)
  by_cases hi0 : p.1.val = i₀
  · have hwi : ws.getD p.1.val 0 = ws.getD i₀ 0 := by rw [hi0]
    rw [ite_eq_left hi0, hwi] at hlt
    rw [hwi]
    simp only [hi0, true_and]
    by_cases hj0 : p.2.val = j₀
    · simp only [hj0, decide_true, ite_true, lt_self_iff_false, ite_false]; omega
    · by_cases hgt : j₀ < p.2.val
      · simp only [hj0, hgt, decide_false, Bool.false_eq_true, ite_false, ite_true]; omega
      · simp only [hj0, hgt, decide_false, Bool.false_eq_true, ite_false]; omega
  · rw [ite_eq_right hi0] at hlt
    simp only [hi0, false_and, decide_false, Bool.false_eq_true, ite_false]; omega

/-- Construct the unique slot covering edge `pos : Fin 18`. -/
private theorem exists_unique_edge_owner (ws : List Nat) (i₀ j₀ : Nat) (hlen : ws.length = 10) (hsum : ws.sum = 18)
    (hj : j₀ + 2 ≤ ws.getD i₀ 0) (pos : Fin 18) :
    ∃! p : Slot (fanW ws i₀ j₀),
      rawPos (fanW ws i₀ j₀) p ≤ pos.val ∧
        pos.val < rawPos (fanW ws i₀ j₀) p + (if cut (fanW ws i₀ j₀) p then 2 else 1) := by
  have h10 := prefix_ten ws i₀ j₀ hlen hsum hj
  have hmono : ∀ a b, a ≤ b → «prefix» (fanW ws i₀ j₀) a ≤ «prefix» (fanW ws i₀ j₀) b := fun a b hab =>
    Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have hex_i : ∃ i : Fin 10, «prefix» (fanW ws i₀ j₀) i.val ≤ pos.val ∧ pos.val < «prefix» (fanW ws i₀ j₀) (i.val + 1) := by
    have haux : ∀ k ≤ 10, pos.val < «prefix» (fanW ws i₀ j₀) k →
        ∃ i : Fin 10, i.val < k ∧ «prefix» (fanW ws i₀ j₀) i.val ≤ pos.val ∧ pos.val < «prefix» (fanW ws i₀ j₀) (i.val + 1) := by
      intro k; induction k with
      | zero => intro _ h; simp [«prefix»] at h
      | succ k ih =>
        intro hk hlt
        by_cases hle : «prefix» (fanW ws i₀ j₀) k ≤ pos.val
        · exact ⟨⟨k, by omega⟩, Nat.lt_succ_self k, hle, hlt⟩
        · obtain ⟨i, hil, h1, h2⟩ := ih (by omega) (by omega)
          exact ⟨i, by omega, h1, h2⟩
    obtain ⟨i, _, h1, h2⟩ := haux 10 (le_refl _) (by rw [h10]; exact pos.isLt)
    exact ⟨i, h1, h2⟩
  obtain ⟨i, hi1, hi2⟩ := hex_i
  have hstep_i : «prefix» (fanW ws i₀ j₀) (i.val + 1) = «prefix» (fanW ws i₀ j₀) i.val + ws.getD i.val 0 := by
    simp only [«prefix», Finset.sum_range_succ]
    congr 1
    have hfin : (i.val : Fin 10) = i := by apply Fin.ext; simp
    rw [hfin]; exact steps_eq_getD ws i₀ j₀ hj i
  let off := pos.val - «prefix» (fanW ws i₀ j₀) i.val
  have hpos_eq : pos.val = «prefix» (fanW ws i₀ j₀) i.val + off := by omega
  have hoff_lt : off < ws.getD i.val 0 := by omega
  have hex_r : ∃ r : Fin ((fanW ws i₀ j₀).width i),
      rawPos (fanW ws i₀ j₀) ⟨i, r⟩ ≤ pos.val ∧
        pos.val < rawPos (fanW ws i₀ j₀) ⟨i, r⟩ + (if cut (fanW ws i₀ j₀) ⟨i, r⟩ then 2 else 1) := by
    by_cases hi0 : i.val = i₀
    · have hwi : ws.getD i.val 0 = ws.getD i₀ 0 := by rw [hi0]
      have hw : (fanW ws i₀ j₀).width i = ws.getD i₀ 0 - 1 := by rw [width_eq, ite_eq_left hi0, hwi]
      have hoff_lt' : off < ws.getD i₀ 0 := hwi ▸ hoff_lt
      by_cases hle_j : off ≤ j₀
      · let r : Fin ((fanW ws i₀ j₀).width i) := ⟨off, by rw [hw]; omega⟩
        have hraw : rawPos (fanW ws i₀ j₀) ⟨i, r⟩ = pos.val := by
          rw [rawPos, offset_eq_val ws i₀ j₀ i r.val r.isLt.le]
          simp only [r, show ¬(j₀ < off) by omega, and_false, ite_false]; omega
        refine ⟨r, hraw.le, ?_⟩
        rw [hraw]; split_ifs <;> omega
      · by_cases heq_j : off = j₀ + 1
        · let r : Fin ((fanW ws i₀ j₀).width i) := ⟨j₀, by rw [hw]; omega⟩
          have hcut_r : cut (fanW ws i₀ j₀) ⟨i, r⟩ = true := by
            change (fanW ws i₀ j₀).skip i r = true; rw [skip_eq]; simp [r, hi0]
          have hraw : rawPos (fanW ws i₀ j₀) ⟨i, r⟩ = «prefix» (fanW ws i₀ j₀) i.val + j₀ := by
            rw [rawPos, offset_eq_val ws i₀ j₀ i r.val r.isLt.le]
            simp only [r, lt_self_iff_false, and_false, ite_false, Nat.add_zero]
          refine ⟨r, by omega, ?_⟩
          rw [hraw, hcut_r]; simp only [ite_true]; omega
        · let r : Fin ((fanW ws i₀ j₀).width i) := ⟨off - 1, by rw [hw]; omega⟩
          have hgt : j₀ < off - 1 := by omega
          have hge : 1 ≤ off := by omega
          have hraw : rawPos (fanW ws i₀ j₀) ⟨i, r⟩ = pos.val := by
            rw [rawPos, offset_eq_val ws i₀ j₀ i r.val r.isLt.le]
            simp only [r, hi0, hgt, and_self, ite_true]
            rw [Nat.sub_add_cancel hge, hpos_eq, hi0]
          refine ⟨r, hraw.le, ?_⟩
          rw [hraw]; split_ifs <;> omega
    · have hw : (fanW ws i₀ j₀).width i = ws.getD i.val 0 := by rw [width_eq, ite_eq_right hi0]; omega
      let r : Fin ((fanW ws i₀ j₀).width i) := ⟨off, by rw [hw]; exact hoff_lt⟩
      have hraw : rawPos (fanW ws i₀ j₀) ⟨i, r⟩ = pos.val := by
        rw [rawPos, offset_eq_val ws i₀ j₀ i r.val r.isLt.le]
        simp only [r, hi0, false_and, ite_false]; omega
      refine ⟨r, hraw.le, ?_⟩
      rw [hraw]; split_ifs <;> omega
  obtain ⟨r, hr1, hr2⟩ := hex_r
  refine ⟨⟨i, r⟩, ⟨hr1, hr2⟩, fun q ⟨hq1, hq2⟩ => ?_⟩
  have hqb := (rawPos_lt ws i₀ j₀ hlen hsum hj q).1
  have hq_lo : «prefix» (fanW ws i₀ j₀) q.1.val ≤ pos.val := le_trans (Nat.le_add_right _ _) hq1
  have hq_hi : pos.val < «prefix» (fanW ws i₀ j₀) (q.1.val + 1) := lt_of_lt_of_le hq2 hqb
  have hqi : q.1 = i := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono (q.1.val + 1) i.val (by omega); omega
    · have := hmono (i.val + 1) q.1.val (by omega); omega
  rcases q with ⟨qi, qr⟩
  dsimp only at hqi hq1 hq2
  subst qi
  congr 1
  apply Fin.ext
  rw [rawPos, offset_eq_val ws i₀ j₀ i qr.val qr.isLt.le] at hq1 hq2
  rw [rawPos, offset_eq_val ws i₀ j₀ i r.val r.isLt.le] at hr1 hr2
  have hcut_eq : ∀ s : Fin ((fanW ws i₀ j₀).width i),
      cut (fanW ws i₀ j₀) ⟨i, s⟩ = decide (i.val = i₀ ∧ s.val = j₀) := fun s => skip_eq ws i₀ j₀ i s
  rw [hcut_eq qr] at hq2
  rw [hcut_eq r] at hr2
  by_cases hi0 : i.val = i₀
  · simp only [hi0, true_and, decide_eq_true_eq] at hq1 hq2 hr1 hr2
    have h1 : ∀ a b : Nat,
        (a + if j₀ < a then 1 else 0) ≤ (b + if j₀ < b then 1 else 0) + (if b = j₀ then 1 else 0) →
        (b + if j₀ < b then 1 else 0) ≤ (a + if j₀ < a then 1 else 0) + (if a = j₀ then 1 else 0) →
        a = b := by
      intro a b hab hba
      split_ifs at hab hba <;> omega
    apply h1 qr.val r.val
    · split_ifs at hq1 hr2 ⊢ <;> omega
    · split_ifs at hr1 hq2 ⊢ <;> omega
  · simp only [hi0, false_and, decide_false, Bool.false_eq_true, ite_false] at hq1 hq2 hr1 hr2
    omega

private theorem edgeUse_eq_indicator (ws : List Nat) (i₀ j₀ : Nat) (hlen : ws.length = 10) (hsum : ws.sum = 18)
    (hj : j₀ + 2 ≤ ws.getD i₀ 0)
    (p : Slot (fanW ws i₀ j₀)) (j : Fin 18) :
    edgeUse (fanW ws i₀ j₀) p j =
      if rawPos (fanW ws i₀ j₀) p ≤ j.val ∧ j.val < rawPos (fanW ws i₀ j₀) p + (if cut (fanW ws i₀ j₀) p then 2 else 1)
      then 1 else 0 := by
  have ⟨hbound1, hbound2⟩ := rawPos_lt ws i₀ j₀ hlen hsum hj p
  have hrp_lt : rawPos (fanW ws i₀ j₀) p < 18 := by
    have h1 : (1 : Nat) ≤ if cut (fanW ws i₀ j₀) p = true then 2 else 1 := by split_ifs <;> omega
    omega
  have hfirst : first (fanW ws i₀ j₀) p = ⟨rawPos (fanW ws i₀ j₀) p, hrp_lt⟩ :=
    Fin.ext (first_val_of_lt (fanW ws i₀ j₀) p hrp_lt)
  unfold edgeUse
  cases hc : cut (fanW ws i₀ j₀) p with
  | false =>
    simp only [Bool.false_eq_true, false_and, ite_false, add_zero, hfirst]
    by_cases h : j = ⟨rawPos (fanW ws i₀ j₀) p, hrp_lt⟩
    · subst h; simp
    · have hne : j.val ≠ rawPos (fanW ws i₀ j₀) p := fun heq => h (Fin.ext heq)
      rw [ite_eq_right h, ite_eq_right (by omega)]
  | true =>
    have hrp1_lt : rawPos (fanW ws i₀ j₀) p + 1 < 18 := by
      have hb : rawPos (fanW ws i₀ j₀) p + 2 ≤ «prefix» (fanW ws i₀ j₀) (p.1.val + 1) := by simpa [hc] using hbound1
      omega
    have hsucc : first (fanW ws i₀ j₀) p + 1 = ⟨rawPos (fanW ws i₀ j₀) p + 1, hrp1_lt⟩ := by
      apply Fin.ext; rw [hfirst]; change (rawPos (fanW ws i₀ j₀) p + 1) % 18 = rawPos (fanW ws i₀ j₀) p + 1
      exact Nat.mod_eq_of_lt hrp1_lt
    rw [hsucc, hfirst]
    simp only [true_and, ite_true]
    by_cases h0 : j = ⟨rawPos (fanW ws i₀ j₀) p, hrp_lt⟩
    · subst h0
      have hne : (⟨rawPos (fanW ws i₀ j₀) p, hrp_lt⟩ : Fin 18) ≠ ⟨rawPos (fanW ws i₀ j₀) p + 1, hrp1_lt⟩ := by
        intro h; have := congrArg Fin.val h; omega
      rw [ite_eq_left rfl, ite_eq_right hne, ite_eq_left (by dsimp only; omega)]
    · by_cases h1 : j = ⟨rawPos (fanW ws i₀ j₀) p + 1, hrp1_lt⟩
      · subst h1
        rw [ite_eq_right h0, ite_eq_left rfl, ite_eq_left (by dsimp only; omega)]
      · have hne0 : j.val ≠ rawPos (fanW ws i₀ j₀) p := fun heq => h0 (Fin.ext heq)
        have hne1 : j.val ≠ rawPos (fanW ws i₀ j₀) p + 1 := fun heq => h1 (Fin.ext heq)
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right (by omega)]

private theorem width_at_ear (ws : List Nat) (i₀ j₀ : Nat) (hi : i₀ < 10) (hj : j₀ + 2 ≤ ws.getD i₀ 0) :
    j₀ < (fanW ws i₀ j₀).width ⟨i₀, hi⟩ := by
  rw [width_eq]; dsimp only; rw [ite_eq_left rfl]; omega

private theorem cut_iff_ear (ws : List Nat) (i₀ j₀ : Nat) (hi : i₀ < 10) (hj : j₀ + 2 ≤ ws.getD i₀ 0) :
    let iF : Fin 10 := ⟨i₀, hi⟩
    let jF : Fin ((fanW ws i₀ j₀).width iF) := ⟨j₀, width_at_ear ws i₀ j₀ hi hj⟩
    ∀ p : Slot (fanW ws i₀ j₀), cut (fanW ws i₀ j₀) p = true ↔ p = ⟨iF, jF⟩ := by
  intro iF jF p
  rcases p with ⟨i, r⟩
  change (fanW ws i₀ j₀).skip i r = true ↔ _
  rw [skip_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hi_eq : i = iF := Fin.ext h1
    subst hi_eq
    congr 1; exact Fin.ext h2
  · intro heq
    cases heq
    exact ⟨rfl, rfl⟩

private theorem ear_first_eq (ws : List Nat) (i₀ j₀ : Nat) (hlen : ws.length = 10)
    (hi : i₀ < 10) (hj : j₀ + 2 ≤ ws.getD i₀ 0) :
    let r : Fans.B18Actual.FanChart.Ring := ⟨ws, some (i₀, j₀)⟩
    let iF : Fin 10 := ⟨i₀, hi⟩
    let jF : Fin ((fanW ws i₀ j₀).width iF) := ⟨j₀, width_at_ear ws i₀ j₀ hi hj⟩
    rawPos (fanW ws i₀ j₀) ⟨iF, jF⟩ = Fans.B18Actual.FanChart.origin r ∧
      first (fanW ws i₀ j₀) ⟨iF, jF⟩ = Fin.ofNat 18 (Fans.B18Actual.FanChart.origin r) := by
  intro r iF jF
  have hraw : rawPos (fanW ws i₀ j₀) ⟨iF, jF⟩ = Fans.B18Actual.FanChart.origin r := by
    rw [rawPos, offset_eq_val ws i₀ j₀ iF jF.val jF.isLt.le]
    simp only [jF, lt_self_iff_false, and_false, ite_false, Nat.add_zero]
    rw [prefix_eq_take_sum ws i₀ j₀ hlen hj i₀ (by omega)]
    rfl
  exact ⟨hraw, by rw [first_eq_rawPos, hraw]⟩

/-- For every valid one-ear ring `⟨ws, some (i₀, j₀)⟩`, `TenStarPorts.regular` is always `true`. -/
theorem regular_fanWord (ws : List Nat) (i₀ j₀ : Nat) (hlen : ws.length = 10) (hsum : ws.sum = 18)
    (hi : i₀ < 10) (hj : j₀ + 2 ≤ ws.getD i₀ 0) :
    Stars.B18Actual.TenStarPorts.regular (fanW ws i₀ j₀)
      (Fin.ofNat 18 (Fans.B18Actual.FanChart.origin ⟨ws, some (i₀, j₀)⟩)) = true := by
  let r : Fans.B18Actual.FanChart.Ring := ⟨ws, some (i₀, j₀)⟩
  let e := Fin.ofNat 18 (Fans.B18Actual.FanChart.origin r)
  let iF : Fin 10 := ⟨i₀, hi⟩
  let jF : Fin ((fanW ws i₀ j₀).width iF) := ⟨j₀, width_at_ear ws i₀ j₀ hi hj⟩
  let pEar : Slot (fanW ws i₀ j₀) := ⟨iF, jF⟩
  have hcut_ear : ∀ p : Slot (fanW ws i₀ j₀), cut (fanW ws i₀ j₀) p = true ↔ p = pEar := cut_iff_ear ws i₀ j₀ hi hj
  have ⟨hrawEar, hfirstEar⟩ := ear_first_eq ws i₀ j₀ hlen hi hj
  have hcut_pEar : cut (fanW ws i₀ j₀) pEar = true := (hcut_ear pEar).mpr rfl
  have hrawEar_lt : rawPos (fanW ws i₀ j₀) pEar + 1 < 18 := by
    have ⟨hb1, hb2⟩ := rawPos_lt ws i₀ j₀ hlen hsum hj pEar
    have hb : rawPos (fanW ws i₀ j₀) pEar + 2 ≤ «prefix» (fanW ws i₀ j₀) (pEar.1.val + 1) := by simpa [hcut_pEar] using hb1
    omega
  have he_val : e.val = rawPos (fanW ws i₀ j₀) pEar := by
    have h1 : first (fanW ws i₀ j₀) pEar = e := hfirstEar
    rw [← h1, first_val_of_lt (fanW ws i₀ j₀) pEar (by omega)]
  have hedge : ∀ j : Fin 18, ∑ p : Slot (fanW ws i₀ j₀), edgeUse (fanW ws i₀ j₀) p j = 1 := fun j => by
    obtain ⟨p₀, hp₀, huniq⟩ := exists_unique_edge_owner ws i₀ j₀ hlen hsum hj j
    have hpt : ∀ p : Slot (fanW ws i₀ j₀), edgeUse (fanW ws i₀ j₀) p j = if p = p₀ then 1 else 0 := fun p => by
      rw [edgeUse_eq_indicator ws i₀ j₀ hlen hsum hj p j]
      by_cases hp : p = p₀
      · subst hp; rw [ite_eq_left hp₀, ite_eq_left rfl]
      · rw [ite_eq_right (fun h => hp (huniq p h)), ite_eq_right hp]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hslot_of_edge : ∀ j : Fin 18, j ≠ e → j ≠ e + 1 →
      ∃! p : Slot (fanW ws i₀ j₀), p ≠ pEar ∧ first (fanW ws i₀ j₀) p = j := by
    intro j hje hje1
    obtain ⟨p₀, hp₀, huniq⟩ := exists_unique_edge_owner ws i₀ j₀ hlen hsum hj j
    have hp0_ne : p₀ ≠ pEar := by
      intro heq; subst heq
      have hp0' : rawPos (fanW ws i₀ j₀) pEar ≤ j.val ∧ j.val < rawPos (fanW ws i₀ j₀) pEar + 2 := by
        simpa [hcut_pEar] using hp₀
      rcases (by omega : j.val = rawPos (fanW ws i₀ j₀) pEar ∨ j.val = rawPos (fanW ws i₀ j₀) pEar + 1) with h0 | h1
      · apply hje; apply Fin.ext; rw [h0, he_val]
      · apply hje1; apply Fin.ext; rw [h1]
        change rawPos (fanW ws i₀ j₀) pEar + 1 = (e.val + 1) % 18
        rw [he_val, Nat.mod_eq_of_lt hrawEar_lt]
    have hp0_ncut : cut (fanW ws i₀ j₀) p₀ = false := Bool.eq_false_iff.mpr fun h => hp0_ne ((hcut_ear p₀).mp h)
    have hraw_p0 : rawPos (fanW ws i₀ j₀) p₀ = j.val := by
      have hp0' : rawPos (fanW ws i₀ j₀) p₀ ≤ j.val ∧ j.val < rawPos (fanW ws i₀ j₀) p₀ + 1 := by
        simpa [hp0_ncut] using hp₀
      omega
    have hfirst_p0 : first (fanW ws i₀ j₀) p₀ = j :=
      Fin.ext ((first_val_of_lt (fanW ws i₀ j₀) p₀ (by omega)).trans hraw_p0)
    refine ⟨p₀, ⟨hp0_ne, hfirst_p0⟩, fun p ⟨hpne, hfp⟩ => ?_⟩
    have hp_ncut : cut (fanW ws i₀ j₀) p = false := Bool.eq_false_iff.mpr fun h => hpne ((hcut_ear p).mp h)
    have ⟨hpb1, hpb2⟩ := rawPos_lt ws i₀ j₀ hlen hsum hj p
    have hraw_p_lt : rawPos (fanW ws i₀ j₀) p < 18 := by
      have hb : rawPos (fanW ws i₀ j₀) p + 1 ≤ «prefix» (fanW ws i₀ j₀) (p.1.val + 1) := by simpa [hp_ncut] using hpb1
      omega
    have hraw_p : rawPos (fanW ws i₀ j₀) p = j.val :=
      (first_val_of_lt (fanW ws i₀ j₀) p hraw_p_lt).symm.trans (congrArg Fin.val hfp)
    exact huniq p (by dsimp only; rw [hp_ncut, hraw_p]; simp)
  have hne_m1_0 : e - 1 ≠ e := fin18_sub1_ne e
  have hne_m1_1 : e - 1 ≠ e + 1 := fin18_sub1_ne_add1 e
  have hne_p2_0 : e + 2 ≠ e := fin18_add2_ne e
  have hne_p2_1 : e + 2 ≠ e + 1 := fin18_add2_ne_add1 e
  have hne_m1_p2 : e - 1 ≠ e + 2 := fin18_sub1_ne_add2 e
  obtain ⟨pBef, ⟨hpBef_ne, hpBef_f⟩, hpBef_u⟩ := hslot_of_edge (e - 1) hne_m1_0 hne_m1_1
  obtain ⟨pAft, ⟨hpAft_ne, hpAft_f⟩, hpAft_u⟩ := hslot_of_edge (e + 2) hne_p2_0 hne_p2_1
  have hpAft_ne_pBef : pAft ≠ pBef := fun h => hne_m1_p2 (hpBef_f.symm.trans (h ▸ hpAft_f))
  have hcontact_nonEar : ∀ p : Slot (fanW ws i₀ j₀), p ≠ pEar →
      contact (fanW ws i₀ j₀) p e = if p = pAft then some (e + 2) else if p = pBef then some e else none := by
    intro p hpne
    have hncut : cut (fanW ws i₀ j₀) p = false := Bool.eq_false_iff.mpr fun h => hpne ((hcut_ear p).mp h)
    have hnext_p : next (fanW ws i₀ j₀) p = first (fanW ws i₀ j₀) p + 1 := by simp [next, hncut]
    have ⟨hpb1, hpb2⟩ := rawPos_lt ws i₀ j₀ hlen hsum hj p
    have hltp : rawPos (fanW ws i₀ j₀) p < 18 := by
      have hb : rawPos (fanW ws i₀ j₀) p + 1 ≤ «prefix» (fanW ws i₀ j₀) (p.1.val + 1) := by simpa [hncut] using hpb1
      omega
    have hfp_ne_e : first (fanW ws i₀ j₀) p ≠ e := by
      intro hfe
      have hre : rawPos (fanW ws i₀ j₀) p = rawPos (fanW ws i₀ j₀) pEar :=
        (first_val_of_lt (fanW ws i₀ j₀) p hltp).symm.trans ((congrArg Fin.val hfe).trans he_val)
      obtain ⟨q, _, hq⟩ := exists_unique_edge_owner ws i₀ j₀ hlen hsum hj e
      have hp_eq := hq p (by dsimp only; rw [hncut, he_val, hre]; simp)
      have he_eq := hq pEar (by dsimp only; rw [hcut_pEar, he_val]; simp)
      exact hpne (hp_eq.trans he_eq.symm)
    have hfp_ne_e1 : first (fanW ws i₀ j₀) p ≠ e + 1 := by
      intro hfe1
      have he1val : (e + 1).val = rawPos (fanW ws i₀ j₀) pEar + 1 := by
        change (e.val + 1) % 18 = _; rw [he_val, Nat.mod_eq_of_lt hrawEar_lt]
      have hre : rawPos (fanW ws i₀ j₀) p = rawPos (fanW ws i₀ j₀) pEar + 1 :=
        (first_val_of_lt (fanW ws i₀ j₀) p hltp).symm.trans ((congrArg Fin.val hfe1).trans he1val)
      obtain ⟨q, _, hq⟩ := exists_unique_edge_owner ws i₀ j₀ hlen hsum hj (e + 1)
      have hp_eq := hq p (by dsimp only; rw [hncut, he1val, hre]; simp)
      have he_eq := hq pEar (by dsimp only; rw [hcut_pEar, he1val]; simp)
      exact hpne (hp_eq.trans he_eq.symm)
    unfold contact touched
    rw [hnext_p]
    by_cases hpa : p = pAft
    · subst hpa; rw [hpAft_f]; simp
    · have hfp_ne_e2 : first (fanW ws i₀ j₀) p ≠ e + 2 := fun h => hpa (hpAft_u p ⟨hpne, h⟩)
      rw [ite_eq_right (by rintro (h | h) <;> contradiction)]
      by_cases hpb : p = pBef
      · subst hpb; rw [hpBef_f, sub_add_cancel]; simp [hpa]
      · have hfp_ne_em1 : first (fanW ws i₀ j₀) p ≠ e - 1 := fun h => hpb (hpBef_u p ⟨hpne, h⟩)
        have hnot2 : ¬(first (fanW ws i₀ j₀) p + 1 = e ∨ first (fanW ws i₀ j₀) p + 1 = e + 2) := by
          rintro (h | h)
          · exact hfp_ne_em1 (eq_sub_of_add_eq h)
          · exact hfp_ne_e1 (add_right_cancel (h.trans (fin18_add2_eq e)))
        rw [ite_eq_right hnot2, ite_eq_right hpa, ite_eq_right hpb]
  unfold Stars.B18Actual.TenStarPorts.regular
  rw [decide_eq_true_eq]
  refine ⟨fun p hp => by rw [(hcut_ear p).mp hp]; exact hfirstEar, hedge, ?_, ?_⟩
  · intro j
    have hpt : ∀ p : Slot (fanW ws i₀ j₀), endUse (fanW ws i₀ j₀) p e j =
        (if p = pEar then (if j = e then (1 : Int) else 0) + (if j = e + 2 then 1 else 0) else 0) +
        (if p = pAft then (if j = e + 2 then -1 else 0) else 0) +
        (if p = pBef then (if j = e then -1 else 0) else 0) := fun p => by
      by_cases hpe : p = pEar
      · subst hpe
        have hf : first (fanW ws i₀ j₀) pEar = e := hfirstEar
        have hn : next (fanW ws i₀ j₀) pEar = e + 2 := by
          unfold next; rw [ite_eq_left hcut_pEar, hf]
        unfold endUse
        rw [ite_eq_left hcut_pEar, hf, hn, ite_eq_left rfl,
          ite_eq_right hpAft_ne.symm, ite_eq_right hpBef_ne.symm]
        omega
      · have hnc : cut (fanW ws i₀ j₀) p = false := Bool.eq_false_iff.mpr fun h => hpe ((hcut_ear p).mp h)
        unfold endUse
        rw [ite_eq_right (by simp [hnc]), hcontact_nonEar p hpe, ite_eq_right hpe, zero_add]
        by_cases hpa : p = pAft
        · rw [hpa, ite_eq_left rfl, ite_eq_right hpAft_ne_pBef, add_zero]
          by_cases hj2 : j = e + 2 <;> simp [hj2, eq_comm]
        · simp only [hpa, ite_false, zero_add]
          by_cases hpb : p = pBef
          · rw [hpb, ite_eq_left rfl]
            by_cases hje : j = e <;> simp [hje, eq_comm]
          · rw [ite_eq_right hpb, ite_eq_right hpb]; rfl
    change ∑ p : Slot (fanW ws i₀ j₀), endUse (fanW ws i₀ j₀) p e j = 0
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    split_ifs <;> omega
  · have hpt : ∀ p : Slot (fanW ws i₀ j₀),
        (if cut (fanW ws i₀ j₀) p = true then (1 : Nat) else 0) = if p = pEar then 1 else 0 := fun p => by
      by_cases h : p = pEar
      · rw [h, ite_eq_left hcut_pEar, ite_eq_left rfl]
      · have hnc : cut (fanW ws i₀ j₀) p = false := Bool.eq_false_iff.mpr fun hc => h ((hcut_ear p).mp hc)
        simp only [hnc, Bool.false_eq_true, ite_false, ite_eq_right h]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem ownerShell_spec (ws : List Nat) (i₀ j₀ : Nat) (hlen : ws.length = 10) (hsum : ws.sum = 18)
    (hj : j₀ + 2 ≤ ws.getD i₀ 0) (pos : Nat) (hpos : pos < 18) :
    let i := ownerShell (prefixArr ws) pos
    «prefix» (fanW ws i₀ j₀) i.val ≤ pos ∧ pos < «prefix» (fanW ws i₀ j₀) (i.val + 1) := by
  intro i
  have h10 := prefix_ten ws i₀ j₀ hlen hsum hj
  have hget : ∀ k ≤ 10, (prefixArr ws).getD k 0 = «prefix» (fanW ws i₀ j₀) k := prefixArr_getD ws i₀ j₀ hlen hj
  have hex : ∃ j ∈ List.finRange 10, decide (pos < (prefixArr ws).getD (j.val + 1) 0) = true := by
    refine ⟨⟨9, by decide⟩, List.mem_finRange _, decide_eq_true ?_⟩
    rw [hget 10 (le_refl _), h10]; exact hpos
  cases hf : (List.finRange 10).find? (fun j => decide (pos < (prefixArr ws).getD (j.val + 1) 0)) with
  | none =>
    obtain ⟨j, hjmem, hjok⟩ := hex
    have hfalse := List.find?_eq_none.mp hf j hjmem
    exact absurd hjok hfalse
  | some j =>
    have hji : i = j := by dsimp only [i, ownerShell]; rw [hf]; rfl
    rw [hji]
    have hjok_b : decide (pos < (prefixArr ws).getD (j.val + 1) 0) = true := by
      simpa using List.find?_some hf
    have hjok := of_decide_eq_true hjok_b
    rw [hget (j.val + 1) (by omega)] at hjok
    refine ⟨?_, hjok⟩
    by_cases hj0 : j.val = 0
    · rw [hj0]; simp [«prefix»]
    · let prev : Fin 10 := ⟨j.val - 1, by omega⟩
      have hprev_lt : ¬(pos < «prefix» (fanW ws i₀ j₀) j.val) := by
        have hlt_find : ∀ x ∈ List.finRange 10, x.val < j.val →
            decide (pos < (prefixArr ws).getD (x.val + 1) 0) = false := by
          intro x _ hxl
          obtain ⟨_, xs, ys, hsplit, hnot⟩ := List.find?_eq_some_iff_append.mp hf
          have hlen_xs : xs.length = j.val := by
            have hget_j : (List.finRange 10)[xs.length]'(by rw [hsplit]; simp) = j := by
              simp [hsplit]
            rw [List.getElem_finRange] at hget_j
            exact congrArg Fin.val hget_j
          have hx_in_xs : x ∈ xs := by
            have h1 : (List.finRange 10)[x.val]'(by simp) = x := by simp [List.getElem_finRange]
            rw [← h1]
            have hlt_xs : x.val < xs.length := by omega
            have h2 : (xs ++ j :: ys)[x.val]'(by simp; omega) = xs[x.val]'hlt_xs := List.getElem_append_left hlt_xs
            have h3 : (List.finRange 10)[x.val]'(by simp) = xs[x.val]'hlt_xs := by
              simpa [hsplit] using h2
            rw [h3]; exact List.getElem_mem hlt_xs
          exact Bool.eq_false_iff.mpr (by simpa using hnot x hx_in_xs)
        have hf_prev := hlt_find prev (List.mem_finRange _) (by dsimp [prev]; omega)
        rw [show prev.val + 1 = j.val by dsimp [prev]; omega, hget j.val (by omega)] at hf_prev
        exact of_decide_eq_false hf_prev
      omega

/-- Exact equality between O(1) `expenseFast` and `TenStarOne.expense`. -/
theorem expenseFast_eq (C : Finset Tile) (ws : List Nat) (i₀ j₀ : Nat) (hlen : ws.length = 10) (hsum : ws.sum = 18)
    (hi : i₀ < 10) (hj : j₀ + 2 ≤ ws.getD i₀ 0)
    (o n c : DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key → ℚ) :
    expenseFast ws i₀ j₀ (TenFastMesh.degTable (region C (fanW ws i₀ j₀))) o n c =
      Stars.B18Actual.TenStarOne.expense (region C (fanW ws i₀ j₀)) (fanW ws i₀ j₀)
        (Fin.ofNat 18 (Fans.B18Actual.FanChart.origin ⟨ws, some (i₀, j₀)⟩)) o n c := by
  let r : Fans.B18Actual.FanChart.Ring := ⟨ws, some (i₀, j₀)⟩
  let S := region C (fanW ws i₀ j₀)
  let e := Fin.ofNat 18 (Fans.B18Actual.FanChart.origin r)
  let iF : Fin 10 := ⟨i₀, hi⟩
  let jF : Fin ((fanW ws i₀ j₀).width iF) := ⟨j₀, width_at_ear ws i₀ j₀ hi hj⟩
  let pEar : Slot (fanW ws i₀ j₀) := ⟨iF, jF⟩
  have hcut_ear : ∀ p : Slot (fanW ws i₀ j₀), cut (fanW ws i₀ j₀) p = true ↔ p = pEar := cut_iff_ear ws i₀ j₀ hi hj
  have hcut_pEar : cut (fanW ws i₀ j₀) pEar = true := (hcut_ear pEar).mpr rfl
  have ⟨hrawEar, hfirstEar⟩ := ear_first_eq ws i₀ j₀ hlen hi hj
  have hmono : ∀ a b, a ≤ b → «prefix» (fanW ws i₀ j₀) a ≤ «prefix» (fanW ws i₀ j₀) b := fun a b hab =>
    Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have heRaw : (prefixArr ws).getD i₀ 0 + j₀ = Fans.B18Actual.FanChart.origin r := by
    rw [prefixArr_getD ws i₀ j₀ hlen hj i₀ (by omega), prefix_eq_take_sum ws i₀ j₀ hlen hj i₀ (by omega)]
    rfl
  have hrawEar_lt : rawPos (fanW ws i₀ j₀) pEar + 1 < 18 := by
    have ⟨hb1, hb2⟩ := rawPos_lt ws i₀ j₀ hlen hsum hj pEar
    have hb : rawPos (fanW ws i₀ j₀) pEar + 2 ≤ «prefix» (fanW ws i₀ j₀) (pEar.1.val + 1) := by simpa [hcut_pEar] using hb1
    omega
  have he_val : e.val = Fans.B18Actual.FanChart.origin r := by
    have h1 : first (fanW ws i₀ j₀) pEar = e := hfirstEar
    rw [← h1, first_val_of_lt (fanW ws i₀ j₀) pEar (by omega), hrawEar]
  have hbef_val : (e - 1).val = (Fans.B18Actual.FanChart.origin r + 17) % 18 := by
    rw [fin18_sub1_val e, he_val]
  have haft_val : (e + 2).val = (Fans.B18Actual.FanChart.origin r + 2) % 18 := by
    rw [fin18_add2_val e, he_val]
  have hslot_of : ∀ (j : Fin 18), j ≠ e → j ≠ e + 1 →
      ∃! p : Slot (fanW ws i₀ j₀), p ≠ pEar ∧ first (fanW ws i₀ j₀) p = j := by
    intro j hje hje1
    obtain ⟨p₀, hp₀, huniq⟩ := exists_unique_edge_owner ws i₀ j₀ hlen hsum hj j
    have hp0_ne : p₀ ≠ pEar := by
      intro heq; subst heq
      have hp0' : rawPos (fanW ws i₀ j₀) pEar ≤ j.val ∧ j.val < rawPos (fanW ws i₀ j₀) pEar + 2 := by
        simpa [hcut_pEar] using hp₀
      rcases (by omega : j.val = rawPos (fanW ws i₀ j₀) pEar ∨ j.val = rawPos (fanW ws i₀ j₀) pEar + 1) with h0 | h1
      · apply hje; apply Fin.ext; rw [h0, hrawEar, he_val]
      · apply hje1; apply Fin.ext; rw [h1, hrawEar]
        change Fans.B18Actual.FanChart.origin r + 1 = (e.val + 1) % 18
        rw [he_val, Nat.mod_eq_of_lt (by rw [← hrawEar]; exact hrawEar_lt)]
    have hnc : cut (fanW ws i₀ j₀) p₀ = false := Bool.eq_false_iff.mpr fun h => hp0_ne ((hcut_ear p₀).mp h)
    have hraw0 : rawPos (fanW ws i₀ j₀) p₀ = j.val := by
      have hp0' : rawPos (fanW ws i₀ j₀) p₀ ≤ j.val ∧ j.val < rawPos (fanW ws i₀ j₀) p₀ + 1 := by
        simpa [hnc] using hp₀
      omega
    have hfirst0 : first (fanW ws i₀ j₀) p₀ = j :=
      Fin.ext ((first_val_of_lt (fanW ws i₀ j₀) p₀ (by omega)).trans hraw0)
    refine ⟨p₀, ⟨hp0_ne, hfirst0⟩, fun p ⟨hpne, hfp⟩ => ?_⟩
    have hncp : cut (fanW ws i₀ j₀) p = false := Bool.eq_false_iff.mpr fun h => hpne ((hcut_ear p).mp h)
    have ⟨hpb1, hpb2⟩ := rawPos_lt ws i₀ j₀ hlen hsum hj p
    have hltp : rawPos (fanW ws i₀ j₀) p < 18 := by
      have hb : rawPos (fanW ws i₀ j₀) p + 1 ≤ «prefix» (fanW ws i₀ j₀) (p.1.val + 1) := by simpa [hncp] using hpb1
      omega
    have hrawp : rawPos (fanW ws i₀ j₀) p = j.val :=
      (first_val_of_lt (fanW ws i₀ j₀) p hltp).symm.trans (congrArg Fin.val hfp)
    exact huniq p (by dsimp only; rw [hncp, hrawp]; simp)
  obtain ⟨pBef, ⟨hpBef_ne, hpBef_f⟩, hpBef_u⟩ := hslot_of (e - 1) (fin18_sub1_ne e) (fin18_sub1_ne_add1 e)
  obtain ⟨pAft, ⟨hpAft_ne, hpAft_f⟩, hpAft_u⟩ := hslot_of (e + 2) (fin18_add2_ne e) (fin18_add2_ne_add1 e)
  have hpAft_ne_pBef : pAft ≠ pBef := fun h =>
    fin18_sub1_ne_add2 e (hpBef_f.symm.trans (h ▸ hpAft_f))
  have hshell_eq : ∀ (p : Slot (fanW ws i₀ j₀)) (j : Fin 18), p ≠ pEar → first (fanW ws i₀ j₀) p = j →
      ownerShell (prefixArr ws) j.val = p.1 := by
    intro p j hpne hfp
    have hnc : cut (fanW ws i₀ j₀) p = false := Bool.eq_false_iff.mpr fun h => hpne ((hcut_ear p).mp h)
    have ⟨hpb1, hpb2⟩ := rawPos_lt ws i₀ j₀ hlen hsum hj p
    have hltp : rawPos (fanW ws i₀ j₀) p < 18 := by
      have hb : rawPos (fanW ws i₀ j₀) p + 1 ≤ «prefix» (fanW ws i₀ j₀) (p.1.val + 1) := by simpa [hnc] using hpb1
      omega
    have hrawp : rawPos (fanW ws i₀ j₀) p = j.val :=
      (first_val_of_lt (fanW ws i₀ j₀) p hltp).symm.trans (congrArg Fin.val hfp)
    have hp1 : «prefix» (fanW ws i₀ j₀) p.1.val ≤ j.val := by rw [← hrawp]; exact Nat.le_add_right _ _
    have hp2 : j.val < «prefix» (fanW ws i₀ j₀) (p.1.val + 1) := by
      have hb : rawPos (fanW ws i₀ j₀) p + 1 ≤ «prefix» (fanW ws i₀ j₀) (p.1.val + 1) := by simpa [hnc] using hpb1
      omega
    have ⟨ho1, ho2⟩ := ownerShell_spec ws i₀ j₀ hlen hsum hj j.val j.isLt
    apply Fin.ext; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono ((ownerShell (prefixArr ws) j.val).val + 1) p.1.val (by omega); omega
    · have := hmono (p.1.val + 1) (ownerShell (prefixArr ws) j.val).val (by omega); omega
  have hsBef : ownerShell (prefixArr ws) ((Fans.B18Actual.FanChart.origin r + 17) % 18) = pBef.1 := by
    rw [← hbef_val]; exact hshell_eq pBef (e - 1) hpBef_ne hpBef_f
  have hsAft : ownerShell (prefixArr ws) ((Fans.B18Actual.FanChart.origin r + 2) % 18) = pAft.1 := by
    rw [← haft_val]; exact hshell_eq pAft (e + 2) hpAft_ne hpAft_f
  have hcont : ∀ p : Slot (fanW ws i₀ j₀), p ≠ pEar →
      (contact (fanW ws i₀ j₀) p e).isSome = decide (p = pAft ∨ p = pBef) := by
    intro p hpne
    have hnc : cut (fanW ws i₀ j₀) p = false := Bool.eq_false_iff.mpr fun h => hpne ((hcut_ear p).mp h)
    have hnext_p : next (fanW ws i₀ j₀) p = first (fanW ws i₀ j₀) p + 1 := by simp [next, hnc]
    have ⟨hpb1, hpb2⟩ := rawPos_lt ws i₀ j₀ hlen hsum hj p
    have hltp : rawPos (fanW ws i₀ j₀) p < 18 := by
      have hb : rawPos (fanW ws i₀ j₀) p + 1 ≤ «prefix» (fanW ws i₀ j₀) (p.1.val + 1) := by simpa [hnc] using hpb1
      omega
    have hfp_ne_e : first (fanW ws i₀ j₀) p ≠ e := by
      intro hfe
      have hre : rawPos (fanW ws i₀ j₀) p = rawPos (fanW ws i₀ j₀) pEar :=
        (first_val_of_lt (fanW ws i₀ j₀) p hltp).symm.trans ((congrArg Fin.val hfe).trans (he_val.trans hrawEar.symm))
      obtain ⟨q, _, hq⟩ := exists_unique_edge_owner ws i₀ j₀ hlen hsum hj e
      have he_raw : e.val = rawPos (fanW ws i₀ j₀) pEar := he_val.trans hrawEar.symm
      exact hpne ((hq p (by dsimp only; rw [hnc, he_raw, hre]; simp)).trans
        (hq pEar (by dsimp only; rw [hcut_pEar, he_raw]; simp)).symm)
    have hfp_ne_e1 : first (fanW ws i₀ j₀) p ≠ e + 1 := by
      intro hfe1
      have he1val : (e + 1).val = rawPos (fanW ws i₀ j₀) pEar + 1 := by
        change (e.val + 1) % 18 = _; rw [he_val, ← hrawEar, Nat.mod_eq_of_lt hrawEar_lt]
      have hre : rawPos (fanW ws i₀ j₀) p = rawPos (fanW ws i₀ j₀) pEar + 1 :=
        (first_val_of_lt (fanW ws i₀ j₀) p hltp).symm.trans ((congrArg Fin.val hfe1).trans he1val)
      obtain ⟨q, _, hq⟩ := exists_unique_edge_owner ws i₀ j₀ hlen hsum hj (e + 1)
      exact hpne ((hq p (by dsimp only; rw [hnc, he1val, hre]; simp)).trans
        (hq pEar (by dsimp only; rw [hcut_pEar, he1val]; simp)).symm)
    unfold contact touched; rw [hnext_p]
    by_cases hpa : p = pAft
    · subst hpa; rw [hpAft_f]; simp
    · have hne2 : first (fanW ws i₀ j₀) p ≠ e + 2 := fun h => hpa (hpAft_u p ⟨hpne, h⟩)
      rw [ite_eq_right (by rintro (h | h) <;> contradiction)]
      by_cases hpb : p = pBef
      · subst hpb; rw [hpBef_f, sub_add_cancel]; simp [hpa]
      · have hnem1 : first (fanW ws i₀ j₀) p ≠ e - 1 := fun h => hpb (hpBef_u p ⟨hpne, h⟩)
        have hnot2 : ¬(first (fanW ws i₀ j₀) p + 1 = e ∨ first (fanW ws i₀ j₀) p + 1 = e + 2) := by
          rintro (h | h)
          · exact hnem1 (eq_sub_of_add_eq h)
          · exact hfp_ne_e1 (add_right_cancel (h.trans (fin18_add2_eq e)))
        rw [ite_eq_right hnot2]; simp [hpa, hpb]
  have hk_eq : (fun j : Fin 10 => Fin.ofNat 10 ((TenFastMesh.degTable S).getD j.val 0 - 4)) =
      (fun j : Fin 10 => Stars.B18Actual.TenStarZero.key S (.inl j)) := by
    funext j
    have hd : (TenFastMesh.degTable S).getD j.val 0 = degree S (.inl j) := TenFastMesh.degOf_eq S (.inl j)
    exact congrArg (fun d => Fin.ofNat 10 (d - 4)) hd
  let k := fun j : Fin 10 => Stars.B18Actual.TenStarZero.key S (.inl j)
  have hquote : ∀ p : Slot (fanW ws i₀ j₀),
      Stars.B18Actual.TenStarCutBoundary.quote (fanW ws i₀ j₀) e (o ∘ k) (n ∘ k) (c ∘ k) p =
        o (k p.1) +
        (if p = pEar then c (k p.1) - o (k p.1) else 0) +
        (if p = pBef then n (k p.1) - o (k p.1) else 0) +
        (if p = pAft then n (k p.1) - o (k p.1) else 0) := fun p => by
    unfold Stars.B18Actual.TenStarCutBoundary.quote
    by_cases hpe : p = pEar
    · subst hpe; simp only [hcut_pEar, ite_true, hpBef_ne.symm, hpAft_ne.symm, ite_false, Function.comp_apply]; ring
    · have hnc : cut (fanW ws i₀ j₀) p = false := Bool.eq_false_iff.mpr fun h => hpe ((hcut_ear p).mp h)
      rw [ite_eq_right (by simp [hnc]), hcont p hpe, ite_eq_right hpe]
      by_cases hpa : p = pAft
      · subst hpa; simp only [true_or, decide_true, ite_true, hpAft_ne_pBef, ite_false, Function.comp_apply]; ring
      · by_cases hpb : p = pBef
        · subst hpb; simp only [or_true, decide_true, ite_true, hpa, ite_false, Function.comp_apply]; ring
        · simp only [hpa, hpb, or_self, decide_false, Bool.false_eq_true, ite_false, Function.comp_apply]; ring
  have hbase_sum : (∑ p : Slot (fanW ws i₀ j₀), o (k p.1)) =
      ((List.finRange 10).map fun i => ((ws.getD i.val 0 - (if i.val == i₀ then 1 else 0) : Nat) : ℚ) * o (k i)).sum := by
    rw [Fintype.sum_sigma]
    have h1 : ∀ i : Fin 10, (∑ _ : Fin ((fanW ws i₀ j₀).width i), o (k i)) =
        ((ws.getD i.val 0 - (if i.val == i₀ then 1 else 0) : Nat) : ℚ) * o (k i) := fun i => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, width_eq]
      exact congrArg (fun n : Nat => (n : ℚ) * o (k i)) (by by_cases hi0 : i.val = i₀ <;> simp [hi0])
    simp_rw [h1]
    rw [Fin.sum_univ_def]
  have hsum_exp : Stars.B18Actual.TenStarOne.expense S (fanW ws i₀ j₀) e o n c =
      ((List.finRange 10).map fun i => ((ws.getD i.val 0 - (if i.val == i₀ then 1 else 0) : Nat) : ℚ) * o (k i)).sum +
      (c (k pEar.1) - o (k pEar.1)) + (n (k pBef.1) - o (k pBef.1)) + (n (k pAft.1) - o (k pAft.1)) := by
    unfold Stars.B18Actual.TenStarOne.expense
    change ∑ p : Slot (fanW ws i₀ j₀), Stars.B18Actual.TenStarCutBoundary.quote (fanW ws i₀ j₀) e (o ∘ k) (n ∘ k) (c ∘ k) p = _
    simp_rw [hquote, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hbase_sum]
  have hk_pt : ∀ j : Fin 10, Fin.ofNat 10 ((TenFastMesh.degTable S).getD j.val 0 - 4) = k j :=
    congrFun hk_eq
  have hsEar : Fin.ofNat 10 i₀ = pEar.1 := by apply Fin.ext; simp [pEar, iF, Fin.ofNat, Nat.mod_eq_of_lt hi]
  show expenseFast ws i₀ j₀ (TenFastMesh.degTable S) o n c = Stars.B18Actual.TenStarOne.expense S (fanW ws i₀ j₀) e o n c
  unfold expenseFast
  dsimp only
  simp_rw [hk_pt]
  rw [heRaw, hsBef, hsAft, hsEar, hsum_exp]

/-! ### Fast one-ear wrappers for `commonBlocked` and `moved` (ZERO `regular` calls, O(1) `expenseFast`) -/

def starOneFailsFast (m : TenFastMesh.FastMesh) (C : Finset Tile) (ws : List Nat) (i₀ j₀ : Nat)
    (r : Rate) (ds : Option (Price × Price))
    (o n c : DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key → ℚ) : Bool :=
  let ring : Fans.B18Actual.FanChart.Ring := ⟨ws, some (i₀, j₀)⟩
  let w := Fans.B18Actual.FanChart.word ring
  if !m.shapedOk then Stars.B18Actual.TenStarOne.fails C w (Fin.ofNat 18 (Fans.B18Actual.FanChart.origin ring)) r ds o n c
  else
    let qt := TenFastMesh.qTableOfDeg r m.deg ds
    if !TenFastMesh.validFast m.deg qt then false
    else
      match TenFastMesh.sumPricesFast r qt m.entries 0 with
      | none => false
      | some tot =>
        let exp := expenseFast ws i₀ j₀ m.deg o n c
        decide ((tot : ℚ) / DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceGrid.den + exp <
          TenFastMesh.requiredFast r qt)

theorem starOneFailsFast_eq (C : Finset Tile) (ws : List Nat) (i₀ j₀ : Nat)
    (hlen : ws.length = 10) (hsum : ws.sum = 18) (hi : i₀ < 10) (hj : j₀ + 2 ≤ ws.getD i₀ 0)
    (r : Rate) (ds : Option (Price × Price))
    (o n c : DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key → ℚ) :
    starOneFailsFast (TenFastMesh.buildMesh (region C (fanW ws i₀ j₀))) C ws i₀ j₀ r ds o n c =
      Stars.B18Actual.TenStarOne.fails C (fanW ws i₀ j₀)
        (Fin.ofNat 18 (Fans.B18Actual.FanChart.origin ⟨ws, some (i₀, j₀)⟩)) r ds o n c := by
  let ring : Fans.B18Actual.FanChart.Ring := ⟨ws, some (i₀, j₀)⟩
  let S := region C (fanW ws i₀ j₀)
  let e := Fin.ofNat 18 (Fans.B18Actual.FanChart.origin ring)
  let m := TenFastMesh.buildMesh S
  rw [← TenFastMesh.starOneFailsMesh_eq]
  have hreg := regular_fanWord ws i₀ j₀ hlen hsum hi hj
  have hexp := expenseFast_eq C ws i₀ j₀ hlen hsum hi hj o n c
  have hmdeg : m.deg = TenFastMesh.degTable S := rfl
  have hk_eq : (fun j : Fin 10 => Fin.ofNat 10 (m.deg.getD j.val 0 - 4)) =
      (fun j : Fin 10 => Stars.B18Actual.TenStarZero.key S (.inl j)) := by
    funext j
    have hd : (TenFastMesh.degTable S).getD j.val 0 = degree S (.inl j) := TenFastMesh.degOf_eq S (.inl j)
    exact congrArg (fun d => Fin.ofNat 10 (d - 4)) hd
  show starOneFailsFast m C ws i₀ j₀ r ds o n c = TenFastMesh.starOneFailsMesh m C (fanW ws i₀ j₀) e r ds o n c
  unfold starOneFailsFast TenFastMesh.starOneFailsMesh
  dsimp only
  rw [show Stars.B18Actual.TenStarPorts.regular (fanW ws i₀ j₀) e = true from hreg]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : (!m.shapedOk) = true
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : (!TenFastMesh.validFast m.deg (TenFastMesh.qTableOfDeg r m.deg ds)) = true
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      cases TenFastMesh.sumPricesFast r (TenFastMesh.qTableOfDeg r m.deg ds) m.entries 0 with
      | none => rfl
      | some tot =>
        dsimp only
        rw [hk_eq, hmdeg, hexp]
        rfl

def commonBlockedFast (m : TenFastMesh.FastMesh) (c : TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) : Bool :=
  let C := TenCanonical.center c
  let w := Fans.B18Actual.FanChart.word r
  match r.ear with
  | none => TenFastMesh.starZeroFailsMesh m C w bare none (DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.cost false)
  | some (i₀, j₀) =>
    if r.steps.length == 10 && r.steps.sum == 18 && decide (i₀ < 10) && decide (j₀ + 2 ≤ r.steps.getD i₀ 0) then
      starOneFailsFast m C r.steps i₀ j₀ oneEar none
        (DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.cost true)
        DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.cost
        DiskCovering.N30.Lower.B17.FullStars.FullStarCut.cost
    else
      TenFastMesh.starOneFailsMesh m C w (Fin.ofNat 18 (Fans.B18Actual.FanChart.origin r))
        oneEar none (DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.cost true)
        DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.cost
        DiskCovering.N30.Lower.B17.FullStars.FullStarCut.cost

theorem commonBlockedFast_eq (c : TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) :
    commonBlockedFast (TenFastMesh.buildMesh (region (TenCanonical.center c) (Fans.B18Actual.FanChart.word r))) c r =
      Scalar.B18Actual.TenScalarDomain.commonBlocked c r := by
  rw [← TenFastMesh.commonBlockedMesh_eq]
  rcases r with ⟨ws, ear⟩
  unfold commonBlockedFast TenFastMesh.commonBlockedMesh
  cases ear with
  | none => rfl
  | some p =>
    rcases p with ⟨i₀, j₀⟩
    dsimp only
    split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hlen, hsum⟩, hi⟩, hj⟩ := h
      rw [starOneFailsFast_eq (TenCanonical.center c) ws i₀ j₀ hlen hsum hi hj,
        TenFastMesh.starOneFailsMesh_eq]
    · rfl

private theorem markedMeshFast_ok (C : Finset Tile) (ws : List Nat) (i₀ j₀ : Nat)
    (hlen : ws.length = 10) (hsum : ws.sum = 18) (hi : i₀ < 10) (hj : j₀ + 2 ≤ ws.getD i₀ 0)
    (r : Rate) (ds : Option (Price × Price))
    (o n c : DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key → ℚ) (t : Bank) (fine : Bool)
    (old : Book)
    (hshT : (TenFastMesh.buildMesh (region C (fanW ws i₀ j₀))).shapedOk = true)
    (hvT : TenFastMesh.validFast (TenFastMesh.buildMesh (region C (fanW ws i₀ j₀))).deg
        (TenFastMesh.qTableOfDeg r (TenFastMesh.buildMesh (region C (fanW ws i₀ j₀))).deg ds) = true) :
    let m := TenFastMesh.buildMesh (region C (fanW ws i₀ j₀))
    let qt := TenFastMesh.qTableOfDeg r m.deg ds
    let row := TenFastMesh.quotesMesh m qt r t fine old
    let payment := expenseFast ws i₀ j₀ m.deg o n c
    decide (row.1 + payment < TenFastMesh.requiredFast r qt) =
      Grades.B18Actual.TenGradeExit.one C (fanW ws i₀ j₀)
        (Fin.ofNat 18 (Fans.B18Actual.FanChart.origin ⟨ws, some (i₀, j₀)⟩)) r ds o n c t fine := by
  let S := region C (fanW ws i₀ j₀)
  let q := Stars.B18Actual.TenStarZero.fees r S ds
  have hregT := regular_fanWord ws i₀ j₀ hlen hsum hi hj
  have hqt := TenFastMesh.qTableOfDeg_eq_qTable r S ds
  have hsh_raw : (TenFaceLists.tiles (retained S)).all TenGrade.shaped = true := hshT
  have hsh_fin : (retained S).checkAll TenGrade.shaped = true := by rw [← TenFastMesh.shapedOk_eq]; exact hshT
  have hvt : valid S q = true := by rw [← TenFastMesh.validFast_eq, ← hqt]; exact hvT
  have hcap : (TenFastMesh.quotesMesh (TenFastMesh.buildMesh S)
      (TenFastMesh.qTableOfDeg r (TenFastMesh.degTable S) ds) r t fine old).1 =
      TenGrade.cap r q (field S t fine) (retained S) := by
    rw [hqt]; exact TenFastMesh.quotesMesh_eq hsh_raw q r t fine old
  have hreq : TenFastMesh.requiredFast r (TenFastMesh.qTableOfDeg r (TenFastMesh.degTable S) ds) =
      Stars.B18Actual.TenStarZero.required r q := by
    rw [hqt]; exact TenFastMesh.requiredFast_eq r q
  have hexp := expenseFast_eq C ws i₀ j₀ hlen hsum hi hj o n c
  have hmdeg : (TenFastMesh.buildMesh S).deg = TenFastMesh.degTable S := rfl
  dsimp only
  rw [hmdeg, hcap, hexp, hreq]
  unfold Grades.B18Actual.TenGradeExit.one
  dsimp only
  rw [hregT, hvt, hsh_fin]; rfl

def markedMeshFast (C : Finset Tile) (ws : List Nat) (i₀ j₀ : Nat)
    (hlen : ws.length = 10) (hsum : ws.sum = 18) (hi : i₀ < 10) (hj : j₀ + 2 ≤ ws.getD i₀ 0)
    (m : TenFastMesh.FastMesh)
    (hm : m = TenFastMesh.buildMesh (region C (fanW ws i₀ j₀)))
    (r : Rate) (ds : Option (Price × Price))
    (o n c : DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key → ℚ) (t : Bank) (fine : Bool) :
    StateM Book (Computed (Grades.B18Actual.TenGradeExit.one C (fanW ws i₀ j₀)
      (Fin.ofNat 18 (Fans.B18Actual.FanChart.origin ⟨ws, some (i₀, j₀)⟩)) r ds o n c t fine)) := do
  let S := region C (fanW ws i₀ j₀)
  if hsh : m.shapedOk = false then
    return ⟨false, by
      subst hm
      have hf : (retained S).checkAll TenGrade.shaped = false := by rw [← TenFastMesh.shapedOk_eq]; exact hsh
      unfold Grades.B18Actual.TenGradeExit.one; dsimp only; rw [hf]; simp only [Bool.and_false, Bool.false_and]⟩
  else
    have hshT : m.shapedOk = true := Bool.eq_true_of_not_eq_false hsh
    let qt := TenFastMesh.qTableOfDeg r m.deg ds
    if hv : TenFastMesh.validFast m.deg qt = false then
      return ⟨false, by
        subst hm
        have hqt := TenFastMesh.qTableOfDeg_eq_qTable r S ds
        have hvf : valid S (Stars.B18Actual.TenStarZero.fees r S ds) = false := by
          rw [← TenFastMesh.validFast_eq, ← hqt]; exact hv
        unfold Grades.B18Actual.TenGradeExit.one; dsimp only; rw [hvf]; simp only [Bool.and_false, Bool.false_and]⟩
    else
      have hvT : TenFastMesh.validFast m.deg qt = true := Bool.eq_true_of_not_eq_false hv
      let old ← get
      let row := TenFastMesh.quotesMesh m qt r t fine old
      set row.2
      let payment := expenseFast ws i₀ j₀ m.deg o n c
      return ⟨decide (row.1 + payment < TenFastMesh.requiredFast r qt), by
        subst hm
        exact markedMeshFast_ok C ws i₀ j₀ hlen hsum hi hj r ds o n c t fine old hshT hvT⟩

def movedMeshFast (a b : Nat) (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring)
    (m : TenFastMesh.FastMesh) (hm : m = TenFastMesh.buildMesh (region C (Fans.B18Actual.FanChart.word r))) :
    StateM Book (Computed (Marked.B18Actual.TenMovedMarked.hits a b C r)) := do
  match h : r with
  | ⟨ws, none⟩ =>
    return ⟨false, by subst h; simp [Marked.B18Actual.TenMovedMarked.hits]⟩
  | ⟨ws, some (i₀, j₀)⟩ =>
    if hvalid : ws.length = 10 ∧ ws.sum = 18 ∧ i₀ < 10 ∧ j₀ + 2 ≤ ws.getD i₀ 0 then
      let w := fanW ws i₀ j₀
      let e := Fin.ofNat 18 (Fans.B18Actual.FanChart.origin ⟨ws, some (i₀, j₀)⟩)
      let applyPrice := fun (i : Stars.B18Actual.TenStarMarkedRates.Marked) (fine : Bool) =>
        let l := Stars.B18Actual.TenStarMarkedRates.layer i
        Grades.B18Actual.TenGradeExit.one C w e (Stars.B18Actual.TenStarRates.rates l)
          (Marked.B18Actual.TenMovedMarked.charges i a b)
          (Stars.B18Actual.TenStarOrdinaryRates.cost l)
          (Stars.B18Actual.TenStarMarkedRates.adjacent i)
          (Stars.B18Actual.TenStarMarkedRates.double i)
          (Grades.B18Actual.TenGradeBanks.bank l fine) fine
      let act := fun (i : Stars.B18Actual.TenStarMarkedRates.Marked) (fine : Bool) =>
        let l := Stars.B18Actual.TenStarMarkedRates.layer i
        markedMeshFast C ws i₀ j₀ hvalid.1 hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2 m (by subst h; exact hm)
          (Stars.B18Actual.TenStarRates.rates l)
          (Marked.B18Actual.TenMovedMarked.charges i a b)
          (Stars.B18Actual.TenStarOrdinaryRates.cost l)
          (Stars.B18Actual.TenStarMarkedRates.adjacent i)
          (Stars.B18Actual.TenStarMarkedRates.double i)
          (Grades.B18Actual.TenGradeBanks.bank l fine) fine
      let result ← any (fun i => [false, true].any (applyPrice i))
        (fun i => any (applyPrice i) (act i) [false, true]) (List.finRange 2)
      return ⟨result.val, by
        subst h
        simpa [Marked.B18Actual.TenMovedMarked.hits, Marked.B18Actual.TenMovedMarked.applies,
          applyPrice, w, e, fanW] using result.property⟩
    else
      TenLayerFares.movedMesh a b C r m hm

end DiskCovering.N30.Lower.B18.K10.OneEarFast
