module

public import DiskCovering.N27.Lower.Classification.Bundle00
public import DiskCovering.N27.Lower.Residual.MixedSupportOrder
public import DiskCovering.N27.Lower.Residual.PhaseSupportGap

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.TenSupportCheck

open Classification.SupportAccounting
open scoped BigOperators

/-- Materialize a walk in one prefix scan. -/
def walk {n : ℕ} {α β : Type} (step : α → β → α) (base : α)
    (digit : Fin n → β) : Vector α (n + 1) :=
  ⟨((List.ofFn digit).scanl step base).toArray, by simp⟩

theorem walk_eq {n : ℕ} {α β : Type} (step : α → β → α) (base : α)
    (digit : Fin n → β) (u : Fin (n + 1) → α) (hzero : u 0 = base)
    (hsucc : ∀ i : Fin n, u i.succ = step (u i.castSucc) (digit i)) :
    (walk step base digit).get = u := by
  funext i
  induction i using Fin.induction with
  | zero =>
    change ((List.ofFn digit).scanl step base)[0]'(by simp) = u 0
    rw [List.getElem_scanl_zero, hzero]
  | succ i ih =>
    rw [hsucc, ← ih]
    change ((List.ofFn digit).scanl step base)[i.val + 1]'(by simp) =
      step (((List.ofFn digit).scanl step base)[i.val]'(by simp)) (digit i)
    rw [List.getElem_succ_scanl, List.getElem_ofFn]

/-- Count each owner once per shell position, then count occupied and repeated owners. -/
def histogram {b k : ℕ} (u : Fin k → Fin b) : Vector Nat b :=
  (List.finRange k).foldl (fun counts i =>
    let o := u i
    counts.set o.val (counts[o.val] + 1) o.isLt) (Vector.replicate b 0)

private theorem filterCard {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (List.finRange n).countP (fun i => decide (p i)) = (Finset.univ.filter p).card := by
  have hf : ((List.finRange n).filter fun i => decide (p i)).toFinset = Finset.univ.filter p := by
    ext i
    simp
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), hf]

private theorem histogram_get {b k : ℕ} (u : Fin k → Fin b) (o : Fin b) :
    (histogram u)[o.val] = multiplicity u o := by
  let step (v : Vector Nat b) (i : Fin k) := v.set (u i).val (v[(u i).val] + 1) (u i).isLt
  have add (is : List (Fin k)) (v : Vector Nat b) :
      (is.foldl step v)[o.val] = v[o.val] + is.countP (fun i => decide (u i = o)) := by
    induction is generalizing v with
    | nil => simp
    | cons i rest ih =>
      rw [List.foldl_cons, ih]
      by_cases h : u i = o
      · simp [step, h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      · have hv : (u i).val ≠ o.val := fun eq => h (Fin.ext eq)
        simp [step, h, hv]
  change ((List.finRange k).foldl step (Vector.replicate b 0))[o.val] = _
  rw [add, Vector.getElem_replicate, Nat.zero_add, filterCard, Classification.SupportAccounting.multiplicity]

def counts {b k : ℕ} (u : Fin k → Fin b) : Nat × Nat :=
  let counts := histogram u
  ((List.finRange b).countP fun i => decide (0 < counts[i.val]),
    (List.finRange b).countP fun i => decide (2 ≤ counts[i.val]))

theorem counts_eq {b k : ℕ} (u : Fin k → Fin b) :
    counts u = ((used u).card, (repeated u).card) := by
  have used_eq : Finset.univ.filter (fun o => 0 < multiplicity u o) = used u := by
    ext o
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => Classical.byContradiction fun hn =>
      (Nat.ne_of_gt h) (multiplicity_zero_of_not_used u hn), multiplicity_pos u⟩
  have repeated_eq : Finset.univ.filter (fun o => 2 ≤ multiplicity u o) = repeated u := by
    ext o
    simp only [repeated, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨by rw [← used_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, h⟩,
      And.right⟩
  simp only [counts, histogram_get, filterCard, used_eq, repeated_eq]

private def rotate (start j : Fin 10) : Fin 10 := (finRotate 10)^[j.val] start

private theorem rotate_next (start : Fin 10) (j : Fin 9) :
    rotate start j.succ = finRotate 10 (rotate start j.castSucc) := by
  simp only [rotate, Fin.val_succ, Fin.val_castSucc, Function.iterate_succ', Function.comp_apply]

set_option maxRecDepth 10000 in
private theorem rotate_cut :
    ∀ start i : Fin 10, i ≠ (finRotate 10).symm start ↔ ∃ j : Fin 9, rotate start j.castSucc = i := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem rotate_reverse :
    ∀ start j : Fin 10, ((finRotate 10).symm)^[j.val] start = rotate (finRotate 10 start) j.rev := by
  decide +kernel

private theorem one_change (p : Fin 10 → Prop) [DecidablePred p] :
    (List.finRange 10).countP (fun i => decide (p i)) ≤ 1 ↔
      ∃ start : Fin 10, ∀ j : Fin 9, ¬p (rotate start j.castSucc) := by
  rw [filterCard, Finset.card_le_one_iff_subset_singleton]
  constructor
  · rintro ⟨cut, subset⟩
    refine ⟨finRotate 10 cut, ?_⟩
    intro j h
    have hi := Finset.mem_singleton.mp (subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    apply (rotate_cut (finRotate 10 cut) _).mpr ⟨j, rfl⟩
    rw [Equiv.symm_apply_apply]
    exact hi
  · rintro ⟨start, h⟩
    refine ⟨(finRotate 10).symm start, ?_⟩
    intro i hi
    apply Finset.mem_singleton.mpr
    by_contra hn
    obtain ⟨j, rfl⟩ := (rotate_cut start i).mp hn
    exact h j (Finset.mem_filter.mp hi).2

/-- A cut may omit one circular ascent or descent. Count each kind once. -/
def ordered {b : ℕ} (u : Fin 10 → Fin b) : Bool :=
  decide ((List.finRange 10).countP (fun i => decide (u (finRotate 10 i) < u i)) ≤ 1) ||
    decide ((List.finRange 10).countP (fun i => decide (u i < u (finRotate 10 i))) ≤ 1)

theorem ordered_eq {b : ℕ} (u : Fin 10 → Fin b) :
    ordered u = decide (DiskCovering.N27.Lower.Residual.MixedSupportOrder.CyclicOrdered u) := by
  have forward (s : Fin 10) :
      Monotone (fun j => u (rotate s j)) ↔
        ∀ j : Fin 9, ¬u (finRotate 10 (rotate s j.castSucc)) < u (rotate s j.castSucc) := by
    simp only [Fin.monotone_iff_le_succ, rotate_next, not_lt]
  have backward (s : Fin 10) :
      Antitone (fun j => u (rotate s j)) ↔
        ∀ j : Fin 9, ¬u (rotate s j.castSucc) < u (finRotate 10 (rotate s j.castSucc)) := by
    simp only [Fin.antitone_iff_succ_le, rotate_next, not_lt]
  apply Bool.eq_iff_iff.mpr
  rw [show (decide (DiskCovering.N27.Lower.Residual.MixedSupportOrder.CyclicOrdered u) = true) = DiskCovering.N27.Lower.Residual.MixedSupportOrder.CyclicOrdered u
    from decide_eq_true_eq]
  simp only [ordered, Bool.or_eq_true, decide_eq_true_eq, one_change, ← forward, ← backward]
  unfold DiskCovering.N27.Lower.Residual.MixedSupportOrder.CyclicOrdered
  constructor
  · rintro (⟨s,h⟩ | ⟨s,h⟩)
    · exact ⟨s, Or.inl (Or.inl h)⟩
    · exact ⟨s, Or.inl (Or.inr h)⟩
  · rintro ⟨s, (h | h) | (h | h)⟩
    · exact Or.inl ⟨s, h⟩
    · exact Or.inr ⟨s, h⟩
    · refine Or.inr ⟨finRotate 10 s, fun i j hij => ?_⟩
      have hj : j.rev ≤ i.rev := by simpa using hij
      simpa only [rotate_reverse, Fin.rev_rev] using h hj
    · refine Or.inl ⟨finRotate 10 s, fun i j hij => ?_⟩
      have hj : j.rev ≤ i.rev := by simpa using hij
      simpa only [rotate_reverse, Fin.rev_rev] using h hj

private def crossesOrigin (base a : Fin 15) : ℤ :=
  if 15 ≤ base.val + a.val then 1 else 0

private def descent (a b : Fin 15) : ℤ := if b < a then 1 else 0

private theorem descent_shift (base a b : Fin 15) :
    descent (DiskCovering.N27.Lower.Residual.PhaseSupportGap.shift base a) (DiskCovering.N27.Lower.Residual.PhaseSupportGap.shift base b) =
      descent a b + crossesOrigin base b - crossesOrigin base a := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := base.isLt
  unfold descent crossesOrigin DiskCovering.N27.Lower.Residual.PhaseSupportGap.shift
  simp only [Fin.lt_def]
  split <;> split <;> split <;> split <;> omega

private theorem countP_int (p : Fin 10 → Prop) [DecidablePred p] :
    ((List.finRange 10).countP (fun i => decide (p i)) : ℤ) =
      ∑ i : Fin 10, if p i then 1 else 0 := by
  rw [filterCard, ← Finset.sum_boole]

/-- Rotating the owner origin balances the added and removed descents around the cycle. -/
theorem ordered_shift (base : Fin 15) (u : Fin 10 → Fin 15) :
    ordered (fun j => DiskCovering.N27.Lower.Residual.PhaseSupportGap.shift base (u j)) = ordered u := by
  have reorder :
      (∑ i : Fin 10, crossesOrigin base (u (finRotate 10 i))) =
        ∑ i : Fin 10, crossesOrigin base (u i) :=
    Equiv.sum_comp (finRotate 10) (fun i => crossesOrigin base (u i))
  have down :
      (List.finRange 10).countP (fun i => decide
        (DiskCovering.N27.Lower.Residual.PhaseSupportGap.shift base (u (finRotate 10 i)) < DiskCovering.N27.Lower.Residual.PhaseSupportGap.shift base (u i))) =
      (List.finRange 10).countP (fun i => decide (u (finRotate 10 i) < u i)) := by
    apply Int.ofNat_inj.mp
    simp only [countP_int]
    change (∑ i : Fin 10, descent (DiskCovering.N27.Lower.Residual.PhaseSupportGap.shift base (u i))
      (DiskCovering.N27.Lower.Residual.PhaseSupportGap.shift base (u (finRotate 10 i)))) = ∑ i : Fin 10, descent (u i) (u (finRotate 10 i))
    simp_rw [descent_shift]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, reorder]
    ring
  have up :
      (List.finRange 10).countP (fun i => decide
        (DiskCovering.N27.Lower.Residual.PhaseSupportGap.shift base (u i) < DiskCovering.N27.Lower.Residual.PhaseSupportGap.shift base (u (finRotate 10 i)))) =
      (List.finRange 10).countP (fun i => decide (u i < u (finRotate 10 i))) := by
    apply Int.ofNat_inj.mp
    simp only [countP_int]
    change (∑ i : Fin 10, descent (DiskCovering.N27.Lower.Residual.PhaseSupportGap.shift base (u (finRotate 10 i)))
      (DiskCovering.N27.Lower.Residual.PhaseSupportGap.shift base (u i))) = ∑ i : Fin 10, descent (u (finRotate 10 i)) (u i)
    simp_rw [descent_shift]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, reorder]
    ring
  simp only [ordered, down, up]

end DiskCovering.N27.Lower.Residual.TenSupportCheck
