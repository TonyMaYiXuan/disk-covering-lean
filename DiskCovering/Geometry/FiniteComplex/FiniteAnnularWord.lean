module

public import DiskCovering.Geometry.FiniteComplex.FiniteRingWord

@[expose] public section

/-! Normal form of a forward annular word after cutting its inner
projection at the last-to-first step.  Runs may have length one; their
fan length is then zero.  The statement never assumes distinct guards.

The input is a finite word of actual incidence states.  This module only
orders its positions and identifies its two kinds of steps.  Transport
from actual BBI/BII faces to these states belongs to the consumer.
-/

namespace DiskCovering.Geometry.FiniteComplex.FiniteAnnularWord

open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

open scoped Classical

/-- The two step classes count the two rings when their actual edge maps
are bijective.  The maps may be obtained from unordered ring-edge
uniqueness and coverage before either direction or cut has been chosen. -/
theorem length_of_partition_bijections {L M I : ℕ}
    (p : Fin L → Prop) (outer : {t // p t} → Fin M) (inner : {t // ¬ p t} → Fin I)
    (houter : Function.Bijective outer) (hinner : Function.Bijective inner) : L = M + I := by
  let split : Fin L ≃ ({t // p t} ⊕ {t // ¬ p t}) := {
    toFun := fun t => if h : p t then Sum.inl ⟨t, h⟩ else Sum.inr ⟨t, h⟩
    invFun := fun t => match t with | Sum.inl t => t.val | Sum.inr t => t.val
    left_inv := by intro t; by_cases h : p t <;> simp [h]
    right_inv := by
      intro t
      cases t with
      | inl t => simp [t.property]
      | inr t => simp [t.property] }
  have hsplit := Fintype.card_congr split
  have ho := Fintype.card_congr (Equiv.ofBijective outer houter)
  have hi := Fintype.card_congr (Equiv.ofBijective inner hinner)
  simp only [Fintype.card_fin, Fintype.card_sum] at hsplit ho hi
  omega

/-- A word after choosing the inner cut and the outer origin.  The
monotone inner projection is supplied by `cyclic_word_cut_forward`.
The two ring sizes and all original word positions are retained. -/
structure OrderedWord (M I : ℕ) where
  outer_pos : 0 < M
  inner_ge_two : 2 ≤ I
  length : ℕ
  length_eq : length = M + I
  outer : Fin length → Fin M
  inner : Fin length → Fin I
  inner_monotone : Monotone inner
  inner_surjective : Function.Surjective inner
  outer_first : outer ⟨0, by omega⟩ = ⟨0, outer_pos⟩
  step : ∀ t : Fin length,
    (outer (finRotate length t) = finRotate M (outer t) ∧
      inner (finRotate length t) = inner t) ∨
    (outer (finRotate length t) = outer t ∧
      inner (finRotate length t) = finRotate I (inner t))

namespace OrderedWord

variable {M I : ℕ} (W : OrderedWord M I)

theorem length_pos : 0 < W.length := by have := W.length_eq; have := W.outer_pos; omega

def zero : Fin W.length := ⟨0, W.length_pos⟩

theorem inner_first : W.inner W.zero = ⟨0, by have := W.inner_ge_two; omega⟩ := by
  obtain ⟨t, ht⟩ := W.inner_surjective ⟨0, by have := W.inner_ge_two; omega⟩
  have h := W.inner_monotone (show W.zero ≤ t from Nat.zero_le _)
  rw [ht] at h
  apply Fin.ext
  have hn : (W.inner W.zero).val ≤ 0 := h
  exact Nat.eq_zero_of_le_zero hn

def «prefix» (j : ℕ) : ℕ := orderedWordPrefix W.inner j

def fanAt (j : ℕ) : ℕ := W.prefix (j + 1) - W.prefix j - 1

def fan (j : Fin I) : ℕ := W.fanAt j.val

def fanPrefix (j : ℕ) : ℕ := ∑ k ∈ Finset.range j, W.fanAt k

/-- The literal list used by collar certificates.  The entries are
defined at every natural index before taking the finite prefix. -/
def fanList : List ℕ := (List.range I).map W.fanAt

theorem fanList_length : W.fanList.length = I := by simp only [fanList,List.length_map,List.length_range]

theorem fanList_get (j : ℕ) (hj : j < I) :
    (W.fanList[j]?).getD 0 = W.fanAt j := by
  have hlen : j < W.fanList.length := by simpa only [W.fanList_length] using hj
  rw [List.getElem?_eq_getElem hlen]
  simp only [Option.getD_some,fanList,List.getElem_map,List.getElem_range]

private theorem list_range_sum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp only [List.range_zero,List.map_nil,List.sum_nil,Finset.range_zero,Finset.sum_empty]
  | succ n ih =>
      simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,
        List.sum_append,List.sum_cons,List.sum_nil,add_zero,Finset.sum_range_succ,ih]

theorem fanList_take_sum (j : ℕ) (hj : j ≤ I) :
    (W.fanList.take j).sum = W.fanPrefix j := by
  rw [fanList,← List.map_take,List.take_range,min_eq_left hj]
  exact list_range_sum W.fanAt j

def outerIndex (k : ℕ) : Fin M := ⟨k % M, Nat.mod_lt _ W.outer_pos⟩

theorem prefix_zero : W.prefix 0 = 0 := (orderedWordPrefix_ends W.inner).1

theorem prefix_last : W.prefix I = W.length := (orderedWordPrefix_ends W.inner).2

theorem prefix_le_length (j : ℕ) : W.prefix j ≤ W.length := by
  have h := Finset.card_le_card (Finset.filter_subset (s := (Finset.univ : Finset (Fin W.length)))
    (fun i => (W.inner i).val < j))
  simpa only [«prefix», orderedWordPrefix, Finset.card_fin] using h

theorem prefix_strict (j : ℕ) (hj : j < I) : W.prefix j < W.prefix (j + 1) := by
  obtain ⟨t, ht⟩ := W.inner_surjective ⟨j, hj⟩
  have hr := (orderedWord_at_run W.inner_monotone t (⟨j, hj⟩ : Fin I)).mp ht
  change W.prefix j ≤ t.val ∧ t.val < W.prefix (j + 1) at hr
  omega

theorem prefix_step (j : ℕ) (hj : j < I) :
    W.prefix (j + 1) = W.prefix j + W.fanAt j + 1 := by
  have h := W.prefix_strict j hj
  dsimp only [fanAt]
  omega

theorem prefix_eq_fanPrefix_add (j : ℕ) (hj : j ≤ I) :
    W.prefix j = W.fanPrefix j + j := by
  revert hj
  induction j with
  | zero =>
      intro _
      simp only [W.prefix_zero, fanPrefix, Finset.range_zero, Finset.sum_empty, zero_add]
  | succ j ih =>
      intro hj
      have hi := ih (by omega)
      have hs := W.prefix_step j (by omega)
      rw [fanPrefix, Finset.sum_range_succ]
      change W.prefix (j + 1) = W.fanPrefix j + W.fanAt j + (j + 1)
      omega

theorem fanPrefix_step (j : ℕ) : W.fanPrefix (j + 1) = W.fanPrefix j + W.fanAt j := by
  exact Finset.sum_range_succ (fun k => W.fanAt k) j

theorem fan_sum : (∑ j : Fin I, W.fan j) = M := by
  have h := W.prefix_eq_fanPrefix_add I (le_refl _)
  rw [W.prefix_last, W.length_eq] at h
  have hsum : (∑ j : Fin I, W.fan j) = W.fanPrefix I :=
    Fin.sum_univ_eq_sum_range W.fanAt I
  omega

theorem fanList_sum : W.fanList.sum = M := by
  have h := W.fanList_take_sum I (le_refl _)
  have ht : W.fanList.take I=W.fanList := by
    exact List.take_of_length_le (by rw [W.fanList_length])
  rw [ht] at h
  have hs : (∑ j : Fin I, W.fan j) = W.fanPrefix I :=
    Fin.sum_univ_eq_sum_range W.fanAt I
  exact h.trans (hs.symm.trans W.fan_sum)

theorem outerIndex_next (k : ℕ) :
    W.outerIndex (k + 1) = finRotate M (W.outerIndex k) := by
  apply Fin.ext
  rw [finRotate_val]
  change (k + 1) % M = (k % M + 1) % M
  exact (Nat.mod_add_mod _ _ _).symm

/-- The exact outer coordinate at every original word position.  Its
integer lift counts the preceding outer steps; no guard injectivity is
used to obtain it. -/
theorem outer_formula (t : Fin W.length) :
    (W.inner t).val ≤ t.val ∧
      (W.outer t).val = (t.val - (W.inner t).val) % M := by
  have hrec : ∀ n : ℕ, ∀ hn : n < W.length,
      (W.inner ⟨n, hn⟩).val ≤ n ∧
        (W.outer ⟨n, hn⟩).val = (n - (W.inner ⟨n, hn⟩).val) % M := by
    intro n
    induction n with
    | zero =>
        intro hn
        have hi : W.inner ⟨0, hn⟩ = ⟨0, by have := W.inner_ge_two; omega⟩ := W.inner_first
        have ho : W.outer ⟨0, hn⟩ = ⟨0, W.outer_pos⟩ := W.outer_first
        simp only [hi, ho, Fin.val_mk, Nat.zero_le, Nat.sub_zero, Nat.zero_mod, and_self]
    | succ n ih =>
        intro hn
        have hn0 : n < W.length := by omega
        obtain ⟨hle, houter⟩ := ih hn0
        let a : Fin W.length := ⟨n, hn0⟩
        let b : Fin W.length := ⟨n + 1, hn⟩
        change (W.inner a).val ≤ n at hle
        change (W.outer a).val = (n - (W.inner a).val) % M at houter
        have hnext : finRotate W.length a = b := by
          apply Fin.ext
          rw [finRotate_val, Nat.mod_eq_of_lt hn]
        have hmono : (W.inner a).val ≤ (W.inner b).val :=
          W.inner_monotone (show a ≤ b by exact Nat.le_succ n)
        rcases W.step a with ⟨ho, hi⟩ | ⟨ho, hi⟩
        · rw [hnext] at ho hi
          have hov := congrArg Fin.val ho
          rw [finRotate_val] at hov
          have hiv := congrArg Fin.val hi
          refine ⟨by change (W.inner b).val ≤ n + 1; omega, ?_⟩
          change (W.outer b).val = (n + 1 - (W.inner b).val) % M
          calc
            (W.outer b).val = ((n - (W.inner a).val) % M + 1) % M := by
              simpa only [houter] using hov
            _ = (n - (W.inner a).val + 1) % M := Nat.mod_add_mod _ _ _
            _ = (n + 1 - (W.inner b).val) % M := by congr 1; omega
        · rw [hnext] at ho hi
          have hiv := congrArg Fin.val hi
          rw [finRotate_val] at hiv
          have hinc : (W.inner b).val = (W.inner a).val + 1 := by
            by_cases hh : (W.inner a).val + 1 < I
            · simpa only [Nat.mod_eq_of_lt hh] using hiv
            · have he : (W.inner a).val + 1 = I := by have := (W.inner a).isLt; omega
              rw [he, Nat.mod_self] at hiv
              have hi2 := W.inner_ge_two
              omega
          refine ⟨by change (W.inner b).val ≤ n + 1; omega, ?_⟩
          change (W.outer b).val = (n + 1 - (W.inner b).val) % M
          rw [ho]
          rw [houter]
          congr 1
          omega
  exact hrec t.val t.isLt

theorem run_position_lt (j : Fin I) (h : ℕ) (hh : h ≤ W.fan j) :
    W.prefix j.val + h < W.length := by
  have hs := W.prefix_step j.val j.isLt
  have hl := W.prefix_le_length (j.val + 1)
  change h ≤ W.fanAt j.val at hh
  omega

def runIndex (j : Fin I) (h : ℕ) (hh : h ≤ W.fan j) : Fin W.length :=
  ⟨W.prefix j.val + h, W.run_position_lt j h hh⟩

def lastIndex (j : Fin I) : Fin W.length := W.runIndex j (W.fan j) (le_refl _)

theorem inner_runIndex (j : Fin I) (h : ℕ) (hh : h ≤ W.fan j) :
    W.inner (W.runIndex j h hh) = j := by
  apply (orderedWord_at_run W.inner_monotone _ j).mpr
  have hs := W.prefix_step j.val j.isLt
  change h ≤ W.fanAt j.val at hh
  change W.prefix j.val ≤ W.prefix j.val + h ∧
    W.prefix j.val + h < W.prefix (j.val + 1)
  omega

theorem outer_runIndex (j : Fin I) (h : ℕ) (hh : h ≤ W.fan j) :
    W.outer (W.runIndex j h hh) = W.outerIndex (W.fanPrefix j.val + h) := by
  apply Fin.ext
  have ho := (W.outer_formula (W.runIndex j h hh)).2
  rw [W.inner_runIndex] at ho
  have hp := W.prefix_eq_fanPrefix_add j.val j.isLt.le
  change (W.outer (W.runIndex j h hh)).val = (W.fanPrefix j.val + h) % M
  rw [ho]
  change (W.prefix j.val + h - j.val) % M = _
  congr 1
  omega

theorem runIndex_next (j : Fin I) (h : ℕ) (hh : h < W.fan j) :
    finRotate W.length (W.runIndex j h hh.le) =
      W.runIndex j (h + 1) (by omega) := by
  apply Fin.ext
  rw [finRotate_val]
  have hl := W.run_position_lt j (h + 1) (by omega)
  change (W.prefix j.val + h + 1) % W.length = W.prefix j.val + (h + 1)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Every interior step of a run is exactly one BBI fan face. -/
theorem bbi_step (j : Fin I) (h : ℕ) (hh : h < W.fan j) :
    W.outer (W.runIndex j h hh.le) = W.outerIndex (W.fanPrefix j.val + h) ∧
    W.outer (finRotate W.length (W.runIndex j h hh.le)) =
      W.outerIndex (W.fanPrefix j.val + h + 1) ∧
    W.inner (W.runIndex j h hh.le) = j ∧
    W.inner (finRotate W.length (W.runIndex j h hh.le)) = j := by
  refine ⟨W.outer_runIndex j h hh.le, ?_, W.inner_runIndex j h hh.le, ?_⟩
  · rw [W.runIndex_next j h hh, W.outer_runIndex]
    congr 1
  · rw [W.runIndex_next j h hh, W.inner_runIndex]

theorem inner_lastIndex_next (j : Fin I) :
    W.inner (finRotate W.length (W.lastIndex j)) = finRotate I j := by
  have hs := W.prefix_step j.val j.isLt
  by_cases hj : j.val + 1 < I
  · let nextJ : Fin I := ⟨j.val + 1, hj⟩
    have hrotj : finRotate I j = nextJ := by
      apply Fin.ext
      rw [finRotate_val, Nat.mod_eq_of_lt hj]
    have hrot : finRotate W.length (W.lastIndex j) = W.runIndex nextJ 0 (Nat.zero_le _) := by
      apply Fin.ext
      rw [finRotate_val]
      change (W.prefix j.val + W.fanAt j.val + 1) % W.length = W.prefix (j.val + 1) + 0
      rw [← hs, Nat.add_zero]
      exact Nat.mod_eq_of_lt (W.run_position_lt nextJ 0 (Nat.zero_le _))
    rw [hrot, W.inner_runIndex, hrotj]
  · have hjlast : j.val + 1 = I := by have := j.isLt; omega
    have hrot : finRotate W.length (W.lastIndex j) = W.zero := by
      apply Fin.ext
      rw [finRotate_val]
      change (W.prefix j.val + W.fanAt j.val + 1) % W.length = 0
      rw [← hs, hjlast, W.prefix_last, Nat.mod_self]
    rw [hrot, W.inner_first]
    apply Fin.ext
    rw [finRotate_val, hjlast, Nat.mod_self]

theorem inner_rotate_ne (W : OrderedWord M I) (j : Fin I) : finRotate I j ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_val] at hv
  by_cases hj : j.val + 1 < I
  · rw [Nat.mod_eq_of_lt hj] at hv
    omega
  · have he : j.val + 1 = I := by have := j.isLt; omega
    rw [he, Nat.mod_self] at hv
    have hi := W.inner_ge_two
    omega

/-- The final step of each run is exactly the BII face at that run's
guard.  Zero fans are included: their run consists of this one step. -/
theorem bii_step (j : Fin I) :
    W.outer (W.lastIndex j) = W.outerIndex (W.fanPrefix (j.val + 1)) ∧
    W.outer (finRotate W.length (W.lastIndex j)) = W.outer (W.lastIndex j) ∧
    W.inner (W.lastIndex j) = j ∧
    W.inner (finRotate W.length (W.lastIndex j)) = finRotate I j := by
  have hin : W.inner (W.lastIndex j) = j := W.inner_runIndex j (W.fan j) (le_refl _)
  have hnext := W.inner_lastIndex_next j
  have hout : W.outer (W.lastIndex j) = W.outerIndex (W.fanPrefix (j.val + 1)) := by
    change W.outer (W.runIndex j (W.fan j) (le_refl _)) = _
    rw [W.outer_runIndex, W.fanPrefix_step]
    rfl
  refine ⟨hout, ?_, hin, hnext⟩
  rcases W.step (W.lastIndex j) with h | h
  · exact (W.inner_rotate_ne j (hnext.symm.trans (h.2.trans hin))).elim
  · exact h.1

/-- Every original word position lies in exactly the stated run and has
a unique offset.  In particular no original mixed face is omitted by
the BBI/BII normal form. -/
theorem runIndex_cover (t : Fin W.length) :
    ∃ j : Fin I, ∃ h : ℕ, ∃ hh : h ≤ W.fan j, t = W.runIndex j h hh := by
  let j := W.inner t
  have hr := (orderedWord_at_run W.inner_monotone t j).mp rfl
  change W.prefix j.val ≤ t.val ∧ t.val < W.prefix (j.val + 1) at hr
  have hs := W.prefix_step j.val j.isLt
  let h := t.val - W.prefix j.val
  have hh : h ≤ W.fan j := by dsimp only [h, fan]; omega
  exact ⟨j, h, hh, Fin.ext (by dsimp only [runIndex, h]; omega)⟩

theorem runIndex_unique {j k : Fin I} {h l : ℕ}
    (hh : h ≤ W.fan j) (hl : l ≤ W.fan k)
    (he : W.runIndex j h hh = W.runIndex k l hl) : j = k ∧ h = l := by
  have hjk : j = k := by
    have hinner := congrArg W.inner he
    simpa only [W.inner_runIndex] using hinner
  subst k
  have hv := congrArg Fin.val he
  change W.prefix j.val + h = W.prefix j.val + l at hv
  exact ⟨rfl, by omega⟩

theorem step_normal_form (t : Fin W.length) :
    (∃ j : Fin I, ∃ h : ℕ, ∃ hh : h < W.fan j, t = W.runIndex j h hh.le) ∨
    ∃ j : Fin I, t = W.lastIndex j := by
  obtain ⟨j, h, hh, ht⟩ := W.runIndex_cover t
  by_cases hlt : h < W.fan j
  · exact Or.inl ⟨j, h, hlt, ht⟩
  · have he : h = W.fan j := by omega
    subst h
    exact Or.inr ⟨j, ht⟩

theorem changing_step_lastIndex (t : Fin W.length)
    (hchange : W.inner t ≠ W.inner (finRotate W.length t)) :
    t = W.lastIndex (W.inner t) := by
  rcases W.step_normal_form t with ⟨j, h, hh, ht⟩ | ⟨j, ht⟩
  · subst t
    have hs := W.bbi_step j h hh
    exact (hchange (hs.2.2.1.trans hs.2.2.2.symm)).elim
  · have hj : W.inner t = j := by rw [ht]; exact (W.bii_step j).2.2.1
    simpa only [hj] using ht

end OrderedWord

end
end DiskCovering.Geometry.FiniteComplex.FiniteAnnularWord
