module

public import Mathlib.Tactic
public import DiskCovering.Exact.Root.RationalClosedBox

@[expose] public section

/-! # Closed rational boxes for cyclic gap variables

This module gives the shared exact-arithmetic semantics used by angle-box
certificates.  A rational box always denotes a closed box after casting its
endpoints to `ℝ`; all sums and segment bounds use one common vector of real
gap variables, together with the single global sum slab.
-/

namespace DiskCovering.Exact.Interval
open Root (ClosedBox)

open scoped BigOperators

/-- A rational closed box for a finite list of gap coordinates. -/
structure GapAngleBox (n : ℕ) where
  lo : Fin n → ℚ
  hi : Fin n → ℚ
  deriving DecidableEq, Repr

namespace GapAngleBox
open Root (ClosedBox)

/-- The real closed box denoted by a rational gap box. -/
def toClosedBox {n : ℕ} (b : GapAngleBox n) : Root.ClosedBox n :=
  Root.ClosedBox.ofRat b.lo b.hi

/-- Membership in the real closed box denoted by `b`. -/
def Contains {n : ℕ} (b : GapAngleBox n) (x : Fin n → ℝ) : Prop :=
  b.toClosedBox.Contains x

theorem contains_iff {n : ℕ} {b : GapAngleBox n} {x : Fin n → ℝ} :
    b.Contains x ↔ ∀ i, (b.lo i : ℝ) ≤ x i ∧ x i ≤ (b.hi i : ℝ) :=
  Iff.rfl

def left {n : ℕ} (b : GapAngleBox n) (axis : Fin n) (cut : ℚ) : GapAngleBox n :=
  ⟨b.lo, Function.update b.hi axis cut⟩

def right {n : ℕ} (b : GapAngleBox n) (axis : Fin n) (cut : ℚ) : GapAngleBox n :=
  ⟨Function.update b.lo axis cut, b.hi⟩

theorem split_covers {n : ℕ} (b : GapAngleBox n) (axis : Fin n) (cut : ℚ)
    {x : Fin n → ℝ} (hx : b.Contains x) :
    (b.left axis cut).Contains x ∨ (b.right axis cut).Contains x :=
  Root.ClosedBox.ofRat_split_covers b.lo b.hi axis cut hx

def lowSum {n : ℕ} (b : GapAngleBox n) : ℚ := ∑ i, b.lo i

def highSum {n : ℕ} (b : GapAngleBox n) : ℚ := ∑ i, b.hi i

def inSegment (n : ℕ) (i j : ℕ) (k : Fin n) : Prop :=
  i ≤ k.val ∧ k.val < j

instance inSegmentDecidable (n : ℕ) (i j : ℕ) :
    DecidablePred (inSegment n i j) := by
  intro k
  unfold inSegment
  infer_instance

/-- Sum of rational coordinates whose indices lie in the half-open segment
`[i,j)`. -/
def segmentSumQ {n : ℕ} (q : Fin n → ℚ) (i j : ℕ) : ℚ :=
  ∑ k : Fin n, if inSegment n i j k then q k else 0

/-- The same segment sum for the shared real vector of gap variables. -/
def segmentSumR {n : ℕ} (x : Fin n → ℝ) (i j : ℕ) : ℝ :=
  ∑ k : Fin n, if inSegment n i j k then x k else 0

private def outsideSumQ {n : ℕ} (q : Fin n → ℚ) (i j : ℕ) : ℚ :=
  ∑ k : Fin n, if ¬ inSegment n i j k then q k else 0

private def outsideSumR {n : ℕ} (x : Fin n → ℝ) (i j : ℕ) : ℝ :=
  ∑ k : Fin n, if ¬ inSegment n i j k then x k else 0

private lemma cast_fin_sum {n : ℕ} (q : Fin n → ℚ) :
    ((∑ i : Fin n, q i : ℚ) : ℝ) = ∑ i : Fin n, (q i : ℝ) := by
  norm_cast

private lemma cast_masked_sum {n : ℕ} (q : Fin n → ℚ) (p : Fin n → Prop)
    [DecidablePred p] :
    ((∑ i : Fin n, if p i then q i else 0 : ℚ) : ℝ) =
      ∑ i : Fin n, if p i then (q i : ℝ) else 0 := by
  simp only [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : p i <;> simp [h]

private lemma cast_max_rat (a b : ℚ) :
    ((max a b : ℚ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
  · have h' : b ≤ a := le_of_not_ge h
    rw [max_eq_left h', max_eq_left (by exact_mod_cast h')]

private lemma cast_min_rat (a b : ℚ) :
    ((min a b : ℚ) : ℝ) = min (a : ℝ) (b : ℝ) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
  · have h' : b ≤ a := le_of_not_ge h
    rw [min_eq_right h', min_eq_right (by exact_mod_cast h')]

private lemma masked_sum_lower {n : ℕ} (q : Fin n → ℚ) (x : Fin n → ℝ)
    (p : Fin n → Prop) [DecidablePred p]
    (hcoord : ∀ i, (q i : ℝ) ≤ x i) :
    ((∑ i : Fin n, if p i then q i else 0 : ℚ) : ℝ) ≤
      ∑ i : Fin n, if p i then x i else 0 := by
  calc
    _ = ∑ i : Fin n, if p i then (q i : ℝ) else 0 := cast_masked_sum q p
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      by_cases hp : p i
      · simp [hp, hcoord i]
      · simp [hp]

private lemma masked_sum_upper {n : ℕ} (q : Fin n → ℚ) (x : Fin n → ℝ)
    (p : Fin n → Prop) [DecidablePred p]
    (hcoord : ∀ i, x i ≤ (q i : ℝ)) :
    (∑ i : Fin n, if p i then x i else 0) ≤
      ((∑ i : Fin n, if p i then q i else 0 : ℚ) : ℝ) := by
  calc
    _ ≤ ∑ i : Fin n, if p i then (q i : ℝ) else 0 := Finset.sum_le_sum fun i _ => by
      by_cases hp : p i
      · simp [hp, hcoord i]
      · simp [hp]
    _ = _ := (cast_masked_sum q p).symm

private lemma sum_segment_outside_q {n : ℕ} (q : Fin n → ℚ) (i j : ℕ) :
    (∑ k : Fin n, q k) = segmentSumQ q i j + outsideSumQ q i j := by
  simp only [segmentSumQ, outsideSumQ]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : inSegment n i j k <;> simp [h]

private lemma sum_segment_outside_r {n : ℕ} (x : Fin n → ℝ) (i j : ℕ) :
    (∑ k : Fin n, x k) = segmentSumR x i j + outsideSumR x i j := by
  simp only [segmentSumR, outsideSumR]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : inSegment n i j k <;> simp [h]

private lemma segment_outside_q_eq {n : ℕ} (q : Fin n → ℚ) (i j : ℕ) :
    outsideSumQ q i j = (∑ k : Fin n, q k) - segmentSumQ q i j := by
  have h := sum_segment_outside_q q i j
  linarith

private lemma segment_outside_r_eq {n : ℕ} (x : Fin n → ℝ) (i j : ℕ) :
    outsideSumR x i j = (∑ k : Fin n, x k) - segmentSumR x i j := by
  have h := sum_segment_outside_r x i j
  linarith

/-- The pair segment enclosure from the coordinate box and the global slab.
The first coordinate is the larger of the direct segment lower bound and the
bound induced by the upper bounds outside the segment.  The second coordinate
is its dual upper bound. -/
def pairSegmentBounds {n : ℕ} (b : GapAngleBox n) (sumLo sumHi : ℚ)
    (i j : ℕ) : ℚ × ℚ :=
  let segmentLo := segmentSumQ b.lo i j
  let segmentHi := segmentSumQ b.hi i j
  let outsideLo := b.lowSum - segmentLo
  let outsideHi := b.highSum - segmentHi
  (max segmentLo (sumLo - outsideHi), min segmentHi (sumHi - outsideLo))

/-- Any one shared real gap vector in the closed rational box and global sum
slab satisfies the pair segment bounds.  No per-face or per-pair copy of the
variables is introduced. -/
theorem segment_bounds_of_box_sum {n : ℕ} (b : GapAngleBox n)
    (sumLo sumHi : ℚ) (x : Fin n → ℝ) (i j : ℕ)
    (hbox : b.Contains x)
    (hsumLo : (sumLo : ℝ) ≤ ∑ k : Fin n, x k)
    (hsumHi : (∑ k : Fin n, x k) ≤ (sumHi : ℝ)) :
    ((pairSegmentBounds b sumLo sumHi i j).1 : ℝ) ≤ segmentSumR x i j ∧
      segmentSumR x i j ≤ ((pairSegmentBounds b sumLo sumHi i j).2 : ℝ) := by
  have hcoordLo : ∀ k, (b.lo k : ℝ) ≤ x k := fun k => (hbox k).1
  have hcoordHi : ∀ k, x k ≤ (b.hi k : ℝ) := fun k => (hbox k).2
  have hsegLo : (segmentSumQ b.lo i j : ℝ) ≤ segmentSumR x i j := by
    exact masked_sum_lower b.lo x (inSegment n i j) hcoordLo
  have hsegHi : segmentSumR x i j ≤ (segmentSumQ b.hi i j : ℝ) := by
    exact masked_sum_upper b.hi x (inSegment n i j) hcoordHi
  have houtLo : (outsideSumQ b.lo i j : ℝ) ≤ outsideSumR x i j := by
    exact masked_sum_lower b.lo x (fun k => ¬ inSegment n i j k) hcoordLo
  have houtHi : outsideSumR x i j ≤ (outsideSumQ b.hi i j : ℝ) := by
    exact masked_sum_upper b.hi x (fun k => ¬ inSegment n i j k) hcoordHi
  have hsumLoQ : (b.lowSum : ℝ) = ∑ k : Fin n, (b.lo k : ℝ) := by
    exact cast_fin_sum b.lo
  have hsumHiQ : (b.highSum : ℝ) = ∑ k : Fin n, (b.hi k : ℝ) := by
    exact cast_fin_sum b.hi
  have houtLoQ : ((b.lowSum - segmentSumQ b.lo i j : ℚ) : ℝ) =
      (outsideSumQ b.lo i j : ℝ) := by
    have hq : outsideSumQ b.lo i j = b.lowSum - segmentSumQ b.lo i j := by
      simpa [lowSum] using segment_outside_q_eq b.lo i j
    exact_mod_cast hq.symm
  have houtHiQ : ((b.highSum - segmentSumQ b.hi i j : ℚ) : ℝ) =
      (outsideSumQ b.hi i j : ℝ) := by
    have hq : outsideSumQ b.hi i j = b.highSum - segmentSumQ b.hi i j := by
      simpa [highSum] using segment_outside_q_eq b.hi i j
    exact_mod_cast hq.symm
  have htotalDecomp : (∑ k : Fin n, x k) =
      segmentSumR x i j + outsideSumR x i j := sum_segment_outside_r x i j
  have hsegLoFromSum : (sumLo : ℝ) -
      ((b.highSum - segmentSumQ b.hi i j : ℚ) : ℝ) ≤ segmentSumR x i j := by
    rw [houtHiQ]
    rw [htotalDecomp] at hsumLo
    linarith
  have hsegHiFromSum : segmentSumR x i j ≤ (sumHi : ℝ) -
      ((b.lowSum - segmentSumQ b.lo i j : ℚ) : ℝ) := by
    rw [houtLoQ]
    rw [htotalDecomp] at hsumHi
    linarith
  have hpairLo : ((pairSegmentBounds b sumLo sumHi i j).1 : ℝ) =
      max (segmentSumQ b.lo i j : ℝ)
        ((sumLo : ℝ) - ((b.highSum - segmentSumQ b.hi i j : ℚ) : ℝ)) := by
    simp only [pairSegmentBounds]
    rw [cast_max_rat]
    norm_cast
  have hpairHi : ((pairSegmentBounds b sumLo sumHi i j).2 : ℝ) =
      min (segmentSumQ b.hi i j : ℝ)
        ((sumHi : ℝ) - ((b.lowSum - segmentSumQ b.lo i j : ℚ) : ℝ)) := by
    simp only [pairSegmentBounds]
    rw [cast_min_rat]
    norm_cast
  rw [hpairLo, hpairHi]
  exact ⟨max_le hsegLo hsegLoFromSum, le_min hsegHi hsegHiFromSum⟩

/-- The simultaneous one-pass interval contraction used by the exact residual
worker. -/
def tightenBox {n : ℕ} (b : GapAngleBox n) (sumLo sumHi : ℚ) : GapAngleBox n :=
  ⟨fun i => max (b.lo i) (sumLo - (b.highSum - b.hi i)),
    fun i => min (b.hi i) (sumHi - (b.lowSum - b.lo i))⟩

/-- One exact contraction pass.  It rejects a global sum conflict or a
reversed coordinate interval; all accepted endpoints remain closed. -/
def tightenOnce? {n : ℕ} (b : GapAngleBox n) (sumLo sumHi : ℚ) :
    Option (GapAngleBox n) :=
  if b.highSum < sumLo ∨ sumHi < b.lowSum then none
  else if ∃ i, (tightenBox b sumLo sumHi).hi i < (tightenBox b sumLo sumHi).lo i then none
  else some (tightenBox b sumLo sumHi)

/-- Real coordinate sums are bounded by the endpoint sums of the rational box. -/
theorem box_sum_bounds {n : ℕ} {b : GapAngleBox n} {x : Fin n → ℝ}
    (hbox : b.Contains x) :
    (b.lowSum : ℝ) ≤ ∑ i : Fin n, x i ∧
      (∑ i : Fin n, x i) ≤ (b.highSum : ℝ) := by
  have hlo : (b.lowSum : ℝ) = ∑ i : Fin n, (b.lo i : ℝ) := cast_fin_sum b.lo
  have hhi : (b.highSum : ℝ) = ∑ i : Fin n, (b.hi i : ℝ) := cast_fin_sum b.hi
  constructor
  · rw [hlo]
    exact Finset.sum_le_sum fun i _ => (hbox i).1
  · rw [hhi]
    exact Finset.sum_le_sum fun i _ => (hbox i).2

private def exceptSumQ {n : ℕ} (q : Fin n → ℚ) (i : Fin n) : ℚ :=
  ∑ k : Fin n, if k ≠ i then q k else 0

private def exceptSumR {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k : Fin n, if k ≠ i then x k else 0

private lemma sum_coord_except_r {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (∑ k : Fin n, x k) = x i + exceptSumR x i := by
  calc
    (∑ k : Fin n, x k) =
        ∑ k : Fin n, ((if k = i then x k else 0) + (if k ≠ i then x k else 0)) := by
          apply Finset.sum_congr rfl
          intro k hk
          by_cases h : k = i <;> simp [h]
    _ = (∑ k : Fin n, if k = i then x k else 0) + exceptSumR x i := by
          rw [Finset.sum_add_distrib]
          rfl
    _ = x i + exceptSumR x i := by simp

private lemma sum_coord_except_q {n : ℕ} (q : Fin n → ℚ) (i : Fin n) :
    (∑ k : Fin n, q k) = q i + exceptSumQ q i := by
  calc
    (∑ k : Fin n, q k) =
        ∑ k : Fin n, ((if k = i then q k else 0) + (if k ≠ i then q k else 0)) := by
          apply Finset.sum_congr rfl
          intro k hk
          by_cases h : k = i <;> simp [h]
    _ = (∑ k : Fin n, if k = i then q k else 0) + exceptSumQ q i := by
          rw [Finset.sum_add_distrib]
          rfl
    _ = q i + exceptSumQ q i := by simp

private lemma except_sum_lower {n : ℕ} (q : Fin n → ℚ) (x : Fin n → ℝ)
    (i : Fin n) (hcoord : ∀ k, (q k : ℝ) ≤ x k) :
    (exceptSumQ q i : ℝ) ≤ exceptSumR x i := by
  unfold exceptSumQ exceptSumR
  calc
    ((∑ k : Fin n, if k ≠ i then q k else 0 : ℚ) : ℝ) ≤
      ∑ k : Fin n, if k ≠ i then x k else 0 :=
        masked_sum_lower q x (fun k => k ≠ i) hcoord

private lemma except_sum_upper {n : ℕ} (q : Fin n → ℚ) (x : Fin n → ℝ)
    (i : Fin n) (hcoord : ∀ k, x k ≤ (q k : ℝ)) :
    exceptSumR x i ≤ (exceptSumQ q i : ℝ) := by
  unfold exceptSumQ exceptSumR
  exact masked_sum_upper q x (fun k => k ≠ i) hcoord

/-- One contraction pass preserves every feasible point. -/
theorem tightenBox_sound {n : ℕ} (b : GapAngleBox n) (sumLo sumHi : ℚ)
    {x : Fin n → ℝ} (hbox : b.Contains x)
    (hsumLo : (sumLo : ℝ) ≤ ∑ k : Fin n, x k)
    (hsumHi : (∑ k : Fin n, x k) ≤ (sumHi : ℝ)) :
    (tightenBox b sumLo sumHi).Contains x := by
  have hcoordLo : ∀ k, (b.lo k : ℝ) ≤ x k := fun k => (hbox k).1
  have hcoordHi : ∀ k, x k ≤ (b.hi k : ℝ) := fun k => (hbox k).2
  have hloSum := box_sum_bounds hbox
  intro i
  constructor
  · have hExceptHi := except_sum_upper b.hi x i hcoordHi
    have hExceptDecomp := sum_coord_except_r x i
    have hExceptDecompQ := sum_coord_except_q b.hi i
    have hhiQ : b.highSum = b.hi i + exceptSumQ b.hi i := by
      simpa [highSum] using hExceptDecompQ
    have hhiDiffQ : b.highSum - b.hi i = exceptSumQ b.hi i := by linarith
    have hhiDiff : ((b.highSum - b.hi i : ℚ) : ℝ) =
        (exceptSumQ b.hi i : ℝ) := by exact_mod_cast hhiDiffQ
    have hnew : (sumLo : ℝ) - (exceptSumQ b.hi i : ℝ) ≤ x i := by
      rw [hExceptDecomp] at hsumLo
      linarith
    change ((max (b.lo i) (sumLo - (b.highSum - b.hi i)) : ℚ) : ℝ) ≤ x i
    rw [cast_max_rat]
    have hnewCast : ((sumLo - (b.highSum - b.hi i) : ℚ) : ℝ) ≤ x i := by
      calc
        ((sumLo - (b.highSum - b.hi i) : ℚ) : ℝ) =
            (sumLo : ℝ) - ((b.highSum - b.hi i : ℚ) : ℝ) := by norm_cast
        _ = (sumLo : ℝ) - (exceptSumQ b.hi i : ℝ) := by rw [hhiDiff]
        _ ≤ x i := hnew
    exact max_le (hcoordLo i) hnewCast
  · have hExceptLo := except_sum_lower b.lo x i hcoordLo
    have hExceptDecomp := sum_coord_except_r x i
    have hExceptDecompQ := sum_coord_except_q b.lo i
    have hloQ : b.lowSum = b.lo i + exceptSumQ b.lo i := by
      simpa [lowSum] using hExceptDecompQ
    have hloDiffQ : b.lowSum - b.lo i = exceptSumQ b.lo i := by linarith
    have hloDiff : ((b.lowSum - b.lo i : ℚ) : ℝ) =
        (exceptSumQ b.lo i : ℝ) := by exact_mod_cast hloDiffQ
    have hnew : x i ≤ (sumHi : ℝ) - (exceptSumQ b.lo i : ℝ) := by
      rw [hExceptDecomp] at hsumHi
      linarith
    change x i ≤ ((min (b.hi i) (sumHi - (b.lowSum - b.lo i)) : ℚ) : ℝ)
    rw [cast_min_rat]
    have hnewCast : x i ≤ ((sumHi - (b.lowSum - b.lo i) : ℚ) : ℝ) := by
      calc
        x i ≤ (sumHi : ℝ) - (exceptSumQ b.lo i : ℝ) := hnew
        _ = (sumHi : ℝ) - ((b.lowSum - b.lo i : ℚ) : ℝ) := by rw [hloDiff]
        _ = ((sumHi - (b.lowSum - b.lo i) : ℚ) : ℝ) := by norm_cast
    exact le_min (hcoordHi i) hnewCast

/-- A successful optional step is sound, including its unchanged coordinates. -/
theorem tightenOnce_sound {n : ℕ} {b : GapAngleBox n} {sumLo sumHi : ℚ}
    {tight : GapAngleBox n} (hstep : tightenOnce? b sumLo sumHi = some tight)
    {x : Fin n → ℝ} (hbox : b.Contains x)
    (hsumLo : (sumLo : ℝ) ≤ ∑ k : Fin n, x k)
    (hsumHi : (∑ k : Fin n, x k) ≤ (sumHi : ℝ)) : tight.Contains x := by
  unfold tightenOnce? at hstep
  split at hstep
  · contradiction
  · split at hstep
    · contradiction
    · cases hstep
      exact tightenBox_sound b sumLo sumHi hbox hsumLo hsumHi

/-- If the raw coordinate box contradicts the requested sum slab, its feasible
set is empty. -/
theorem noFeasible_of_sumConflict {n : ℕ} (b : GapAngleBox n) (sumLo sumHi : ℚ)
    (hconflict : b.highSum < sumLo ∨ sumHi < b.lowSum) :
    ¬ ∃ x : Fin n → ℝ, b.Contains x ∧
      (sumLo : ℝ) ≤ ∑ k : Fin n, x k ∧
        (∑ k : Fin n, x k) ≤ (sumHi : ℝ) := by
  rintro ⟨x, hbox, hsumLo, hsumHi⟩
  have hboxsum := box_sum_bounds hbox
  rcases hconflict with h | h
  · have : (b.highSum : ℝ) < (sumLo : ℝ) := by exact_mod_cast h
    linarith [hboxsum.2]
  · have : (sumHi : ℝ) < (b.lowSum : ℝ) := by exact_mod_cast h
    linarith [hboxsum.1]

/-- If the simultaneous tightening reverses one closed coordinate interval,
the original box-and-slab feasible set is empty. -/
theorem noFeasible_of_tightenBox_reversed {n : ℕ} (b : GapAngleBox n)
    (sumLo sumHi : ℚ) (i : Fin n)
    (hrev : (tightenBox b sumLo sumHi).hi i <
      (tightenBox b sumLo sumHi).lo i) :
    ¬ ∃ x : Fin n → ℝ, b.Contains x ∧
      (sumLo : ℝ) ≤ ∑ k : Fin n, x k ∧
        (∑ k : Fin n, x k) ≤ (sumHi : ℝ) := by
  rintro ⟨x, hbox, hsumLo, hsumHi⟩
  have htight := tightenBox_sound b sumLo sumHi hbox hsumLo hsumHi
  have hrev' : ((tightenBox b sumLo sumHi).hi i : ℝ) <
      ((tightenBox b sumLo sumHi).lo i : ℝ) := by exact_mod_cast hrev
  exact (not_lt_of_ge ((htight i).1.trans (htight i).2)) hrev'

/-- Rejection by one exact pass certifies that the original feasible set was
empty. -/
theorem tightenOnce_none_empty {n : ℕ} {b : GapAngleBox n} {sumLo sumHi : ℚ}
    (hstep : tightenOnce? b sumLo sumHi = none) :
    ¬ ∃ x : Fin n → ℝ, b.Contains x ∧
      (sumLo : ℝ) ≤ ∑ k : Fin n, x k ∧
        (∑ k : Fin n, x k) ≤ (sumHi : ℝ) := by
  unfold tightenOnce? at hstep
  split at hstep
  · exact noFeasible_of_sumConflict b sumLo sumHi ‹_›
  · split at hstep
    · rcases ‹∃ i, (tightenBox b sumLo sumHi).hi i <
          (tightenBox b sumLo sumHi).lo i› with ⟨i, hi⟩
      exact noFeasible_of_tightenBox_reversed b sumLo sumHi i hi
    · contradiction

/-- A fixed number of exact closed-interval contraction passes.  The caller
chooses the finite pass budget (the residual worker uses at most 30). -/
def tightenExact? {n : ℕ} (sumLo sumHi : ℚ) :
    Nat → GapAngleBox n → Option (GapAngleBox n)
  | 0, b => some b
  | fuel + 1, b =>
      match tightenOnce? b sumLo sumHi with
      | none => none
      | some b' => tightenExact? sumLo sumHi fuel b'

/-- Every successful finite iteration contains all original feasible points. -/
theorem tightenExact_sound {n : ℕ} (sumLo sumHi : ℚ) (fuel : Nat)
    {b tight : GapAngleBox n} (hiter : tightenExact? sumLo sumHi fuel b = some tight)
    {x : Fin n → ℝ} (hbox : b.Contains x)
    (hsumLo : (sumLo : ℝ) ≤ ∑ k : Fin n, x k)
    (hsumHi : (∑ k : Fin n, x k) ≤ (sumHi : ℝ)) : tight.Contains x := by
  induction fuel generalizing b tight x with
  | zero =>
      simp only [tightenExact?] at hiter
      cases hiter
      exact hbox
  | succ fuel ih =>
      cases hstep : tightenOnce? b sumLo sumHi with
      | none => simp [tightenExact?, hstep] at hiter
      | some middle =>
          have hrec : tightenExact? sumLo sumHi fuel middle = some tight := by
            simpa [tightenExact?, hstep] using hiter
          have hmid := tightenOnce_sound hstep hbox hsumLo hsumHi
          exact ih (b := middle) (tight := tight) (x := x) hrec hmid hsumLo hsumHi

/-- Rejection in any pass proves the original feasible set empty. -/
theorem tightenExact_none_empty {n : ℕ} (sumLo sumHi : ℚ) (fuel : Nat)
    {b : GapAngleBox n} (hiter : tightenExact? sumLo sumHi fuel b = none) :
    ¬ ∃ x : Fin n → ℝ, b.Contains x ∧
      (sumLo : ℝ) ≤ ∑ k : Fin n, x k ∧
        (∑ k : Fin n, x k) ≤ (sumHi : ℝ) := by
  induction fuel generalizing b with
  | zero => simp [tightenExact?] at hiter
  | succ fuel ih =>
      cases hstep : tightenOnce? b sumLo sumHi with
      | none =>
          have hnone : tightenOnce? b sumLo sumHi = none := hstep
          exact tightenOnce_none_empty hnone
      | some middle =>
          have hrec : tightenExact? sumLo sumHi fuel middle = none := by
            simpa [tightenExact?, hstep] using hiter
          intro hfeasible
          rcases hfeasible with ⟨x, hbox, hsumLo, hsumHi⟩
          apply (ih (b := middle) hrec) ⟨x,
            tightenOnce_sound hstep hbox hsumLo hsumHi, hsumLo, hsumHi⟩

/-- A sum contradiction in the final tightened closed box also proves the
original feasible set empty. -/
theorem tightened_sum_conflict_empty {n : ℕ} (sumLo sumHi : ℚ) (fuel : Nat)
    {b tight : GapAngleBox n} (hiter : tightenExact? sumLo sumHi fuel b = some tight)
    (hconflict : tight.highSum < sumLo ∨ sumHi < tight.lowSum) :
    ¬ ∃ x : Fin n → ℝ, b.Contains x ∧
      (sumLo : ℝ) ≤ ∑ k : Fin n, x k ∧
        (∑ k : Fin n, x k) ≤ (sumHi : ℝ) := by
  rintro ⟨x, hbox, hsumLo, hsumHi⟩
  have htight := tightenExact_sound sumLo sumHi fuel hiter hbox hsumLo hsumHi
  have hsum := box_sum_bounds htight
  rcases hconflict with h | h
  · have h' : (tight.highSum : ℝ) < (sumLo : ℝ) := by exact_mod_cast h
    linarith [hsum.2]
  · have h' : (sumHi : ℝ) < (tight.lowSum : ℝ) := by exact_mod_cast h
    linarith [hsum.1]


end GapAngleBox
end DiskCovering.Exact.Interval
