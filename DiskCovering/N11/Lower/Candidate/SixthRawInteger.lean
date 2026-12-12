module

public import DiskCovering.N11.Lower.Candidate.SixthSchema
public import DiskCovering.N11.Lower.Candidate.RawDifferenceRuntime

@[expose] public section

/-!
Integer common-denominator binding for the actual c=1/6 proposal.

The original data scale q and squared-radius numerator t give D=6*t*q^4.
Quadratic raw terms have numerator 4*t*q*sum_e w_e*d_ei*d_ej;
quartic terms have numerator sum_e w_e*d_ei*d_ej*d_ek*d_el.
Rod coefficients have denominator q^2. This is exact algebra and introduces
no extra rounding or coefficient enclosure.

This module contains the exact common-denominator semantic adapter and the
executable one-pass raw/rod summaries used by the actual binding gate.
-/

namespace DiskCovering.N11.Lower.Candidate.CandidateSixthRawInteger11

open scoped BigOperators
open DiskCovering.N11.Lower.Candidate.CandidateSemantics11 DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11

set_option maxRecDepth 32768


/-! ## One-pass raw aggregation

Both summaries below use fixed-size integer arrays and indexed updates over
an explicit Cartesian enumeration of the finite raw domain. Thus each
`rawNumerator` and each `(edge,pair)` `rodPairNumerator` is accumulated once;
the pointwise specification theorems prove that the resulting totals equal
the exact grouped sums in the original checker. The raw numerator remains
the common-denominator form derived from `CandidateResponse11.actual`, and
the raw/rod maps and denominators are read from the same certificate.
-/

def anchors11 : List Anchor := List.finRange 9

def anchorPairs11 : List (Anchor × Anchor) := anchors11 ×ˢ anchors11

def rawRows11 : List Raw :=
  anchorPairs11.map Sum.inl ++ (anchorPairs11 ×ˢ anchorPairs11).map Sum.inr

def rodRows11 : List ((Anchor × Anchor) × Edge) :=
  anchorPairs11 ×ˢ List.finRange 45

def edgeRows11 : List Edge := List.finRange 45

private theorem anchorPairs11_nodup : anchorPairs11.Nodup := by
  exact (List.nodup_finRange 9).product (List.nodup_finRange 9)

private theorem rawRows11_nodup : rawRows11.Nodup := by
  unfold rawRows11
  apply List.Nodup.append
  · exact anchorPairs11_nodup.map (by intro a b h; cases h; rfl)
  · exact (anchorPairs11_nodup.product anchorPairs11_nodup).map
      (by intro a b h; cases h; rfl)
  · refine List.disjoint_left.2 ?_
    intro a ha hb
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨p, hp, rfl⟩
    rcases hb with ⟨q, hq, hab⟩
    cases hab

private theorem rawRows11_toFinset : rawRows11.toFinset = Finset.univ := by
  ext r
  cases r with
  | inl p =>
      rcases p with ⟨i, j⟩
      simp [rawRows11, anchorPairs11, anchors11]
  | inr p =>
      rcases p with ⟨p, q⟩
      rcases p with ⟨i, j⟩
      rcases q with ⟨k, l⟩
      simp [rawRows11, anchorPairs11, anchors11,
        List.mem_product, List.mem_finRange]

private theorem rodRows11_nodup : rodRows11.Nodup := by
  exact anchorPairs11_nodup.product (List.nodup_finRange 45)

private theorem rodRows11_toFinset :
    rodRows11.toFinset = Finset.univ := by
  ext x
  rcases x with ⟨⟨i, j⟩, e⟩
  simp [rodRows11, anchorPairs11, anchors11]

private theorem rawMapLookup_eq_rawMode (cert : Certificate) (r : Raw) :
    cert.rawMap.get (rawIndex r) = rawMode cert r := rfl

/-- Count raw rows assigned to one mode by their raw-map entry. This diagnostic
fold performs only map lookups and mode comparisons; it never evaluates a row
numerator. -/
def rawModeRowCountFromMap (rawMap : Vector Mode 6642) (m : Mode) : Nat :=
  rawRows11.foldl (fun total r =>
    if rawMap.get (rawIndex r) = m then total + 1 else total) 0

/-! The response differences are independent of the raw row and reused across
all 6,642 raw terms. Keep the table as a compact indexed vector; the theorem
below is its exact semantic bridge back to `integerDifference`. -/
@[noinline] def integerDifferenceTable11 : Vector (Vector ℤ 9) 45 :=
  DiskCovering.N11.Lower.Candidate.CandidateRawDifferenceRuntime11.table

theorem integerDifferenceTable11_get (e : Edge) (i : Anchor) :
    (integerDifferenceTable11.get e).get i = integerDifference e i := by
  exact DiskCovering.N11.Lower.Candidate.CandidateRawDifferenceRuntime11.table_get e i

-- The evaluator uses the prebuilt table; proofs rewrite through the projection
-- theorem instead of expanding its 45×9 entries at each use.
attribute [irreducible] integerDifferenceTable11

def rawNumeratorEdgeTerm (weights : Edge → ℤ) (r : Raw) (e : Edge) : ℤ :=
  match r with
  | Sum.inl p => weights e * (integerDifferenceTable11.get e).get p.1 *
      (integerDifferenceTable11.get e).get p.2
  | Sum.inr p => weights e * (integerDifferenceTable11.get e).get p.1.1 *
      (integerDifferenceTable11.get e).get p.1.2 *
      (integerDifferenceTable11.get e).get p.2.1 *
      (integerDifferenceTable11.get e).get p.2.2

def rawNumeratorFast (weights : Edge → ℤ) (edgeRows : List Edge)
    (r : Raw) : ℤ :=
  match r with
  | Sum.inl _ => 4*DiskCovering.N11.Lower.Candidate.CandidateWitness11.target*DiskCovering.N11.Lower.Candidate.CandidateResponse11.q *
      edgeRows.foldl (fun total e => total + rawNumeratorEdgeTerm weights r e) 0
  | Sum.inr _ =>
      edgeRows.foldl (fun total e => total + rawNumeratorEdgeTerm weights r e) 0

private theorem listFoldlAdd_eq_sum {α : Type} (xs : List α) (f : α → ℤ)
    (initial : ℤ) :
    xs.foldl (fun total e => total + f e) initial =
      initial + (xs.map f).sum := by
  induction xs generalizing initial with
  | nil => simp
  | cons e xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      ring

private theorem edgeRows11_fold_eq_sum (f : Edge → ℤ) :
    edgeRows11.foldl (fun total e => total + f e) 0 = ∑ e : Edge, f e := by
  calc
    edgeRows11.foldl (fun total e => total + f e) 0 =
        (edgeRows11.map f).sum := by
        simpa using listFoldlAdd_eq_sum edgeRows11 f 0
    _ = ∑ e : Edge, f e := by
        change ((List.finRange 45).map f).sum =
          ∑ e ∈ Finset.univ, f e
        rw [← List.toFinset_finRange]
        rw [← List.sum_toFinset f (List.nodup_finRange 45)]

private theorem rawNumeratorFast_actual (r : Raw) :
    rawNumeratorFast DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual.weights edgeRows11 r =
      rawNumerator r := by
  cases r with
  | inl p =>
      simp only [rawNumeratorFast, rawNumeratorEdgeTerm,
        integerDifferenceTable11_get, rawNumerator]
      rw [edgeRows11_fold_eq_sum]
  | inr p =>
      simp only [rawNumeratorFast, rawNumeratorEdgeTerm,
        integerDifferenceTable11_get, rawNumerator]
      rw [edgeRows11_fold_eq_sum]

/-! ## Focused raw-mode sum

For a one-mode feasibility probe, first inspect the actual certificate map and
evaluate the expensive numerator only on rows assigned to the requested mode.
The theorem below still identifies the result with the original full grouped
sum, so this evaluator is an optimization of the same exact proposition.
-/

/-- This sum only needs the map, so callers can avoid unrelated certificate fields. -/
def rawModeNumeratorSumFromMap (rawMap : Vector Mode 6642) (m : Mode) : ℤ :=
  rawRows11.foldl (fun total r => total +
    if rawMap.get (rawIndex r) = m then
      rawNumeratorFast DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual.weights edgeRows11 r
    else 0) 0

/-- Sum just the raw numerators selected by the actual raw-map entry. -/
def rawModeNumeratorSum (cert : Certificate) (m : Mode) : ℤ :=
  rawModeNumeratorSumFromMap cert.rawMap m

/-- Exact bridge from the filtered row fold to the original grouped sum. -/
theorem rawModeNumeratorSum_spec (cert : Certificate) (m : Mode) :
    rawModeNumeratorSum cert m =
      ∑ r : Raw, if rawMode cert r = m then rawNumerator r else 0 := by
  calc
    rawModeNumeratorSum cert m =
        (rawRows11.map fun r =>
          if rawMode cert r = m then
            rawNumeratorFast DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual.weights edgeRows11 r
          else 0).sum := by
        unfold rawModeNumeratorSum rawModeNumeratorSumFromMap
        rw [listFoldlAdd_eq_sum]
        simp only [rawMapLookup_eq_rawMode, zero_add]
        rfl
    _ = ∑ r : Raw,
        if rawMode cert r = m then
          rawNumeratorFast DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual.weights edgeRows11 r
        else 0 := by
        rw [← rawRows11_toFinset, ← List.sum_toFinset _ rawRows11_nodup]
    _ = ∑ r : Raw, if rawMode cert r = m then rawNumerator r else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        by_cases h : rawMode cert r = m
        · simp [h, rawNumeratorFast_actual]
        · simp [h]

def addRawTotal (rawMap : Vector Mode 6642) (weights : Edge → ℤ)
    (edgeRows : List Edge) (acc : Array ℤ) (r : Raw) : Array ℤ :=
  let m := rawMap.get (rawIndex r)
  acc.set! m.val (acc[m.val]! + rawNumeratorFast weights edgeRows r)

/-- All 6,642 raw rows are accumulated once, keyed by the actual certificate
mode. -/
def rawTotalSummary (cert : Certificate) : Array ℤ := Id.run do
  let rawMap := cert.rawMap
  let weights := DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual.weights
  let edgeRows := edgeRows11
  let mut totals : Array ℤ := Array.replicate 703 0
  for r in rawRows11 do
    totals := addRawTotal rawMap weights edgeRows totals r
  return totals

private theorem addRawTotal_size (rawMap : Vector Mode 6642) (weights : Edge → ℤ)
    (edgeRows : List Edge) (acc : Array ℤ) (r : Raw) :
    (addRawTotal rawMap weights edgeRows acc r).size = acc.size := by
  change (acc.set! (rawMap.get (rawIndex r)).val
    (acc[(rawMap.get (rawIndex r)).val]! +
      rawNumeratorFast weights edgeRows r)).size = acc.size
  rw [Array.size_set!]

private theorem addRawTotal_get (rawMap : Vector Mode 6642) (weights : Edge → ℤ)
    (edgeRows : List Edge) (acc : Array ℤ) (r : Raw) (m : Mode)
    (hacc : acc.size = 703) :
    (addRawTotal rawMap weights edgeRows acc r)[m.val]! =
      acc[m.val]! + if rawMap.get (rawIndex r) = m then
        rawNumeratorFast weights edgeRows r else 0 := by
  change (acc.set! (rawMap.get (rawIndex r)).val
    (acc[(rawMap.get (rawIndex r)).val]! +
      rawNumeratorFast weights edgeRows r))[m.val]! =
      acc[m.val]! + if rawMap.get (rawIndex r) = m then
        rawNumeratorFast weights edgeRows r else 0
  by_cases h : rawMap.get (rawIndex r) = m
  · subst m
    have hi : (rawMap.get (rawIndex r)).val < acc.size := by
      simp [hacc]
    rw [Array.getElem!_set!_self acc (rawMap.get (rawIndex r)).val _ hi]
    simp
  · have hval : (rawMap.get (rawIndex r)).val ≠ m.val :=
      fun hval => h (Fin.ext hval)
    rw [Array.getElem!_set!_ne acc (rawMap.get (rawIndex r)).val m.val _ hval]
    simp [h]

private theorem rawFold_apply_spec (rawMap : Vector Mode 6642)
    (weights : Edge → ℤ) (edgeRows : List Edge) (xs : List Raw)
    (acc : Array ℤ) (m : Mode) (hacc : acc.size = 703) :
    (xs.foldl (addRawTotal rawMap weights edgeRows) acc)[m.val]! =
      acc[m.val]! + (xs.map fun r =>
        if rawMap.get (rawIndex r) = m then
          rawNumeratorFast weights edgeRows r else 0).sum := by
  revert acc hacc
  induction xs with
  | nil =>
      intro acc hacc
      simp
  | cons r xs ih =>
      intro acc hacc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hacc' : (addRawTotal rawMap weights edgeRows acc r).size = 703 := by
        rw [addRawTotal_size rawMap weights edgeRows acc r]
        exact hacc
      rw [ih (addRawTotal rawMap weights edgeRows acc r) hacc']
      rw [addRawTotal_get rawMap weights edgeRows acc r m hacc]
      ring

private theorem rawTotalSummary_eq_fold (cert : Certificate) :
    rawTotalSummary cert =
      rawRows11.foldl (addRawTotal cert.rawMap DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual.weights edgeRows11)
        (Array.replicate 703 (0 : ℤ)) := by
  simp [rawTotalSummary]

/-- Pointwise equality with the original 6,642-term grouped integer sum. -/
theorem rawTotalSummary_spec (cert : Certificate) (m : Mode) :
    (rawTotalSummary cert)[m.val]! =
      ∑ r : Raw, if rawMode cert r = m then rawNumerator r else 0 := by
  calc
    (rawTotalSummary cert)[m.val]! =
        (rawRows11.map fun r => if rawMode cert r = m then
          rawNumeratorFast DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual.weights edgeRows11 r else 0).sum := by
        rw [rawTotalSummary_eq_fold]
        rw [rawFold_apply_spec cert.rawMap DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual.weights edgeRows11 rawRows11
          (Array.replicate 703 (0 : ℤ)) m (by simp)]
        simp [m.isLt, rawMapLookup_eq_rawMode]
        rfl
    _ = ∑ r : Raw, if rawMode cert r = m then
        rawNumeratorFast DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual.weights edgeRows11 r else 0 := by
        rw [← rawRows11_toFinset, ← List.sum_toFinset _ rawRows11_nodup]
    _ = ∑ r : Raw, if rawMode cert r = m then rawNumerator r else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        by_cases h : rawMode cert r = m
        · simp [h, rawNumeratorFast_actual]
        · simp [h]

private theorem rodPairMapLookup_eq_rodPairMode (cert : Certificate)
    (p : Anchor × Anchor) :
    cert.rodPairMap.get (pairIndex p) = rodPairMode cert p := rfl

def rodPairNumeratorRuntime (e : Edge) (p : Anchor × Anchor) : ℤ :=
  DiskCovering.N11.Lower.Candidate.CandidateRawDifferenceRuntime11.difference e p.1 *
    DiskCovering.N11.Lower.Candidate.CandidateRawDifferenceRuntime11.difference e p.2

private theorem rodPairNumeratorRuntime_binding (e : Edge) (p : Anchor × Anchor) :
    rodPairNumeratorRuntime e p = rodPairNumerator e p := by
  simp only [rodPairNumeratorRuntime, DiskCovering.N11.Lower.Candidate.CandidateRawDifferenceRuntime11.difference_binding,
    rodPairNumerator]

def addRodTotal (rodPairMap : Vector RodMode 81)
    (acc : Array (Array ℤ)) (x : (Anchor × Anchor) × Edge) :
    Array (Array ℤ) :=
  let m := rodPairMap.get (pairIndex x.1)
  let e := x.2
  let row := acc[m.val]!
  acc.set! m.val (row.set! e.val (row[e.val]! + rodPairNumeratorRuntime e x.1))

/-- All 81 raw pairs at all 45 edges are accumulated once, keyed by the
actual rod-pair mode and edge. -/
def rodTotalSummary (cert : Certificate) : Array (Array ℤ) := Id.run do
  let rodPairMap := cert.rodPairMap
  let mut totals : Array (Array ℤ) :=
    Array.replicate 37 (Array.replicate 45 (0 : ℤ))
  for x in rodRows11 do
    totals := addRodTotal rodPairMap totals x
  return totals

private theorem addRodTotal_invariants (rodPairMap : Vector RodMode 81)
    (acc : Array (Array ℤ)) (x : (Anchor × Anchor) × Edge)
    (houter : acc.size = 37)
    (hinner : ∀ m : RodMode, (acc[m.val]!).size = 45) :
    (addRodTotal rodPairMap acc x).size = 37 ∧
      ∀ m : RodMode, ((addRodTotal rodPairMap acc x)[m.val]!).size = 45 := by
  simp only [addRodTotal, rodPairNumeratorRuntime_binding]
  let mode := rodPairMap.get (pairIndex x.1)
  let row := acc[mode.val]!
  constructor
  · change (acc.set! mode.val
      (row.set! x.2.val (row[x.2.val]! + rodPairNumerator x.2 x.1))).size = 37
    rw [Array.size_set!]
    exact houter
  · intro m
    change ((acc.set! mode.val
      (row.set! x.2.val (row[x.2.val]! + rodPairNumerator x.2 x.1)))[m.val]!).size = 45
    by_cases hm : mode = m
    · subst m
      have hmode : mode.val < acc.size := by
        simp [houter]
      rw [Array.getElem!_set!_self acc mode.val _ hmode]
      rw [Array.size_set!]
      exact hinner mode
    · have hval : mode.val ≠ m.val :=
        fun hval => hm (Fin.ext hval)
      rw [Array.getElem!_set!_ne acc mode.val m.val _ hval]
      exact hinner m

private theorem addRodTotal_get (rodPairMap : Vector RodMode 81)
    (acc : Array (Array ℤ)) (x : (Anchor × Anchor) × Edge)
    (m : RodMode) (e : Edge) (houter : acc.size = 37)
    (hinner : ∀ k : RodMode, (acc[k.val]!).size = 45) :
    ((addRodTotal rodPairMap acc x)[m.val]!)[e.val]! =
      (acc[m.val]!)[e.val]! +
        if (rodPairMap.get (pairIndex x.1), x.2) = (m, e) then
          rodPairNumerator x.2 x.1 else 0 := by
  simp only [addRodTotal, rodPairNumeratorRuntime_binding]
  let mode := rodPairMap.get (pairIndex x.1)
  let row := acc[mode.val]!
  change ((acc.set! mode.val
      (row.set! x.2.val (row[x.2.val]! + rodPairNumerator x.2 x.1)))[m.val]!)[e.val]! =
    (acc[m.val]!)[e.val]! +
      if (mode, x.2) = (m, e) then rodPairNumerator x.2 x.1 else 0
  by_cases hm : mode = m
  · subst m
    have hmode : mode.val < acc.size := by
      simp [mode, houter]
    rw [Array.getElem!_set!_self acc mode.val _ hmode]
    by_cases he : x.2 = e
    · subst e
      have hedge : x.2.val < row.size := by
        rw [hinner mode]
        exact x.2.isLt
      rw [Array.getElem!_set!_self row x.2.val _ hedge]
      simp [mode, row]
    · have heval : x.2.val ≠ e.val := fun heval => he (Fin.ext heval)
      rw [Array.getElem!_set!_ne row x.2.val e.val _ heval]
      simp [mode, row, he]
  · have hmodeVal : mode.val ≠ m.val := fun hmodeVal => hm (Fin.ext hmodeVal)
    rw [Array.getElem!_set!_ne acc mode.val m.val _ hmodeVal]
    simp [mode, hm]

private theorem rodFold_apply_spec (rodPairMap : Vector RodMode 81)
    (xs : List ((Anchor × Anchor) × Edge))
    (acc : Array (Array ℤ)) (m : RodMode) (e : Edge)
    (houter : acc.size = 37)
    (hinner : ∀ k : RodMode, (acc[k.val]!).size = 45) :
    ((xs.foldl (addRodTotal rodPairMap) acc)[m.val]!)[e.val]! =
      (acc[m.val]!)[e.val]! + (xs.map fun x =>
        if (rodPairMap.get (pairIndex x.1), x.2) = (m, e) then
          rodPairNumerator x.2 x.1 else 0).sum := by
  revert acc houter hinner
  induction xs with
  | nil =>
      intro acc houter hinner
      simp
  | cons x xs ih =>
      intro acc houter hinner
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      obtain ⟨houter', hinner'⟩ :=
        addRodTotal_invariants rodPairMap acc x houter hinner
      rw [ih (addRodTotal rodPairMap acc x) houter' hinner']
      rw [addRodTotal_get rodPairMap acc x m e houter hinner]
      ring

private theorem rodTotalSummary_eq_fold (cert : Certificate) :
    rodTotalSummary cert =
      rodRows11.foldl (addRodTotal cert.rodPairMap)
        (Array.replicate 37 (Array.replicate 45 (0 : ℤ))) := by
  simp [rodTotalSummary]

/-- Pointwise equality with the original grouped rod integer sum. -/
theorem rodTotalSummary_spec (cert : Certificate) (m : RodMode) (e : Edge) :
    ((rodTotalSummary cert)[m.val]!)[e.val]! =
      ∑ p : Anchor × Anchor,
        if rodPairMode cert p = m then rodPairNumerator e p else 0 := by
  calc
    ((rodTotalSummary cert)[m.val]!)[e.val]! =
      (rodRows11.map fun x =>
        if (cert.rodPairMap.get (pairIndex x.1), x.2) = (m, e) then
          rodPairNumerator x.2 x.1 else 0).sum := by
        rw [rodTotalSummary_eq_fold]
        have houter :
            (Array.replicate 37 (Array.replicate 45 (0 : ℤ))).size = 37 := by
          simp
        have hinner : ∀ k : RodMode,
            ((Array.replicate 37 (Array.replicate 45 (0 : ℤ)))[k.val]!).size = 45 := by
          intro k
          simp [k.isLt]
        rw [rodFold_apply_spec cert.rodPairMap rodRows11
          (Array.replicate 37 (Array.replicate 45 (0 : ℤ))) m e houter hinner]
        simp [m.isLt, e.isLt]
    _ = ∑ x : (Anchor × Anchor) × Edge,
        if (cert.rodPairMap.get (pairIndex x.1), x.2) = (m, e) then
          rodPairNumerator x.2 x.1 else 0 := by
        rw [← rodRows11_toFinset, ← List.sum_toFinset _ rodRows11_nodup]
    _ = ∑ p : Anchor × Anchor, ∑ e' : Edge,
        if cert.rodPairMap.get (pairIndex p) = m ∧ e' = e then
          rodPairNumerator e' p else 0 := by
        simp only [Fintype.sum_prod_type, Prod.mk.injEq]
    _ = ∑ p : Anchor × Anchor,
        if rodPairMode cert p = m then rodPairNumerator e p else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [rodPairMapLookup_eq_rodPairMode]
        by_cases h : rodPairMode cert p = m
        · simp [h]
        · simp [h]

/-- Same raw-frequency checks as `checkRawBindingInt`, with each coefficient
family replaced by a precomputed summary. `rawTotalSummary_spec` and
`rodTotalSummary_spec` prove that both summaries equal their exact original
grouped integer sums. -/
def checkRawBindingSummary (cert : Certificate) : Bool :=
  let totals := rawTotalSummary cert
  let rodTotals := rodTotalSummary cert
  decide (∀ r : Raw,
    frequency cert (rawMode cert r) =
      Energy.Harmonic.HarmonicFourier.canonical (Energy.Harmonic.HarmonicFourier.rawFrequency r)) &&
  decide (∀ m : Mode,
    cert.coefficient.get m * (rawDenominator : ℚ) =
      ((totals[m.val]!) : ℚ)) &&
  decide (∀ p : Anchor × Anchor,
    frequency cert (cert.rodMode.get (rodPairMode cert p)) =
      Energy.Harmonic.HarmonicFourier.canonical (Energy.Harmonic.HarmonicFourier.pairFrequency p.1 p.2)) &&
  decide (∀ m : RodMode, ∀ e : Edge,
    (cert.rodCoefficient.get m).get e * (rodDenominator : ℚ) =
      (((rodTotals[m.val]!)[e.val]!) : ℚ))

/-- The summary checker has exactly the original integer-check semantics. -/
theorem checkRawBindingSummary_eq_checkRawBindingInt (cert : Certificate) :
    checkRawBindingSummary cert = checkRawBindingInt cert := by
  simp only [checkRawBindingSummary, checkRawBindingInt,
    rawTotalSummary_spec, rodTotalSummary_spec]

noncomputable section

theorem q_ne_zero : (DiskCovering.N11.Lower.Candidate.CandidateResponse11.q : ℚ) ≠ 0 := by
  exact_mod_cast ne_of_gt DiskCovering.N11.Lower.Candidate.CandidateResponse11.q_pos

theorem q_integer_ne_zero : DiskCovering.N11.Lower.Candidate.CandidateResponse11.q ≠ 0 := by
  exact ne_of_gt DiskCovering.N11.Lower.Candidate.CandidateResponse11.q_pos

theorem target_ne_zero : (DiskCovering.N11.Lower.Candidate.CandidateWitness11.target : ℚ) ≠ 0 := by
  norm_num [DiskCovering.N11.Lower.Candidate.CandidateWitness11.target]

theorem rawDenominator_ne_zero : (rawDenominator : ℚ) ≠ 0 := by
  simp only [rawDenominator, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  exact mul_ne_zero (mul_ne_zero (by norm_num) target_ne_zero) (pow_ne_zero _ q_ne_zero)

theorem rodDenominator_ne_zero : (rodDenominator : ℚ) ≠ 0 := by
  simp only [rodDenominator, Int.cast_pow]
  exact pow_ne_zero _ q_ne_zero

theorem integerResponse_binding (v : Node) (j : Anchor) :
    (integerResponse v j : ℚ)/(DiskCovering.N11.Lower.Candidate.CandidateResponse11.q : ℚ) =
      rationalResponse DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual v j := by
  refine Fin.addCases (m := 9) (n := 20) (fun i => ?_) (fun i => ?_) v
  · by_cases hij : i = j
    · simp [integerResponse, rationalResponse, hij, q_integer_ne_zero]
    · simp [integerResponse, rationalResponse, hij]
  · simp [integerResponse, rationalResponse]

theorem integerDifference_binding (e : Edge) (i : Anchor) :
    (integerDifference e i : ℚ)/(DiskCovering.N11.Lower.Candidate.CandidateResponse11.q : ℚ) =
      proposalDifference e i := by
  unfold integerDifference proposalDifference
  rw [Int.cast_sub, sub_div, integerResponse_binding, integerResponse_binding]

/-- All terms use one fixed denominator. The proof is uniform in the
finite raw index and never unfolds the 45 actual weights into a giant
real-valued calculation. -/
theorem rawCoefficient_scaled (r : Raw) :
    (rawDenominator : ℚ)*rawCoefficient r = (rawNumerator r : ℚ) := by
  cases r with
  | inl p =>
      simp only [rawCoefficient, rawNumerator, rawDenominator,
        proposalWeights, ← integerDifference_binding,
        Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_ofNat]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      field_simp [q_ne_zero, target_ne_zero]
      ring
  | inr p =>
      simp only [rawCoefficient, rawNumerator, rawDenominator,
        proposalWeights, proposalSquaredRadius, ← integerDifference_binding,
        Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_ofNat]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      have hq : (DiskCovering.N11.Lower.Candidate.CandidateResponse11.q : ℚ) ≠ 0 := q_ne_zero
      have ht : (DiskCovering.N11.Lower.Candidate.CandidateWitness11.target : ℚ) ≠ 0 := target_ne_zero
      field_simp [hq, ht]

theorem rodPairCoefficient_scaled (e : Edge) (p : Anchor × Anchor) :
    (rodDenominator : ℚ)*rodPairCoefficient e p = (rodPairNumerator e p : ℚ) := by
  simp only [rodPairCoefficient, rodPairNumerator, rodDenominator,
    ← integerDifference_binding, Int.cast_mul, Int.cast_pow]
  have hq : (DiskCovering.N11.Lower.Candidate.CandidateResponse11.q : ℚ) ≠ 0 := q_ne_zero
  field_simp [hq]

theorem checkRawBindingInt_sound (cert : Certificate)
    (hc : checkRawBindingInt cert = true) : checkRawBinding cert = true := by
  have hf :
      (∀ r : Raw, frequency cert (rawMode cert r) =
        Energy.Harmonic.HarmonicFourier.canonical (Energy.Harmonic.HarmonicFourier.rawFrequency r)) ∧
      (∀ m : Mode, cert.coefficient.get m*(rawDenominator : ℚ) =
        ((∑ r : Raw, if rawMode cert r = m then rawNumerator r else 0 : ℤ) : ℚ)) ∧
      (∀ p : Anchor × Anchor, frequency cert (cert.rodMode.get (rodPairMode cert p)) =
        Energy.Harmonic.HarmonicFourier.canonical (Energy.Harmonic.HarmonicFourier.pairFrequency p.1 p.2)) ∧
      (∀ m : RodMode, ∀ e : Edge,
        (cert.rodCoefficient.get m).get e*(rodDenominator : ℚ) =
          ((∑ p : Anchor × Anchor,
            if rodPairMode cert p = m then rodPairNumerator e p else 0 : ℤ) : ℚ)) := by
    simpa only [checkRawBindingInt, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hc
  have hC (m : Mode) : cert.coefficient.get m =
      ∑ r : Raw, if rawMode cert r = m then rawCoefficient r else 0 := by
    apply mul_left_cancel₀ rawDenominator_ne_zero
    calc
      (rawDenominator : ℚ)*cert.coefficient.get m =
          ∑ r : Raw, ((if rawMode cert r = m then rawNumerator r else 0 : ℤ) : ℚ) := by
            rw [mul_comm]
            simpa only [Int.cast_sum] using hf.2.1 m
      _ = ∑ r : Raw, (rawDenominator : ℚ)*
          (if rawMode cert r = m then rawCoefficient r else 0) := by
            apply Finset.sum_congr rfl
            intro r _
            by_cases he : rawMode cert r = m
            · simp only [ite_eq_left he]
              exact (rawCoefficient_scaled r).symm
            · simp [he]
      _ = _ := by rw [Finset.mul_sum]
  have hA (m : RodMode) (e : Edge) : (cert.rodCoefficient.get m).get e =
      ∑ p : Anchor × Anchor, if rodPairMode cert p = m then rodPairCoefficient e p else 0 := by
    apply mul_left_cancel₀ rodDenominator_ne_zero
    calc
      (rodDenominator : ℚ)*(cert.rodCoefficient.get m).get e =
          ∑ p : Anchor × Anchor,
            ((if rodPairMode cert p = m then rodPairNumerator e p else 0 : ℤ) : ℚ) := by
              rw [mul_comm]
              simpa only [Int.cast_sum] using hf.2.2.2 m e
      _ = ∑ p : Anchor × Anchor, (rodDenominator : ℚ)*
          (if rodPairMode cert p = m then rodPairCoefficient e p else 0) := by
            apply Finset.sum_congr rfl
            intro p _
            by_cases he : rodPairMode cert p = m
            · simp only [ite_eq_left he]
              exact (rodPairCoefficient_scaled e p).symm
            · simp [he]
      _ = _ := by rw [Finset.mul_sum]
  simpa only [checkRawBinding, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using
    And.intro hf.1 (And.intro hC (And.intro hf.2.2.1 hA))


end
end DiskCovering.N11.Lower.Candidate.CandidateSixthRawInteger11
