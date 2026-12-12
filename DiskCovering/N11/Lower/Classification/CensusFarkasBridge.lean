module

public import DiskCovering.N11.Lower.Classification.CensusTransportGeometry
meta import DiskCovering.N11.Lower.Classification.CensusTransportGeometry
public import DiskCovering.N11.Lower.Residual.Semantics
meta import DiskCovering.N11.Lower.Residual.Semantics

@[expose] public section

namespace DiskCovering.N11.Lower.Classification.ProofTasks
open Root (denominator radius_in_interval radius_positive upper upperNumerator)
open Geometry.Basic (dot dot_le_length_mul length length_nonneg length_sq sqNorm vadd vsub)

open DiskCovering
open Root
open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101
open DiskCovering.N11.Lower.Classification.Frontier11 Frontier.Frontier11
open Residual.ResidualGeometry
open Residual.ResidualSemantics11
open scoped BigOperators

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

lemma graphEdge_or_reverse11 (s : CensusState11) {e : Edge}
    (he : e ∈ graphEdges s) :
    e ∈ completeEdges (rowCaseData11 s) ∨
      (e.2, e.1) ∈ completeEdges (rowCaseData11 s) := by
  simp [graphEdges] at he
  have h0 (a : ℕ) (ha : a < s.boundaryCount) :
      (a, s.boundaryCount + a) ∈ completeEdges (rowCaseData11 s) := by
    unfold rowCaseData11 Residual.ResidualGeometry.completeEdges
    apply List.mem_append.mpr
    left
    apply List.mem_flatMap.mpr
    exact ⟨a, List.mem_range.mpr ha, by simp⟩
  have h1 (a : ℕ) (ha : a < s.boundaryCount) :
      (a, s.boundaryCount + (a + 1) % s.boundaryCount) ∈
        completeEdges (rowCaseData11 s) := by
    unfold rowCaseData11 Residual.ResidualGeometry.completeEdges
    apply List.mem_append.mpr
    left
    apply List.mem_flatMap.mpr
    exact ⟨a, List.mem_range.mpr ha, by simp⟩
  have hf0 (f : Face) (k : ℕ) (hfk : (f, k) ∈ s.faces.zipIdx) :
      (2 * s.boundaryCount + s.interiorCount + k,
        s.boundaryCount + f.1) ∈ completeEdges (rowCaseData11 s) := by
    unfold rowCaseData11 Residual.ResidualGeometry.completeEdges
    apply List.mem_append.mpr
    right
    apply List.mem_flatMap.mpr
    exact ⟨(f, k), hfk, by simp⟩
  have hf1 (f : Face) (k : ℕ) (hfk : (f, k) ∈ s.faces.zipIdx) :
      (2 * s.boundaryCount + s.interiorCount + k,
        s.boundaryCount + f.2.1) ∈ completeEdges (rowCaseData11 s) := by
    unfold rowCaseData11 Residual.ResidualGeometry.completeEdges
    apply List.mem_append.mpr
    right
    apply List.mem_flatMap.mpr
    exact ⟨(f, k), hfk, by simp⟩
  have hf2 (f : Face) (k : ℕ) (hfk : (f, k) ∈ s.faces.zipIdx) :
      (2 * s.boundaryCount + s.interiorCount + k,
        s.boundaryCount + f.2.2) ∈ completeEdges (rowCaseData11 s) := by
    unfold rowCaseData11 Residual.ResidualGeometry.completeEdges
    apply List.mem_append.mpr
    right
    apply List.mem_flatMap.mpr
    exact ⟨(f, k), hfk, by simp⟩
  rcases he with ⟨a, ha, he⟩ | ⟨a, b, c, k, hmem, he⟩
  · rcases he with hEq | hEq | hEq | hEq
    · subst e
      left
      exact h0 a ha
    · subst e
      right
      exact h0 a ha
    · subst e
      left
      exact h1 a ha
    · subst e
      right
      exact h1 a ha
  · rcases he with hEq | hEq | hEq | hEq | hEq | hEq
    · subst e
      left
      exact hf0 (a, b, c) k hmem
    · subst e
      right
      exact hf0 (a, b, c) k hmem
    · subst e
      left
      exact hf1 (a, b, c) k hmem
    · subst e
      right
      exact hf1 (a, b, c) k hmem
    · subst e
      left
      exact hf2 (a, b, c) k hmem
    · subst e
      right
      exact hf2 (a, b, c) k hmem

lemma length_vadd_le11 (a b : Point) :
    length (vadd a b) ≤ length a + length b := by
  have ha := length_sq a
  have hb := length_sq b
  have hv := length_sq (vadd a b)
  have hdot := dot_le_length_mul a b
  have hna := length_nonneg a
  have hnb := length_nonneg b
  have hsq : length (vadd a b) ^ 2 ≤ (length a + length b) ^ 2 := by
    dsimp [vadd, sqNorm, dot] at hv ha hb hdot ⊢
    nlinarith
  nlinarith [length_nonneg (vadd a b)]

lemma length_vsub_swap11 (p q : Point) :
    length (vsub p q) = length (vsub q p) := by
  unfold length
  congr 1
  simp [vsub, sqNorm]
  ring

lemma vsub_vadd_chain11 (p q r : Point) :
    vsub p r = vadd (vsub p q) (vsub q r) := by
  ext <;> simp [vsub, vadd]

lemma graphWalk_length_le11 {ρ : ℝ} (s : CensusState11)
    (z : ℕ → Point)
    (hrod : ∀ e ∈ completeEdges (rowCaseData11 s),
      length (vsub (z e.1) (z e.2)) ≤ ρ) :
    ∀ {a b n}, GraphWalk s a b n →
      length (vsub (z a) (z b)) ≤ n * ρ := by
  intro start target len hw
  induction hw with
  | refl =>
      simp [vsub, length, sqNorm]
  | @snoc mid fin dist hpath hedge ih =>
      have hchain := vsub_vadd_chain11 (z start) (z mid) (z fin)
      have htri := length_vadd_le11 (vsub (z start) (z mid))
        (vsub (z mid) (z fin))
      rw [← hchain] at htri
      have hbc : length (vsub (z mid) (z fin)) ≤ ρ := by
        rcases graphEdge_or_reverse11 s hedge with hdirect | hreverse
        · exact hrod _ hdirect
        · rw [length_vsub_swap11]
          exact hrod _ hreverse
      calc
        length (vsub (z start) (z fin)) ≤
            length (vsub (z start) (z mid)) +
              length (vsub (z mid) (z fin)) := htri
        _ ≤ (dist : ℝ) * ρ + ρ := add_le_add ih hbc
        _ = ((dist : ℝ) + 1) * ρ := by ring
        _ = ((dist + 1 : ℕ) : ℝ) * ρ := by
          norm_num [Nat.cast_add, Nat.cast_one]

def segmentSumR11 {B : ℕ} (g : Fin B → ℝ) (i j : ℕ) : ℝ :=
  ∑ h : Fin B, if i ≤ h.val ∧ h.val < j then g h else 0

lemma segmentSumR11_transport {B C : ℕ} (hB : B = C)
    (g : Fin C → ℝ) (i j : ℕ) (_hi : i < B) (_hj : j < B) :
    segmentSumR11 (fun h : Fin B =>
      g ⟨h.val, by simpa [hB] using h.isLt⟩) i j =
      segmentSumR11 g i j := by
  cases hB
  rfl

lemma gapSegment_transport11 {B C : ℕ} (hB : B = C)
    (g : Fin C → ℝ) (i j : ℕ) :
    gapSegment (fun h : Fin B =>
      g ⟨h.val, by simpa [hB] using h.isLt⟩) i j =
      gapSegment g i j := by
  cases hB
  rfl

lemma fin_sum_transport11 {B C : ℕ} (hB : B = C)
    (g : Fin C → ℝ) :
    (∑ h : Fin B, g ⟨h.val, by simpa [hB] using h.isLt⟩) = ∑ h : Fin C, g h := by
  cases hB
  rfl

lemma gapSegment_eq_segmentSumR11_pre {B : ℕ} (g : Fin B → ℝ)
    {i j : ℕ} (hi : i < j) (hj : j < B)
    (hshort : 2 * (j - i) < B) :
    gapSegment g i j = segmentSumR11 g i j := by
  unfold gapSegment segmentSumR11
  apply Finset.sum_congr rfl
  intro h hh
  have hB' : h.val < B := h.isLt
  have hguard : ¬ (i ≥ j ∨ i ≥ B ∨ j ≥ B ∨ h.val ≥ B) := by omega
  have hbool : shortArcContains B i j h.val =
      decide (i ≤ h.val ∧ h.val < j) := by
    simp [shortArcContains, hguard, hshort]
  simp [hbool]

lemma gapSegment_eq_total_sub_segmentSumR11_pre {B : ℕ} (g : Fin B → ℝ)
    {i j : ℕ} (hi : i < j) (hj : j < B)
    (hnotshort : ¬ 2 * (j - i) < B) :
    gapSegment g i j =
      (∑ h : Fin B, g h) - segmentSumR11 g i j := by
  unfold gapSegment segmentSumR11
  have hpoint (h : Fin B) :
      (if shortArcContains B i j h.val then g h else 0) =
        g h - (if i ≤ h.val ∧ h.val < j then g h else 0) := by
    have hB : h.val < B := h.isLt
    have hiB : i < B := lt_trans hi hj
    have hguard : ¬ (i ≥ j ∨ i ≥ B ∨ j ≥ B ∨ h.val ≥ B) := by omega
    by_cases hs : i ≤ h.val ∧ h.val < j
    · have hc : ¬ (j ≤ h.val ∧ h.val < B ∨ h.val < i) := by omega
      have hbool : shortArcContains B i j h.val =
          decide ((j ≤ h.val ∧ h.val < B) ∨ h.val < i) := by
        simp [shortArcContains, hguard, hnotshort]
      simp [hbool, hs]
    · have hc : j ≤ h.val ∧ h.val < B ∨ h.val < i := by omega
      have hbool : shortArcContains B i j h.val =
          decide ((j ≤ h.val ∧ h.val < B) ∨ h.val < i) := by
        simp [shortArcContains, hguard, hnotshort]
      by_cases hlt : h.val < j
      · have hnoti : ¬ i ≤ h.val := by
          intro hih
          exact hs ⟨hih, hlt⟩
        simp [hbool, hlt, hnoti]
      · simp [hbool, hlt]
  calc
    (∑ h : Fin B, if shortArcContains B i j h.val then g h else 0) =
        ∑ h : Fin B, (g h - (if i ≤ h.val ∧ h.val < j then g h else 0)) := by
          apply Finset.sum_congr rfl
          intro h hh
          exact hpoint h
    _ = (∑ h : Fin B, g h) -
        ∑ h : Fin B, (if i ≤ h.val ∧ h.val < j then g h else 0) := by
          rw [Finset.sum_sub_distrib]

def shortArcFinset11 (B i j : ℕ) : Finset (Fin B) :=
  Finset.univ.filter (fun h => shortArcContains B i j h.val = true)

lemma shortArcFinset_card_le_four11 {B : ℕ}
    (hB : B = 9 ∨ B = 10) {i j : ℕ}
    (hi : i < j) (hj : j < B)
    (hneq : 2 * (j - i) ≠ B) :
    (shortArcFinset11 B i j).card ≤ 4 := by
  have hiB : i < B := lt_trans hi hj
  rcases hB with rfl | rfl
  · have hi' : i ≤ 8 := by omega
    have hj' : j ≤ 8 := by omega
    interval_cases i <;> interval_cases j <;> norm_num at hneq <;>
      native_decide
  · have hi' : i ≤ 9 := by omega
    have hj' : j ≤ 9 := by omega
    interval_cases i <;> interval_cases j <;> norm_num at hneq <;>
      native_decide

lemma gapSegment_bounds11 {B : ℕ} (g : Fin B → ℝ)
    (hB : B = 9 ∨ B = 10)
    (hgap : ∀ h, 0 ≤ g h ∧ g h ≤ (Candidate.CandidateInput.gapCap : ℝ))
    {i j : ℕ} (hi : i < j) (hj : j < B)
    (hneq : 2 * (j - i) ≠ B) :
    0 ≤ gapSegment g i j ∧ gapSegment g i j < Real.pi := by
  let S := shortArcFinset11 B i j
  have hrewrite : gapSegment g i j = ∑ h ∈ S, g h := by
    dsimp [S]
    unfold gapSegment
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro h hh
    by_cases hs : shortArcContains B i j h.val = true
    · simp
    · have hs' : shortArcContains B i j h.val = false :=
        Bool.eq_false_of_not_eq_true hs
      simp
  have hcard : S.card ≤ 4 := by
    dsimp [S]
    exact shortArcFinset_card_le_four11 hB hi hj hneq
  have hnonneg : 0 ≤ ∑ h ∈ S, g h := by
    exact Finset.sum_nonneg (fun h hh => (hgap h).1)
  have hupper : (∑ h ∈ S, g h) ≤ (4 : ℝ) * Candidate.CandidateInput.gapCap := by
    calc
      (∑ h ∈ S, g h) ≤ ∑ h ∈ S, (Candidate.CandidateInput.gapCap : ℝ) :=
        Finset.sum_le_sum (fun h hh => (hgap h).2)
      _ = (S.card : ℝ) * Candidate.CandidateInput.gapCap := by
        rw [Finset.sum_const]
        simp [nsmul_eq_mul]
      _ ≤ (4 : ℝ) * Candidate.CandidateInput.gapCap := by
        have hc : (S.card : ℝ) ≤ 4 := by exact_mod_cast hcard
        have hcap0 : (0 : ℝ) ≤ Candidate.CandidateInput.gapCap := by
          norm_num [Candidate.CandidateInput.gapCap]
        exact mul_le_mul_of_nonneg_right hc hcap0
  rw [hrewrite]
  constructor
  · exact hnonneg
  · norm_num [Candidate.CandidateInput.gapCap] at hupper ⊢
    nlinarith [Real.pi_gt_d20]

lemma realization_pair_gapSegment11 (c : CaseData)
    (θ : Residual.ResidualGeometry.Angle) (z : ℕ → Point) (ρ : ℝ)
    (hB : c.boundaryCount ≤ 10)
    (hshape : checkShape c = true)
    (hreal : Residual.ResidualGeometry.Realization c θ z ρ)
    (i j : Fin c.boundaryCount) (hij : i.val < j.val) :
    sqDist (z i.val) (z j.val) =
      2 * (1 - Real.cos (gapSegment (gapVector c θ hB) i.val j.val)) := by
  let g := gapVector c θ hB
  have hdist := realization_pair_distance c θ z ρ hB hreal i j hij
  have hsegEq : segmentSumR11 g i.val j.val =
      Exact.Interval.GapAngleBox.segmentSumR g i.val j.val := by
    rfl
  rw [← hsegEq] at hdist
  by_cases hshort : 2 * (j.val - i.val) < c.boundaryCount
  · have hgap := gapSegment_eq_segmentSumR11_pre g hij j.isLt hshort
    rw [hgap]
    exact hdist
  · have hsum := gapCoord_sum c θ hB hshape hreal.2.1
    have hsumG : (∑ h : Fin c.boundaryCount, g h) = 2 * Real.pi := by
      change (∑ h : Fin c.boundaryCount, gapCoord c θ hB h) = 2 * Real.pi
      exact hsum
    have hcomp := gapSegment_eq_total_sub_segmentSumR11_pre g hij j.isLt hshort
    have hangle : gapSegment g i.val j.val =
        2 * Real.pi - segmentSumR11 g i.val j.val := by
      rw [hcomp, hsumG]
    have hcos : Real.cos (segmentSumR11 g i.val j.val) =
        Real.cos (gapSegment g i.val j.val) := by
      rw [hangle, Real.cos_two_pi_sub]
    rw [hcos] at hdist
    exact hdist

def upperQ11 : ℚ := (upperNumerator : ℚ) / (denominator : ℚ)

lemma upperQ11_cast : (upperQ11 : ℝ) = upper := by
  norm_num [upperQ11, upper]

lemma farkas_cosine_numeric11 {d : ℕ} (hd : d = 2 ∨ d = 4) :
    (Exact.Interval.RationalTrig.cosRadianBounds (alphaQ d)).2 <
      1 - ((d : ℚ)^2 / 2) * upperQ11^2 := by
  rcases hd with rfl | rfl <;> native_decide

lemma gapSegment_lt_alpha11 {s : CensusState11}
    {θ : Residual.ResidualGeometry.Angle} {z : ℕ → Point} {ρ : ℝ}
    {d : ℕ} (hshape : checkShape (rowCaseData11 s) = true)
    (hB : s.boundaryCount = 9 ∨ s.boundaryCount = 10)
    (hρupper : ρ ≤ upper)
    (hreal : Residual.ResidualGeometry.Realization (rowCaseData11 s) θ z ρ)
    (i j : Fin s.boundaryCount) (hij : i.val < j.val)
    (hneq : 2 * (j.val - i.val) ≠ s.boundaryCount)
    (hd : d = 2 ∨ d = 4)
    (hpath : GraphWalk s i.val j.val d) :
    gapSegment (gapVector (rowCaseData11 s) θ (by
      have hs := hshape
      simp only [checkShape, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact hs.1.1.2.1)) i.val j.val <
      (alphaQ d : ℝ) := by
  let hBle : (rowCaseData11 s).boundaryCount ≤ 10 := by
    have hs := hshape
    simp only [checkShape, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.1.1.2.1
  let g := gapVector (rowCaseData11 s) θ hBle
  change gapSegment g i.val j.val < (alphaQ d : ℝ)
  have hgaps : ∀ h, 0 ≤ g h ∧ g h ≤ (Candidate.CandidateInput.gapCap : ℝ) := by
    intro h
    exact gapCoord_bounds (rowCaseData11 s) θ hBle hreal.2.1 h
  have hsegBounds := gapSegment_bounds11 g hB hgaps hij j.isLt hneq
  have hrod := hreal.2.2.2
  have hwalk := graphWalk_length_le11 s z hrod hpath
  have hwalk' : length (vsub (z i.val) (z j.val)) ≤
      (d : ℝ) * ρ := by simpa using hwalk
  have hsq : sqDist (z i.val) (z j.val) ≤
      (d : ℝ)^2 * ρ^2 := by
    have hlenSq := length_sq (vsub (z i.val) (z j.val))
    have hlenSq' : length (vsub (z i.val) (z j.val)) ^ 2 =
        sqDist (z i.val) (z j.val) := by
      simpa [vsub, sqNorm, sqDist] using hlenSq
    have hlenNonneg := length_nonneg (vsub (z i.val) (z j.val))
    have hρ0 := hreal.1
    have hdρ : 0 ≤ (d : ℝ) * ρ := mul_nonneg (by positivity) hρ0
    nlinarith [hlenSq']
  have hdist := realization_pair_gapSegment11 (rowCaseData11 s) θ z ρ
    hBle hshape hreal i j hij
  rw [hdist] at hsq
  change 2 * (1 - Real.cos (gapSegment g i.val j.val)) ≤
      (d : ℝ)^2 * ρ^2 at hsq
  have hcosSeg : 1 - ((d : ℝ)^2 / 2) * ρ^2 ≤
      Real.cos (gapSegment g i.val j.val) := by
    nlinarith
  have hupper0 : 0 ≤ upper := radius_positive.le.trans radius_in_interval.2
  have hρ0 : 0 ≤ ρ := hreal.1
  have hsqρ : ρ^2 ≤ upper^2 :=
    (sq_le_sq₀ hρ0 hupper0).2 hρupper
  have hcosSeg' : 1 - ((d : ℝ)^2 / 2) * upper^2 ≤
      Real.cos (gapSegment g i.val j.val) := by
    have hd0 : 0 ≤ (d : ℝ)^2 / 2 := by positivity
    nlinarith
  have hnum := farkas_cosine_numeric11 hd
  have hnumR : ((Exact.Interval.RationalTrig.cosRadianBounds (alphaQ d)).2 : ℝ) <
      1 - ((d : ℝ)^2 / 2) * upper^2 := by
    have hnum' :
        ((Exact.Interval.RationalTrig.cosRadianBounds (alphaQ d)).2 : ℝ) <
          (1 - ((d : ℚ)^2 / 2) * upperQ11^2 : ℚ) := by
      exact_mod_cast hnum
    norm_num [Rat.cast_sub, Rat.cast_mul, Rat.cast_pow] at hnum'
    rw [upperQ11_cast] at hnum'
    exact hnum'
  have harg : |alphaQ d| ≤ 7 := by
    rcases hd with rfl | rfl <;>
      norm_num [alphaQ, alphaNumerator, powAlphaDenom]
  have hcosAlpha :=
    (Exact.Interval.RationalTrig.cosRadian_enclosed (alphaQ d) harg).2
  have hcosStrict : Real.cos (alphaQ d) <
      Real.cos (gapSegment g i.val j.val) := by
    have hcosAlpha' : Real.cos (alphaQ d) ≤
        ((Exact.Interval.RationalTrig.cosRadianBounds (alphaQ d)).2 : ℝ) := hcosAlpha
    exact lt_of_le_of_lt hcosAlpha' (lt_of_lt_of_le hnumR hcosSeg')
  have halpha0 : 0 ≤ (alphaQ d : ℝ) := by
    rcases hd with rfl | rfl <;>
      norm_num [alphaQ, alphaNumerator, powAlphaDenom]
  have halphaPi : (alphaQ d : ℝ) ≤ Real.pi := by
    have hpi := Real.pi_gt_d20
    rcases hd with rfl | rfl <;>
      norm_num [alphaQ, alphaNumerator, powAlphaDenom] at * <;> linarith
  by_contra hnot
  have hle : (alphaQ d : ℝ) ≤ gapSegment g i.val j.val :=
    le_of_not_gt hnot
  have hcosle := Real.cos_le_cos_of_nonneg_of_le_pi halpha0
    hsegBounds.2.le hle
  exact (not_lt_of_ge hcosle) hcosStrict

lemma segmentSumR11_eq_gapAngleBox {B : ℕ} (g : Fin B → ℝ) (i j : ℕ) :
    segmentSumR11 g i j =
      Exact.Interval.GapAngleBox.segmentSumR g i j := by
  rfl

theorem rows92_caseShape11 :
    actualCensus11.rows92.toList.all
      (fun s => checkShape (rowCaseData11 s)) = true := by
  native_decide

theorem rows101_caseShape11 :
    actualCensus11.rows101.toList.all
      (fun s => checkShape (rowCaseData11 s)) = true := by
  native_decide

theorem row92_caseShape_of_get11 (row : CensusState11) (i : ℕ)
    (hrow : actualCensus11.rows92[i]? = some row) :
    checkShape (rowCaseData11 row) = true := by
  have hmemArr : row ∈ actualCensus11.rows92 := Array.mem_of_getElem? hrow
  have hmemList : row ∈ actualCensus11.rows92.toList :=
    Array.mem_toList_iff.mpr hmemArr
  exact (List.all_eq_true.mp rows92_caseShape11) row hmemList

theorem row101_caseShape_of_get11 (row : CensusState11) (i : ℕ)
    (hrow : actualCensus11.rows101[i]? = some row) :
    checkShape (rowCaseData11 row) = true := by
  have hmemArr : row ∈ actualCensus11.rows101 := Array.mem_of_getElem? hrow
  have hmemList : row ∈ actualCensus11.rows101.toList :=
    Array.mem_toList_iff.mpr hmemArr
  exact (List.all_eq_true.mp rows101_caseShape11) row hmemList

lemma segmentSumR_bounds11 {B : ℕ} (g : Fin B → ℝ)
    (hB : B = 9 ∨ B = 10)
    (hgap : ∀ h, 0 ≤ g h ∧ g h ≤ (Candidate.CandidateInput.gapCap : ℝ))
    {i j : ℕ} (_hi : i < j) (hj : j < B)
    (hshort : 2 * (j - i) < B) :
    0 ≤ segmentSumR11 g i j ∧ segmentSumR11 g i j < Real.pi := by
  have hnonneg : 0 ≤ segmentSumR11 g i j := by
    unfold segmentSumR11
    apply Finset.sum_nonneg
    intro h hh
    split_ifs
    · exact (hgap h).1
    · norm_num
  have hsum_le : segmentSumR11 g i j ≤
      ∑ h : Fin B, if i ≤ h.val ∧ h.val < j then
        (Candidate.CandidateInput.gapCap : ℝ) else 0 := by
    unfold segmentSumR11
    apply Finset.sum_le_sum
    intro h hh
    split_ifs
    · exact (hgap h).2
    · norm_num
  have hcap_sum :
      (∑ h : Fin B, if i ≤ h.val ∧ h.val < j then
        (Candidate.CandidateInput.gapCap : ℝ) else 0) =
        ((j - i : ℕ) : ℝ) * (Candidate.CandidateInput.gapCap : ℝ) := by
    let f : ℕ → ℝ := fun n =>
      if i ≤ n ∧ n < j then (Candidate.CandidateInput.gapCap : ℝ) else 0
    calc
      (∑ h : Fin B, if i ≤ h.val ∧ h.val < j then
          (Candidate.CandidateInput.gapCap : ℝ) else 0) =
          ∑ n ∈ Finset.range B, f n := by
            simpa [f] using Fin.sum_univ_eq_sum_range f B
      _ = ∑ n ∈ (Finset.range B).filter (fun n => i ≤ n ∧ n < j),
          (Candidate.CandidateInput.gapCap : ℝ) := by
            rw [Finset.sum_filter]
      _ = ∑ n ∈ Finset.Ico i j, (Candidate.CandidateInput.gapCap : ℝ) := by
            have hset : (Finset.range B).filter (fun n => i ≤ n ∧ n < j) =
                Finset.Ico i j := by
              ext n
              simp
              omega
            rw [hset]
      _ = ((j - i : ℕ) : ℝ) * (Candidate.CandidateInput.gapCap : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico]
            simp [nsmul_eq_mul]
  have hcount : j - i ≤ 4 := by
    rcases hB with rfl | rfl <;> omega
  have hupper : segmentSumR11 g i j ≤
      (4 : ℝ) * (Candidate.CandidateInput.gapCap : ℝ) := by
    rw [hcap_sum] at hsum_le
    have hcount' : ((j - i : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hcount
    have hcap0 : (0 : ℝ) ≤ Candidate.CandidateInput.gapCap := by
      norm_num [Candidate.CandidateInput.gapCap]
    have hm := mul_le_mul_of_nonneg_right hcount' hcap0
    nlinarith
  constructor
  · exact hnonneg
  · norm_num [Candidate.CandidateInput.gapCap] at hupper ⊢
    nlinarith [Real.pi_gt_d20]

lemma segmentSumR_lt_alpha11 {s : CensusState11}
    {θ : Residual.ResidualGeometry.Angle} {z : ℕ → Point} {ρ : ℝ}
    {d : ℕ} (hshape : checkShape (rowCaseData11 s) = true)
    (hB : s.boundaryCount = 9 ∨ s.boundaryCount = 10)
    (hρupper : ρ ≤ upper)
    (hreal : Residual.ResidualGeometry.Realization (rowCaseData11 s) θ z ρ)
    (i j : Fin s.boundaryCount) (hij : i.val < j.val)
    (hd : d = 2 ∨ d = 4)
    (hshort : 2 * (j.val - i.val) < s.boundaryCount)
    (hpath : GraphWalk s i.val j.val d) :
    segmentSumR11 (gapVector (rowCaseData11 s) θ (by
      have hs := hshape
      simp only [checkShape, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact hs.1.1.2.1)) i.val j.val <
      (alphaQ d : ℝ) := by
  let hBle : (rowCaseData11 s).boundaryCount ≤ 10 := by
    have hs := hshape
    simp only [checkShape, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.1.1.2.1
  let g := gapVector (rowCaseData11 s) θ hBle
  change segmentSumR11 g i.val j.val < (alphaQ d : ℝ)
  have hgaps : ∀ h, 0 ≤ g h ∧ g h ≤ (Candidate.CandidateInput.gapCap : ℝ) := by
    intro h
    exact gapCoord_bounds (rowCaseData11 s) θ hBle hreal.2.1 h
  have hsegBounds := segmentSumR_bounds11 g hB hgaps hij j.isLt hshort
  have hrod := hreal.2.2.2
  have hwalk := graphWalk_length_le11 s z hrod hpath
  have hwalk' : length (vsub (z i.val) (z j.val)) ≤
      (d : ℝ) * ρ := by
    simpa using hwalk
  have hsq : sqDist (z i.val) (z j.val) ≤
      (d : ℝ)^2 * ρ^2 := by
    have hlenSq := length_sq (vsub (z i.val) (z j.val))
    have hlenSq' : length (vsub (z i.val) (z j.val)) ^ 2 =
        sqDist (z i.val) (z j.val) := by
      simpa [vsub, sqNorm, sqDist] using hlenSq
    have hlenNonneg := length_nonneg (vsub (z i.val) (z j.val))
    have hρ0 := hreal.1
    have hdρ : 0 ≤ (d : ℝ) * ρ := mul_nonneg (by positivity) hρ0
    nlinarith [hlenSq']
  have hdist := realization_pair_distance (rowCaseData11 s) θ z ρ hBle hreal i j hij
  have hsegEq : segmentSumR11 g i.val j.val =
      Exact.Interval.GapAngleBox.segmentSumR g i.val j.val := by
    exact segmentSumR11_eq_gapAngleBox g i.val j.val
  rw [← hsegEq] at hdist
  have hcosSeg : 1 - ((d : ℝ)^2 / 2) * ρ^2 ≤
      Real.cos (segmentSumR11 g i.val j.val) := by
    rw [hdist] at hsq
    nlinarith
  have hupper0 : 0 ≤ upper := radius_positive.le.trans radius_in_interval.2
  have hρ0 : 0 ≤ ρ := hreal.1
  have hsqρ : ρ^2 ≤ upper^2 :=
    (sq_le_sq₀ hρ0 hupper0).2 hρupper
  have hcosSeg' : 1 - ((d : ℝ)^2 / 2) * upper^2 ≤
      Real.cos (segmentSumR11 g i.val j.val) := by
    have hd0 : 0 ≤ (d : ℝ)^2 / 2 := by positivity
    nlinarith
  have hnum := farkas_cosine_numeric11 hd
  have hnumR : ((Exact.Interval.RationalTrig.cosRadianBounds (alphaQ d)).2 : ℝ) <
      1 - ((d : ℝ)^2 / 2) * upper^2 := by
    have hnum' :
        ((Exact.Interval.RationalTrig.cosRadianBounds (alphaQ d)).2 : ℝ) <
          (1 - ((d : ℚ)^2 / 2) * upperQ11^2 : ℚ) := by
      exact_mod_cast hnum
    norm_num [Rat.cast_sub, Rat.cast_mul, Rat.cast_pow] at hnum'
    rw [upperQ11_cast] at hnum'
    exact hnum'
  have harg : |alphaQ d| ≤ 7 := by
    rcases hd with rfl | rfl <;>
      norm_num [alphaQ, alphaNumerator, powAlphaDenom]
  have hcosAlpha :=
    (Exact.Interval.RationalTrig.cosRadian_enclosed (alphaQ d) harg).2
  have hcosStrict : Real.cos (alphaQ d) <
      Real.cos (segmentSumR11 g i.val j.val) := by
    have hcosAlpha' : Real.cos (alphaQ d) ≤
        ((Exact.Interval.RationalTrig.cosRadianBounds (alphaQ d)).2 : ℝ) := hcosAlpha
    exact lt_of_le_of_lt hcosAlpha' (lt_of_lt_of_le hnumR hcosSeg')
  have halpha0 : 0 ≤ (alphaQ d : ℝ) := by
    rcases hd with rfl | rfl <;>
      norm_num [alphaQ, alphaNumerator, powAlphaDenom]
  have halphaPi : (alphaQ d : ℝ) ≤ Real.pi := by
    have hpi := Real.pi_gt_d20
    rcases hd with rfl | rfl <;>
      norm_num [alphaQ, alphaNumerator, powAlphaDenom] at * <;> linarith
  by_contra hnot
  have hle : (alphaQ d : ℝ) ≤ segmentSumR11 g i.val j.val :=
    le_of_not_gt hnot
  have hcosle := Real.cos_le_cos_of_nonneg_of_le_pi halpha0
    hsegBounds.2.le hle
  exact (not_lt_of_ge hcosle) hcosStrict

def activeDistanceBound11 (r : FarkasRow11) : Bool :=
  (List.range r.boundaryCount).all (fun i =>
    (List.range r.boundaryCount).all (fun j =>
      decide (activePair r i j = false ∨
        distanceAt r i j = 2 ∨ distanceAt r i j = 4)))

def farkasRowsActiveDistanceBound11 (rows : Array FarkasRow11) : Bool :=
  rows.toList.all activeDistanceBound11

def activeSpec11 (r : FarkasRow11) : Bool :=
  (List.range 100).all (fun i =>
    (List.range 100).all (fun j =>
      decide (activePair r i j = false ∨
        (distanceAt r i j = 2 ∨ distanceAt r i j = 4))))

def farkasRowsActiveSpec11 (rows : Array FarkasRow11) : Bool :=
  rows.toList.all activeSpec11

theorem farkas92_activeSpec11 :
    farkasRowsActiveSpec11 actualCensus11.farkas92 = true := by
  native_decide

theorem farkas101_activeSpec11 :
    farkasRowsActiveSpec11 actualCensus11.farkas101 = true := by
  native_decide

theorem farkas92_activeDistanceBound11 :
    farkasRowsActiveDistanceBound11 actualCensus11.farkas92 = true := by
  native_decide

theorem farkas101_activeDistanceBound11 :
    farkasRowsActiveDistanceBound11 actualCensus11.farkas101 = true := by
  native_decide

lemma find_mem_of_some11 {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {a : α}, xs.find? p = some a → a ∈ xs := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
      intro a h
      simp only [List.find?_cons] at h
      split at h
      · simp_all
      · exact List.mem_cons_of_mem x (ih h)

lemma activeDistanceBound_of_mem11
    (rows : Array FarkasRow11)
    (hall : rows.toList.all activeDistanceBound11)
    {r : FarkasRow11} (hmem : r ∈ rows.toList) :
    ∀ (i j : Fin r.boundaryCount), activePair r i.val j.val = true →
      distanceAt r i.val j.val = 2 ∨ distanceAt r i.val j.val = 4 := by
  have hr := (List.all_eq_true.mp hall) r hmem
  unfold activeDistanceBound11 at hr
  intro i j hactive
  have ha := of_decide_eq_true hactive
  have hi := (List.all_eq_true.mp hr) i.val (List.mem_range.mpr i.isLt)
  have hij := (List.all_eq_true.mp hi) j.val (List.mem_range.mpr j.isLt)
  have hout := of_decide_eq_true hij
  simp [hactive] at hout
  exact hout

theorem lookupFarkas92_activeDistance11
    (key : Array ℕ) (r : FarkasRow11)
    (hlookup : lookupFarkasByDistance actualCensus11.farkas92 key = some r) :
    ∀ (i j : Fin r.boundaryCount), activePair r i.val j.val = true →
      distanceAt r i.val j.val = 2 ∨ distanceAt r i.val j.val = 4 := by
  have hmem : r ∈ actualCensus11.farkas92.toList := by
    apply find_mem_of_some11 (fun f => f.distances == key)
    simpa [lookupFarkasByDistance] using hlookup
  exact activeDistanceBound_of_mem11 actualCensus11.farkas92
    farkas92_activeDistanceBound11 hmem

theorem lookupFarkas101_activeDistance11
    (key : Array ℕ) (r : FarkasRow11)
    (hlookup : lookupFarkasByDistance actualCensus11.farkas101 key = some r) :
    ∀ (i j : Fin r.boundaryCount), activePair r i.val j.val = true →
      distanceAt r i.val j.val = 2 ∨ distanceAt r i.val j.val = 4 := by
  have hmem : r ∈ actualCensus11.farkas101.toList := by
    apply find_mem_of_some11 (fun f => f.distances == key)
    simpa [lookupFarkasByDistance] using hlookup
  exact activeDistanceBound_of_mem11 actualCensus11.farkas101
    farkas101_activeDistanceBound11 hmem

lemma activePair_fin_of_bounds11 (r : FarkasRow11) {i j : ℕ}
    (hi : i < r.boundaryCount) (hj : j < r.boundaryCount) :
    ∃ (ii jj : Fin r.boundaryCount), ii.val = i ∧ jj.val = j := by
  exact ⟨⟨i, hi⟩, ⟨j, hj⟩, rfl, rfl⟩

lemma activeSpec_of_dimensions11 (r : FarkasRow11)
    (hdim : checkFarkasDimensions r = true) {i j : ℕ}
    (ha : activePair r i j = true)
    (hspec : activeSpec11 r = true) :
    distanceAt r i j = 2 ∨ distanceAt r i j = 4 := by
  simp only [checkFarkasDimensions, Bool.and_eq_true, decide_eq_true_eq] at hdim
  have hBdim : r.boundaryCount = 9 ∨ r.boundaryCount = 10 := hdim.1.1.1.1
  have hsize : r.distances.size = r.boundaryCount * r.boundaryCount := hdim.1.1.1.2
  have hBle100 : r.boundaryCount ≤ 100 := by
    rcases hBdim with h9 | h10 <;> omega
  have hBsq100 : r.boundaryCount * r.boundaryCount ≤ 100 := by
    rcases hBdim with h9 | h10
    · simp [h9]
    · simp [h10]
  have ha' := of_decide_eq_true ha
  have hi100 : i < 100 := by
    by_contra hnot
    have hi' : 100 ≤ i := Nat.le_of_not_gt hnot
    have hidx : r.boundaryCount * r.boundaryCount ≤
        i * r.boundaryCount + j := by
      have h1 : r.boundaryCount * r.boundaryCount ≤
          r.boundaryCount * 100 :=
        Nat.mul_le_mul_left _ hBle100
      have h2 : r.boundaryCount * 100 ≤ i * r.boundaryCount := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_right r.boundaryCount hi'
      exact le_trans h1 (le_trans h2 (Nat.le_add_right _ _))
    have hidx' : r.distances.size ≤ i * r.boundaryCount + j := by
      simpa [hsize] using hidx
    have hnone : r.distances[i * r.boundaryCount + j]? = none := by
      simp [hidx']
    have hd999 : distanceAt r i j = 999 := by
      simp [distanceAt, hnone]
    omega
  have hj100 : j < 100 := by
    by_contra hnot
    have hj' : 100 ≤ j := Nat.le_of_not_gt hnot
    have hidx : r.boundaryCount * r.boundaryCount ≤
        i * r.boundaryCount + j := by
      exact le_trans hBsq100 (by omega)
    have hidx' : r.distances.size ≤ i * r.boundaryCount + j := by
      simpa [hsize] using hidx
    have hnone : r.distances[i * r.boundaryCount + j]? = none := by
      simp [hidx']
    have hd999 : distanceAt r i j = 999 := by
      simp [distanceAt, hnone]
    omega
  unfold activeSpec11 at hspec
  have hr := (List.all_eq_true.mp hspec) i (List.mem_range.mpr hi100)
  have hij := of_decide_eq_true ((List.all_eq_true.mp hr) j
    (List.mem_range.mpr hj100))
  simpa [ha] using hij

theorem farkasGapAssumptions_of_realization11
    {r : FarkasRow11} {s : CensusState11}
    {θ : Residual.ResidualGeometry.Angle} {z : ℕ → Point} {ρ : ℝ}
    (hB : r.boundaryCount = s.boundaryCount)
    (hshape : checkShape (rowCaseData11 s) = true)
    (hreal : Residual.ResidualGeometry.Realization (rowCaseData11 s) θ z ρ)
    (hρupper : ρ ≤ upper)
    (_hdim : checkFarkasDimensions r = true)
    (hdistance : distanceMatrixCheck s r = true)
    (hactive : ∀ i j, activePair r i j = true →
      distanceAt r i j = 2 ∨ distanceAt r i j = 4) :
    FarkasGapAssumptions r (fun h =>
      gapCoord (rowCaseData11 s) θ (by
        have hs := hshape
        simp only [checkShape, Bool.and_eq_true, decide_eq_true_eq] at hs
        exact hs.1.1.2.1) ⟨h.val, by simpa [rowCaseData11, hB] using h.isLt⟩) := by
  let hBle : (rowCaseData11 s).boundaryCount ≤ 10 := by
    have hs := hshape
    simp only [checkShape, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.1.1.2.1
  have hBrow : r.boundaryCount = (rowCaseData11 s).boundaryCount := by
    simpa [rowCaseData11] using hB
  let g : Fin r.boundaryCount → ℝ := fun h =>
    (gapVector (rowCaseData11 s) θ hBle)
      ⟨h.val, by simpa [rowCaseData11, hB] using h.isLt⟩
  have hordered := hreal.2.1
  have hgaps : ∀ h, 0 ≤ g h ∧ g h ≤ (Candidate.CandidateInput.gapCap : ℝ) := by
    intro h
    simpa [g, gapVector] using
      (gapCoord_bounds (rowCaseData11 s) θ hBle hordered ⟨h.val, by
        simpa [rowCaseData11, hB] using h.isLt⟩)
  have hsumS := gapCoord_sum (rowCaseData11 s) θ hBle hshape hordered
  have hsum : (∑ h : Fin r.boundaryCount, g h) = 2 * Real.pi := by
    calc
      _ = ∑ h : Fin (rowCaseData11 s).boundaryCount,
          (gapVector (rowCaseData11 s) θ hBle) h := by
            convert fin_sum_transport11 hBrow
              (gapVector (rowCaseData11 s) θ hBle) using 1
      _ = ∑ h : Fin (rowCaseData11 s).boundaryCount,
          gapCoord (rowCaseData11 s) θ hBle h := by rfl
      _ = 2 * Real.pi := hsumS
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact (hgaps h).1
  · exact hsum
  · intro i j ha
    change gapSegment g i j <
      (alphaNumerator (distanceAt r i j) : ℝ) / powAlphaDenom
    have hd := hactive i j ha
    have ha' := of_decide_eq_true ha
    have hout : (¬ i < r.boundaryCount ∨ ¬ j < r.boundaryCount) →
        gapSegment g i j <
          (alphaNumerator (distanceAt r i j) : ℝ) / powAlphaDenom := by
      intro hnot
      have hzero : gapSegment g i j = 0 := by
        unfold gapSegment
        apply Finset.sum_eq_zero
        intro h hh
        have hfalse : shortArcContains r.boundaryCount i j h.val = false := by
          rcases hnot with hi | hj
          · simp [shortArcContains, hi]
          · simp [shortArcContains, hj]
        simp [hfalse]
      have hpos : 0 <
          (alphaNumerator (distanceAt r i j) : ℝ) / powAlphaDenom := by
        rcases hd with hd | hd <;> simp [hd, alphaNumerator, powAlphaDenom]
      linarith
    by_cases hbound : i < r.boundaryCount ∧ j < r.boundaryCount
    · let hiActive : i < r.boundaryCount := hbound.1
      let hjActive : j < r.boundaryCount := hbound.2
      let ii : Fin r.boundaryCount := ⟨i, hiActive⟩
      let jj : Fin r.boundaryCount := ⟨j, hjActive⟩
      let iiS : Fin s.boundaryCount := ⟨i, by simpa [hB] using hiActive⟩
      let jjS : Fin s.boundaryCount := ⟨j, by simpa [hB] using hjActive⟩
      have hdist' := hdistance
      unfold distanceMatrixCheck at hdist'
      have hdi := (List.all_eq_true.mp hdist') i (List.mem_range.mpr hiActive)
      have hdij := (List.all_eq_true.mp hdi) j (List.mem_range.mpr hjActive)
      have hpath := (shortestWalkCheck_sound s r i j hdij).1
      by_cases hshort : 2 * (j - i) < r.boundaryCount
      · have hα := segmentSumR_lt_alpha11 (s := s) hshape
          (by
            have hs := hshape
            simp only [checkShape, Bool.and_eq_true, decide_eq_true_eq] at hs
            simp [rowCaseData11] at hs
            omega)
          hρupper hreal iiS jjS (by simpa [iiS, jjS] using (of_decide_eq_true ha).1)
          hd (by simpa [hB] using hshort) (by simpa [iiS, jjS] using hpath)
        have hsegTransport :
            segmentSumR11 g i j = segmentSumR11
              (gapVector (rowCaseData11 s) θ hBle) iiS.val jjS.val := by
          change segmentSumR11 (fun h : Fin r.boundaryCount =>
              (gapVector (rowCaseData11 s) θ hBle)
                ⟨h.val, by simpa [rowCaseData11, hB] using h.isLt⟩) i j = _
          convert segmentSumR11_transport hBrow
            (gapVector (rowCaseData11 s) θ hBle) i j hiActive hjActive using 1
        calc
          gapSegment g i j = segmentSumR11 g i j :=
          gapSegment_eq_segmentSumR11_pre g (by exact (of_decide_eq_true ha).1)
              hjActive hshort
          _ = segmentSumR11 (gapVector (rowCaseData11 s) θ hBle)
              iiS.val jjS.val := hsegTransport
          _ < (alphaNumerator (distanceAt r i j) : ℝ) / powAlphaDenom := by
            simpa [alphaQ, powAlphaDenom] using hα
      · have hα := gapSegment_lt_alpha11 (s := s) hshape
          (by
            have hs := hshape
            simp only [checkShape, Bool.and_eq_true, decide_eq_true_eq] at hs
            simp [rowCaseData11] at hs
            omega)
          hρupper hreal iiS jjS
          (by simpa [iiS, jjS] using (of_decide_eq_true ha).1)
          (by simpa [hB] using (of_decide_eq_true ha).2.1)
          hd (by simpa [iiS, jjS] using hpath)
        have hgapTransport :
            gapSegment g i j = gapSegment
              (gapVector (rowCaseData11 s) θ hBle) iiS.val jjS.val := by
          change gapSegment (fun h : Fin r.boundaryCount =>
              (gapVector (rowCaseData11 s) θ hBle)
                ⟨h.val, by simpa [rowCaseData11, hB] using h.isLt⟩) i j = _
          convert gapSegment_transport11 hBrow
            (gapVector (rowCaseData11 s) θ hBle) i j using 1
        rw [hgapTransport]
        simpa [alphaQ, powAlphaDenom] using hα
    · exact hout (not_and_or.mp hbound)

theorem lookupFarkas92_activeSpec11
    (key : Array ℕ) (r : FarkasRow11)
    (hdim : checkFarkasDimensions r = true)
    (hlookup : lookupFarkasByDistance actualCensus11.farkas92 key = some r) :
    ∀ i j, activePair r i j = true →
      distanceAt r i j = 2 ∨ distanceAt r i j = 4 := by
  have hmem : r ∈ actualCensus11.farkas92.toList := by
    apply find_mem_of_some11 (fun f => f.distances == key)
    simpa [lookupFarkasByDistance] using hlookup
  have hspec : activeSpec11 r = true :=
    (List.all_eq_true.mp farkas92_activeSpec11) r hmem
  intro i j ha
  exact activeSpec_of_dimensions11 r hdim ha hspec

theorem lookupFarkas101_activeSpec11
    (key : Array ℕ) (r : FarkasRow11)
    (hdim : checkFarkasDimensions r = true)
    (hlookup : lookupFarkasByDistance actualCensus11.farkas101 key = some r) :
    ∀ i j, activePair r i j = true →
      distanceAt r i j = 2 ∨ distanceAt r i j = 4 := by
  have hmem : r ∈ actualCensus11.farkas101.toList := by
    apply find_mem_of_some11 (fun f => f.distances == key)
    simpa [lookupFarkasByDistance] using hlookup
  have hspec : activeSpec11 r = true :=
    (List.all_eq_true.mp farkas101_activeSpec11) r hmem
  intro i j ha
  exact activeSpec_of_dimensions11 r hdim ha hspec

lemma gapSegment_eq_segmentSumR11 {B : ℕ} (g : Fin B → ℝ)
    {i j : ℕ} (hi : i < j) (hj : j < B)
    (hshort : 2 * (j - i) < B) :
    gapSegment g i j = segmentSumR11 g i j := by
  unfold gapSegment segmentSumR11
  apply Finset.sum_congr rfl
  intro h hh
  have hB : h.val < B := h.isLt
  have hiB : i < B := lt_trans hi hj
  have hguard : ¬ (i ≥ j ∨ i ≥ B ∨ j ≥ B ∨ h.val ≥ B) := by omega
  have hbool : shortArcContains B i j h.val =
      decide (i ≤ h.val ∧ h.val < j) := by
    simp [shortArcContains, hguard, hshort]
  simp [hbool]

lemma gapSegment_eq_total_sub_segmentSumR11 {B : ℕ} (g : Fin B → ℝ)
    {i j : ℕ} (hi : i < j) (hj : j < B)
    (hnotshort : ¬ 2 * (j - i) < B) :
    gapSegment g i j =
      (∑ h : Fin B, g h) - segmentSumR11 g i j := by
  unfold gapSegment segmentSumR11
  have hpoint (h : Fin B) :
      (if shortArcContains B i j h.val then g h else 0) =
        g h - (if i ≤ h.val ∧ h.val < j then g h else 0) := by
    have hB : h.val < B := h.isLt
    have hiB : i < B := lt_trans hi hj
    have hguard : ¬ (i ≥ j ∨ i ≥ B ∨ j ≥ B ∨ h.val ≥ B) := by omega
    by_cases hs : i ≤ h.val ∧ h.val < j
    · have hc : ¬ (j ≤ h.val ∧ h.val < B ∨ h.val < i) := by omega
      have hbool : shortArcContains B i j h.val =
          decide ((j ≤ h.val ∧ h.val < B) ∨ h.val < i) := by
        simp [shortArcContains, hguard, hnotshort]
      simp [hbool, hs]
    · have hc : j ≤ h.val ∧ h.val < B ∨ h.val < i := by omega
      have hbool : shortArcContains B i j h.val =
          decide ((j ≤ h.val ∧ h.val < B) ∨ h.val < i) := by
        simp [shortArcContains, hguard, hnotshort]
      by_cases hlt : h.val < j
      · have hnoti : ¬ i ≤ h.val := by
          intro hih
          exact hs ⟨hih, hlt⟩
        simp [hbool, hlt, hnoti]
      · simp [hbool, hlt]
  calc
    (∑ h : Fin B, if shortArcContains B i j h.val then g h else 0) =
        ∑ h : Fin B, (g h - (if i ≤ h.val ∧ h.val < j then g h else 0)) := by
          apply Finset.sum_congr rfl
          intro h hh
          exact hpoint h
    _ = (∑ h : Fin B, g h) -
        ∑ h : Fin B, (if i ≤ h.val ∧ h.val < j then g h else 0) := by
          rw [Finset.sum_sub_distrib]

end
end DiskCovering.N11.Lower.Classification.ProofTasks
