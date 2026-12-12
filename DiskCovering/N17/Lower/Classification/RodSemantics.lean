module

public import DiskCovering.N17.Lower.Classification.ArcBounds
meta import DiskCovering.N17.Lower.Classification.ArcBounds
public import DiskCovering.N17.Lower.Classification.DirectCertificate
meta import DiskCovering.N17.Lower.Classification.DirectCertificate
public import DiskCovering.Geometry.FiniteComplex.FiniteRodArc
meta import DiskCovering.Geometry.FiniteComplex.FiniteRodArc

@[expose] public section

/-! Continuous semantics of every checked negative-cycle exclusion.

The input supplies the actual sites, face witnesses, anchors and one
cyclic angle lift.  The proof inspects the certificate's own rod paths,
uses the original structural radius U, excludes each long chord branch
by the actual arc budget, and sums the resulting real inequalities.
No symmetry or optimization of the unknown configuration is assumed.
-/

namespace DiskCovering.N17.Lower.Classification.DirectCertificate
open Geometry.Basic (length length_vsub_swap vsub)

open Geometry.UnitDiskVoronoi
open Geometry.FiniteComplex.FiniteRodArc

noncomputable section

private theorem four_sine_check :
    Exact.Interval.RationalTrig.checkSinTurn (20370 / 200000) (5971492 / 10000000) 2 = true := by
  native_decide

private theorem six_sine_check :
    Exact.Interval.RationalTrig.checkSinTurn (35330 / 200000) (8956651 / 10000000) 2 = true := by
  native_decide

theorem four_sine_margin :
    4 * structuralUpper < 2 * Real.sin (Real.pi * (20370 / 100000)) := by
  have h := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ four_sine_check).1
  have he : 2 * Real.pi * ((20370 / 200000 : ℚ) : ℝ) =
      Real.pi * (20370 / 100000 : ℝ) := by norm_num; ring
  rw [he] at h
  norm_num [structuralUpper] at h ⊢
  linarith

theorem six_sine_margin :
    6 * structuralUpper < 2 * Real.sin (Real.pi * (35330 / 100000)) := by
  have h := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ six_sine_check).1
  have he : 2 * Real.pi * ((35330 / 200000 : ℚ) : ℝ) =
      Real.pi * (35330 / 100000 : ℝ) := by norm_num; ring
  rw [he] at h
  norm_num [structuralUpper] at h ⊢
  linarith

theorem four_rod_short_arc (ρ u v : ℝ) (hρ : ρ ≤ structuralUpper)
    (hδ0 : 0 ≤ v - u) (hδ1 : v - u ≤ 1)
    (hbranch : v - u < 1 - 20370 / 100000)
    (hrod : length (vsub (boundaryPoint u) (boundaryPoint v)) ≤ 4 * ρ) :
    v - u < 20370 / 100000 :=
  shortArc_of_rod_length 4 structuralUpper _ ρ u v (by norm_num) (by norm_num)
    hρ hδ0 hδ1 hbranch hrod four_sine_margin

theorem six_rod_short_arc (ρ u v : ℝ) (hρ : ρ ≤ structuralUpper)
    (hδ0 : 0 ≤ v - u) (hδ1 : v - u ≤ 1)
    (hbranch : v - u < 1 - 35330 / 100000)
    (hrod : length (vsub (boundaryPoint u) (boundaryPoint v)) ≤ 6 * ρ) :
    v - u < 35330 / 100000 :=
  shortArc_of_rod_length 6 structuralUpper _ ρ u v (by norm_num) (by norm_num)
    hρ hδ0 hδ1 hbranch hrod six_sine_margin

/-- One actual realization, with the same anchor/site/face numbering as
`rods faces`.  The angle lift is allowed any real origin. -/
structure LiftedRealization (faces : List Face) (ρ : ℝ) where
  node : ℕ → Point
  turn : ℕ → ℝ
  anchor : ∀ i < 12, node i = boundaryPoint (turn i)
  rod : ∀ e ∈ rods faces, length (vsub (node e.1) (node e.2)) ≤ ρ
  period : turn 12 = turn 0 + 1
  ordered : ∀ i j, i ≤ j → j ≤ 12 → turn i ≤ turn j
  arc_upper : ∀ i < 12, turn (i + 1) - turn i ≤ arcTurnCap

theorem sorted_rod_length (z : ℕ → Point) (a b : ℕ) :
    length (vsub (z (sortedEdge a b).1) (z (sortedEdge a b).2)) =
      length (vsub (z a) (z b)) := by
  by_cases hab : a ≤ b
  · simp [sortedEdge, min_eq_left hab, max_eq_right hab]
  · have hba : b ≤ a := by omega
    simp [sortedEdge, min_eq_right hba, max_eq_left hba, length_vsub_swap]

theorem checked_rod_endpoint_length {faces : List Face} {ρ : ℝ}
    (s : LiftedRealization faces ρ) (hρ0 : 0 ≤ ρ) (e : DifferenceEdge)
    (hcheck : rodPathCheck faces e = true) :
    length (vsub (s.node e.source) (s.node e.target)) ≤
      (if e.cap = 20370 then (4 : ℝ) else 6) * ρ := by
  have hs := hcheck
  simp only [rodPathCheck, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hfirst : e.path.head? = some e.source := by tauto
  have hlast : e.path.getLast? = some e.target := by tauto
  have hcount : e.path.length - 1 ≤ if e.cap = 20370 then 4 else 6 := by tauto
  have hsteps : (e.path.zip e.path.tail).all (fun st =>
      (rods faces).contains (sortedEdge st.1 st.2)) = true := by tauto
  have hdist := list_path_distance s.node ρ e.path e.source e.target hfirst hlast (by
    intro st hst
    have hmem : sortedEdge st.1 st.2 ∈ rods faces := by
      simpa only [List.contains_iff_mem] using (List.all_eq_true.mp hsteps) st hst
    have hrod := s.rod _ hmem
    rwa [sorted_rod_length] at hrod)
  have hcountR : ((e.path.length - 1 : ℕ) : ℝ) ≤
      if e.cap = 20370 then (4 : ℝ) else 6 := by
    by_cases hc : e.cap = 20370 <;> simp [hc] at hcount ⊢ <;> exact_mod_cast hcount
  exact hdist.trans (mul_le_mul_of_nonneg_right hcountR hρ0)

theorem LiftedRealization.cyclic_gap_nonneg {faces : List Face} {ρ : ℝ}
    (s : LiftedRealization faces ρ) (i : ℕ) (hi : i < 12) :
    0 ≤ s.turn ((i + 1) % 12) - s.turn i +
      (if (i + 1) % 12 = 0 then 1 else 0) := by
  by_cases h : i + 1 < 12
  · have hm : (i + 1) % 12 = i + 1 := Nat.mod_eq_of_lt h
    have hn : i + 1 ≠ 0 := by omega
    rw [hm]
    simp only [hn, ite_false, add_zero]
    exact sub_nonneg.mpr (s.ordered i (i + 1) (by omega) (by omega))
  · have he : i + 1 = 12 := by omega
    have hm : (i + 1) % 12 = 0 := by rw [he]
    rw [hm]
    simp only [ite_true]
    have hlast := s.ordered i 12 (by omega) (by omega)
    rw [s.period] at hlast
    linarith

theorem checked_rod_angle_bound {faces : List Face} {ρ : ℝ}
    (s : LiftedRealization faces ρ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ structuralUpper)
    (e : DifferenceEdge) (hsrc : e.source < 12) (htgt : e.target < 12)
    (hcheck : rodPathCheck faces e = true) :
    100000 * s.turn e.target - 100000 * s.turn e.source ≤ (e.weight : ℝ) := by
  have hs := hcheck
  simp only [rodPathCheck, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hcaps : e.cap = 20370 ∨ e.cap = 35330 := by tauto
  have hn : ((e.target + 12 - e.source) % 12) * 9650 < 100000 - e.cap := by tauto
  have hw : e.weight = (e.cap : ℤ) - if e.target < e.source then 100000 else 0 := by
    tauto
  let shift : ℝ := if e.target < e.source then 1 else 0
  let δ := s.turn e.target - s.turn e.source + shift
  have hδ0 : 0 ≤ δ := by
    dsimp [δ, shift]
    by_cases h : e.target < e.source
    · simp only [h, ite_true]
      have hlow := s.ordered 0 e.target (by omega) (by omega)
      have hhigh := s.ordered e.source 12 (by omega) (by omega)
      rw [s.period] at hhigh
      linarith
    · simp only [h, ite_false, add_zero]
      exact sub_nonneg.mpr (s.ordered e.source e.target (by omega) (by omega))
  have hδ1 : δ ≤ 1 := by
    dsimp [δ, shift]
    by_cases h : e.target < e.source
    · simp only [h, ite_true]
      have horder := s.ordered e.target e.source (by omega) (by omega)
      linarith
    · simp only [h, ite_false, add_zero]
      have hlow := s.ordered 0 e.source (by omega) (by omega)
      have hhigh := s.ordered e.target 12 (by omega) (by omega)
      rw [s.period] at hhigh
      linarith
  have hforward : δ ≤ (((e.target + 12 - e.source) % 12 : ℕ) : ℝ) * arcTurnCap := by
    simpa [δ, shift] using lift_forward_upper s.turn 12 arcTurnCap (by norm_num)
      s.period s.arc_upper e.source e.target hsrc htgt
  have hnodes := checked_rod_endpoint_length s hρ0 e hcheck
  rw [s.anchor e.source hsrc, s.anchor e.target htgt] at hnodes
  have hperiod : boundaryPoint (s.turn e.target + shift) = boundaryPoint (s.turn e.target) := by
    dsimp [shift]
    by_cases h : e.target < e.source <;> simp [h, boundaryPoint_period_one]
  have hchord : length (vsub (boundaryPoint (s.turn e.source))
      (boundaryPoint (s.turn e.target + shift))) ≤
      (if e.cap = 20370 then (4 : ℝ) else 6) * ρ := by
    rw [hperiod]
    exact hnodes
  have hgap : (s.turn e.target + shift) - s.turn e.source = δ := by dsimp [δ]; ring
  have hgap0 : 0 ≤ (s.turn e.target + shift) - s.turn e.source := by rw [hgap]; exact hδ0
  have hgap1 : (s.turn e.target + shift) - s.turn e.source ≤ 1 := by rw [hgap]; exact hδ1
  norm_num [arcTurnCap] at hforward
  rcases hcaps with hcap | hcap
  · have hn' := hn
    rw [hcap] at hn'
    norm_num at hn'
    have hnR : ((((e.target + 12 - e.source) % 12) * 9650 : ℕ) : ℝ) < 79630 := by
      exact_mod_cast hn'
    push_cast at hnR
    have hbranch : (s.turn e.target + shift) - s.turn e.source < 1 - 20370 / 100000 := by
      rw [hgap]
      nlinarith
    have hrod : length (vsub (boundaryPoint (s.turn e.source))
        (boundaryPoint (s.turn e.target + shift))) ≤ 4 * ρ := by simpa [hcap] using hchord
    have hshort := four_rod_short_arc ρ (s.turn e.source) (s.turn e.target + shift)
      hρ hgap0 hgap1 hbranch hrod
    rw [hgap] at hshort
    by_cases hwrap : e.target < e.source
    · simp [hwrap, hcap] at hw
      have hwR : (e.weight : ℝ) = 20370 - 100000 := by exact_mod_cast hw
      dsimp [δ, shift] at hshort
      simp [hwrap] at hshort
      nlinarith
    · simp [hwrap, hcap] at hw
      have hwR : (e.weight : ℝ) = 20370 := by exact_mod_cast hw
      dsimp [δ, shift] at hshort
      simp [hwrap] at hshort
      nlinarith
  · have hn' := hn
    rw [hcap] at hn'
    norm_num at hn'
    have hnR : ((((e.target + 12 - e.source) % 12) * 9650 : ℕ) : ℝ) < 64670 := by
      exact_mod_cast hn'
    push_cast at hnR
    have hbranch : (s.turn e.target + shift) - s.turn e.source < 1 - 35330 / 100000 := by
      rw [hgap]
      nlinarith
    have hrod : length (vsub (boundaryPoint (s.turn e.source))
        (boundaryPoint (s.turn e.target + shift))) ≤ 6 * ρ := by simpa [hcap] using hchord
    have hshort := six_rod_short_arc ρ (s.turn e.source) (s.turn e.target + shift)
      hρ hgap0 hgap1 hbranch hrod
    rw [hgap] at hshort
    by_cases hwrap : e.target < e.source
    · simp [hwrap, hcap] at hw
      have hwR : (e.weight : ℝ) = 35330 - 100000 := by exact_mod_cast hw
      dsimp [δ, shift] at hshort
      simp [hwrap] at hshort
      nlinarith
    · simp [hwrap, hcap] at hw
      have hwR : (e.weight : ℝ) = 35330 := by exact_mod_cast hw
      dsimp [δ, shift] at hshort
      simp [hwrap] at hshort
      nlinarith

theorem checked_edge_bound {faces : List Face} {ρ : ℝ}
    (s : LiftedRealization faces ρ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ structuralUpper)
    (e : DifferenceEdge) (hcheck : differenceEdgeCheck faces e = true) :
    100000 * s.turn e.target - 100000 * s.turn e.source ≤ (e.weight : ℝ) := by
  have hs := hcheck
  simp only [differenceEdgeCheck, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hsrc : e.source < 12 := hs.1.1
  have htgt : e.target < 12 := hs.1.2
  cases hk : e.kind with
  | arcUpper =>
      have hd : e.target = (e.source + 1) % 12 ∧
          e.weight = 9650 - if e.target = 0 then 100000 else 0 := by simpa [hk] using hs.2
      have hgap := lift_cyclic_gap s.turn 12 arcTurnCap s.period s.arc_upper e.source hsrc
      rw [← hd.1] at hgap
      norm_num [arcTurnCap] at hgap
      by_cases hw : e.target = 0
      · have hweight : (e.weight : ℝ) = 9650 - 100000 := by
          exact_mod_cast (by simpa [hw] using hd.2 : e.weight = 9650 - 100000)
        simp [hw] at hgap ⊢
        linarith
      · have hweight : (e.weight : ℝ) = 9650 := by
          exact_mod_cast (by simpa [hw] using hd.2 : e.weight = 9650)
        simp [hw] at hgap ⊢
        linarith
  | arcLower =>
      have hd : e.source = (e.target + 1) % 12 ∧
          e.weight = if e.source = 0 then 100000 else 0 := by simpa [hk] using hs.2
      have hgap := s.cyclic_gap_nonneg e.target htgt
      rw [← hd.1] at hgap
      by_cases hw : e.source = 0
      · have hweight : (e.weight : ℝ) = 100000 := by
          exact_mod_cast (by simpa [hw] using hd.2 : e.weight = 100000)
        simp [hw] at hgap ⊢
        linarith
      · have hweight : (e.weight : ℝ) = 0 := by
          exact_mod_cast (by simpa [hw] using hd.2 : e.weight = 0)
        simp [hw] at hgap
        linarith
  | rod => exact checked_rod_angle_bound s hρ0 hρ e hsrc htgt (by simpa [hk] using hs.2)

theorem chain_bound (u : ℕ → ℝ) (es : List DifferenceEdge) (a b : ℕ)
    (hchain : chainCheck a b es = true)
    (hedges : ∀ e ∈ es, u e.target - u e.source ≤ (e.weight : ℝ)) :
    u b - u a ≤ ((es.map (·.weight)).sum : ℤ) := by
  induction es generalizing a with
  | nil =>
      have he : a = b := by simpa [chainCheck] using hchain
      subst a
      simp
  | cons e es ih =>
      have hs : a = e.source ∧ chainCheck e.target b es = true := by
        simpa [chainCheck] using hchain
      have he := hedges e (by simp)
      have ht := ih e.target hs.2 (fun f hf => hedges f (by simp [hf]))
      rw [hs.1]
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      linarith

/-- The finite negative-cycle gate refutes every actual realization of
the same full face/rod table at the structural radius. -/
theorem negativeCheck_excludes {faces : List Face} {ρ : ℝ}
    (s : LiftedRealization faces ρ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ structuralUpper)
    (es : List DifferenceEdge) (hcheck : negativeCheck faces es = true) : False := by
  cases es with
  | nil => simp [negativeCheck] at hcheck
  | cons e es =>
      have hs := hcheck
      simp only [negativeCheck, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hc : chainCheck e.source e.source (e :: es) = true := by tauto
      have he : (e :: es).all (differenceEdgeCheck faces) = true := by tauto
      have hn : (((e :: es).map (·.weight)).sum : ℤ) < 0 := by tauto
      have hbound := chain_bound (fun i => 100000 * s.turn i) (e :: es)
        e.source e.source hc (fun f hf =>
          checked_edge_bound s hρ0 hρ f ((List.all_eq_true.mp he) f hf))
      have hnR : ((((e :: es).map (·.weight)).sum : ℤ) : ℝ) < 0 := by exact_mod_cast hn
      linarith

end
end DiskCovering.N17.Lower.Classification.DirectCertificate
