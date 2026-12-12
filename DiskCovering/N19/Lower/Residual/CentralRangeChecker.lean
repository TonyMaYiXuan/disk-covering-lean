module

public import DiskCovering.N19.Lower.Residual.CentralRangeCheck
public import DiskCovering.N19.Lower.Residual.CentralRangeGeometry
public import DiskCovering.N19.Lower.Residual.CentralTrigTable
public import DiskCovering.N19.Lower.Residual.CapacityAnchorData

@[expose] public section

/-!
The central direct-range certificate has only finite rational boxes,
table indices, line indices, and binary splits.  The same real source H
is consumed by soundness; no continuous premise is stored in a certificate.
-/
namespace DiskCovering.N19.Lower.Residual.Hexagon.CentralRangeChecker

open Exact.Interval DiskCovering.N19.Lower.Residual.Hexagon.BoxPartition DiskCovering.N19.Lower.Residual.Hexagon.CentralRangeGeometry DiskCovering.N19.Lower.Residual.Hexagon.CentralPairGeometry DiskCovering.N19.Lower.Residual.Hexagon.CapacityProfile
open DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram DiskCovering.N19.Lower.Residual.Hexagon.CentralPrograms DiskCovering.N19.Lower.Residual.Hexagon.CentralTrigTable

theorem checked_getD {α : Type*} (p : α → Bool) {xs : Array α} {d : α}
    (hd : p d = true) (hx : xs.all p = true) (i : ℕ) : p (xs[i]?.getD d) = true := by
  by_cases hi : i < xs.size
  · simpa only [Array.getElem?_eq_getElem hi, Option.getD_some] using
      (Array.all_eq_true.mp hx) i hi
  · have hn : xs.size ≤ i := Nat.le_of_not_gt hi
    simpa only [Array.getElem?_eq_none hn, Option.getD_none] using hd

theorem cosAt_checked {table : Array Entry} (hc : table.all CentralTrigTable.Entry.checkCos = true) (i : ℕ) :
    (cosAt table i).checkCos = true :=
  checked_getD CentralTrigTable.Entry.checkCos (by decide) hc i

theorem sinAt_checked {table : Array Entry} (hc : table.all CentralTrigTable.Entry.checkSin = true) (i : ℕ) :
    (sinAt table i).checkSin = true :=
  checked_getD CentralTrigTable.Entry.checkSin (by decide) hc i

noncomputable def secondRadius (x : Fin 3 → ℝ) : ℝ := x 0 + (9 / 5 - x 0) * x 1
noncomputable def halfSquared (x : Fin 3 → ℝ) : ℝ :=
  halfChordSquared (x 0) (secondRadius x) (Real.cos (Real.pi * x 2))
noncomputable def midSquared (x : Fin 3 → ℝ) : ℝ :=
  midpointSquared (x 0) (secondRadius x) (Real.cos (Real.pi * x 2))
noncomputable def realQ (x : Fin 3 → ℝ) : ℝ :=
  sourceQ (Real.sqrt (midSquared x)) (Real.sqrt (halfSquared x))

/-- These are explicit physical inequalities already proved from the
actual two support centers; none occurs in a finite Certificate. -/
def Domain (x : Fin 3 → ℝ) : Prop :=
  halfSquared x ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ midSquared x ∧
    lowerZ ≤ realQ x ∧ lowerZ ≤ (x 0 + 1) ^ 2

noncomputable def residual (x : Fin 3 → ℝ) : ℝ :=
  DiskCovering.N19.Lower.Residual.Hexagon.CappedConcavity.H capacity (realQ x) ((x 0 + 1) ^ 2) ((secondRadius x + 1) ^ 2) +
    3 * Real.pi * x 2 / 32 - Real.arcsin (Real.sqrt (halfSquared x)) / 12

theorem pi_bounds : (piLo : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piHi : ℝ) := by
  constructor <;> norm_num [piLo, piHi] <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

theorem piTerm_sound (k : ℚ) : Real.pi * (k : ℝ) ≤ (piTerm k : ℝ) := by
  by_cases hk : 0 ≤ k
  · rw [piTerm, ite_eq_left hk, Rat.cast_mul]
    exact mul_le_mul_of_nonneg_right pi_bounds.2 (by exact_mod_cast hk)
  · rw [piTerm, ite_eq_right hk, Rat.cast_mul]
    exact mul_le_mul_of_nonpos_right pi_bounds.1 (by exact_mod_cast (le_of_not_ge hk))

theorem lowerZLo_sound : (lowerZLo : ℝ) ≤ lowerZ := by
  have hs : (3605551275463 / 1000000000000 : ℝ) ≤ Real.sqrt 13 := by
    nlinarith [sqrt13_pos, sqrt13_sq]
  have hsq : (3605551275463 / 1000000000000 - 2 : ℝ) ^ 2 ≤ (Real.sqrt 13 - 2) ^ 2 :=
    (sq_le_sq₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact (show (lowerZLo : ℝ) ≤ (3605551275463 / 1000000000000 - 2 : ℝ) ^ 2 by
    norm_num [lowerZLo]).trans hsq

theorem lineBound_sound (i : ℕ) (hi : i < 45) (z : ℚ)
    (hz : lowerZ ≤ (z : ℝ)) (hu : z ≤ 25) :
    capacity (z : ℝ) ≤ (lineBound i z : ℝ) := by
  have h := DiskCovering.N19.Lower.Residual.Hexagon.CapacityAnchorData.actual_lines_bound ⟨i, hi⟩ hz (by exact_mod_cast hu)
  have he : lineAt i = DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.line ⟨i, hi⟩ := by simp only [lineAt, dite_eq_left hi]
  rw [lineBound, he, Rat.cast_max, Rat.cast_zero, Rat.cast_add, Rat.cast_mul]
  exact h.trans (le_max_right _ _)

theorem Leaf.sound (cosTable sinTable : Array Entry) (leaf : Leaf) (box : Box)
    (hcosTable : cosTable.all CentralTrigTable.Entry.checkCos = true)
    (hsinTable : sinTable.all CentralTrigTable.Entry.checkSin = true)
    (hc : leaf.check cosTable sinTable box = true)
    {x : Fin 3 → ℝ} (hx : box.Contains x) (hdom : Domain x) : residual x ≤ 7 / 30 := by
  let p := prepare cosTable leaf box
  have hcheck : ((decide (BasicFacts cosTable leaf p) &&
      DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram.check geometry [p.r, p.s, p.c]) &&
      (if 1 < p.hh.lo then true else
        (DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram.check pointQ [pointBounds p.m.hi, pointBounds p.h.hi] &&
        decide (0 ≤ p.h.hi ∧ p.h.hi ≤ 1)) &&
        (if p.upperQ < lowerZLo then true else decide (TailFacts sinTable leaf p)))) = true := hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨hbasic, hgeom⟩, hrest⟩
  rcases hbasic with ⟨hrd, htd, hdd, hsSubset, hloIndex, hhiIndex, hloArg, hhiArg⟩
  have hr : Contains p.r (x 0) := hx 0
  have ht : Contains p.t (x 1) := hx 1
  have hd : Contains p.d (x 2) := hx 2
  have hr0 : 0 ≤ x 0 := (show (0 : ℝ) ≤ p.r.lo by exact_mod_cast hrd.1).trans hr.1
  have hrU : (p.r.hi : ℝ) ≤ 9 / 5 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (show (p.r.hi : ℝ) ≤ ((9 / 5 : ℚ) : ℝ) from Rat.cast_le.mpr hrd.2.2)
  have ht0 : (0 : ℝ) ≤ p.t.lo := by exact_mod_cast htd.1
  have htU : (p.t.hi : ℝ) ≤ 1 := by exact_mod_cast htd.2.2
  have hsRaw := second_radius_bounds hr ht hrU ht0 htU
  have hsRaw' : Contains (secondRaw p.r p.t) (secondRadius x) := by
    simpa only [Contains, secondRaw, secondRadius, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hsRaw
  have hs := Exact.Interval.subset hsSubset hsRaw'
  have hsOrder : x 0 ≤ secondRadius x := by
    have hnonneg := mul_nonneg (show 0 ≤ 9 / 5 - x 0 by linarith [hr.2])
      (ht0.trans ht.1)
    dsimp [secondRadius]
    linarith
  have hs0 : 0 ≤ secondRadius x := hr0.trans hsOrder
  have hcos : Contains p.c (Real.cos (Real.pi * x 2)) := by
    apply cos_interval _ _ (cosAt_checked hcosTable _) (cosAt_checked hcosTable _)
    · simpa only [hloArg] using hdd.1
    · simpa only [hhiArg] using hdd.2.2
    · simpa only [Contains, hloArg, hhiArg] using hd
  rcases hdom with ⟨hh, hm, hQL, hcL⟩
  have hhh : Contains p.hh (halfSquared x) := hh_contains hgeom hr hs hcos
  by_cases he : 1 < p.hh.lo
  · have heR : (1 : ℝ) < p.hh.lo := by exact_mod_cast he
    exact False.elim (by linarith [hhh.1, hh.2])
  simp only [ite_eq_right he, Bool.and_eq_true, decide_eq_true_eq] at hrest
  rcases hrest with ⟨⟨hpcheck, hhHi⟩, htail⟩
  have hq : Contains p.q (realQ x) := Q_contains hgeom hr hs hcos hh hm
  have hhb : Contains p.h (Real.sqrt (halfSquared x)) := h_contains hgeom hr hs hcos hh
  have hmb : Contains p.m (Real.sqrt (midSquared x)) := m_contains hgeom hr hs hcos hm
  have hpq : Contains p.point (sourceQ (p.m.hi : ℝ) (p.h.hi : ℝ)) :=
    pointQ_contains p.m.hi p.h.hi hpcheck
  have hHmem : Real.sqrt (halfSquared x) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have h := Real.sqrt_le_sqrt hh.2
    simpa using h
  have hHhi : (p.h.hi : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hhHi.1, by exact_mod_cast hhHi.2⟩
  have hmono := sourceQ_mono (Real.sqrt_nonneg (midSquared x)) hmb.2 hHmem hHhi hhb.2
  have hQup : realQ x ≤ (p.upperQ : ℝ) := by
    change realQ x ≤ ((min p.q.hi p.point.hi : ℚ) : ℝ)
    rw [Rat.cast_min]
    exact le_min hq.2 (hmono.trans hpq.2)
  by_cases hempty : p.upperQ < lowerZLo
  · have heR : (p.upperQ : ℝ) < (lowerZLo : ℝ) := by exact_mod_cast hempty
    exact False.elim (by linarith [lowerZLo_sound])
  have hf : TailFacts sinTable leaf p := by simpa only [ite_eq_right hempty, decide_eq_true_eq] using htail
  rcases hf with ⟨hleft, hright, hcaps, hxy, hbetaIndex, hbetaDomain, hbetaArg, hfinish⟩
  have hcap1Raw : ((p.r.hi : ℝ) + 1) ^ 2 ≤ (p.cap1 : ℝ) := by exact_mod_cast hcaps.1
  have hcap2Raw : ((p.s.hi : ℝ) + 1) ^ 2 ≤ (p.cap2 : ℝ) := by exact_mod_cast hcaps.2.1
  have hcapOrder : (p.cap1 : ℝ) ≤ (p.cap2 : ℝ) := by exact_mod_cast hcaps.2.2
  have hcap1 : (x 0 + 1) ^ 2 ≤ (p.cap1 : ℝ) :=
    ((sq_le_sq₀ (by linarith) (by linarith [hr.2])).mpr (by linarith [hr.2])).trans hcap1Raw
  have hcap2 : (secondRadius x + 1) ^ 2 ≤ (p.cap2 : ℝ) :=
    ((sq_le_sq₀ (by linarith) (by linarith [hs.2])).mpr (by linarith [hs.2])).trans hcap2Raw
  have hrealOrder : (x 0 + 1) ^ 2 ≤ (secondRadius x + 1) ^ 2 :=
    (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  have hH := DiskCovering.N19.Lower.Residual.Hexagon.CappedConcavity.H_mono_resources capacity_concave capacity_monotone
    hQL hcL hrealOrder hQup hcap1 hcap2 hcapOrder
  have hxCast : (p.x : ℝ) = min (p.upperQ : ℝ) (p.cap1 : ℝ) := by
    simp only [Prepared.x, Rat.cast_min]
  have hyCast : (p.y : ℝ) = min (2 * (p.upperQ : ℝ) - (p.x : ℝ)) (p.cap2 : ℝ) := by
    simp only [Prepared.y, Rat.cast_min, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
  have hQL' : lowerZ ≤ (p.upperQ : ℝ) := hQL.trans hQup
  have hcL' : lowerZ ≤ (p.cap1 : ℝ) := hcL.trans hcap1
  have hxL : lowerZ ≤ (p.x : ℝ) := by rw [hxCast]; exact le_min hQL' hcL'
  have hxQ : (p.x : ℝ) ≤ (p.upperQ : ℝ) := by rw [hxCast]; exact min_le_left _ _
  have hyL : lowerZ ≤ (p.y : ℝ) := by
    rw [hyCast]
    exact le_min (by linarith) (hcL'.trans hcapOrder)
  have hl := lineBound_sound leaf.leftLine hleft p.x hxL hxy.1
  have hr' := lineBound_sound leaf.rightLine hright p.y hyL hxy.2
  have hH' : DiskCovering.N19.Lower.Residual.Hexagon.CappedConcavity.H capacity (realQ x) ((x 0 + 1) ^ 2)
      ((secondRadius x + 1) ^ 2) ≤
        (lineBound leaf.leftLine p.x : ℝ) + (lineBound leaf.rightLine p.y : ℝ) := by
    have heq : DiskCovering.N19.Lower.Residual.Hexagon.CappedConcavity.H capacity (p.upperQ : ℝ) (p.cap1 : ℝ) (p.cap2 : ℝ) =
        capacity (p.x : ℝ) + capacity (p.y : ℝ) := by
      simp only [DiskCovering.N19.Lower.Residual.Hexagon.CappedConcavity.H, hxCast, hyCast]
    rw [heq] at hH
    exact hH.trans (add_le_add hl hr')
  have hb := arcsin_lower (sinAt sinTable leaf.beta) (sinAt_checked hsinTable leaf.beta)
    hbetaDomain.1 hbetaDomain.2
    ((show ((sinAt sinTable leaf.beta).bounds.hi : ℝ) ≤ (p.h.lo : ℝ) by exact_mod_cast hbetaArg).trans hhb.1)
  let k : ℚ := 3 * p.d.hi / 32 - (sinAt sinTable leaf.beta).argument / 12
  have hk : (k : ℝ) = 3 * (p.d.hi : ℝ) / 32 - ((sinAt sinTable leaf.beta).argument : ℝ) / 12 := by
    dsimp [k]
    push_cast
    ring
  have hpi := piTerm_sound k
  have hfinal : (lineBound leaf.leftLine p.x : ℝ) + (lineBound leaf.rightLine p.y : ℝ) +
      (piTerm k : ℝ) ≤ 7 / 30 := by
    have h' : ((lineBound leaf.leftLine p.x + lineBound leaf.rightLine p.y +
        piTerm (3 * p.d.hi / 32 - (sinAt sinTable leaf.beta).argument / 12) : ℚ) : ℝ)
        ≤ ((7 / 30 : ℚ) : ℝ) := Rat.cast_le.mpr hfinish
    simpa only [k, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using h'
  have hangle := mul_le_mul_of_nonneg_left hd.2 Real.pi_pos.le
  unfold residual
  rw [hk] at hpi
  nlinarith

theorem sound (cs ss : Array Entry) (cert : Certificate) (box : Box)
    (hcs : cs.all CentralTrigTable.Entry.checkCos = true) (hss : ss.all CentralTrigTable.Entry.checkSin = true)
    (hc : check cs ss cert box = true) {x : Fin 3 → ℝ}
    (hx : box.Contains x) (hd : Domain x) : residual x ≤ 7 / 30 := by
  induction cert generalizing box with
  | leaf input => exact input.sound cs ss box hcs hss hc hx hd
  | split axis cut left right ihl ihr =>
      have hp := Bool.and_eq_true_iff.mp hc
      rcases box.split_covers axis cut hx with hl | hr
      · exact ihl (box.left axis cut) hp.1 hl
      · exact ihr (box.right axis cut) hp.2 hr

end DiskCovering.N19.Lower.Residual.Hexagon.CentralRangeChecker
