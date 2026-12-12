module

public import DiskCovering.Proof.Obstruction.TwoCircleCapacity

@[expose] public section

/-!
Concentric test circles charge multiple responsibilities to the same disk.
A finite interval certificate bounds the total per disk on the full radial
domain of each group, including zero-distance centers and tangent caps.
-/

namespace DiskCovering.Proof.Obstruction.ConcentricCircleObstruction
open Geometry.Basic (length length_nonneg length_vsub_triangle vsub)

open DiskCovering.Proof.Obstruction.TwoCircleObstruction DiskCovering.Proof.Obstruction.TwoCircleCapacity
open scoped BigOperators

theorem one_circle_budget {n : ℕ} {c : Fin n → Point} {q R : ℝ}
    (hq : 0 < q) (hqR : q ≤ R) (hc : ClosedCover c R) :
    Real.pi ≤ ∑ i, diskAngle q (length (c i)) := by
  classical
  by_cases hz : ∃ i, length (c i) = 0 ∧ q ≤ 1
  · obtain ⟨i, hi, hq1⟩ := hz
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => diskAngle q (length (c i)))
      (fun j _ => diskAngle_nonneg q (length (c j))) (Finset.mem_univ i)
    simpa [diskAngle, hi, hq1] using h
  let live : Finset (Fin n) := Finset.univ.filter fun i => 0 < length (c i)
  have hlive (i : Fin n) : i ∈ live ↔ 0 < length (c i) := by simp [live]
  have h := sum_halfAngle live hq (fun i hi => (hlive i).mp hi) (by
    intro p hp
    obtain ⟨i, hi⟩ := hc p (hp.le.trans hqR)
    have hpos : 0 < length (c i) := by
      by_contra! hnot
      have hi0 : length (c i) = 0 := le_antisymm hnot (length_nonneg _)
      have hq1 : q ≤ 1 := by
        have hnorm := length_vsub_triangle p (c i) (0, 0)
        simp only [vsub, sub_zero] at hnorm
        change length p ≤ length (vsub p (c i)) + length (c i) at hnorm
        linarith
      exact hz ⟨i, hi0, hq1⟩
    exact ⟨i, (hlive i).mpr hpos, hi⟩)
  refine h.trans ?_
  calc
    _ = ∑ i ∈ live, diskAngle q (length (c i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [diskAngle, ne_of_gt ((hlive i).mp hi)]
    _ ≤ ∑ i, diskAngle q (length (c i)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => diskAngle_nonneg q (length (c i)))

theorem circle_budget {n : ℕ} {c : Fin n → Point} {R : ℚ}
    (hc : ClosedCover c R) {tests : List TestCircle}
    (htests : circleParameters R tests = true) :
    (circlePrice tests : ℝ) * Real.pi ≤ ∑ i, circleMass tests (length (c i)) := by
  induction tests with
  | nil => simp [circlePrice, circleMass]
  | cons t ts ih =>
    change (decide (0 < t.radius ∧ t.radius ≤ R ∧ 0 ≤ t.weight) &&
      circleParameters R ts) = true at htests
    obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp htests
    obtain ⟨hr, hrR, hw⟩ := of_decide_eq_true hh
    have hr' : (0 : ℝ) < t.radius := by exact_mod_cast hr
    have hrR' : (t.radius : ℝ) ≤ R := by exact_mod_cast hrR
    have hw' : (0 : ℝ) ≤ t.weight := by exact_mod_cast hw
    have h := mul_le_mul_of_nonneg_left (one_circle_budget hr' hrR' hc) hw'
    simp only [circlePrice, circleMass, List.map_cons, List.sum_cons, Rat.cast_add,
      add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add h (ih ht)

theorem excludes {n m fo fi : ℕ} {R outerLimit innerLimit : ℚ} {tests : List TestCircle}
    (hc : circleParameters R tests = true)
    (ho : circlesCheck tests outerLimit fo ⟨R-1, R⟩ = true)
    (hi : circlesCheck tests innerLimit fi ⟨0, R-1⟩ = true)
    (hmargin : (m : ℝ) * (outerLimit : ℝ) + ((n-m : ℕ) : ℝ) * (innerLimit : ℝ) <
      (circlePrice tests : ℝ) * Real.pi)
    {c : Fin n → Point} (hcover : ClosedCover c R)
    (hproj : ∀ i, length (c i) ≤ R) (hcount : (outer c R).card = m) : False := by
  classical
  let s := outer c R
  let f := fun i : Fin n => circleMass tests (length (c i))
  let inner := Finset.univ \ s
  have hin : inner.card = n - m := by
    simp [inner, Finset.card_sdiff_of_subset (Finset.subset_univ _), s, hcount]
  have houter : (∑ i ∈ s, f i) ≤ (m : ℝ) * (outerLimit : ℝ) := by
    have h := Finset.sum_le_sum (s := s) (fun i hi => circles_sound ho
      (d := length (c i)) (by
        refine ⟨?_, hproj i⟩
        push_cast
        exact mem_outer.mp hi) (length_nonneg _))
    simpa [s, f, hcount] using h
  have hinner : (∑ i ∈ inner, f i) ≤ ((n-m : ℕ) : ℝ) * (innerLimit : ℝ) := by
    have h := Finset.sum_le_sum (s := inner) (fun i hm => circles_sound hi
      (d := length (c i)) (by
        have hn : i ∉ s := (Finset.mem_sdiff.mp hm).2
        refine ⟨by simpa using length_nonneg (c i), ?_⟩
        push_cast
        exact le_of_not_ge (fun h => hn (mem_outer.mpr h))) (length_nonneg _))
    simpa [f, hin] using h
  have he : (∑ i ∈ inner, f i) + (∑ i ∈ s, f i) = ∑ i, f i :=
    Finset.sum_sdiff (Finset.subset_univ s)
  have hd := circle_budget hcover hc
  change (circlePrice tests : ℝ) * Real.pi ≤ ∑ i, f i at hd
  rw [← he] at hd
  linarith only [houter, hinner, hmargin, hd]

end DiskCovering.Proof.Obstruction.ConcentricCircleObstruction
