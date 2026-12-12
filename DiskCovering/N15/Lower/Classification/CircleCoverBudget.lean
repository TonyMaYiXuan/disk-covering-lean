module

public import DiskCovering.Geometry.Radial.BoundaryTurn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
A finite collection of real lifted arcs covering the direction circle has
total turn length at least one.  Each arc is cut at the parameter seam and
bounded by two real intervals whose lengths add to the original width.
The proof permits overlap and repeated or disconnected geometric sources;
it never adds a noncontinuous owner's net angle.
-/

namespace DiskCovering.N15.Lower.Classification

open MeasureTheory
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open scoped BigOperators ENNReal

noncomputable section

def turnShadow (a w : ℝ) : Set ℝ :=
  Set.Icc a (min 1 (a + w)) ∪ Set.Icc 0 (max 0 (a + w - 1))

private theorem equal_boundary_turn_open {t v : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (he : boundaryPoint v = boundaryPoint t) : v = t := by
  rcases boundaryPoint_eq_turn_period hv ⟨ht.1.le, ht.2.le⟩ he with
    h | ⟨hv0, ht1⟩ | ⟨hv1, ht0⟩
  · exact h
  · linarith [ht.2]
  · linarith [ht.1]

theorem mem_turnShadow_of_lift {a w t v : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (_hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Icc a (a + w))
    (he : boundaryPoint v = boundaryPoint t) : t ∈ turnShadow a w := by
  have hv0 : 0 ≤ v := ha0.trans hv.1
  have hv2 : v < 2 := by linarith [hv.2]
  by_cases hv1 : v ≤ 1
  · have hvt := equal_boundary_turn_open ht ⟨hv0, hv1⟩ he
    left
    rw [← hvt]
    exact ⟨hv.1, le_min hv1 hv.2⟩
  · have hshift : boundaryPoint (v - 1) = boundaryPoint t := by
      have h := boundaryPoint_int_shift v (-1)
      have he' : v + ((-1 : ℤ) : ℝ) = v - 1 := by norm_num; ring
      rw [he'] at h
      exact h.trans he
    have hvt := equal_boundary_turn_open ht
      (show v - 1 ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩) hshift
    right
    refine ⟨ht.1.le, ?_⟩
    rw [← hvt]
    exact (by linarith [hv.2] : v - 1 ≤ a + w - 1).trans (le_max_right _ _)

theorem volume_turnShadow_le {a w : ℝ}
    (_ha0 : 0 ≤ a) (ha1 : a < 1) (hw0 : 0 ≤ w) (_hw1 : w ≤ 1) :
    volume (turnShadow a w) ≤ ENNReal.ofReal w := by
  have hfirst : 0 ≤ min 1 (a + w) - a := by
    exact sub_nonneg.mpr (le_min ha1.le (by linarith))
  have hsecond : 0 ≤ max 0 (a + w - 1) := le_max_left _ _
  have hlength : (min 1 (a + w) - a) + max 0 (a + w - 1) = w := by
    by_cases h : a + w ≤ 1
    · rw [min_eq_right h, max_eq_left (by linarith : a + w - 1 ≤ 0)]
      ring
    · rw [min_eq_left (le_of_not_ge h), max_eq_right (by linarith : 0 ≤ a + w - 1)]
      ring
  calc
    volume (turnShadow a w) ≤
        volume (Set.Icc a (min 1 (a + w))) +
          volume (Set.Icc 0 (max 0 (a + w - 1))) := measure_union_le _ _
    _ = ENNReal.ofReal (min 1 (a + w) - a) +
        ENNReal.ofReal (max 0 (a + w - 1)) := by
      rw [Real.volume_Icc, Real.volume_Icc]
      simp only [sub_zero]
    _ = ENNReal.ofReal ((min 1 (a + w) - a) + max 0 (a + w - 1)) :=
      (ENNReal.ofReal_add hfirst hsecond).symm
    _ = ENNReal.ofReal w := by rw [hlength]

private theorem measure_finite_union_le {ι : Type*} (s : Finset ι) (S : ι → Set ℝ) :
    volume (⋃ i ∈ s, S i) ≤ ∑ i ∈ s, volume (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have he : (⋃ j ∈ insert i s, S j) = S i ∪ ⋃ j ∈ s, S j := by
        ext x
        simp
      rw [he, Finset.sum_insert hi]
      exact (measure_union_le _ _).trans (add_le_add le_rfl ih)

private theorem sum_ofReal_nonnegative {ι : Type*}
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, ENNReal.ofReal (w i)) = ENNReal.ofReal (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hwi := hw i (Finset.mem_insert_self _ _)
      have hws (j : ι) (hj : j ∈ s) := hw j (Finset.mem_insert_of_mem hj)
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ih hws]
      exact (ENNReal.ofReal_add hwi (Finset.sum_nonneg hws)).symm

/-- Full finite arc-cover soundness.  `lo` and `hi` are arbitrary real
lifts.  The premise asserts coverage by actual unit-circle points, so
different lifts, overlaps, and a seam-crossing arc are all permitted. -/
theorem circle_arc_cover_budget {ι : Type*} (s : Finset ι) (lo hi : ι → ℝ)
    (hwidth : ∀ i ∈ s, 0 ≤ hi i - lo i ∧ hi i - lo i ≤ 1)
    (hcover : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ i ∈ s, ∃ v ∈ Set.Icc (lo i) (hi i), boundaryPoint v = boundaryPoint t) :
    (1 : ℝ) ≤ ∑ i ∈ s, (hi i - lo i) := by
  classical
  let a : ι → ℝ := fun i => lo i - (Int.floor (lo i) : ℝ)
  let w : ι → ℝ := fun i => hi i - lo i
  have ha0 (i : ι) : 0 ≤ a i := sub_nonneg.mpr (Int.floor_le _)
  have ha1 (i : ι) : a i < 1 := by
    have h := Int.lt_floor_add_one (lo i)
    dsimp only [a,Int.fract]
    linarith
  have hsubset : Set.Ioo (0 : ℝ) 1 ⊆ ⋃ i ∈ s, turnShadow (a i) (w i) := by
    intro t ht
    obtain ⟨i, his, v, hv, he⟩ := hcover t ht
    let v' := v - (Int.floor (lo i) : ℝ)
    have hv' : v' ∈ Set.Icc (a i) (a i + w i) := by
      dsimp only [v', a, w,Int.fract]
      constructor <;> linarith [hv.1, hv.2]
    have he' : boundaryPoint v' = boundaryPoint t := by
      have hshift := boundaryPoint_int_shift v (-(Int.floor (lo i)))
      have hid : v + ((-(Int.floor (lo i)) : ℤ) : ℝ) = v' := by
        dsimp [v']
        push_cast
        ring
      rw [hid] at hshift
      exact hshift.trans he
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨his,
      mem_turnShadow_of_lift (ha0 i) (ha1 i) (hwidth i his).1
        (hwidth i his).2 ht hv' he'⟩⟩
  have hmeasure : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (∑ i ∈ s, w i) := by
    calc
      1 = volume (Set.Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; norm_num
      _ ≤ volume (⋃ i ∈ s, turnShadow (a i) (w i)) := measure_mono hsubset
      _ ≤ ∑ i ∈ s, volume (turnShadow (a i) (w i)) := measure_finite_union_le s _
      _ ≤ ∑ i ∈ s, ENNReal.ofReal (w i) := Finset.sum_le_sum (fun i his =>
        volume_turnShadow_le (ha0 i) (ha1 i) (hwidth i his).1 (hwidth i his).2)
      _ = _ := sum_ofReal_nonnegative s w (fun i his => (hwidth i his).1)
  have hsum0 : 0 ≤ ∑ i ∈ s, w i :=
    Finset.sum_nonneg (fun i his => (hwidth i his).1)
  have hreal := ENNReal.toReal_mono
    (show ENNReal.ofReal (∑ i ∈ s, w i) ≠ ⊤ by simp) hmeasure
  simpa only [ENNReal.toReal_one, ENNReal.toReal_ofReal hsum0] using hreal

end
end DiskCovering.N15.Lower.Classification
