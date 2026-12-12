module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.SplitIfs

@[expose] public section

/-!
Finite circular angle capacities, in full-turn coordinates.  Every physical
owner uses one cap and one width.  A cap crossing the artificial zero seam is
split into clipped real intervals whose total length is exactly its width.
The final cover inequality is obtained from actual set coverage, not sampled
angles, pairwise angular diameter or positive oriented area.
-/

namespace DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps

open Set MeasureTheory
open scoped BigOperators

noncomputable section

def shift : Fin 3 → ℝ := ![-1,0,1]

def piece (center width : ℝ) (i : Fin 3) : Set ℝ :=
  Icc (max 0 (center+shift i-width/2)) (min 1 (center+shift i+width/2))

def cap (center width : ℝ) : Set ℝ := ⋃ i : Fin 3, piece center width i

def PeriodicCap (center width t : ℝ) : Prop :=
  ∃ k : ℤ, |t-center-(k : ℝ)| ≤ width/2

theorem piece_subset_unit (center width : ℝ) (i : Fin 3) :
    piece center width i ⊆ Icc (0 : ℝ) 1 := by
  intro t ht
  exact ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩

theorem cap_subset_unit (center width : ℝ) : cap center width ⊆ Icc (0 : ℝ) 1 := by
  intro t ht
  obtain ⟨i, hi⟩ := mem_iUnion.mp ht
  exact piece_subset_unit center width i hi

theorem periodicCap_mem {center width t : ℝ}
    (hc : center ∈ Icc (0 : ℝ) 1) (hw : width ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hcap : PeriodicCap center width t) :
    t ∈ cap center width := by
  obtain ⟨k, hk⟩ := hcap
  have hk' := abs_le.mp hk
  have hlow : (-2 : ℝ) < (k : ℝ) := by linarith [hc.1, hc.2, hw.2, ht.1, ht.2]
  have hhigh : (k : ℝ) < 2 := by linarith [hc.1, hc.2, hw.2, ht.1, ht.2]
  have hlowZ : (-2 : ℤ) < k := by exact_mod_cast hlow
  have hhighZ : k < 2 := by exact_mod_cast hhigh
  have hkcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  have hpiece (i : Fin 3) (hi : shift i=(k : ℝ)) : t ∈ piece center width i := by
    change max 0 (center+shift i-width/2) ≤ t ∧ t ≤ min 1 (center+shift i+width/2)
    rw [hi]
    exact ⟨max_le ht.1 (by linarith [hk'.2]), le_min ht.2 (by linarith [hk'.1])⟩
  apply mem_iUnion.mpr
  rcases hkcases with rfl | rfl | rfl
  · exact ⟨0, hpiece 0 (by norm_num [shift])⟩
  · exact ⟨1, hpiece 1 (by norm_num [shift])⟩
  · exact ⟨2, hpiece 2 (by norm_num [shift, Matrix.cons_val_two])⟩

/-- The three seam pieces have exactly one cap's total length; the owner
is not charged multiple times when its footprint crosses zero. -/
theorem piece_lengths {center width : ℝ}
    (hc : center ∈ Icc (0 : ℝ) 1) (hw : width ∈ Icc (0 : ℝ) 1) :
    (∑ i : Fin 3, volume.real (piece center width i)) = width := by
  have hmid : max 0 (center - width / 2) ≤ min 1 (center + width / 2) := by
    apply max_le
    · exact le_min (by norm_num) (by linarith [hc.1, hw.1])
    · exact le_min (by linarith [hc.2, hw.1]) (by linarith [hw.1])
  have hminus : volume.real (piece center width 0) =
      max (center - 1 + width / 2) 0 := by
    simp only [piece, shift, Matrix.cons_val_zero, Real.volume_real_Icc]
    rw [max_eq_left (show center + (-1) - width / 2 ≤ 0 by linarith [hc.2, hw.1]),
      min_eq_right (show center + (-1) + width / 2 ≤ 1 by linarith [hc.2, hw.2])]
    congr 1
    ring
  have hmiddle : volume.real (piece center width 1) =
      min 1 (center + width / 2) - max 0 (center - width / 2) := by
    simpa [piece, shift, Matrix.cons_val_one] using Real.volume_real_Icc_of_le hmid
  have hplus : volume.real (piece center width 2) = max (width / 2 - center) 0 := by
    have hshift : shift 2 = 1 := by norm_num [shift, Matrix.cons_val_two]
    simp only [piece, hshift, Real.volume_real_Icc]
    rw [max_eq_right (show 0 ≤ center + 1 - width / 2 by linarith [hc.1, hw.2]),
      min_eq_left (show 1 ≤ center + 1 + width / 2 by linarith [hc.1, hw.1])]
    congr 1
    ring
  rw [Fin.sum_univ_three, hminus, hmiddle, hplus]
  by_cases hl : center - width / 2 ≤ 0
  · have hr : center + width / 2 ≤ 1 := by linarith [hw.2]
    rw [max_eq_right (show center - 1 + width / 2 ≤ 0 by linarith),
      min_eq_right hr, max_eq_left hl,
      max_eq_left (show 0 ≤ width / 2 - center by linarith)]
    linarith
  · have hl' : 0 ≤ center - width / 2 := le_of_not_ge hl
    rw [max_eq_right hl', max_eq_right (show width / 2 - center ≤ 0 by linarith)]
    by_cases hr : center + width / 2 ≤ 1
    · rw [min_eq_right hr, max_eq_right (show center - 1 + width / 2 ≤ 0 by linarith)]
      linarith
    · have hr' : 1 ≤ center + width / 2 := le_of_not_ge hr
      rw [min_eq_left hr', max_eq_left (show 0 ≤ center - 1 + width / 2 by linarith)]
      linarith

theorem cap_length_le {center width : ℝ}
    (hc : center ∈ Icc (0 : ℝ) 1) (hw : width ∈ Icc (0 : ℝ) 1) :
    volume.real (cap center width) ≤ width := by
  calc
    _ ≤ ∑ i : Fin 3, volume.real (piece center width i) :=
      measureReal_iUnion_fintype_le (piece center width)
    _ = width := piece_lengths hc hw

/-- Full-turn capacity for a finite family of genuine covering caps. -/
theorem one_le_sum_widths {owners : Type*} [Fintype owners]
    (center width : owners → ℝ)
    (hcenter : ∀ i, center i ∈ Icc (0 : ℝ) 1)
    (hwidth : ∀ i, width i ∈ Icc (0 : ℝ) 1)
    (hcover : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i, PeriodicCap (center i) (width i) t) :
    1 ≤ ∑ i, width i := by
  have heq : Icc (0 : ℝ) 1 = ⋃ i, cap (center i) (width i) := by
    ext t
    constructor
    · intro ht
      obtain ⟨i, hi⟩ := hcover t ht
      exact mem_iUnion.mpr ⟨i, periodicCap_mem (hcenter i) (hwidth i) ht hi⟩
    · intro ht
      obtain ⟨i, hi⟩ := mem_iUnion.mp ht
      exact cap_subset_unit (center i) (width i) hi
  calc
    1 = volume.real (Icc (0 : ℝ) 1) := by norm_num
    _ = volume.real (⋃ i, cap (center i) (width i)) := by rw [heq]
    _ ≤ ∑ i, volume.real (cap (center i) (width i)) :=
      measureReal_iUnion_fintype_le (fun i => cap (center i) (width i))
    _ ≤ ∑ i, width i := Finset.sum_le_sum (fun i _ => cap_length_le (hcenter i) (hwidth i))

end
end DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps
