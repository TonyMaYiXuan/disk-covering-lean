module

public import DiskCovering.N30.Lower.B18.Four.Angle
public import DiskCovering.N30.Lower.Classification.OwnerRealizations
meta import DiskCovering.N30.Lower.B18.Four.Angle
meta import DiskCovering.N30.Lower.Classification.OwnerRealizations

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Four.B18Actual.FourCircle
open Root (upperRadius)
open Geometry.Basic (length vsub)

open DiskCovering.N30.Lower.B18.Four.B18Actual.FourAngle DiskCovering.N30.Lower.B18.Four.B18Actual.FourPrice Geometry.UnitDiskVoronoi
open scoped BigOperators

def src (a : Nat) : Fin 18 := Fin.ofNat 18 (first a)
def dst (a : Nat) : Fin 18 := Fin.ofNat 18 (last a)
def pin (i : Fin 18) : Fin 88 := ⟨i.val, by omega⟩
def wrap (i j : Fin 18) : ℚ := if j < i then 1 else 0

noncomputable def gaps (x : Fin 18 → ℝ) (i : Fin 18) : ℝ :=
  x (i+1) - x i + (wrap i (i+1) : ℝ)

theorem total_gaps (x : Fin 18 → ℝ) : ∑ i, gaps x i = 1 := by
  have seam : (∑ i : Fin 18, wrap i (i+1)) = 1 := by native_decide
  have seamR : (∑ i : Fin 18, (wrap i (i+1) : ℝ)) = 1 := by exact_mod_cast seam
  have cyc : (∑ i : Fin 18, x (i+1)) = ∑ i, x i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 18)) x
  simp only [gaps, Finset.sum_add_distrib, Finset.sum_sub_distrib, cyc, sub_self, zero_add, seamR]

def delta (a b : Fin 18) : ℚ := if a=b then 1 else 0

theorem differences : ∀ (a : Fin 153) (j : Fin 18),
    useGap a.val (j-1) - useGap a.val j = delta j (dst a.val) - delta j (src a.val) := by
  native_decide

theorem seams : ∀ a : Fin 153, (∑ i : Fin 18, useGap a.val i * wrap i (i+1)) =
    wrap (src a.val) (dst a.val) := by native_decide

theorem arc_gap (a : Fin 153) (x : Fin 18 → ℝ) :
    angle a.val (gaps x) = x (dst a.val) - x (src a.val) +
      (wrap (src a.val) (dst a.val) : ℝ) := by
  have shift : (∑ j : Fin 18, (useGap a.val j : ℝ) * x (j+1)) =
      ∑ j, (useGap a.val (j-1) : ℝ) * x j := by
    simpa using Equiv.sum_comp (Equiv.addRight (1 : Fin 18))
      (fun j => (useGap a.val (j-1) : ℝ) * x j)
  have seam : (∑ j : Fin 18, (useGap a.val j : ℝ) * (wrap j (j+1) : ℝ)) =
      (wrap (src a.val) (dst a.val) : ℝ) := by exact_mod_cast seams a
  have inc (j : Fin 18) : (useGap a.val (j-1) : ℝ) - useGap a.val j =
      (delta j (dst a.val) : ℝ) - delta j (src a.val) := by exact_mod_cast differences a j
  unfold angle
  simp only [gaps, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, shift, seam]
  congr 1
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, inc, sub_mul]
  rw [Finset.sum_sub_distrib]
  simp [delta, apply_ite, ite_mul]

private theorem support_index : ∀ (k : Bank) (i : Chords k), (term k i).arc < 153 := by native_decide
private theorem cut_index : ∀ k : Bank, cut k < 153 := by native_decide
private theorem cut_width : ∀ k : Bank, (∑ i, useGap (cut k) i) = 5 := by native_decide
private theorem pairs_pins : ∀ (k : Bank) (i : Chords k), pairs k i =
    (pin (src (term k i).arc), pin (dst (term k i).arc)) := by native_decide

theorem seam_point (u : ℝ) (i j : Fin 18) :
    boundaryPoint (u + (wrap i j : ℝ)) = boundaryPoint u := by
  by_cases h : j < i
  · simpa [wrap, h] using boundaryPoint_period_one u
  · simp [wrap, h]

theorem unit_chord (u v : ℝ) :
    sqDist (boundaryPoint u) (boundaryPoint v) =
      Energy.Graph.RoundedSchurAngles.energy 1 (v-u) := by
  rw [boundaryPoint_chord_sq]
  unfold Energy.Graph.RoundedSchurAngles.energy
  rw [show 2 * Real.pi * (v-u) = 2 * (Real.pi * (v-u)) by ring,
    Real.cos_two_mul_eq_one_sub, show Real.pi * (u-v) = -(Real.pi * (v-u)) by ring, Real.sin_neg]
  ring

theorem chords_from_pins (k : Bank) (z : Fin 88 → Point) (x : Fin 18 → ℝ)
    (anchors : ∀ i, z (pin i) = boundaryPoint (x i)) (i : Chords k) :
    sqDist (z (pairs k i).1) (z (pairs k i).2) =
      Energy.Graph.RoundedSchurAngles.energy 1 (angle (term k i).arc (gaps x)) := by
  let a : Fin 153 := ⟨(term k i).arc, support_index k i⟩
  rw [pairs_pins k i, anchors, anchors]
  have h := unit_chord (x (src a.val)) (x (dst a.val) + (wrap (src a.val) (dst a.val) : ℝ))
  rw [seam_point] at h
  rw [show angle (term k i).arc (gaps x) =
      x (dst a.val) + (wrap (src a.val) (dst a.val) : ℝ) - x (src a.val) by
    rw [show (term k i).arc = a.val from rfl, arc_gap]
    ring]
  exact h

theorem cut_from_six_rods (k : Bank) (x : Fin 18 → ℝ) {r : ℝ} (rle : r ≤ upperRadius)
    (hg : ∀ i, 0 ≤ gaps x i) (hG : ∀ i, gaps x i ≤ (gapCap : ℝ))
    (six : length (vsub (boundaryPoint (x (src (cut k)))) (boundaryPoint (x (dst (cut k))))) ≤
      6 * r) : angle (cut k) (gaps x) ≤ (cutCap : ℝ) := by
  let a : Fin 153 := ⟨cut k, cut_index k⟩
  let u := x (src a.val)
  let v := x (dst a.val) + (wrap (src a.val) (dst a.val) : ℝ)
  have eq : angle (cut k) (gaps x) = v-u := by
    change angle a.val (gaps x) = _
    rw [arc_gap]
    dsimp [u,v]
    ring
  have nonneg (i : Fin 18) : (0 : ℝ) ≤ (useGap (cut k) i : ℝ) := by
    unfold useGap
    split <;> norm_num
  have zero : 0 ≤ angle (cut k) (gaps x) := Finset.sum_nonneg fun i _ => mul_nonneg (nonneg i) (hg i)
  have cap := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (hG i) (nonneg i))
  have count : (∑ i, (useGap (cut k) i : ℝ)) = 5 := by exact_mod_cast cut_width k
  rw [← Finset.sum_mul, count] at cap
  change angle (cut k) (gaps x) ≤ _ at cap
  rw [eq] at zero cap ⊢
  have rod : length (vsub (boundaryPoint u) (boundaryPoint v)) ≤ 6 * r := by
    simpa only [u, v, seam_point] using six
  have margin := Classification.OwnerWindows.margin Classification.OwnerWindows.LengthBand.six
  have bound := Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length 6 upperRadius
    ((Classification.OwnerWindows.LengthBand.six.cap : ℚ) : ℝ) r u v (by norm_num [Classification.OwnerWindows.LengthBand.cap])
    (by norm_num [Classification.OwnerWindows.LengthBand.cap]) rle zero
    (by norm_num [gapCap] at cap; linarith)
    (by norm_num [gapCap, Classification.OwnerWindows.LengthBand.cap] at cap ⊢; linarith)
    rod (by simpa [Classification.OwnerWindows.LengthBand.steps] using margin)
  norm_num [Classification.OwnerWindows.LengthBand.cap, cutCap] at bound ⊢
  linarith

/-- The only cut needed by all 364 effective support lines follows from one six-leg distance. -/
theorem excludes (k : Bank) (z : Fin 88 → Point) (x : Fin 18 → ℝ) {r : ℝ}
    (rge : 0 ≤ r) (rle : r ≤ upperRadius)
    (hg : ∀ i, 0 ≤ gaps x i) (hG : ∀ i, gaps x i ≤ (gapCap : ℝ))
    (anchors : ∀ i, z (pin i) = boundaryPoint (x i))
    (original : ∀ i, sqDist (z (edges k i).1) (z (edges k i).2) ≤ r^2)
    (six : length (vsub (z (pin (src (cut k)))) (z (pin (dst (cut k))))) ≤ 6 * r) : False := by
  have route := six
  simp_rw [anchors] at route
  exact DiskCovering.N30.Lower.B18.Four.B18Actual.FourAngle.excludes k z (gaps x) rge rle hg hG (total_gaps x)
    (cut_from_six_rods k x rle hg hG route) original (chords_from_pins k z x anchors)

end DiskCovering.N30.Lower.B18.Four.B18Actual.FourCircle
