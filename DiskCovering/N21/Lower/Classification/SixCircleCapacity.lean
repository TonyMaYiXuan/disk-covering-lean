module

public import DiskCovering.Geometry.UnitDiskVoronoi.Circle
meta import DiskCovering.Geometry.UnitDiskVoronoi.Circle
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
meta import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! Forty-one actual unit-circle points show that any unit-disk cover at
radius at most 5/9 has at least six disks.  The finite cosine checks concern
actual pairs; the resulting capacity bound is proved for arbitrary centers.
This closes the B >= 16 range of N21 after central-disk rescaling.  It does
not claim the stronger seven-disk conclusion needed at B = 15. -/

namespace DiskCovering.N21.Lower.Classification.SixCircleCapacity
open Geometry.Basic (sqDist_eq sqNorm unitDisk_iff)

open Geometry.UnitDiskVoronoi
open scoped BigOperators

abbrev Sample := Fin 41

def clockwise (i j : Sample) : ℕ := (j.val+41-i.val)%41

def near (width : ℕ) (i j : Sample) : Prop :=
  clockwise i j ≤ width ∨ clockwise j i ≤ width

instance (width : ℕ) (i j : Sample) : Decidable (near width i j) := by
  unfold near
  infer_instance

def chart (anchor i : Sample) : ℤ :=
  if clockwise anchor i ≤ 20 then (clockwise anchor i : ℤ)
  else (clockwise anchor i : ℤ)-41

theorem chart_injective (anchor : Sample) : Function.Injective (chart anchor) := by
  have h : ∀ a i j : Sample, chart a i=chart a j → i=j := by native_decide
  exact h anchor

theorem chart_span_seven : ∀ a i j : Sample,
    near 7 a i → near 7 a j → near 7 i j → chart a i-chart a j ≤ 7 := by
  native_decide

/-- A short circular clique has at most `width+1` samples.  The finite
three-point chart law, not pairwise diameter alone, justifies the lift. -/
theorem cardinality_of_chart (width : ℕ)
    (hchart : ∀ a i j : Sample, near width a i → near width a j →
      near width i j → chart a i-chart a j ≤ (width : ℤ))
    (S : Finset Sample)
    (hnear : ∀ i ∈ S, ∀ j ∈ S, near width i j) : S.card ≤ width+1 := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨a, ha⟩ := hS
    let image : Finset ℤ := S.image (chart a)
    have himage : image.Nonempty := ⟨chart a a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
    let lo : ℤ := image.min' himage
    let hi : ℤ := image.max' himage
    have hlo : lo ∈ image := Finset.min'_mem image himage
    have hhi : hi ∈ image := Finset.max'_mem image himage
    have horder : lo ≤ hi := Finset.min'_le image hi hhi
    obtain ⟨i, hiS, hieq⟩ := Finset.mem_image.mp hhi
    obtain ⟨j, hjS, hjeq⟩ := Finset.mem_image.mp hlo
    have hwidth := hchart a i j (hnear a ha i hiS) (hnear a ha j hjS)
      (hnear i hiS j hjS)
    rw [hieq, hjeq] at hwidth
    have hsubset : image ⊆ Finset.Icc lo hi := by
      intro x hx
      exact Finset.mem_Icc.mpr
        ⟨Finset.min'_le image x hx, Finset.le_max' image x hx⟩
    have hcardInterval : (Finset.Icc lo hi).card ≤ width+1 := by
      rw [Int.card_Icc]
      have hnonneg : 0 ≤ hi+1-lo := by omega
      have hbound : ((hi+1-lo).toNat : ℤ) ≤ (width : ℤ)+1 := by
        rw [Int.toNat_of_nonneg hnonneg]
        omega
      exact_mod_cast hbound
    have hcard : image.card=S.card :=
      Finset.card_image_of_injective _ (chart_injective a)
    rw [← hcard]
    exact (Finset.card_le_card hsubset).trans hcardInterval
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

def turn (i : Sample) : ℚ := (i.val : ℚ)/41

def cosineCheck (width : ℕ) (upper : ℚ) : Bool :=
  (List.finRange 41).all fun i => (List.finRange 41).all fun j =>
    if near width i j then true
    else Exact.Interval.RationalTrig.checkCosTurn |turn i-turn j| (-2) upper

theorem ordinary_cosine_check : cosineCheck 7 (3/8) = true := by
  native_decide

noncomputable def point (i : Sample) : Point := boundaryPoint (turn i : ℝ)

theorem point_unit (i : Sample) : sqNorm (point i)=1 := boundaryPoint_sqNorm _

theorem distance_of_not_near (width : ℕ) (upper : ℚ)
    (hcheck : cosineCheck width upper = true) {i j : Sample}
    (hfar : ¬ near width i j) :
    2*(1-(upper : ℝ)) ≤ sqDist (point i) (point j) := by
  have hall := List.all_eq_true.mp hcheck
  have hi := hall i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  have hchecked : Exact.Interval.RationalTrig.checkCosTurn |turn i-turn j| (-2) upper = true := by
    simpa only [ite_eq_right hfar] using hj
  have hbound := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hchecked).2
  have habs : 2*Real.pi*|((turn i : ℝ)-(turn j : ℝ))| =
      |2*Real.pi*((turn i : ℝ)-(turn j : ℝ))| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
  push_cast at hbound
  rw [habs, Real.cos_abs] at hbound
  unfold point
  rw [sqDist_eq, boundaryPoint_sqNorm, boundaryPoint_sqNorm, boundaryPoint_dot]
  linarith

noncomputable def served (c : Point) (r : ℝ) : Finset Sample :=
  Finset.univ.filter fun i => sqDist (point i) c ≤ r^2

theorem radius_square_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 5/9) :
    r^2 ≤ (25/81 : ℝ) := by
  have hprod := mul_nonneg hr0 (sub_nonneg.mpr hr)
  nlinarith [sq_nonneg (r-5/9)]

theorem served_card_le_eight (c : Point) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 5/9) : (served c r).card ≤ 8 := by
  apply cardinality_of_chart 7 chart_span_seven
  intro i hi j hj
  by_contra hfar
  have hlow := distance_of_not_near 7 (3/8) ordinary_cosine_check hfar
  have hhi := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hrsq := radius_square_le hr0 hr
  norm_num at hlow
  nlinarith

/-- This capacity conclusion uses the given cover of the whole disk and
needs no normalization, general position, or cyclic order of its centers. -/
theorem six_le_of_cover {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hr : r ≤ 5 / 9) : 6 ≤ n := by
  classical
  have hcover : Finset.univ.biUnion (fun i : Fin n => served (c i) r) =
      (Finset.univ : Finset Sample) := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, served, Finset.mem_filter]
    constructor
    · intro _
      trivial
    · intro _
      exact hc.2 (point j) ((unitDisk_iff (point j)).mpr (by rw [point_unit]))
  have hcard : (Finset.univ.biUnion (fun i : Fin n => served (c i) r)).card ≤
      ∑ i : Fin n, (served (c i) r).card := Finset.card_biUnion_le
  rw [hcover] at hcard
  have hsum : (∑ i : Fin n, (served (c i) r).card) ≤ 8 * n := by
    calc
      _ ≤ ∑ _i : Fin n, 8 :=
        Finset.sum_le_sum (fun i _ => served_card_le_eight (c i) hc.1 hr)
      _ = 8 * n := by simp [Nat.mul_comm]
  have htotal : 41 ≤ 8 * n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard.trans hsum
  omega

end DiskCovering.N21.Lower.Classification.SixCircleCapacity
