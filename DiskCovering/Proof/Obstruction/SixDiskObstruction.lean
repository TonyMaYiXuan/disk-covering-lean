module

public import DiskCovering.Geometry.UnitDiskVoronoi.Circle
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Data.Int.Interval
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-!
A finite geometric proof that six disks of radius at most 13/25 cannot
cover the unit disk.  Forty actual circle points suffice: an arbitrary disk
serves at most seven, and a disk that also serves the origin serves at most
four.  Five times seven plus four is 39.

Only integer circle-order facts and rational trigonometric enclosures are
checked by computation.  The cardinality and Euclidean transports are proved
for arbitrary real centers.  No circle measure, sampled inference about a
continuous capacity function, or fixed-center assumption is used.
-/

namespace DiskCovering.Proof.Obstruction.SixDiskObstruction
open Geometry.Basic (sqDist_eq sqNorm sqNorm_nonneg unitDisk_iff vadd vsmul vsub)

open Geometry.UnitDiskVoronoi
open scoped BigOperators

abbrev Sample := Fin 40

def clockwise (i j : Sample) : ℕ := (j.val+40-i.val)%40

def near (width : ℕ) (i j : Sample) : Prop :=
  clockwise i j ≤ width ∨ clockwise j i ≤ width

instance (width : ℕ) (i j : Sample) : Decidable (near width i j) := by
  unfold near
  infer_instance

def chart (anchor i : Sample) : ℤ :=
  if clockwise anchor i ≤ 20 then (clockwise anchor i : ℤ)
  else (clockwise anchor i : ℤ)-40

theorem chart_injective (anchor : Sample) : Function.Injective (chart anchor) := by
  have h : ∀ a i j : Sample, chart a i=chart a j → i=j := by native_decide
  exact h anchor

theorem chart_span_three : ∀ a i j : Sample,
    near 3 a i → near 3 a j → near 3 i j → chart a i-chart a j ≤ 3 := by
  native_decide

theorem chart_span_six : ∀ a i j : Sample,
    near 6 a i → near 6 a j → near 6 i j → chart a i-chart a j ≤ 6 := by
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

def turn (i : Sample) : ℚ := (i.val : ℚ)/40

def cosineCheck (width : ℕ) (upper : ℚ) : Bool :=
  (List.finRange 40).all fun i => (List.finRange 40).all fun j =>
    if near width i j then true
    else Exact.Interval.RationalTrig.checkCosTurn |turn i-turn j| (-2) upper

theorem ordinary_cosine_check : cosineCheck 6 (91/200) = true := by
  native_decide

theorem origin_cosine_check : cosineCheck 3 (81/100) = true := by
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

/-- The common ball contains the origin and two unit points.  The weights
1/2,1/4,1/4 give this exact variance inequality, valid even in degeneracies. -/
theorem origin_pair_distance {p q c : Point} {r : ℝ}
    (hpUnit : sqNorm p=1) (hqUnit : sqNorm q=1)
    (hzero : sqNorm c ≤ r^2) (hp : sqDist p c ≤ r^2) (hq : sqDist q c ≤ r^2) :
    sqDist p q ≤ 16*r^2-4 := by
  have hn := sqNorm_nonneg (vsub (vsmul 4 c) (vadd p q))
  have hid : 8*sqNorm c+4*sqDist p c+4*sqDist q c =
      2*sqNorm p+2*sqNorm q+sqDist p q+
        sqNorm (vsub (vsmul 4 c) (vadd p q)) := by
    unfold sqNorm sqDist vsub vsmul vadd
    ring
  rw [hpUnit, hqUnit] at hid
  nlinarith

noncomputable def served (c : Point) (r : ℝ) : Finset Sample :=
  Finset.univ.filter fun i => sqDist (point i) c ≤ r^2

theorem radius_square_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 13/25) :
    r^2 ≤ (169/625 : ℝ) := by
  have hprod := mul_nonneg hr0 (sub_nonneg.mpr hr)
  nlinarith [sq_nonneg (r-13/25)]

theorem served_card_le_seven (c : Point) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 13/25) : (served c r).card ≤ 7 := by
  apply cardinality_of_chart 6 chart_span_six
  intro i hi j hj
  by_contra hfar
  have hlow := distance_of_not_near 6 (91/200) ordinary_cosine_check hfar
  have hhi := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hrsq := radius_square_le hr0 hr
  norm_num at hlow
  nlinarith

theorem served_origin_card_le_four (c : Point) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 13/25) (hzero : sqNorm c ≤ r^2) :
    (served c r).card ≤ 4 := by
  apply cardinality_of_chart 3 chart_span_three
  intro i hi j hj
  by_contra hfar
  have hlow := distance_of_not_near 3 (81/100) origin_cosine_check hfar
  have hhi := origin_pair_distance (point_unit i) (point_unit j) hzero
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hrsq := radius_square_le hr0 hr
  norm_num at hlow
  nlinarith

/-- The complete obstruction holds for arbitrary disk centers and includes
equality at 13/25.  The origin-serving disk is chosen from the given cover. -/
theorem seven_le_of_cover {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hr : r ≤ 13/25) : 7 ≤ n := by
  classical
  obtain ⟨central, hcentral⟩ := hc.2 (0,0) (by norm_num [inUnitDisk, sqDist])
  have hzero : sqNorm (c central) ≤ r^2 := by
    simpa [sqDist, sqNorm] using hcentral
  have hcover : Finset.univ.biUnion (fun i : Fin n => served (c i) r) =
      (Finset.univ : Finset Sample) := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, served, Finset.mem_filter]
    constructor
    · intro h
      trivial
    · intro h
      exact hc.2 (point j) ((unitDisk_iff (point j)).mpr (by rw [point_unit]))
  have hcard : (Finset.univ.biUnion (fun i : Fin n => served (c i) r)).card ≤
      ∑ i : Fin n, (served (c i) r).card := Finset.card_biUnion_le
  rw [hcover] at hcard
  have hcardZ : (40 : ℤ) ≤ ∑ i : Fin n, ((served (c i) r).card : ℤ) := by
    exact_mod_cast hcard
  have hpoint (i : Fin n) : ((served (c i) r).card : ℤ) ≤
      7-(if i=central then 3 else 0) := by
    by_cases heq : i=central
    · subst i
      simpa using (show ((served (c central) r).card : ℤ) ≤ 4 by
        exact_mod_cast served_origin_card_le_four (c central) hc.1 hr hzero)
    · simp only [ite_eq_right heq, sub_zero]
      exact_mod_cast served_card_le_seven (c i) hc.1 hr
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  have hsum' : (∑ i : Fin n, ((served (c i) r).card : ℤ)) ≤ 7*(n : ℤ)-3 := by
    simpa [Finset.sum_sub_distrib, mul_comm] using hsum
  have hnZ : (7 : ℤ) ≤ n := by omega
  exact_mod_cast hnZ

end DiskCovering.Proof.Obstruction.SixDiskObstruction
