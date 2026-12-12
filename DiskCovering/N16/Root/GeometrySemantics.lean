module

public import DiskCovering.N16.Root.Interface
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace DiskCovering.N16.Root
open Geometry.Basic (cross dot length sqNorm vsmul vsub)

open scoped BigOperators
noncomputable section

theorem star_anchor_unit (h : ImportRegular exactRoot) (i : Lower.Candidate.Anchor) :
    sqNorm (Lower.Candidate.starAnchor i) = 1 :=
  Lower.Candidate.starAnchor_sqNorm h i

theorem star_boundary_rods (h : ImportRegular exactRoot) :
    ∀ e : Fin 24, sqDist (Lower.Candidate.star (Lower.Candidate.Input.edges ⟨e.val, by omega⟩).1)
      (Lower.Candidate.star (Lower.Candidate.Input.edges ⟨e.val, by omega⟩).2) = radius^2 :=
  Lower.Candidate.boundary_rods_contact h

theorem star_core_rods_contact (h : ImportRegular exactRoot) :
    ∀ e : Lower.Candidate.Edge, sqDist (Lower.Candidate.star (Lower.Candidate.Input.edges e).1)
      (Lower.Candidate.star (Lower.Candidate.Input.edges e).2) = radius^2 :=
  Lower.Candidate.core_rods_contact h

theorem star_core_rods_length (h : ImportRegular exactRoot) :
    ∀ e : Lower.Candidate.Edge, length (vsub (Lower.Candidate.star (Lower.Candidate.Input.edges e).1)
      (Lower.Candidate.star (Lower.Candidate.Input.edges e).2)) = radius :=
  Lower.Candidate.core_rods_length h

theorem star_contact_part (h : ImportRegular exactRoot) :
    (∀ i : Lower.Candidate.Anchor, sqNorm (Lower.Candidate.starAnchor i) = 1) ∧
    (∀ e : Lower.Candidate.Edge, sqDist (Lower.Candidate.star (Lower.Candidate.Input.edges e).1)
      (Lower.Candidate.star (Lower.Candidate.Input.edges e).2) = radius^2) :=
  ⟨fun i => Lower.Candidate.starAnchor_sqNorm h i, Lower.Candidate.core_rods_contact h⟩

theorem circlePoint_dot_sub (θ : Lower.Candidate.Angle) (i j : Lower.Candidate.Anchor) :
    dot (Lower.Candidate.circlePoint θ i) (Lower.Candidate.circlePoint θ j) =
      Real.cos (θ i - θ j) := by
  dsimp [Lower.Candidate.circlePoint, dot]
  rw [Real.cos_sub]

theorem ordered_star_angles (h : GeometryFiniteFacts) :
    Lower.Candidate.OrderedDomain Lower.Candidate.starAngles := by
  have hvx := h.quadrant.1
  have hvy := h.quadrant.2.1
  have hwx := h.quadrant.2.2.1
  have hwy := h.quadrant.2.2.2
  let av : ℝ := Real.arctan ((pointV exactRoot).1 /
    (pointV exactRoot).2)
  let aw : ℝ := Real.arctan ((pointW exactRoot).1 /
    (pointW exactRoot).2)
  have hratio : (pointV exactRoot).1 /
      (pointV exactRoot).2 <
      (pointW exactRoot).1 / (pointW exactRoot).2 := by
    apply (div_lt_div_iff₀ hvy hwy).2
    have hc := h.successive_cross (⟨1, by decide⟩ : Lower.Candidate.Anchor)
    dsimp [Lower.Candidate.starAnchor, vsmul, cross] at hc
    have hc' : 0 < radius^2 *
        ((pointV exactRoot).2*(pointW exactRoot).1 -
          (pointV exactRoot).1*(pointW exactRoot).2) := by
      have hs := sub_pos.mpr hc
      convert hs using 1; ring
    have hr2 : 0 < radius^2 := sq_pos_of_pos radius_positive
    have hD : 0 < (pointV exactRoot).2*(pointW exactRoot).1 -
        (pointV exactRoot).1*(pointW exactRoot).2 := by
      by_contra hn
      have hm := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr2) (le_of_not_gt hn)
      exact (not_lt_of_ge hm) hc'
    nlinarith [hD]
  have hav0 : 0 ≤ av := by
    dsimp [av]
    exact Real.arctan_nonneg.mpr (le_of_lt (div_pos hvx hvy))
  have haw0 : 0 ≤ aw := by
    dsimp [aw]
    exact Real.arctan_nonneg.mpr (le_of_lt (div_pos hwx hwy))
  have havpi : av < Real.pi/2 := by
    dsimp [av]
    exact Real.arctan_lt_pi_div_two _
  have hawpi : aw < Real.pi/2 := by
    dsimp [aw]
    exact Real.arctan_lt_pi_div_two _
  have havw : av < aw := by
    dsimp [av, aw]
    exact Real.arctan_strictMono hratio
  dsimp [av, aw] at hav0 haw0 havpi hawpi havw
  have hvratio0 : 0 ≤ (pointV exactRoot).1 / (pointV exactRoot).2 :=
    le_of_lt (div_pos hvx hvy)
  have hwratio0 : 0 ≤ (pointW exactRoot).1 / (pointW exactRoot).2 :=
    le_of_lt (div_pos hwx hwy)
  have hangle := Lower.Candidate.star_angles_circlePoint h.regular hvx hvy hwx hwy
  let next (i : Lower.Candidate.Anchor) : Lower.Candidate.Anchor :=
    ⟨(i.val+1)%12, Nat.mod_lt _ (by decide)⟩
  have hcos : ∀ i : Lower.Candidate.Anchor,
      Real.cos (Lower.Candidate.starAngles i - Lower.Candidate.starAngles (next i)) =
        Real.cos (Lower.Candidate.gap Lower.Candidate.starAngles i) := by
    intro i
    by_cases hi : i.val+1 < 12
    · have hnext : Lower.Candidate.extendedAngle Lower.Candidate.starAngles (i.val+1) =
          Lower.Candidate.starAngles (next i) := by
        have hmod : (i.val+1)%12 = i.val+1 := Nat.mod_eq_of_lt hi
        simp [Lower.Candidate.extendedAngle, next, hi, hmod]
      have harg : Lower.Candidate.starAngles i - Lower.Candidate.starAngles (next i) =
          -Lower.Candidate.gap Lower.Candidate.starAngles i := by
        have hcur : Lower.Candidate.extendedAngle Lower.Candidate.starAngles i.val =
            Lower.Candidate.starAngles i := by simp [Lower.Candidate.extendedAngle]
        simp [Lower.Candidate.gap, hnext, hcur]
      rw [harg, Real.cos_neg]
    · have hilast : i = ⟨11, by decide⟩ := by
        have hilt := i.isLt
        have hge : 12 ≤ i.val+1 := Nat.le_of_not_gt hi
        have hval : i.val = 11 := by omega
        exact Fin.ext hval
      subst i
      simp [next, Lower.Candidate.gap, Lower.Candidate.extendedAngle, Lower.Candidate.starAngles,
        Real.cos_two_pi_sub]
  have hdot : ∀ i : Lower.Candidate.Anchor,
      Real.cos (Lower.Candidate.Input.cap : ℝ) <
        Real.cos (Lower.Candidate.gap Lower.Candidate.starAngles i) := by
    intro i
    let j : Lower.Candidate.Anchor := next i
    have hs := h.short_gap_dot i
    have hi := hangle i
    have hj := hangle j
    rw [← hi, ← hj] at hs
    rw [circlePoint_dot_sub] at hs
    rw [hcos i] at hs
    exact hs
  refine ⟨?_, ?_⟩
  · simp [Lower.Candidate.starAngles]
  · intro i
    have hnonneg : 0 ≤ Lower.Candidate.gap Lower.Candidate.starAngles i := by
      fin_cases i <;>
        simp [Lower.Candidate.gap, Lower.Candidate.extendedAngle, Lower.Candidate.starAngles] <;>
        nlinarith [hvratio0, hwratio0, hav0, haw0, havpi, hawpi, havw, Real.pi_pos]
    have hpi : Lower.Candidate.gap Lower.Candidate.starAngles i ≤ Real.pi := by
      fin_cases i <;>
        simp [Lower.Candidate.gap, Lower.Candidate.extendedAngle, Lower.Candidate.starAngles] <;>
        nlinarith [hvratio0, hwratio0, hav0, haw0, havpi, hawpi, havw, Real.pi_pos]
    have hcap0 : 0 ≤ (Lower.Candidate.Input.cap : ℝ) := h.cap_range.1.le
    have hle : Lower.Candidate.gap Lower.Candidate.starAngles i ≤
        (Lower.Candidate.Input.cap : ℝ) := by
      by_contra hnot
      have hcaple : (Lower.Candidate.Input.cap : ℝ) ≤
          Lower.Candidate.gap Lower.Candidate.starAngles i := le_of_lt (lt_of_not_ge hnot)
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hcap0 hpi hcaple
      exact (not_lt_of_ge hcos) (hdot i)
    exact ⟨hnonneg, hle⟩

theorem star_geometry_fixed_part (h : GeometryFiniteFacts) :
    (∀ i : Lower.Candidate.Anchor, sqNorm (Lower.Candidate.starAnchor i) = 1) ∧
    (∀ e : Lower.Candidate.Edge, sqDist (Lower.Candidate.star (Lower.Candidate.Input.edges e).1)
      (Lower.Candidate.star (Lower.Candidate.Input.edges e).2) = radius^2) ∧
    (∀ i : Lower.Candidate.Anchor,
      Lower.Candidate.circlePoint Lower.Candidate.starAngles i = Lower.Candidate.starAnchor i) := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun i => Lower.Candidate.starAnchor_sqNorm h.regular i
  · exact Lower.Candidate.core_rods_contact h.regular
  · exact Lower.Candidate.star_angles_circlePoint h.regular h.quadrant.1 h.quadrant.2.1
      h.quadrant.2.2.1 h.quadrant.2.2.2

theorem star_geometry_of_facts (h : GeometryFiniteFacts) : StarGeometryGoal := by
  obtain ⟨hu, hc, ha⟩ := star_geometry_fixed_part h
  exact ⟨hu, hc, ha, ordered_star_angles h⟩

theorem root_geometry_task_of_facts : RootGeometryTask :=
  fun h => star_geometry_of_facts h

end
end DiskCovering.N16.Root
