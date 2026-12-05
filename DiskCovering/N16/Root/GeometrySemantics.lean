module

public import DiskCovering.N16.Root.Interface
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace DiskCovering.N16.Root

open scoped BigOperators
noncomputable section

theorem star_anchor_unit (h : ImportRegular exactRoot) (i : Candidate.Anchor) :
    sqNorm (Candidate.starAnchor i) = 1 :=
  Candidate.starAnchor_sqNorm h i

theorem star_boundary_rods (h : ImportRegular exactRoot) :
    ∀ e : Fin 24, sqDist (Candidate.star (Candidate.Input.edges ⟨e.val, by omega⟩).1)
      (Candidate.star (Candidate.Input.edges ⟨e.val, by omega⟩).2) = radius^2 :=
  Candidate.boundary_rods_contact h

theorem star_core_rods_contact (h : ImportRegular exactRoot) :
    ∀ e : Candidate.Edge, sqDist (Candidate.star (Candidate.Input.edges e).1)
      (Candidate.star (Candidate.Input.edges e).2) = radius^2 :=
  Candidate.core_rods_contact h

theorem star_core_rods_length (h : ImportRegular exactRoot) :
    ∀ e : Candidate.Edge, length (vsub (Candidate.star (Candidate.Input.edges e).1)
      (Candidate.star (Candidate.Input.edges e).2)) = radius :=
  Candidate.core_rods_length h

theorem star_contact_part (h : ImportRegular exactRoot) :
    (∀ i : Candidate.Anchor, sqNorm (Candidate.starAnchor i) = 1) ∧
    (∀ e : Candidate.Edge, sqDist (Candidate.star (Candidate.Input.edges e).1)
      (Candidate.star (Candidate.Input.edges e).2) = radius^2) :=
  ⟨fun i => Candidate.starAnchor_sqNorm h i, Candidate.core_rods_contact h⟩

theorem circlePoint_dot_sub (θ : Candidate.Angle) (i j : Candidate.Anchor) :
    dot (Candidate.circlePoint θ i) (Candidate.circlePoint θ j) =
      Real.cos (θ i - θ j) := by
  dsimp [Candidate.circlePoint, dot]
  rw [Real.cos_sub]

theorem ordered_star_angles (h : GeometryFiniteFacts) :
    Candidate.OrderedDomain Candidate.starAngles := by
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
    have hc := h.successive_cross (⟨1, by decide⟩ : Candidate.Anchor)
    dsimp [Candidate.starAnchor, vsmul, cross] at hc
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
  have hangle := Candidate.star_angles_circlePoint h.regular hvx hvy hwx hwy
  let next (i : Candidate.Anchor) : Candidate.Anchor :=
    ⟨(i.val+1)%12, Nat.mod_lt _ (by decide)⟩
  have hcos : ∀ i : Candidate.Anchor,
      Real.cos (Candidate.starAngles i - Candidate.starAngles (next i)) =
        Real.cos (Candidate.gap Candidate.starAngles i) := by
    intro i
    by_cases hi : i.val+1 < 12
    · have hnext : Candidate.extendedAngle Candidate.starAngles (i.val+1) =
          Candidate.starAngles (next i) := by
        have hmod : (i.val+1)%12 = i.val+1 := Nat.mod_eq_of_lt hi
        simp [Candidate.extendedAngle, next, hi, hmod]
      have harg : Candidate.starAngles i - Candidate.starAngles (next i) =
          -Candidate.gap Candidate.starAngles i := by
        have hcur : Candidate.extendedAngle Candidate.starAngles i.val =
            Candidate.starAngles i := by simp [Candidate.extendedAngle]
        simp [Candidate.gap, hnext, hcur]
      rw [harg, Real.cos_neg]
    · have hilast : i = ⟨11, by decide⟩ := by
        have hilt := i.isLt
        have hge : 12 ≤ i.val+1 := Nat.le_of_not_gt hi
        have hval : i.val = 11 := by omega
        exact Fin.ext hval
      subst i
      simp [next, Candidate.gap, Candidate.extendedAngle, Candidate.starAngles,
        Real.cos_two_pi_sub]
  have hdot : ∀ i : Candidate.Anchor,
      Real.cos (Candidate.Input.cap : ℝ) <
        Real.cos (Candidate.gap Candidate.starAngles i) := by
    intro i
    let j : Candidate.Anchor := next i
    have hs := h.short_gap_dot i
    have hi := hangle i
    have hj := hangle j
    rw [← hi, ← hj] at hs
    rw [circlePoint_dot_sub] at hs
    rw [hcos i] at hs
    exact hs
  refine ⟨?_, ?_⟩
  · simp [Candidate.starAngles]
  · intro i
    have hnonneg : 0 ≤ Candidate.gap Candidate.starAngles i := by
      fin_cases i <;>
        simp [Candidate.gap, Candidate.extendedAngle, Candidate.starAngles] <;>
        nlinarith [hvratio0, hwratio0, hav0, haw0, havpi, hawpi, havw, Real.pi_pos]
    have hpi : Candidate.gap Candidate.starAngles i ≤ Real.pi := by
      fin_cases i <;>
        simp [Candidate.gap, Candidate.extendedAngle, Candidate.starAngles] <;>
        nlinarith [hvratio0, hwratio0, hav0, haw0, havpi, hawpi, havw, Real.pi_pos]
    have hcap0 : 0 ≤ (Candidate.Input.cap : ℝ) := h.cap_range.1.le
    have hle : Candidate.gap Candidate.starAngles i ≤
        (Candidate.Input.cap : ℝ) := by
      by_contra hnot
      have hcaple : (Candidate.Input.cap : ℝ) ≤
          Candidate.gap Candidate.starAngles i := le_of_lt (lt_of_not_ge hnot)
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hcap0 hpi hcaple
      exact (not_lt_of_ge hcos) (hdot i)
    exact ⟨hnonneg, hle⟩

theorem star_geometry_fixed_part (h : GeometryFiniteFacts) :
    (∀ i : Candidate.Anchor, sqNorm (Candidate.starAnchor i) = 1) ∧
    (∀ e : Candidate.Edge, sqDist (Candidate.star (Candidate.Input.edges e).1)
      (Candidate.star (Candidate.Input.edges e).2) = radius^2) ∧
    (∀ i : Candidate.Anchor,
      Candidate.circlePoint Candidate.starAngles i = Candidate.starAnchor i) := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun i => Candidate.starAnchor_sqNorm h.regular i
  · exact Candidate.core_rods_contact h.regular
  · exact Candidate.star_angles_circlePoint h.regular h.quadrant.1 h.quadrant.2.1
      h.quadrant.2.2.1 h.quadrant.2.2.2

theorem star_geometry_of_facts (h : GeometryFiniteFacts) : StarGeometryGoal := by
  obtain ⟨hu, hc, ha⟩ := star_geometry_fixed_part h
  exact ⟨hu, hc, ha, ordered_star_angles h⟩

theorem root_geometry_task_of_facts : RootGeometryTask :=
  fun h => star_geometry_of_facts h

end
end DiskCovering.N16.Root
