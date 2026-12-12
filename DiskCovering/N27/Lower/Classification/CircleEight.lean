module

public import DiskCovering.N27.Lower.Classification.Bundle00
meta import DiskCovering.N27.Lower.Classification.Bundle00
public import DiskCovering.Geometry.Circle.CircleSampleCount
meta import DiskCovering.Geometry.Circle.CircleSampleCount
public import DiskCovering.Exact.Interval.ScalarTrigInterval
meta import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section


/-!
# Eight disks are needed for the central circle

Seventy-eight actual circle points provide the witness.  One disk below the
comparison radius serves at most eleven of them.  The finite cardinal bound
uses a signed cyclic offset and a genuine integer interval, so it does not
enumerate twelve-tuples or assume that the served samples are consecutive.
-/

namespace DiskCovering.N27.Lower.Classification
open DiskCovering.N27.Root (upperRadiusQ upperRadius_pos upperRadius)
open Geometry.Basic (restrictCenters sqDist_eq sqNorm vsmul)
open Geometry.Radial (radialProjectionAt)
namespace CircleEight

open Geometry.UnitDiskVoronoi
open scoped BigOperators

abbrev Sample := Fin 78

def far (i j : Sample) : Prop :=
  (11 ≤ (i.val : ℤ) - j.val ∧ (i.val : ℤ) - j.val ≤ 67) ∨
  (11 ≤ (j.val : ℤ) - i.val ∧ (j.val : ℤ) - i.val ≤ 67)

instance (i j : Sample) : Decidable (far i j) := by
  unfold far
  infer_instance

def offset (p q : Sample) : ℤ :=
  let d := (q.val : ℤ) - p.val
  if d < -39 then d + 78 else if 39 < d then d - 78 else d

theorem offset_injective (p : Sample) : Function.Injective (offset p) := by
  intro q r hqr
  have hp := p.isLt
  have hq := q.isLt
  have hr := r.isLt
  apply Fin.ext
  simp only [offset] at hqr
  split_ifs at hqr <;> omega

theorem offset_pair_le (p q r : Sample)
    (_hpq : ¬ far p q) (hpr : ¬ far p r) (hqr : ¬ far q r) :
    |offset p q - offset p r| ≤ 10 := by
  have hp := p.isLt
  have hq := q.isLt
  have hr := r.isLt
  unfold far at _hpq hpr hqr
  simp only [offset]
  split_ifs <;> rw [abs_le] <;> constructor <;> omega

theorem no_far_card_le (S : Finset Sample)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, ¬ far i j) : S.card ≤ 11 := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp⟩ := hS
    let T : Finset ℤ := S.image (offset p)
    have hcard : T.card = S.card :=
      Finset.card_image_of_injective S (offset_injective p)
    have hT : T.Nonempty := ⟨offset p p, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    let lo := T.min' hT
    let hi := T.max' hT
    have hlo : lo ∈ T := Finset.min'_mem T hT
    have hhi : hi ∈ T := Finset.max'_mem T hT
    have hlohi : lo ≤ hi := Finset.min'_le T hi hhi
    obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hhi
    obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hlo
    have hwidth := offset_pair_le p q r (hpair p hp q hq)
      (hpair p hp r hr) (hpair q hq r hr)
    rw [hqeq, hreq, abs_of_nonneg (sub_nonneg.mpr hlohi)] at hwidth
    have hsub : T ⊆ Finset.Icc lo hi := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le T x hx, Finset.le_max' T x hx⟩
    have hinterval : (Finset.Icc lo hi).card ≤ 11 := by
      rw [Int.card_Icc]
      have hnonneg : 0 ≤ hi + 1 - lo := by omega
      have hcast : ((hi + 1 - lo).toNat : ℤ) ≤ 11 := by
        rw [Int.toNat_of_nonneg hnonneg]
        omega
      exact_mod_cast hcast
    have hcount := (Finset.card_le_card hsub).trans hinterval
    omega
  · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [hEmpty]

def turn (i : Sample) : ℚ := (i.val : ℚ) / 78

def check : Bool := (List.finRange 78).all fun i =>
  (List.finRange 78).all fun j =>
    if far i j then Exact.Interval.RationalTrig.checkCosTurn |turn i - turn j| (-2) (12649 / 20000)
    else true

theorem actual_check : check = true := by native_decide

noncomputable def point (i : Sample) : Point := boundaryPoint (turn i : ℝ)

theorem point_unit (i : Sample) : sqNorm (point i) = 1 := boundaryPoint_sqNorm _

theorem far_distance {i j : Sample} (hij : far i j) :
    (7351 / 10000 : ℝ) ≤ sqDist (point i) (point j) := by
  have hi := List.all_eq_true.mp actual_check i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  have hcheck :
      Exact.Interval.RationalTrig.checkCosTurn |turn i - turn j| (-2) (12649 / 20000) = true := by
    simpa only [ite_eq_left hij] using hj
  have hbound := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hcheck).2
  have hcos :
      Real.cos (2 * Real.pi * ((turn i : ℝ) - (turn j : ℝ))) ≤ 12649 / 20000 := by
    have habs : 2 * Real.pi * |((turn i : ℝ) - (turn j : ℝ))| =
        |2 * Real.pi * ((turn i : ℝ) - (turn j : ℝ))| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    push_cast at hbound
    rw [habs, Real.cos_abs] at hbound
    exact hbound
  unfold point
  rw [sqDist_eq, boundaryPoint_sqNorm, boundaryPoint_sqNorm, boundaryPoint_dot]
  linarith

noncomputable def served (c : Point) (r : ℝ) : Finset Sample := by
  classical
  exact Finset.univ.filter fun i => sqDist (point i) c ≤ r ^ 2

theorem served_card_le_eleven (c : Point) {r : ℝ}
    (hr : 4 * r ^ 2 < 7351 / 10000) : (served c r).card ≤ 11 := by
  classical
  apply no_far_card_le
  intro i hi j hj hij
  have hdi : sqDist (point i) c ≤ r ^ 2 := (Finset.mem_filter.mp hi).2
  have hdj : sqDist (point j) c ≤ r ^ 2 := (Finset.mem_filter.mp hj).2
  have hlow := far_distance hij
  have hupp := Geometry.Circle.CircleSampleCount.same_disk_distance hdi hdj
  linarith

theorem eight_le_of_circle_cover {n : ℕ} (c : Fin n → Point) {r : ℝ}
    (hr : 4 * r ^ 2 < 7351 / 10000)
    (hc : ∀ p : Point, sqNorm p = 1 → ∃ i, sqDist p (c i) ≤ r ^ 2) : 8 ≤ n := by
  classical
  have hcover : Finset.univ.biUnion (fun i : Fin n => served (c i) r) =
      (Finset.univ : Finset Sample) := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, served,
      Finset.mem_filter]
    exact ⟨fun _ => trivial, fun _ => hc (point j) (point_unit j)⟩
  have hcard : (Finset.univ.biUnion (fun i : Fin n => served (c i) r)).card ≤
      ∑ i : Fin n, (served (c i) r).card := Finset.card_biUnion_le
  rw [hcover] at hcard
  have hsum : (∑ i : Fin n, (served (c i) r).card) ≤ 11 * n := by
    calc
      _ ≤ ∑ _i : Fin n, 11 :=
        Finset.sum_le_sum (fun i _ => served_card_le_eleven (c i) hr)
      _ = 11 * n := by simp [Nat.mul_comm]
  have hn : 78 ≤ 11 * n := by simpa using hcard.trans hsum
  omega

theorem upper_ratio_squared :
    4 * (upperRadius / centralRadius) ^ 2 < 7351 / 10000 := by
  norm_num [upperRadius, upperRadiusQ, centralRadius]

end CircleEight

namespace ActualCompetitor

open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchBarrier

/-- Eight labels in the actual block interface.  Only their original disks,
the common radial projection, and 78 true circle points are used. -/
theorem interfaceShell_ge_eight {R : ℝ} (C : ActualCompetitor R) :
    8 ≤ C.interfaceShell.card := by
  classical
  let : NeZero C.siteCount := ⟨ne_of_gt C.prepared.positive⟩
  let centers : Fin C.interfaceShell.card → Point := fun j =>
    vsmul (1 / centralRadius)
      (radialProjectionAt centralRadius (restrictCenters C.centers C.interfaceShell j))
  have hr0 : 0 ≤ C.coveringRadius / centralRadius :=
    div_nonneg C.radius_nonneg centralRadius_pos.le
  have hU0 : 0 ≤ upperRadius / centralRadius :=
    div_nonneg upperRadius_pos.le centralRadius_pos.le
  have hrU : C.coveringRadius / centralRadius < upperRadius / centralRadius :=
    div_lt_div_of_pos_right C.below_upper centralRadius_pos
  apply DiskCovering.N27.Lower.Classification.CircleEight.eight_le_of_circle_cover centers
    (show 4 * (C.coveringRadius / centralRadius) ^ 2 < 7351 / 10000 from by
      nlinarith [DiskCovering.N27.Lower.Classification.CircleEight.upper_ratio_squared])
  intro u hu
  obtain ⟨i, hi, hui⟩ := projected_circle_cover C.cutData C.prepared.cover
    centralRadius_pos centralRadius_le_one C.central_margin C.shell_farther_than_radius u hu
  let j : Fin C.interfaceShell.card := C.interfaceShell.equivFin ⟨i, hi⟩
  refine ⟨j, ?_⟩
  simpa [centers, restrictCenters, j] using hui

end ActualCompetitor



end DiskCovering.N27.Lower.Classification
