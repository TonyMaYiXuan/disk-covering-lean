module

public import DiskCovering.N27.Root.Constants
meta import DiskCovering.N27.Root.Constants
public import DiskCovering.Geometry.Circle.CircleSampleCount
meta import DiskCovering.Geometry.Circle.CircleSampleCount
public import DiskCovering.Geometry.UnitDiskVoronoi.Voronoi
meta import DiskCovering.Geometry.UnitDiskVoronoi.Voronoi
public import DiskCovering.Geometry.Basic.Irredundant
meta import DiskCovering.Geometry.Basic.Irredundant
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
meta import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
public import DiskCovering.Exact.Interval.ScalarTrigInterval
meta import DiskCovering.Exact.Interval.ScalarTrigInterval
public import Mathlib.Tactic

@[expose] public section


/-!
A complete finite-witness route from the original cover to fourteen actual
boundary owners. Forty equally spaced unit-circle points suffice. A disk of
radius at most the actual rational comparison ceiling serves at most three.

No general position, symmetry, connected responsibility arc, prescribed
owner order, or central-block assumption is used. The Voronoi minimizer at
each sample is an actual original label in `unitBoundaryCells`.
-/

namespace DiskCovering.N27.Lower.Classification.BoundaryCount
open DiskCovering.N27.Root (upperRadius upperRadiusQ upperRadius_pos upperRadius_lt_quarter four_upperRadius_sq_lt)
open Geometry.UnitDiskVoronoi (cell_distance_le closest_cell_exists unitBoundaryCells)
open Geometry.Basic (sqDist_eq sqNorm unitDisk_iff)

open Geometry.UnitDiskVoronoi
open scoped BigOperators

abbrev Sample := Fin 40

def far (i j : Sample) : Prop :=
  (3 ≤ (i.val : ℤ) - j.val ∧ (i.val : ℤ) - j.val ≤ 37) ∨
  (3 ≤ (j.val : ℤ) - i.val ∧ (j.val : ℤ) - i.val ≤ 37)

instance (i j : Sample) : Decidable (far i j) := by
  unfold far
  infer_instance

def turn (i : Sample) : ℚ := (i.val : ℚ) / 40

/-- A pure rational gate. The harmless lower bound -2 also handles the
exact antipodal sample without requiring a Taylor interval endpoint -1. -/
def check : Bool := (List.finRange 40).all fun i =>
  (List.finRange 40).all fun j =>
    if far i j then Exact.Interval.RationalTrig.checkCosTurn |turn i - turn j| (-2) (893 / 1000)
    else true

theorem actual_check : check = true := by native_decide

/-- Integer cyclic order alone forces a separated pair among four labels. -/
theorem four_have_far (i j k l : Sample)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    far i j ∨ far i k ∨ far i l ∨ far j k ∨ far j l ∨ far k l := by
  have hival := i.isLt
  have hjval := j.isLt
  have hkval := k.isLt
  have hlval := l.isLt
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hik' : i.val ≠ k.val := fun h => hik (Fin.ext h)
  have hil' : i.val ≠ l.val := fun h => hil (Fin.ext h)
  have hjk' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  have hjl' : j.val ≠ l.val := fun h => hjl (Fin.ext h)
  have hkl' : k.val ≠ l.val := fun h => hkl (Fin.ext h)
  unfold far
  omega

noncomputable def point (i : Sample) : Point := boundaryPoint (turn i : ℝ)

theorem point_unit (i : Sample) : sqNorm (point i) = 1 :=
  boundaryPoint_sqNorm _

theorem far_distance {i j : Sample} (hij : far i j) :
    (107 / 500 : ℝ) ≤ sqDist (point i) (point j) := by
  have hi := List.all_eq_true.mp actual_check i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  have hcheck :
      Exact.Interval.RationalTrig.checkCosTurn |turn i - turn j| (-2) (893 / 1000) = true := by
    simpa only [ite_eq_left hij] using hj
  have hbound := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hcheck).2
  have hcos :
      Real.cos (2 * Real.pi * ((turn i : ℝ) - (turn j : ℝ))) ≤ 893 / 1000 := by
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

theorem served_card_le_three (c : Point) {r : ℝ}
    (hr : 4 * r ^ 2 < 107 / 500) : (served c r).card ≤ 3 := by
  classical
  by_contra! hlarge
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (served c r).card by omega)
  have hthree : 2 < ((served c r).erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    omega
  obtain ⟨j, hj, k, hk, l, hl, hjk, hjl, hkl⟩ := Finset.two_lt_card.mp hthree
  have hj' := Finset.mem_erase.mp hj
  have hk' := Finset.mem_erase.mp hk
  have hl' := Finset.mem_erase.mp hl
  have hdi : sqDist (point i) c ≤ r ^ 2 := (Finset.mem_filter.mp hi).2
  have hdj : sqDist (point j) c ≤ r ^ 2 := (Finset.mem_filter.mp hj'.2).2
  have hdk : sqDist (point k) c ≤ r ^ 2 := (Finset.mem_filter.mp hk'.2).2
  have hdl : sqDist (point l) c ≤ r ^ 2 := (Finset.mem_filter.mp hl'.2).2
  have hno (a b : Sample) (ha : sqDist (point a) c ≤ r ^ 2)
      (hb : sqDist (point b) c ≤ r ^ 2) (hab : far a b) : False := by
    have hlow := far_distance hab
    have hupp := Geometry.Circle.CircleSampleCount.same_disk_distance ha hb
    linarith
  rcases four_have_far i j k l hj'.1.symm hk'.1.symm hl'.1.symm hjk hjl hkl with
    h | h | h | h | h | h
  · exact hno i j hdi hdj h
  · exact hno i k hdi hdk h
  · exact hno i l hdi hdl h
  · exact hno j k hdj hdk h
  · exact hno j l hdj hdl h
  · exact hno k l hdk hdl h

/-- An exact finite cover count, valid for arbitrary centers. -/
theorem fourteen_le_of_circle_cover {n : ℕ} (c : Fin n → Point) {r : ℝ}
    (hr : 4 * r ^ 2 < 107 / 500)
    (hc : ∀ p : Point, sqNorm p = 1 → ∃ i, sqDist p (c i) ≤ r ^ 2) :
    14 ≤ n := by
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
  have hsum : (∑ i : Fin n, (served (c i) r).card) ≤ 3 * n := by
    calc
      _ ≤ ∑ _i : Fin n, 3 := Finset.sum_le_sum (fun i _ => served_card_le_three (c i) hr)
      _ = 3 * n := by simp [Nat.mul_comm]
  have hn : 40 ≤ 3 * n := by simpa using hcard.trans hsum
  omega

/-- Every true boundary point has a nearest original label, and that label
is an actual owner. The cover hypothesis supplies its distance bound. -/
theorem boundaryOwners_ge_fourteen {n : ℕ} [NeZero n] {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hr : r ≤ upperRadius) :
    14 ≤ (unitBoundaryCells c).card := by
  classical
  have hr2 : r ^ 2 ≤ upperRadius ^ 2 := by
    nlinarith [hc.1, upperRadius_pos]
  have hsmall : 4 * r ^ 2 < 107 / 500 := by
    nlinarith [four_upperRadius_sq_lt]
  let owners := unitBoundaryCells c
  let d : Fin owners.card → Point := fun j => c (owners.equivFin.symm j).val
  apply fourteen_le_of_circle_cover d hsmall
  intro p hp
  have hpDisk : inUnitDisk p := (unitDisk_iff p).mpr hp.le
  obtain ⟨i, hi⟩ := closest_cell_exists c p hpDisk
  have hiOwner : i ∈ owners := by
    change i ∈ unitBoundaryCells c
    simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p, hp, hi⟩
  let j : Fin owners.card := owners.equivFin ⟨i, hiOwner⟩
  refine ⟨j, ?_⟩
  simpa [d, j] using cell_distance_le hc hi

/-- One exact rational sine gate proves the only analytic constant needed
for the central nine-disk obstruction. -/
theorem sine_gate :
    Exact.Interval.RationalTrig.checkSinRadian (89 / 200) (43 / 100) (431 / 1000) = true := by
  native_decide

theorem arcsin_43_div_100_le : Real.arcsin (43 / 100) ≤ 89 / 200 := by
  have hs := (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ sine_gate).1
  norm_num at hs
  apply (Real.arcsin_le_iff_le_sin
    (show (43 / 100 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)
    (show (89 / 200 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩)).2
  exact hs

theorem seven_arcsin_lt_pi {r : ℝ} (hr : r ≤ 43 / 100) :
    7 * Real.arcsin r < Real.pi := by
  have ha := (Real.arcsin_le_arcsin hr).trans arcsin_43_div_100_le
  have hp := Real.pi_gt_d20
  norm_num at hp
  linarith

/-- A self-contained nine-disk lower bound in the range actually consumed
by the central cover. Only the public normalization and true boundary cycle
are used; no optimality theorem for another disk count is imported. -/
theorem nine_le_of_cover_lt_43_div_100 {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hr : r < 43 / 100) : 9 ≤ n := by
  obtain ⟨s, moved, _hrs, hs, hnorm⟩ :=
    Geometry.Radial.RadialNormalization.strict_cover_has_radial_general_position hc hr (by norm_num)
  have hhalf : s < 1 / 2 := by linarith
  obtain ⟨C⟩ := Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.boundaryCycle_exists hnorm hhalf
  have hlo := Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity.boundary_count_gt
    C hnorm hhalf 7 (seven_arcsin_lt_pi hs.le)
  have hhi := Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity.boundary_count_lt_center_count
    C hnorm hhalf
  omega

/-- The original, physical non-owner centers cover a central disk. Its
rescaling has radius below 43/100 at the actual comparison ceiling. -/
theorem interiorSites_ge_nine {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hr : r < upperRadius) :
    9 ≤ (Geometry.Rod.TwoLayerBoundaryCount.interiorSites c).card := by
  let L : ℝ := 1 - 2 * upperRadius
  have hL0 : 0 < L := by
    dsimp [L]
    linarith [upperRadius_lt_quarter]
  have hL1 : L ≤ 1 := by
    dsimp [L]
    linarith [upperRadius_pos]
  have hmargin : L + 2 * r < 1 := by
    dsimp [L]
    linarith
  have hthreshold : upperRadius < (43 / 100) * L := by
    norm_num [L, upperRadius, upperRadiusQ]
  have hsmall : r / L < 43 / 100 :=
    (div_lt_iff₀ hL0).mpr (hr.trans hthreshold)
  exact nine_le_of_cover_lt_43_div_100
    (Geometry.Rod.TwoLayerBoundaryCount.central_cover hc hL0 hL1 hmargin) hsmall

theorem boundaryOwners_le_eighteen {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hn : n ≤ 27) (hc : covers n c r) (hr : r < upperRadius) :
    (unitBoundaryCells c).card ≤ 18 := by
  have hinner := interiorSites_ge_nine hc hr
  have hsum := Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card c
  omega

theorem boundaryOwners_range {n : ℕ} [NeZero n] {c : Fin n → Point} {r : ℝ}
    (hn : n ≤ 27) (hc : covers n c r) (hr : r < upperRadius) :
    14 ≤ (unitBoundaryCells c).card ∧ (unitBoundaryCells c).card ≤ 18 :=
  ⟨boundaryOwners_ge_fourteen hc hr.le, boundaryOwners_le_eighteen hn hc hr⟩

end DiskCovering.N27.Lower.Classification.BoundaryCount
