module

public import DiskCovering.Geometry.UnitDiskVoronoi.Circle
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-!
A finite witness for a circle covering lower bound.

Thirteen equally spaced points suffice.  At the stated radius, one disk
contains at most two of them.  The only finite gate checks 13^2 rational
cosine enclosures and the triangle-free property of the thirteen-cycle.
This avoids importing a circle measure or assuming an ordered arc cover.
-/

namespace DiskCovering.Geometry.Circle.CircleSampleCount
open DiskCovering.Geometry.Basic (sqDist_eq sqNorm)

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

abbrev Sample := Fin 13

def far (i j : Sample) : Prop :=
  2 ≤ (i.val : ℤ) - j.val ∧ (i.val : ℤ) - j.val ≤ 11 ∨
  2 ≤ (j.val : ℤ) - i.val ∧ (j.val : ℤ) - i.val ≤ 11

instance (i j : Sample) : Decidable (far i j) := by
  unfold far
  infer_instance

def turn (i : Sample) : ℚ := (i.val : ℚ)/13

def check : Bool := (List.finRange 13).all fun i =>
  (List.finRange 13).all fun j =>
    if far i j then Exact.Interval.RationalTrig.checkCosTurn |turn i-turn j| (-1) (569/1000)
    else true

theorem actual_check : check = true := by decide +kernel

theorem three_have_far (i j k : Sample) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    far i j ∨ far i k ∨ far j k := by
  have h : ∀ i j k : Sample, i ≠ j → i ≠ k → j ≠ k →
      far i j ∨ far i k ∨ far j k := by decide +kernel
  exact h i j k hij hik hjk

def point (i : Sample) : Point := boundaryPoint (turn i : ℝ)

theorem point_unit (i : Sample) : sqNorm (point i) = 1 := boundaryPoint_sqNorm _

theorem far_distance {i j : Sample} (hij : far i j) :
    (431/500 : ℝ) ≤ sqDist (point i) (point j) := by
  have hall := List.all_eq_true.mp actual_check
  have hi := hall i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  have hc : Exact.Interval.RationalTrig.checkCosTurn |turn i-turn j| (-1) (569/1000) = true := by
    simpa only [ite_eq_left hij] using hj
  have hbound := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hc).2
  have hcos : Real.cos (2*Real.pi*((turn i : ℝ)-(turn j : ℝ))) ≤ 569/1000 := by
    have habs : 2*Real.pi*|((turn i : ℝ)-(turn j : ℝ))| =
        |2*Real.pi*((turn i : ℝ)-(turn j : ℝ))| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
    push_cast at hbound
    rw [habs, Real.cos_abs] at hbound
    exact hbound
  unfold point
  rw [sqDist_eq, boundaryPoint_sqNorm, boundaryPoint_sqNorm, boundaryPoint_dot]
  linarith

theorem same_disk_distance {p q c : Point} {r : ℝ}
    (hp : sqDist p c ≤ r^2) (hq : sqDist q c ≤ r^2) :
    sqDist p q ≤ 4*r^2 := by
  have hx := sq_nonneg ((p.1-c.1)+(q.1-c.1))
  have hy := sq_nonneg ((p.2-c.2)+(q.2-c.2))
  dsimp [sqDist] at *
  nlinarith

def served (c : Point) (r : ℝ) : Finset Sample :=
  Finset.univ.filter fun i => sqDist (point i) c ≤ r^2

theorem served_card_le_two (c : Point) {r : ℝ} (hr : 4*r^2 < 431/500) :
    (served c r).card ≤ 2 := by
  classical
  by_contra! hlarge
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp hlarge
  have hi' : sqDist (point i) c ≤ r^2 := (Finset.mem_filter.mp hi).2
  have hj' : sqDist (point j) c ≤ r^2 := (Finset.mem_filter.mp hj).2
  have hk' : sqDist (point k) c ≤ r^2 := (Finset.mem_filter.mp hk).2
  rcases three_have_far i j k hij hik hjk with h | h | h
  · have := far_distance h
    have := same_disk_distance hi' hj'
    linarith
  · have := far_distance h
    have := same_disk_distance hi' hk'
    linarith
  · have := far_distance h
    have := same_disk_distance hj' hk'
    linarith

/-- Circle coverage alone, without a disk-interior cover or regularity of
the individual footprints, is enough for this cardinality obstruction. -/
theorem seven_le_of_circle_cover {n : ℕ} (c : Fin n → Point) {r : ℝ}
    (hr : 4*r^2 < 431/500)
    (hc : ∀ p : Point, sqNorm p = 1 → ∃ i, sqDist p (c i) ≤ r^2) :
    7 ≤ n := by
  classical
  have hcover : Finset.univ.biUnion (fun i : Fin n => served (c i) r) =
      (Finset.univ : Finset Sample) := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, served,
      Finset.mem_filter]
    exact ⟨fun _ => trivial, fun _ => hc (point j) (point_unit j)⟩
  have hcard : (Finset.univ.biUnion (fun i : Fin n => served (c i) r)).card ≤
      ∑ i : Fin n, (served (c i) r).card :=
    Finset.card_biUnion_le
  rw [hcover] at hcard
  have hsum : (∑ i : Fin n, (served (c i) r).card) ≤ 2*n := by
    calc
      _ ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum (fun i _ => served_card_le_two (c i) hr)
      _ = 2*n := by simp [Nat.mul_comm]
  have hn : 13 ≤ 2*n := by simpa using hcard.trans hsum
  omega


end
end DiskCovering.Geometry.Circle.CircleSampleCount
