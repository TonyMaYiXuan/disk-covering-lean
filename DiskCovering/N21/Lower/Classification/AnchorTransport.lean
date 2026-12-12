module

public import DiskCovering.N21.Lower.Classification.BoundaryBounds
public import DiskCovering.N21.Lower.Residual.AngleEnergy
public import DiskCovering.Geometry.Radial.BoundaryPhase

@[expose] public section

/-! The actual cyclic turns supply one common deficit vector and one common
rotation for every anchor.  The offset used in a Taylor reference cancels
using the sum-one identity.  These statements do not assume an anchor
embedding or assign a different rotation to each rod. -/

namespace DiskCovering.N21.Lower.Classification.AnchorTransport

open scoped BigOperators
open Geometry.UnitDiskVoronoi

/-- Telescoping before a specified actual cut, including the terminal cut. -/
theorem prefix_telescope {n : ℕ} (t : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    (∑ h : Fin n, if h.val < i.val then t h.succ - t h.castSucc else 0) =
      t i - t 0 := by
  let turn (j : ℕ) : ℝ := t ⟨min j n, by omega⟩
  have hg (h : Fin n) : Geometry.Radial.BoundaryPhase.gap n turn h =
      t h.succ - t h.castSucc := by
    simp [Geometry.Radial.BoundaryPhase.gap, turn, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]
  have hi : turn i.val = t i := by
    dsimp [turn]
    congr 1
    apply Fin.ext
    simp [Nat.min_eq_left (show i.val ≤ n by omega)]
  have hz : turn 0 = t 0 := by simp [turn]
  simpa only [hg, hi, hz] using Geometry.Radial.BoundaryPhase.prefix_gap n turn i.val (by omega)

/-- The number of terms before the cut is its actual integer index. -/
theorem prefix_constant {n : ℕ} (c : ℝ) (i : Fin (n + 1)) :
    (∑ h : Fin n, if h.val < i.val then c else 0) = (i.val : ℝ) * c := by
  revert c i
  induction n with
  | zero =>
    intro c i
    have hi : i = 0 := by apply Fin.ext; have := i.isLt; omega
    subst i
    simp
  | succ n ih =>
    intro c i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ite_true,
        Nat.add_lt_add_iff_right, ih c k, Nat.cast_add, Nat.cast_one]
      ring

theorem turns_from_gaps {n : ℕ} (t : Fin (n + 1) → ℝ)
    (cap slack : ℝ) (x : Fin n → ℝ)
    (hgap : ∀ h, t h.succ - t h.castSucc = cap - slack * x h)
    (i : Fin n) :
    t i.castSucc - t 0 = (i.val : ℝ) * cap -
      slack * ∑ h, if h.val < i.val then x h else 0 := by
  calc
    _ = ∑ h : Fin n, if h.val < i.val then
        t h.succ - t h.castSucc else 0 :=
      (prefix_telescope t i.castSucc).symm
    _ = ∑ h : Fin n, ((if h.val < i.val then cap else 0) -
        slack * (if h.val < i.val then x h else 0)) := by
      apply Finset.sum_congr rfl
      intro h _
      split_ifs <;> simp_all only [mul_zero, sub_zero]
    _ = (∑ h : Fin n, if h.val < i.val then cap else 0) -
        slack * ∑ h, if h.val < i.val then x h else 0 := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by simpa using congrArg (fun z : ℝ => z -
      slack * ∑ h, if h.val < i.val then x h else 0) (prefix_constant cap i.castSucc)

/-- Any chosen reference offsets cancel simultaneously; the remaining phase
is the cumulative sum of the same physical gaps. -/
theorem affine_turn_eq {n : ℕ} (t : Fin (n + 1) → ℝ)
    (cap slack : ℝ) (offset x : Fin n → ℝ)
    (hsum : ∑ h, x h = 1)
    (hgap : ∀ h, t h.succ - t h.castSucc = cap - slack * x h)
    (i : Fin n) :
    (i.val : ℝ) * cap - offset i +
      (∑ h, x h * (offset i - slack * (if h.val < i.val then 1 else 0))) =
      t i.castSucc - t 0 := by
  have hterm (h : Fin n) :
      x h * (offset i - slack * (if h.val < i.val then 1 else 0)) =
        offset i * x h - slack * (if h.val < i.val then x h else 0) := by
    split_ifs <;> ring
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
  rw [turns_from_gaps t cap slack x hgap i]
  ring

/-- Equality of all actual anchor distances follows from a single turn
translation.  No coordinate of an actual center or face witness is changed. -/
theorem distances_of_common_turn {n p : ℕ}
    (d : Residual.AngleEnergy.Data n n p)
    (t : Fin (n + 1) → ℝ) (x : Fin n → ℝ)
    (hphase : ∀ i,
      (d.base i : ℝ) + ∑ h, x h * (d.displacement i h : ℝ) =
        t i.castSucc - t 0) (i j : Fin n) :
    sqDist (boundaryPoint (t i.castSucc)) (boundaryPoint (t j.castSucc)) =
      sqDist (Residual.AngleEnergy.point d x i)
        (Residual.AngleEnergy.point d x j) := by
  have hp (k : Fin n) : Residual.AngleEnergy.point d x k =
      boundaryPoint (t k.castSucc - t 0) := by
    unfold Residual.AngleEnergy.point Residual.AngleEnergy.angle boundaryPoint
    rw [hphase k]
  rw [hp i, hp j]
  simpa only [Geometry.Radial.BoundaryPhase.rotate_to_origin] using
    (Geometry.Radial.BoundaryPhase.sqDist_rotatePoint (-(t 0))
      (boundaryPoint (t i.castSucc)) (boundaryPoint (t j.castSucc))).symm

/-- This form directly consumes the base/displacement formulas of both the
uniform B12 reference and the nonuniform B13 Taylor references. -/
theorem distances_of_affine_gaps {n p : ℕ}
    (d : Residual.AngleEnergy.Data n n p)
    (t : Fin (n + 1) → ℝ) (cap slack : ℚ) (offset : Fin n → ℚ)
    (x : Fin n → ℝ) (hsum : ∑ h, x h = 1)
    (hgap : ∀ h, t h.succ - t h.castSucc =
      (cap : ℝ) - (slack : ℝ) * x h)
    (hbase : ∀ i, d.base i = (i.val : ℚ) * cap - offset i)
    (hdisplacement : ∀ i h, d.displacement i h =
      offset i - slack * (if h.val < i.val then 1 else 0))
    (i j : Fin n) :
    sqDist (boundaryPoint (t i.castSucc)) (boundaryPoint (t j.castSucc)) =
      sqDist (Residual.AngleEnergy.point d x i)
        (Residual.AngleEnergy.point d x j) := by
  apply distances_of_common_turn d t x _ i j
  intro k
  have ht := affine_turn_eq t (cap : ℝ) (slack : ℝ)
    (fun l => (offset l : ℝ)) x hsum hgap k
  have hflag (h : Fin n) :
      ((if h.val < k.val then 1 else 0 : ℚ) : ℝ) =
        (if h.val < k.val then 1 else 0 : ℝ) := by
    split_ifs <;> norm_num
  simpa only [hbase k, hdisplacement k, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_natCast, hflag] using ht

end DiskCovering.N21.Lower.Classification.AnchorTransport

namespace DiskCovering.N21.Lower.Classification.StrictVoronoiCover
open Geometry.Radial (RadialStrictVoronoiCover)

open scoped BigOperators

variable {R : ℝ} (D : StrictVoronoiCover R)
    (hR : R ≤ (upperRadius : ℝ))

/-- Coordinates may use any larger certified cap, including the B12 cap. -/
noncomputable abbrev cappedDeficit (cap : ℚ) (i : Fin D.B) : ℝ :=
  (Energy.Analytic.RadialStrictVoronoiCover.arcDeficit D) (cap : ℝ) i

private theorem arc_lt_of_cap_le (hR : R ≤ (upperRadius : ℝ))
    {cap : ℚ} (hcap : boundaryArcCap ≤ cap) (i : Fin D.B) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) i < (cap : ℝ) :=
  (D.arc_lt_cap hR i).trans_le (by exact_mod_cast hcap)

theorem capped_slack_pos (hR : R ≤ (upperRadius : ℝ)) (cap : ℚ) (hcap : boundaryArcCap ≤ cap) :
    0 < (D.B : ℝ) * (cap : ℝ) - 1 :=
  (Energy.Analytic.RadialStrictVoronoiCover.deficit_slack_pos D) (D.arc_lt_of_cap_le hR hcap)

theorem cappedDeficit_nonneg (hR : R ≤ (upperRadius : ℝ)) (cap : ℚ) (hcap : boundaryArcCap ≤ cap)
    (i : Fin D.B) : 0 ≤ D.cappedDeficit cap i :=
  (Energy.Analytic.RadialStrictVoronoiCover.arcDeficit_nonneg D) (D.capped_slack_pos hR cap hcap)
    (fun k => (D.arc_lt_of_cap_le hR hcap k).le) i

theorem cappedDeficit_sum (hR : R ≤ (upperRadius : ℝ)) (cap : ℚ) (hcap : boundaryArcCap ≤ cap) :
    ∑ i, D.cappedDeficit cap i = 1 :=
  (Energy.Analytic.RadialStrictVoronoiCover.arcDeficit_sum D) (D.capped_slack_pos hR cap hcap)

theorem cappedDeficit_le (hR : R ≤ (upperRadius : ℝ)) (cap : ℚ) (hcap : boundaryArcCap ≤ cap)
    (i : Fin D.B) :
    D.cappedDeficit cap i ≤ (cap : ℝ) / ((D.B : ℝ) * (cap : ℝ) - 1) :=
  (Energy.Analytic.RadialStrictVoronoiCover.arcDeficit_le D) (D.capped_slack_pos hR cap hcap) i

theorem arc_from_cappedDeficit (hR : R ≤ (upperRadius : ℝ)) (cap : ℚ) (hcap : boundaryArcCap ≤ cap)
    (i : Fin D.B) :
    (Energy.Analytic.RadialStrictVoronoiCover.arc D) i = (cap : ℝ) -
      ((D.B : ℝ) * (cap : ℝ) - 1) * D.cappedDeficit cap i :=
  (Energy.Analytic.RadialStrictVoronoiCover.arc_eq_of_deficit D) (D.capped_slack_pos hR cap hcap) i

theorem actual_anchor_distances (hR : R ≤ (upperRadius : ℝ)) {p : ℕ}
    (d : Residual.AngleEnergy.Data D.B D.B p)
    (cap : ℚ) (hcap : boundaryArcCap ≤ cap) (offset : Fin D.B → ℚ)
    (hbase : ∀ i, d.base i = (i.val : ℚ) * cap - offset i)
    (hdisplacement : ∀ i h, d.displacement i h =
      offset i - ((D.B : ℚ) * cap - 1) *
        (if h.val < i.val then 1 else 0)) (i j : Fin D.B) :
    sqDist (Geometry.UnitDiskVoronoi.boundaryPoint (D.boundary.turns i.castSucc))
      (Geometry.UnitDiskVoronoi.boundaryPoint (D.boundary.turns j.castSucc)) =
    sqDist (Residual.AngleEnergy.point d (D.cappedDeficit cap) i)
      (Residual.AngleEnergy.point d (D.cappedDeficit cap) j) := by
  apply DiskCovering.N21.Lower.Classification.AnchorTransport.distances_of_affine_gaps d D.boundary.turns cap
    ((D.B : ℚ) * cap - 1) offset (D.cappedDeficit cap)
    (D.cappedDeficit_sum hR cap hcap) _ hbase hdisplacement i j
  intro k
  simpa only [Energy.Analytic.RadialStrictVoronoiCover.arc, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_one]
    using D.arc_from_cappedDeficit hR cap hcap k

/-- Only a proved equality of cardinalities changes the finite coordinate
type; the index value and the physical cut are retained. -/
noncomputable def indexedDeficit {n : ℕ} (hB : D.B = n) (cap : ℚ)
    (i : Fin n) : ℝ :=
  D.cappedDeficit cap (Fin.cast hB.symm i)

theorem indexedDeficit_nonneg (hR : R ≤ (upperRadius : ℝ)) {n : ℕ} (hB : D.B = n)
    (cap : ℚ) (hcap : boundaryArcCap ≤ cap) (i : Fin n) :
    0 ≤ D.indexedDeficit hB cap i :=
  D.cappedDeficit_nonneg hR cap hcap (Fin.cast hB.symm i)

theorem indexedDeficit_sum (hR : R ≤ (upperRadius : ℝ)) {n : ℕ} (hB : D.B = n)
    (cap : ℚ) (hcap : boundaryArcCap ≤ cap) :
    ∑ i, D.indexedDeficit hB cap i = 1 := by
  subst n
  simpa only [indexedDeficit, Fin.cast_refl, id_eq] using D.cappedDeficit_sum hR cap hcap

theorem indexedDeficit_le (hR : R ≤ (upperRadius : ℝ)) {n : ℕ} (hB : D.B = n)
    (cap : ℚ) (hcap : boundaryArcCap ≤ cap) (i : Fin n) :
    D.indexedDeficit hB cap i ≤ (cap : ℝ) / ((n : ℝ) * (cap : ℝ) - 1) := by
  have hh := D.cappedDeficit_le hR cap hcap (Fin.cast hB.symm i)
  simpa only [indexedDeficit, hB] using hh

theorem indexed_anchor_distances (hR : R ≤ (upperRadius : ℝ)) {n p : ℕ} (hB : D.B = n)
    (d : Residual.AngleEnergy.Data n n p)
    (cap : ℚ) (hcap : boundaryArcCap ≤ cap) (offset : Fin n → ℚ)
    (hbase : ∀ i, d.base i = (i.val : ℚ) * cap - offset i)
    (hdisplacement : ∀ i h, d.displacement i h =
      offset i - ((n : ℚ) * cap - 1) *
        (if h.val < i.val then 1 else 0)) (i j : Fin n) :
    sqDist (Geometry.UnitDiskVoronoi.boundaryPoint
      (D.boundary.turns (Fin.cast hB.symm i).castSucc))
      (Geometry.UnitDiskVoronoi.boundaryPoint
        (D.boundary.turns (Fin.cast hB.symm j).castSucc)) =
    sqDist (Residual.AngleEnergy.point d (D.indexedDeficit hB cap) i)
      (Residual.AngleEnergy.point d (D.indexedDeficit hB cap) j) := by
  subst n
  have hdef : D.indexedDeficit rfl cap = D.cappedDeficit cap := by
    funext k
    simp [indexedDeficit]
  simpa only [Fin.cast_refl, id_eq, hdef] using
    D.actual_anchor_distances hR d cap hcap offset hbase hdisplacement i j

end DiskCovering.N21.Lower.Classification.StrictVoronoiCover
