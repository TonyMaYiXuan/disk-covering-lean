module

public import DiskCovering.N19.Lower.Energy.Scalar.RawSupport
public import DiskCovering.N19.Lower.Energy.Scalar.TriangleProfiles
public import DiskCovering.N19.Lower.Classification.NumericalActual
public import DiskCovering.Geometry.Circle.CircleDiskCapacity
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

@[expose] public section

/-!
Actual radial input and concentric-circle resources for the staircases.
Radii are always lengths of the ORIGINAL inner centers divided by the SAME
N19 radius.  The closed inner-core cover supplies every test circle.  The
rough lower cutoff 3/5 follows from true support-witness rods and T(0).
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.RadialResource
open Root (radius radius_pos)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_triangle sqNorm vsub)

open Classification.Model
open scoped BigOperators
noncomputable section

def innerRadius {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.I) : ℝ :=
  length (raw.innerSite i) / radius

def cycleRadius {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) : ℝ :=
  length (raw.cycleNode j) / radius

theorem cycleRadius_eq {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    cycleRadius raw j = innerRadius raw (raw.cycleIndex j) := rfl

/-- The physical restriction for the fixed-radius angular profiles is
derived from the same true circumcenter as the edge capacity. -/
theorem cycle_physical {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    T (raw.arc (raw.supportOwner j)) - 2 ≤ cycleRadius raw j := by
  have hw := DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_length_lower raw j
  have hrod : length (vsub (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) (raw.cycleNode j)) ≤ radius :=
    length_le_of_sq_le radius_pos.le (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw j).2.1
  have ht := length_vsub_triangle (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) (raw.cycleNode j) (0, 0)
  rw [DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero, DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at ht
  apply (le_div_iff₀ radius_pos).mpr
  linarith

theorem next_cycle_physical {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    T (raw.arc (raw.supportOwner j)) - 2 ≤ cycleRadius raw (raw.next j) := by
  have hw := DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_length_lower raw j
  have hrod : length (vsub (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) (raw.cycleNode (raw.next j))) ≤ radius :=
    length_le_of_sq_le radius_pos.le (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw j).2.2
  have ht := length_vsub_triangle (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) (raw.cycleNode (raw.next j)) (0, 0)
  rw [DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero, DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at ht
  apply (le_div_iff₀ radius_pos).mpr
  linarith

theorem cycle_radius_lower {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    3 / 5 < cycleRadius raw j := by
  have ha := DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner j)
  have hmono := DiskCovering.N19.Lower.Energy.Scalar.TriangleProfiles.T_monotone ⟨le_rfl, DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.A_pos.le⟩ ha ha.1
  rw [DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_zero] at hmono
  have hs : (18 / 5 : ℝ) < Real.sqrt 13 := by
    nlinarith [Real.sqrt_nonneg (13 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
  linarith [cycle_physical raw j]

theorem cycleIndex_surjective {ρ : ℝ} (raw : RawCircle ρ) :
    Function.Surjective raw.cycleIndex := by
  have hk := (Classification.NumericalActual.census raw).1
  exact ((Fintype.bijective_iff_injective_and_card raw.cycleIndex).mpr
    ⟨raw.cycle_injective, by simp only [Fintype.card_fin, hk]⟩).2

theorem inner_radius_lower {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.I) :
    3 / 5 < innerRadius raw i := by
  obtain ⟨j, rfl⟩ := cycleIndex_surjective raw i
  exact cycle_radius_lower raw j

theorem inner_length_pos {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.I) :
    0 < length (raw.innerSite i) := by
  have h : 0 < length (raw.innerSite i) / radius := by
    have := inner_radius_lower raw i
    change 3 / 5 < length (raw.innerSite i) / radius at this
    linarith
  exact (div_pos_iff_of_pos_right radius_pos).mp h

/-- Every original test circle is covered by the same full inner-site set.
The proof uses the closed core; no limiting argument or boundary sampling
replaces real-circle coverage. -/
theorem circle_resource {ρ q : ℝ} (raw : RawCircle ρ)
    (hq : 0 < q) (hq1 : q ≤ 1) :
    1 ≤ ∑ i : Fin raw.I, DiskCovering.Geometry.Circle.CircleDiskCapacity.capacity q (innerRadius raw i) := by
  have hqr : 0 < q * radius := mul_pos hq radius_pos
  have hqR : q * radius ≤ radius := by nlinarith [radius_pos]
  have hcover : ∀ p, sqNorm p = (q * radius) ^ 2 →
      ∃ i : Fin raw.I, sqDist p (raw.innerSite i) ≤ radius ^ 2 := by
    intro p hp
    have hpCore : sqDist p (0, 0) ≤ radius ^ 2 := by
      have he : sqDist p (0, 0) = sqNorm p := by simp [sqDist, sqNorm]
      rw [he, hp]
      nlinarith
    obtain ⟨i, hi⟩ := raw.inner_core_cover p hpCore
    exact ⟨i, hi.trans (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.rho_sq_le raw)⟩
  have h := DiskCovering.Geometry.Circle.CircleDiskCapacity.one_le_sum_widths raw.innerSite (q * radius) radius
    hqr (inner_length_pos raw) hcover
  have hw (i : Fin raw.I) :
      DiskCovering.Geometry.Circle.CircleDiskCapacity.width (q * radius) radius (length (raw.innerSite i)) =
        DiskCovering.Geometry.Circle.CircleDiskCapacity.capacity q (innerRadius raw i) := by
    calc
      _ = DiskCovering.Geometry.Circle.CircleDiskCapacity.width (q * radius) radius (innerRadius raw i * radius) := by
        rw [innerRadius, div_mul_cancel₀ _ radius_pos.ne']
      _ = _ := DiskCovering.Geometry.Circle.CircleDiskCapacity.width_scale hq radius_pos
        (by have := inner_radius_lower raw i; linarith)
  simpa only [hw] using h

def potential {m : ℕ} (q weight : Fin m → ℝ) (d : ℝ) : ℝ :=
  ∑ j, weight j * DiskCovering.Geometry.Circle.CircleDiskCapacity.capacity (q j) d

theorem potential_nonneg {m : ℕ} (q weight : Fin m → ℝ)
    (hweight : ∀ j, 0 ≤ weight j) (d : ℝ) : 0 ≤ potential q weight d := by
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (hweight j) (DiskCovering.Geometry.Circle.CircleDiskCapacity.width_mem _ _ _).1

theorem potential_antitone {m : ℕ} (q weight : Fin m → ℝ)
    (hq : ∀ j, 0 < q j) (hq1 : ∀ j, q j ≤ 1)
    (hweight : ∀ j, 0 ≤ weight j) {d e : ℝ} (hd : 0 < d) (hde : d ≤ e) :
    potential q weight e ≤ potential q weight d := by
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left
    (DiskCovering.Geometry.Circle.CircleDiskCapacity.capacity_antitone (hq j) (hq1 j) hd hde) (hweight j)

theorem potential_resource {ρ : ℝ} (raw : RawCircle ρ)
    {m : ℕ} (q weight : Fin m → ℝ)
    (hq : ∀ j, 0 < q j) (hq1 : ∀ j, q j ≤ 1)
    (hweight : ∀ j, 0 ≤ weight j) :
    (∑ j, weight j) ≤ ∑ i : Fin raw.I, potential q weight (innerRadius raw i) := by
  have hterm (j : Fin m) : weight j ≤
      ∑ i : Fin raw.I, weight j * DiskCovering.Geometry.Circle.CircleDiskCapacity.capacity (q j) (innerRadius raw i) := by
    have h := mul_le_mul_of_nonneg_left (circle_resource raw (hq j) (hq1 j)) (hweight j)
    simpa only [mul_one, Finset.mul_sum] using h
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
  rw [Finset.sum_comm] at h
  exact h

end
end DiskCovering.N19.Lower.Energy.Scalar.RadialResource
