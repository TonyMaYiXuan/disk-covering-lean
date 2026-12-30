module

public import DiskCovering.N30.Configuration
public import DiskCovering.N30.Root.Comparison
public import DiskCovering.N30.Lower.Classification.OwnerBounds
public import DiskCovering.N30.Lower.Classification.CentralBlock
public import DiskCovering.N30.Lower.Classification.FewCenters
import DiskCovering.N30.Lower.Classification.TenDiskObstruction
public import DiskCovering.Geometry.Radial.RadialStrictVoronoiCover
public import DiskCovering.Proof.StrictCompetitor

@[expose] public section

/-!
Top-level reduction from `NoStrictCover 30 radius` to prepared radial strict
Voronoi covers in the eight remaining `(m, B)` cases:
- `m = 29` with `B ∈ {16, 17, 18}`,
- `m = 30` with `B ∈ {15, 16, 17, 18, 19}`.

Uses only the clean cardinality and central-block obstructions directly on
`RadialStrictVoronoiCover`, without introducing minimal-count limit traces.
-/

namespace DiskCovering.N30.Lower.Residual.Interface
open DiskCovering.N30.Root (radius radius_pos radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Classification
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover reduce_strict_radial_voronoi_cover)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock (cutData deep_bypass)
open DiskCovering.Proof (NoStrictCover)

noncomputable section

/-- Certified reciprocal scale `Q0 = 1 / upperRadius`. -/
def Q0 : ℝ := 1 / upperRadius

/-- Lower radial band endpoint `M0 = Q0 - 1` at the certified upper scale. -/
def M0 : ℝ := Q0 - 1

/-- Upper radial band endpoint `S0 = √(Q0² - 1)` at the certified upper scale. -/
def S0 : ℝ := Real.sqrt (Q0 ^ 2 - 1)

theorem upperRadius_pos : (0 : ℝ) < upperRadius := by
  norm_num [upperRadius, upperRadiusQ]

theorem upperRadius_lt_quarter : upperRadius < 1 / 4 := by
  norm_num [upperRadius, upperRadiusQ]

theorem upperRadius_lt_half : upperRadius < 1 / 2 := by
  norm_num [upperRadius, upperRadiusQ]

theorem upperRadius_lt_one : upperRadius < 1 := by
  norm_num [upperRadius, upperRadiusQ]

theorem Q0_gt_four : (4 : ℝ) < Q0 := by
  unfold Q0
  rw [lt_div_iff₀ upperRadius_pos]
  norm_num [upperRadius, upperRadiusQ]

theorem Q0_lt_five : Q0 < (5 : ℝ) := by
  unfold Q0
  rw [div_lt_iff₀ upperRadius_pos]
  norm_num [upperRadius, upperRadiusQ]

theorem rho_lt_upperRadius (D : RadialStrictVoronoiCover 30 radius) :
    D.rho < upperRadius :=
  D.rho_lt.trans radius_lt_upperRadius

theorem rho_ge_lower (D : RadialStrictVoronoiCover 30 radius) :
    (41 / 200 : ℝ) ≤ D.rho := by
  by_contra! hlt
  exact no_cover_below_41_200 D.within_budget D.center D.rho D.covering hlt

theorem rho_pos (D : RadialStrictVoronoiCover 30 radius) :
    (0 : ℝ) < D.rho :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 41 / 200) (rho_ge_lower D)

theorem inv_rho_lt_five (D : RadialStrictVoronoiCover 30 radius) :
    1 / D.rho < (5 : ℝ) := by
  rw [div_lt_iff₀ (rho_pos D)]
  linarith [rho_ge_lower D]

/-- The central autonomous block contains at least eleven interior sites,
bounding the boundary-owner count by `D.B + 11 ≤ D.m`. -/
theorem interior_card_ge_eleven {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) : 11 ≤ D.interiorSites.card := by
  let _ : NeZero D.m := ⟨ne_of_gt D.positive⟩
  obtain ⟨root, hcell, _, _, _⟩ := exists_autonomous_block D hU
  let A := cutData root hcell (deep_bypass D.normalizedCover)
  have h11 : 11 ≤ A.block.card :=
    TenDiskObstruction.eleven_le_block D.covering hU A
  have hsub : A.block ⊆ D.interiorSites := A.interior
  exact h11.trans (Finset.card_le_card hsub)

theorem boundary_add_eleven_le {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) : D.B + 11 ≤ D.m := by
  have hsum := Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D
  have h11 := interior_card_ge_eleven D hU
  omega

/-- The eight remaining `(m, B)` parameter regimes for a prepared strict
30-disk competitor below `radius`. -/
def ResidualTarget (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  D.rho < upperRadius ∧
  (41 / 200 : ℝ) ≤ D.rho ∧
  (D.m = 29 ∨ D.m = 30) ∧
  (D.m = 29 → D.B ∈ ({16, 17, 18} : Finset ℕ)) ∧
  (D.m = 30 → D.B ∈ ({15, 16, 17, 18, 19} : Finset ℕ))

/-- Every prepared radial strict 30-disk competitor lies in the eight remaining
`(m, B)` regimes with working radius in `[41/200, upperRadius)`. -/
theorem residual_target (D : RadialStrictVoronoiCover 30 radius) :
    ResidualTarget D := by
  have hU : D.rho < upperRadius := rho_lt_upperRadius D
  have hlo : (41 / 200 : ℝ) ≤ D.rho := rho_ge_lower D
  have hm_lo : 29 ≤ D.m := actual_count_ge_twenty_nine D hU
  have hm_hi : D.m ≤ 30 := D.within_budget
  have hB_lo : 15 ≤ D.B := fifteen_le_owners D hU
  have hB_hi : D.B + 11 ≤ D.m := boundary_add_eleven_le D hU
  refine ⟨hU, hlo, by omega, ?_, ?_⟩
  · intro hm29
    have hnot15 : D.B ≠ 15 := by
      intro h15
      have h30 := thirty_le_of_fifteen D hU h15
      omega
    have hrange : D.B = 16 ∨ D.B = 17 ∨ D.B = 18 := by omega
    rcases hrange with h | h | h <;> simp [h]
  · intro hm30
    have hrange : D.B = 15 ∨ D.B = 16 ∨ D.B = 17 ∨ D.B = 18 ∨ D.B = 19 := by omega
    rcases hrange with h | h | h | h | h <;> simp [h]

/-- Exact eight-branch enumeration of the residual `(m, B)` obligations. -/
structure ResidualBranches : Prop where
  m29_b16 : ∀ D : RadialStrictVoronoiCover 30 radius, D.m = 29 → D.B = 16 → False
  m29_b17 : ∀ D : RadialStrictVoronoiCover 30 radius, D.m = 29 → D.B = 17 → False
  m29_b18 : ∀ D : RadialStrictVoronoiCover 30 radius, D.m = 29 → D.B = 18 → False
  m30_b15 : ∀ D : RadialStrictVoronoiCover 30 radius, D.m = 30 → D.B = 15 → False
  m30_b16 : ∀ D : RadialStrictVoronoiCover 30 radius, D.m = 30 → D.B = 16 → False
  m30_b17 : ∀ D : RadialStrictVoronoiCover 30 radius, D.m = 30 → D.B = 17 → False
  m30_b18 : ∀ D : RadialStrictVoronoiCover 30 radius, D.m = 30 → D.B = 18 → False
  m30_b19 : ∀ D : RadialStrictVoronoiCover 30 radius, D.m = 30 → D.B = 19 → False

/-- Modular lower-bound obligation on prepared strict 30-disk competitors. -/
def ResidualExcluded : Prop :=
  ∀ D : RadialStrictVoronoiCover 30 radius, ResidualTarget D → False

theorem residualExcluded_of_branches (h : ResidualBranches) : ResidualExcluded := by
  intro D hT
  rcases hT.2.2.1 with hm29 | hm30
  · have hB := hT.2.2.2.1 hm29
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with hB | hB | hB
    · exact h.m29_b16 D hm29 hB
    · exact h.m29_b17 D hm29 hB
    · exact h.m29_b18 D hm29 hB
  · have hB := hT.2.2.2.2 hm30
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with hB | hB | hB | hB | hB
    · exact h.m30_b15 D hm30 hB
    · exact h.m30_b16 D hm30 hB
    · exact h.m30_b17 D hm30 hB
    · exact h.m30_b18 D hm30 hB
    · exact h.m30_b19 D hm30 hB

/-- Conditional master theorem: excluding the eight residual `(m, B)` cases
proves `NoStrictCover 30 radius`. -/
theorem no_strict_cover_of_residual (h : ResidualExcluded) :
    NoStrictCover 30 radius := by
  intro c r hc hr
  obtain ⟨D, _⟩ := reduce_strict_radial_voronoi_cover hc hr
    (radius_lt_upperRadius.trans upperRadius_lt_half)
  exact h D (residual_target D)

theorem no_strict_cover_of_branches (h : ResidualBranches) :
    NoStrictCover 30 radius :=
  no_strict_cover_of_residual (residualExcluded_of_branches h)

end
end DiskCovering.N30.Lower.Residual.Interface
