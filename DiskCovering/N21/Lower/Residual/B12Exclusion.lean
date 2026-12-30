module

public import DiskCovering.N21.Lower.Residual.B12Exclusion.Block000
meta import DiskCovering.N21.Lower.Residual.B12Exclusion.Block000
public import DiskCovering.N21.Lower.Residual.B12Exclusion.Block001
meta import DiskCovering.N21.Lower.Residual.B12Exclusion.Block001
public import DiskCovering.N21.Lower.Residual.B12Exclusion.Block002
meta import DiskCovering.N21.Lower.Residual.B12Exclusion.Block002
public import DiskCovering.N21.Lower.Residual.B12Exclusion.Block003
meta import DiskCovering.N21.Lower.Residual.B12Exclusion.Block003
public import DiskCovering.N21.Lower.Residual.B12Exclusion.Block004
meta import DiskCovering.N21.Lower.Residual.B12Exclusion.Block004
public import DiskCovering.N21.Lower.Residual.PhysicalGraphs
meta import DiskCovering.N21.Lower.Residual.PhysicalGraphs
public import DiskCovering.N21.Lower.Residual.B12Sound
meta import DiskCovering.N21.Lower.Residual.B12Sound

@[expose] public section

/-! Actual finite B12 evaluation gates and the resulting whole-angle
43-rod obstruction. -/

namespace DiskCovering.N21.Lower.Residual.B12Exclusion

open DiskCovering.N21.Lower.Residual.B12Data
open scoped BigOperators

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem input_shape :
    weightTable.size = 5 ∧ assignment.size = 38 ∧ zeroMasks.size = 38 ∧
    rodTable.size = 38 ∧ responseTable.size = 38 ∧ pairTable.size = 66 ∧
    roleResponses.size = 5 ∧ rolePairTable.size = 120 ∧
    (∀ s : Fin 5, (roleResponses.getD s.val #[]).size = 120) ∧
    (∀ j : Fin 38, ∀ i : Fin 16, sourceAnchorIndexNat j i < 12) ∧
    (∀ j : Fin 5, (weightTable.getD j.val #[]).size = 43) ∧
    (∀ j : Fin 38, assignment.getD j.val 0 < 5 ∧
      (rodTable.getD j.val #[]).size = 43 ∧
      (responseTable.getD j.val #[]).size = 66) ∧
    (∀ k : Fin 66, (pairs k).1 < (pairs k).2) := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Exhaustive finite coverage of the actual four-zero-gap patterns.  This
statement is discrete; the separate geometric reflection transports all
physical points and the boundary orientation together. -/
theorem maps_complete : ∀ s : Finset (Fin 8), s.card = 4 →
    ∃ j : Fin 38, zeroSet j = s ∨ zeroSet j = reflected s := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem distinct_patterns : Function.Injective zeroSet ∧
    ∀ j : Fin 38, (zeroSet j).card = 4 := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_rods_binding : ∀ (j : Fin 38) (k : Fin 43),
    ((rods j k).1.val, (rods j k).2.val) =
      DiskCovering.N21.Lower.Residual.PhysicalGraphs.b12Rod (zeroSet j) k.val := by
  native_decide

theorem actual_check_all : ∀ j : Fin 38, DiskCovering.N21.Lower.Residual.B12Data.check j = true :=
  check_of_blocks block0_checked block1_checked block2_checked block3_checked block4_checked

theorem actual_check (j : Fin 38) : DiskCovering.N21.Lower.Residual.B12Data.check j = true :=
  actual_check_all j

/-- For every one of the 38 physical anchor maps and every point of its
entire deficit simplex, the literal 43 rods cannot all have length ≤ U.
No symmetry of the point placement occurs among the assumptions. -/
theorem not_realizable (j : Fin 38) (x : Fin 12 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (z : Fin 37 → Point) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ (U : ℝ))
    (hanchor : ∀ i, z ((actual j).anchor i) = DiskCovering.N21.Lower.Residual.AngleEnergy.point (angles j) x i)
    (hrods : ∀ k, sqDist (z (rods j k).1) (z (rods j k).2) ≤ ρ ^ 2) : False := by
  have hanchors : ∀ k : Fin 66,
      sqDist (z (anchor (pairs k).1)) (z (anchor (pairs k).2)) =
      sqDist (DiskCovering.N21.Lower.Residual.AngleEnergy.point (angles j) x (pairs k).1)
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point (angles j) x (pairs k).2) := by
    intro k
    change sqDist (z ((actual j).anchor (pairs k).1))
      (z ((actual j).anchor (pairs k).2)) = _
    rw [hanchor,hanchor]
  have h := DiskCovering.N21.Lower.Residual.B12Sound.sound_distances j (actual_check j) x hx hs z (ρ^2) hanchors hrods
  have hsmall' : ρ^2 ≤ ((angles j).target : ℝ) := by
    change ρ^2 ≤ ((U^2 : ℚ) : ℝ)
    push_cast
    exact pow_le_pow_left₀ hρ hsmall 2
  exact (not_lt_of_ge hsmall') h

end DiskCovering.N21.Lower.Residual.B12Exclusion
