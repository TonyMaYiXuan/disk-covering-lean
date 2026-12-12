module

public import DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding
meta import DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding
public import DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding
meta import DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticCoefficientBinding

open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding
open DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding

/-! Per-mode binding for the optimized integer evaluator.  This is the
    first semantic bridge below the materialized matrix: it proves symbolically
    that the fast lookup of the shared input array is exactly the coefficient
    used by the finite mode-sum definition, using only a 2,278-entry radius
    range check. -/

private def modeRadiusCheck : Bool :=
  allFin (fun m : Fin 2278 => decide ((intAt (216 + 18 * m.val)).toNat < 3))

private theorem modeRadiusCheck_true : modeRadiusCheck = true := by
  native_decide

private theorem mode_radius_lt_three (m : Fin 2278) :
    (intAt (216 + 18 * m.val)).toNat < 3 := by
  have h := (allFin_eq_true_iff
    (fun m : Fin 2278 => (intAt (216 + 18 * m.val)).toNat < 3)).mp
    (by simpa [modeRadiusCheck] using modeRadiusCheck_true) m
  exact h

private theorem fastMaskCount_loop_step (mask b k total : Nat) (hk : k < 5) :
    fastMaskCount.loop mask b k total =
      fastMaskCount.loop mask b (k + 1)
        (total + if (mask / 2 ^ fastIndex b k) % 2 = 1 then 1 else 0) := by
  rw [fastMaskCount.loop, dite_eq_left hk]

private theorem fastMaskCount_loop_done (mask b total : Nat) :
    fastMaskCount.loop mask b 5 total = total := by
  rw [fastMaskCount.loop, dite_eq_right (by omega)]

private theorem fastMaskCount_unfold (mask b : Nat) :
    fastMaskCount mask b =
      (if (mask / 2 ^ fastIndex b 0) % 2 = 1 then 1 else 0) +
      (if (mask / 2 ^ fastIndex b 1) % 2 = 1 then 1 else 0) +
      (if (mask / 2 ^ fastIndex b 2) % 2 = 1 then 1 else 0) +
      (if (mask / 2 ^ fastIndex b 3) % 2 = 1 then 1 else 0) +
      (if (mask / 2 ^ fastIndex b 4) % 2 = 1 then 1 else 0) := by
  unfold fastMaskCount
  rw [fastMaskCount_loop_step _ _ 0 _ (by omega),
      fastMaskCount_loop_step _ _ 1 _ (by omega),
      fastMaskCount_loop_step _ _ 2 _ (by omega),
      fastMaskCount_loop_step _ _ 3 _ (by omega),
      fastMaskCount_loop_step _ _ 4 _ (by omega),
      fastMaskCount_loop_done]
  omega

private theorem fastMaskCount_eq_maskCount (mask : Nat) (b : Fin 4368) :
    fastMaskCount mask b.val = maskCount mask (indexAt b) := by
  rw [fastMaskCount_unfold]
  have hfr : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
  rw [maskCount, hfr]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
  rfl

private theorem fastMaskCount_lt_six (mask b : Nat) :
    fastMaskCount mask b < 6 := by
  rw [fastMaskCount_unfold]
  split_ifs <;> omega

theorem coefficient_binding (b : Fin 4368) (m : Fin 2278) :
    fastCoefficient b.val m.val =
      tableCoefficientAt (indexAt b) (modes m) := by
  unfold fastCoefficient tableCoefficientAt modes modeAt radiusAt cosTable sinTable
    natAt tableScale
  dsimp only
  have hr : (intAt (216 + 18 * m.val)).toNat < 3 := mode_radius_lt_three m
  have hp : fastMaskCount (intAt (216 + 18 * m.val + 1)).toNat b.val < 6 :=
    fastMaskCount_lt_six _ _
  have hq : fastMaskCount (intAt (216 + 18 * m.val + 2)).toNat b.val < 6 :=
    fastMaskCount_lt_six _ _
  rw [← fastMaskCount_eq_maskCount _ b, ← fastMaskCount_eq_maskCount _ b]
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq]

def coefficientBindingCheck : Bool :=
  allFin (fun p : Fin 4368 × Fin 2278 =>
    fastCoefficient p.1.val p.2.val =
      tableCoefficientAt (indexAt p.1) (modes p.2))

theorem coefficientBindingCheck_true : coefficientBindingCheck = true :=
  (allFin_eq_true_iff
    (fun p : Fin 4368 × Fin 2278 =>
      fastCoefficient p.1.val p.2.val =
        tableCoefficientAt (indexAt p.1) (modes p.2))).mpr
    (fun p => coefficient_binding p.1 p.2)

end DiskCovering.N16.Lower.Candidate.QuinticCoefficientBinding
