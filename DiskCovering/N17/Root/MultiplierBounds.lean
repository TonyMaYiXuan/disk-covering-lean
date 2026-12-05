module

public import DiskCovering.N17.Root.RecoveryBox
meta import DiskCovering.N17.Root.RecoveryBox

@[expose] public section

/-! The original multiplier bounds, checked independently of the 82-dimensional
isolation matrix.  The finite certificate refers to the same 157-coordinate
root box used by recovery. -/

namespace DiskCovering.N17.Root.MultiplierBounds

def rodIndex (e : Fin 63) : Fin 157 := ⟨83 + e.val, by omega⟩
def anchorIndex (a : Fin 11) : Fin 157 := ⟨146 + a.val, by omega⟩
def anchorBound : ℚ := 11 / 1000

def check : Bool :=
  (List.finRange 63).all (fun e =>
    decide (0 < OriginalData.center (rodIndex e) - OriginalData.boxRadius)) &&
  (List.finRange 11).all (fun a =>
    decide (-anchorBound ≤ OriginalData.center (anchorIndex a) - OriginalData.boxRadius))

theorem actual_check : check = true := by native_decide

theorem rod_positive (x : Fin 157 → ℝ) (hx : OriginalData.Box x) (e : Fin 63) :
    0 < x (rodIndex e) := by
  have hc : (0 : ℚ) < OriginalData.center (rodIndex e) - OriginalData.boxRadius := by
    have h := (Bool.and_eq_true_iff.mp actual_check).1
    exact of_decide_eq_true (List.all_eq_true.mp h e (List.mem_finRange e))
  have hcR : (0 : ℝ) < (OriginalData.center (rodIndex e) : ℝ) -
      (OriginalData.boxRadius : ℝ) := by exact_mod_cast hc
  have hb := (abs_le.mp (hx (rodIndex e))).1
  linarith

theorem anchor_lower (x : Fin 157 → ℝ) (hx : OriginalData.Box x) (a : Fin 11) :
    -(anchorBound : ℝ) ≤ x (anchorIndex a) := by
  have hc : -anchorBound ≤ OriginalData.center (anchorIndex a) - OriginalData.boxRadius := by
    have h := (Bool.and_eq_true_iff.mp actual_check).2
    exact of_decide_eq_true (List.all_eq_true.mp h a (List.mem_finRange a))
  have hcR : -(anchorBound : ℝ) ≤ (OriginalData.center (anchorIndex a) : ℝ) -
      (OriginalData.boxRadius : ℝ) := by exact_mod_cast hc
  have hb := (abs_le.mp (hx (anchorIndex a))).1
  linarith

theorem recovered_rod_positive {z : Fin 81 → ℝ} (hz : RootSpec z) (e : Fin 63) :
    0 < recovered z ⟨83 + e.val, by omega⟩ :=
  rod_positive (recovered z) (recovered_box hz) e

end DiskCovering.N17.Root.MultiplierBounds
