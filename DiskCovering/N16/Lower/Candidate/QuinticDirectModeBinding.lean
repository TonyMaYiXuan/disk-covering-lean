module

public import DiskCovering.N16.Lower.Candidate.QuinticModeIndexBinding
meta import DiskCovering.N16.Lower.Candidate.QuinticModeIndexBinding

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.QuinticDirectModeBinding

open DiskCovering.N16.Root

open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast
open DiskCovering.N16.Lower.Candidate.QuinticFourierBinding
open DiskCovering.N16.Lower.Candidate.QuinticQuarticGrouping

abbrev AnchorIndex := Fin 12
abbrev ModeIndex := Fin 2278

theorem quarticDecode_flat (p : (AnchorIndex × AnchorIndex) ×
    (AnchorIndex × AnchorIndex)) :
    quarticDecode ⟨quarticFlat p, quartic_flat_lt p⟩ = p := by
  apply Prod.ext
  · apply Prod.ext <;> apply Fin.ext
    · dsimp [quarticDecode, quarticFlat]
      omega
    · dsimp [quarticDecode, quarticFlat]
      omega
  · apply Prod.ext <;> apply Fin.ext
    · dsimp [quarticDecode, quarticFlat]
      omega
    · dsimp [quarticDecode, quarticFlat]
      omega

/-! This is the semantic, non-array version of the quartic mode gate.  It
    checks the canonical frequency against the mode table at the index
    returned by the same binary-search implementation used by FastFin. -/
def directQuarticModeCheck : Bool :=
  allFin (fun n : Fin 20736 =>
    let p := quarticDecode n
    decide (
      modeIndexOf (quarticFrequency p.1.1 p.1.2 p.2.1 p.2.2) < 2278 ∧
      modeMatchesNat (quarticFrequency p.1.1 p.1.2 p.2.1 p.2.2)
        (modeIndexOf (quarticFrequency p.1.1 p.1.2 p.2.1 p.2.2)) = true))

theorem directQuarticModeCheck_true : directQuarticModeCheck = true := by
  native_decide

theorem direct_quartic_mode (i j k l : AnchorIndex) :
    modeIndexOf (quarticFrequency i j k l) < 2278 ∧
      modeMatchesNat (quarticFrequency i j k l)
        (modeIndexOf (quarticFrequency i j k l)) = true := by
  let n : Fin 20736 :=
    ⟨quarticFlat ((i, j), (k, l)), quartic_flat_lt ((i, j), (k, l))⟩
  have h := (allFin_eq_true_iff (P := fun n : Fin 20736 =>
      let p := quarticDecode n
      modeIndexOf (quarticFrequency p.1.1 p.1.2 p.2.1 p.2.2) < 2278 ∧
        modeMatchesNat (quarticFrequency p.1.1 p.1.2 p.2.1 p.2.2)
          (modeIndexOf (quarticFrequency p.1.1 p.1.2 p.2.1 p.2.2)) = true)).mp
    (by simpa [directQuarticModeCheck] using directQuarticModeCheck_true) n
  have hflat : quarticDecode n = ((i, j), (k, l)) := by
    exact quarticDecode_flat _
  simpa [hflat] using h

theorem direct_quartic_mode_match (i j k l : AnchorIndex) :
    modeMatches (quarticFrequency i j k l)
      ⟨modeIndexOf (quarticFrequency i j k l),
        (direct_quartic_mode i j k l).1⟩ = true := by
  simpa [modeMatchesNat, (direct_quartic_mode i j k l).1] using
    (direct_quartic_mode i j k l).2

end DiskCovering.N16.Lower.Candidate.QuinticDirectModeBinding
