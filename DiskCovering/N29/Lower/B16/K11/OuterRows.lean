module

public import DiskCovering.N29.Lower.B16.K11.AnchorInput
public import DiskCovering.N29.Lower.B16.K11.ShiftFaces
meta import DiskCovering.N29.Lower.B16.K11.AnchorInput
meta import DiskCovering.N29.Lower.B16.K11.ShiftFaces
public import DiskCovering.N29.Lower.B16.K11.OuterPoses.Group00
public import DiskCovering.N29.Lower.B16.K11.OuterPoses.Group01
public import DiskCovering.N29.Lower.B16.K11.OuterPoses.Group02
public import DiskCovering.N29.Lower.B16.K11.OuterPoses.Group03
public import DiskCovering.N29.Lower.B16.K11.OuterPoses.Group04
public import DiskCovering.N29.Lower.B16.K11.OuterPoses.Group05
public import DiskCovering.N29.Lower.B16.K11.OuterPoses.Group06
public import DiskCovering.N29.Lower.B16.K11.OuterPoses.Group07
meta import DiskCovering.N29.Lower.B16.K11.OuterPoses.Group00
meta import DiskCovering.N29.Lower.B16.K11.OuterPoses.Group01
meta import DiskCovering.N29.Lower.B16.K11.OuterPoses.Group02
meta import DiskCovering.N29.Lower.B16.K11.OuterPoses.Group03
meta import DiskCovering.N29.Lower.B16.K11.OuterPoses.Group04
meta import DiskCovering.N29.Lower.B16.K11.OuterPoses.Group05
meta import DiskCovering.N29.Lower.B16.K11.OuterPoses.Group06
meta import DiskCovering.N29.Lower.B16.K11.OuterPoses.Group07

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
open OuterPoses.Classification.SixteenRingCore.Eleven.Annular (posesGroup00 posesGroup01 posesGroup02 posesGroup03 posesGroup04 posesGroup05 posesGroup06 posesGroup07)
open Geometry.Basic (length)
structure Weights where
  degree : Nat
  prices : Array Nat
  deriving Inhabited
def polynomial (i : Id) : Option Weights := do
  let entry ← polynomialData i
  guard ((entry.1 == 2 || entry.1 == 3) && entry.2.size == 169 && entry.2.all (fun p => decide (0 < p)))
  return ⟨entry.1, entry.2⟩
def retained (i : Id) := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.tariff DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Eleven.input i.val = -1
instance (i : Id) : Decidable (retained i) := by unfold retained; infer_instance
def classAt (i : Id) : Nat :=
  if ¬retained i then 0 else if (polynomial i).isSome then 1 else if (anchored i).isSome then 2 else 3
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem directory_ok : directory.isSome = true ∧
    (∀ i : Id, ((polynomial i).isSome = true ∨ (anchored i).isSome = true) → retained i) ∧
    (∀ i : Id, (polynomial i).isSome = true → (anchored i).isSome = false) ∧
    ∀ k : Fin 4, ((List.finRange 9312).filter (fun i => classAt i == k.val)).length =
      ([6105, 2357, 308, 542][k.val]?).getD 0 := by native_decide

private theorem pose_of_slice (lo len : Nat) (hbound : lo + len ≤ 9312)
    (h : ∀ j : Fin len, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.tariff DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Eleven.input (lo + j.val) = -1 →
      ∀ b a, Stamp (g ⟨lo + j.val, by omega⟩) b a)
    (i : Id) (hlo : lo ≤ i.val) (hhi : i.val - lo < len)
    (hi : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.tariff DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Eleven.input i.val = -1) (b : Bool) (a : S) :
    Stamp (g i) b a := by
  have hidx : (⟨lo + (i.val - lo), by omega⟩ : Id) = i := Fin.ext (by dsimp; omega)
  have hsum : lo + (i.val - lo) = i.val := by omega
  have hp := h ⟨i.val - lo, hhi⟩ (by simpa only [hsum] using hi) b a
  simpa only [hidx] using hp

theorem all_poses : ∀ i : Id, retained i → ∀ b a, Stamp (g i) b a := by
  intro i hi b a
  dsimp only [retained] at hi
  by_cases h0 : i.val < 3235
  · exact pose_of_slice 0 3235 (by omega) posesGroup00 i (by omega) (by omega) hi b a
  by_cases h1 : i.val < 4387
  · exact pose_of_slice 3235 1152 (by omega) posesGroup01 i (by omega) (by omega) hi b a
  by_cases h2 : i.val < 5812
  · exact pose_of_slice 4387 1425 (by omega) posesGroup02 i (by omega) (by omega) hi b a
  by_cases h3 : i.val < 6570
  · exact pose_of_slice 5812 758 (by omega) posesGroup03 i (by omega) (by omega) hi b a
  by_cases h4 : i.val < 7349
  · exact pose_of_slice 6570 779 (by omega) posesGroup04 i (by omega) (by omega) hi b a
  by_cases h5 : i.val < 8294
  · exact pose_of_slice 7349 945 (by omega) posesGroup05 i (by omega) (by omega) hi b a
  by_cases h6 : i.val < 8876
  · exact pose_of_slice 8294 582 (by omega) posesGroup06 i (by omega) (by omega) hi b a
  exact pose_of_slice 8876 436 (by omega) posesGroup07 i (by omega) (by omega) hi b a
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
