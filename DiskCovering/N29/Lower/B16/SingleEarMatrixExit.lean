module

public import DiskCovering.N29.Lower.B16.Ear.PhysicalPrice
public import DiskCovering.N29.Lower.B16.SingleEarMatrixRoot
public import DiskCovering.N29.Lower.B16.SingleEarAccount

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix
open Ear.Classification.SixteenSingleEar.Matrix (floor_with)
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.OriginalArea Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot radii)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=16} {i : Slot}

/-- Numerics price the exact original disk scale and the actual common endpoint
radii on both seven-step paths. Every angle and triangle below comes from R. -/
theorem lower (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i)
    (R : Compressed D hb i) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    12*(single:ℝ)+12*(13/10:ℝ)<demand R T := by
  have paid := (Rat.cast_lt (K:=ℝ)).2 budget
  push_cast at paid
  exact floor_with cell threshold statePrice _ cover complete path paid M coarse cap one R T pos

end
end DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix
