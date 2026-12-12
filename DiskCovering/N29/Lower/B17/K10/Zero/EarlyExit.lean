module

public import DiskCovering.N29.Lower.B17.K10.Zero.EarlyBlocks.Block000
public import DiskCovering.N29.Lower.B17.K10.Zero.EarlyBlocks.Block001
public import DiskCovering.N29.Lower.B17.K10.Zero.EarlyBlocks.Block002
public import DiskCovering.N29.Lower.B17.K10.Zero.EarlyBlocks.Block003
public import DiskCovering.N29.Lower.B17.K10.Zero.CommonGates
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalOriginal

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Early
open DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods
theorem all_rows (k : Id) : fixed (rep k) = true := by
  by_cases h0 : k.val < 440
  · exact of_range EarlyBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Early.Block000.checked k (by omega) h0
  by_cases h1 : k.val < 880
  · exact of_range EarlyBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Early.Block001.checked k (by omega) h1
  by_cases h2 : k.val < 1280
  · exact of_range EarlyBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Early.Block002.checked k (by omega) h2
  exact of_range EarlyBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Early.Block003.checked k (by omega) k.isLt

theorem paid (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (early : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i ≤ 1) : fixed i = true := by
  obtain ⟨a, b, c⟩ := same i early
  simpa only [fixed, a, b, c] using all_rows (loc i)
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Early

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Early
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (high word)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover}

theorem word_four (V : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Live C) : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate V.word=4 := by
  have total:=((DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.catalog.2.2 V.word).1)
  have high : ¬ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate V.word≤1 := by
    intro h
    have ok:=paid V.word h
    rw [V.early h] at ok
    contradiction
  have other : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate V.word≠2 := by
    intro h
    have ok:=CommonResponse.Certified.paid V.word h
    rw [V.common h] at ok
    contradiction
  have last:=V.no_direct
  omega

end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Early
