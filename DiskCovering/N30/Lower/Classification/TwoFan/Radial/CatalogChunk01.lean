module

public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block010
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block011
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block012
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block013
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block014
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block015
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block016
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block017
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block018
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block019
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block010
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block011
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block012
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block013
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block014
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block015
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block016
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block017
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block018
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block019

@[expose] public section
namespace DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices
open DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial (AngularValid Chart PriceValid)
open DiskCovering.N30.Lower.Classification.TwoFan.Prices (row)

def chartsChunk1 : Fin 10 → Chart
  | ⟨0, _⟩ => Block010.row
  | ⟨1, _⟩ => Block011.row
  | ⟨2, _⟩ => Block012.row
  | ⟨3, _⟩ => Block013.row
  | ⟨4, _⟩ => Block014.row
  | ⟨5, _⟩ => Block015.row
  | ⟨6, _⟩ => Block016.row
  | ⟨7, _⟩ => Block017.row
  | ⟨8, _⟩ => Block018.row
  | ⟨9, _⟩ => Block019.row

theorem angular_chunk1 (i : Fin 10) : AngularValid (chartsChunk1 i) := by
  fin_cases i
  · exact Block010.angular_valid
  · exact Block011.angular_valid
  · exact Block012.angular_valid
  · exact Block013.angular_valid
  · exact Block014.angular_valid
  · exact Block015.angular_valid
  · exact Block016.angular_valid
  · exact Block017.angular_valid
  · exact Block018.angular_valid
  · exact Block019.angular_valid

theorem price_chunk1 (i : Fin 10) : PriceValid (chartsChunk1 i) := by
  fin_cases i
  · exact Block010.price_valid
  · exact Block011.price_valid
  · exact Block012.price_valid
  · exact Block013.price_valid
  · exact Block014.price_valid
  · exact Block015.price_valid
  · exact Block016.price_valid
  · exact Block017.price_valid
  · exact Block018.price_valid
  · exact Block019.price_valid

end DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices
