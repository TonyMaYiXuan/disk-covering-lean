module

public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block000
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block001
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block002
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block003
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block004
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block005
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block006
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block007
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block008
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block009
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block000
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block001
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block002
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block003
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block004
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block005
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block006
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block007
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block008
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.Block009

@[expose] public section
namespace DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices
open DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial (AngularValid Chart PriceValid)
open DiskCovering.N30.Lower.Classification.TwoFan.Prices (row)

def chartsChunk0 : Fin 10 → Chart
  | ⟨0, _⟩ => Block000.row
  | ⟨1, _⟩ => Block001.row
  | ⟨2, _⟩ => Block002.row
  | ⟨3, _⟩ => Block003.row
  | ⟨4, _⟩ => Block004.row
  | ⟨5, _⟩ => Block005.row
  | ⟨6, _⟩ => Block006.row
  | ⟨7, _⟩ => Block007.row
  | ⟨8, _⟩ => Block008.row
  | ⟨9, _⟩ => Block009.row

theorem angular_chunk0 (i : Fin 10) : AngularValid (chartsChunk0 i) := by
  fin_cases i
  · exact Block000.angular_valid
  · exact Block001.angular_valid
  · exact Block002.angular_valid
  · exact Block003.angular_valid
  · exact Block004.angular_valid
  · exact Block005.angular_valid
  · exact Block006.angular_valid
  · exact Block007.angular_valid
  · exact Block008.angular_valid
  · exact Block009.angular_valid

theorem price_chunk0 (i : Fin 10) : PriceValid (chartsChunk0 i) := by
  fin_cases i
  · exact Block000.price_valid
  · exact Block001.price_valid
  · exact Block002.price_valid
  · exact Block003.price_valid
  · exact Block004.price_valid
  · exact Block005.price_valid
  · exact Block006.price_valid
  · exact Block007.price_valid
  · exact Block008.price_valid
  · exact Block009.price_valid

end DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices
